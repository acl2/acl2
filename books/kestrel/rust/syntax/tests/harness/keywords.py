#!/usr/bin/env python3
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Compare the keywords of the ACL2 tokenizer with those of rustc 1.87.0.

usage:
  keywords.py words SYMBOL_RS WORDS.lsp
  keywords.py rustc SYMBOL_RS OUT.json [--toolchain TOOLCHAIN]
  keywords.py compare SYMBOL_RS ACL2.lsp RUSTC.json

SYMBOL_RS is rustc's table of symbols, compiler/rustc_span/src/symbol.rs
in the repository rust-lang/rust at the tag 1.87.0.  Its first entries
are the keywords, in groups; rustc tells a keyword from an identifier,
in an edition, with predicates on their positions in the table, which
this script implements after checking that they are those of 1.87.0.

`words` writes, for rust$::rv-go-keywords, the words of the table that
have the form of an identifier: the keywords, then the other symbols.

`rustc` runs rustc on each keyword w, in each edition, as the name of a
function, `fn w() {}`, which rustc's parser rejects exactly when w is
a keyword, and as a raw identifier, `fn r#w() {}`, which rustc rejects
exactly when w cannot be raw; and on all the other symbols at once.
The compiler is the one that `rustup which --toolchain TOOLCHAIN rustc`
names (1.87.0 by default), unless the environment variable RUSTC gives
a path.

`compare` checks, for each word and edition, that the token that the
ACL2 tokenizer makes of w and of r#w, and the class of w in the ACL2
keyword tables, agree with the table and with rustc.  It also lists
the weak keywords of the table beside those of the ACL2 tables.
"""
import argparse, json, os, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

IDENT = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')
EDITIONS = [2021, 2024]

# The predicates of symbol.rs at 1.87.0 that classify() implements.
PREDICATES = {
    'fn is_special(self) -> bool':
        'self <= kw::Underscore',
    'fn is_used_keyword_always(self) -> bool':
        'self >= kw::As && self <= kw::While',
    'fn is_unused_keyword_always(self) -> bool':
        'self >= kw::Abstract && self <= kw::Yield',
    'fn is_used_keyword_conditional(self, edition: impl FnOnce() -> Edition) -> bool':
        '(self >= kw::Async && self <= kw::Dyn) && edition() >= Edition::Edition2018',
    'fn is_unused_keyword_conditional(self, edition: impl Copy + FnOnce() -> Edition) -> bool':
        'self == kw::Gen && edition().at_least_rust_2024()'
        ' || self == kw::Try && edition().at_least_rust_2018()',
    'pub fn is_reserved(self, edition: impl Copy + FnOnce() -> Edition) -> bool':
        'self.is_special() || self.is_used_keyword_always() || self.is_unused_keyword_always()'
        ' || self.is_used_keyword_conditional(edition)'
        ' || self.is_unused_keyword_conditional(edition)',
    'pub fn is_path_segment_keyword(self) -> bool':
        'self == kw::Super || self == kw::SelfLower || self == kw::SelfUpper'
        ' || self == kw::Crate || self == kw::PathRoot || self == kw::DollarCrate',
    'pub fn can_be_raw(self) -> bool':
        'self != kw::Empty && self != kw::Underscore && !self.is_path_segment_keyword()',
}


def block(src, head):
    """The text between `head {` and its matching `}`."""
    i = src.index(head + ' {') + len(head) + 2
    depth = 1
    for j in range(i, len(src)):
        depth += {'{': 1, '}': -1}.get(src[j], 0)
        if depth == 0:
            return src[i:j]
    raise ValueError(f'no end of {head}')


def parse(path):
    """The keywords, as (name, string) in order; their groups, as
    (comment, strings); and the other symbols that are identifiers."""
    src = open(path, encoding='utf-8').read()
    for sig, body in PREDICATES.items():
        m = re.search(re.escape(sig) + r'\s*\{(.*?)\n    \}', src, re.S)
        if not m or ' '.join(m.group(1).split()) != ' '.join(body.split()):
            sys.exit(f'{path}: `{sig}` is not as in rustc 1.87.0')
    entries, groups, comment = [], [], []
    for line in block(src, 'Keywords').split('\n'):
        line = line.strip()
        if line.startswith('//'):
            text = line[2:].strip()
            if text == 'tidy-alphabetical-start':
                groups.append((' '.join(comment), []))
                comment = []
            elif text != 'tidy-alphabetical-end':
                comment.append(text)
        elif m := re.match(r'(\w+):\s*"([^"]*)",', line):
            entries.append(m.groups())
            groups[-1][1].append(m.group(2))
    symbols = []
    for m in re.finditer(r'^\s*(\w+)(?::\s*"([^"]*)")?,', block(src, 'Symbols'), re.M):
        s = m.group(1) if m.group(2) is None else m.group(2)
        if IDENT.match(s):
            symbols.append(s)
    return entries, groups, symbols


def weak_group(groups):
    return next(g for c, g in groups if c.startswith('Weak keywords'))


def classify(entries, groups):
    """For each keyword string, its class in each edition
    (special, used, unused, weak, or other), and whether it can be raw."""
    pos = {name: i for i, (name, _) in enumerate(entries)}
    weak = weak_group(groups)
    out = {}
    for i, (name, s) in enumerate(entries):
        c = {}
        for ed in EDITIONS:
            if i <= pos['Underscore']:
                c[ed] = 'special'
            elif pos['As'] <= i <= pos['While'] or pos['Async'] <= i <= pos['Dyn']:
                c[ed] = 'used'
            elif (pos['Abstract'] <= i <= pos['Yield'] or name == 'Try'
                  or (name == 'Gen' and ed >= 2024)):
                c[ed] = 'unused'
            else:
                c[ed] = 'weak' if s in weak else 'other'
        c['can_be_raw'] = name not in ('Empty', 'Underscore', 'Super', 'SelfLower',
                                       'SelfUpper', 'Crate', 'PathRoot', 'DollarCrate')
        out[s] = c
    return out


def cmd_words(a):
    entries, _, symbols = parse(a.symbol_rs)
    words = [s for _, s in entries if IDENT.match(s)] + symbols
    with open(a.out, 'w') as f:
        f.write('(' + '\n'.join(f'"{w}"' for w in words) + ')\n')
    print(f'{len(words)} words: {len(words) - len(symbols)} keywords, '
          f'{len(symbols)} other symbols')


def compile_ok(rustc, edition, code):
    """Whether rustc compiles code, as a library, and its errors."""
    with tempfile.TemporaryDirectory() as d:
        src = os.path.join(d, 't.rs')
        with open(src, 'w') as f:
            f.write('#![allow(warnings)]\n' + code)
        p = subprocess.run([rustc, '--edition', str(edition), '--crate-type', 'lib',
                            '--emit=metadata', '--out-dir', d, src],
                           capture_output=True, text=True)
        return p.returncode == 0, [l for l in p.stderr.split('\n') if l.startswith('error')]


def cmd_rustc(a):
    rustc = os.environ.get('RUSTC') or subprocess.run(
        ['rustup', 'which', '--toolchain', a.toolchain, 'rustc'],
        capture_output=True, text=True, check=True).stdout.strip()
    version = subprocess.run([rustc, '--version'], capture_output=True, text=True).stdout.strip()
    entries, _, symbols = parse(a.symbol_rs)
    keywords = [s for _, s in entries if IDENT.match(s)]
    jobs = [(w, ed, raw) for w in keywords for ed in EDITIONS for raw in (False, True)]

    def run(job):
        w, ed, raw = job
        return job, compile_ok(rustc, ed, f'fn {"r#" if raw else ""}{w}() {{}}\n')

    results = {}
    with ThreadPoolExecutor(8) as ex:
        for (w, ed, raw), (ok, errs) in ex.map(run, jobs):
            results.setdefault(w, {})[f'{ed}{"-raw" if raw else ""}'] = {'ok': ok, 'errs': errs[:2]}
    others = {}
    for ed in EDITIONS:
        ok, errs = compile_ok(rustc, ed, ''.join(f'fn {w}() {{}}\n' for w in symbols))
        others[str(ed)] = {'ok': ok, 'errs': errs[:20]}
    with open(a.out, 'w') as f:
        json.dump({'rustc': version, 'keywords': results, 'symbols': others}, f, indent=1)
    print(f'{version}: {len(jobs)} runs for {len(keywords)} keywords, '
          f'and {len(symbols)} other symbols in one run per edition')


SEXP = re.compile(r'\(|\)|"(?:[^"\\]|\\.)*"|[^\s()]+')


def read_acl2(path):
    """The forms of rv-go-keywords: ("w" tok raw class tok raw class),
    for editions 2021 and 2024, as {w: {edition: (tok, raw, class)}}."""
    out, stack = {}, [[]]
    for tok in SEXP.findall(open(path, encoding='utf-8').read()):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            form = stack.pop()
            if len(stack) > 1:
                stack[-1].append(form)
                continue
            v = [None if x == 'NIL' else x[1:].lower() for x in form[1:]]
            out[form[0][1:-1]] = {2021: tuple(v[0:3]), 2024: tuple(v[3:6])}
        else:
            stack[-1].append(tok)
    return out


def cmd_compare(a):
    entries, groups, symbols = parse(a.symbol_rs)
    classes = classify(entries, groups)
    acl2 = read_acl2(a.acl2)
    rustc = json.load(open(a.rustc_results))
    print(f'{a.symbol_rs}: keywords in groups')
    for comment, g in groups:
        print(f'  {len(g):3d}  {comment[:72]}')
    print('  not identifiers:', ', '.join(repr(s) for _, s in entries if not IDENT.match(s)))
    print('results of rustc:', rustc['rustc'])

    problems, checks = [], 0
    for _, w in entries:
        if not IDENT.match(w):
            continue
        c = classes[w]
        for ed in EDITIONS:
            tok, raw_tok, table = acl2[w][ed]
            keyword = c[ed] in ('special', 'used', 'unused')
            expect = [
                ('token of w', tok, ['punct'] if w == '_' else ['keyword'] if keyword else ['ident']),
                ('token of r#w', raw_tok, ['raw-ident'] if c['can_be_raw'] else ['err', 'not-one-token']),
                ('rustc accepts fn w', rustc['keywords'][w][str(ed)]['ok'], [not keyword]),
                ('rustc accepts fn r#w', rustc['keywords'][w][f'{ed}-raw']['ok'], [c['can_be_raw']]),
            ]
            if c[ed] != 'weak':
                expect.append(('class in the tables', table,
                               [{'used': 'strict', 'unused': 'reserved'}.get(c[ed])]))
            for what, got, allowed in expect:
                checks += 1
                if got not in allowed:
                    problems.append(f'{w!r}, edition {ed}: {what} is {got}, expected {allowed[0]}')
    for w in symbols:
        for ed in EDITIONS:
            checks += 1
            if acl2[w][ed] != ('ident', 'raw-ident', None):
                problems.append(f'{w!r}, edition {ed}: {acl2[w][ed]}, expected an identifier')
    for ed in EDITIONS:
        checks += 1
        if not rustc['symbols'][str(ed)]['ok']:
            problems.append(f'rustc rejects some other symbols in edition {ed}: '
                            f'{rustc["symbols"][str(ed)]["errs"]}')

    weak = weak_group(groups)
    ours = sorted(w for w in acl2 if acl2[w][2021][2] == 'weak')
    print('\nweak keywords of the table:', ', '.join(weak))
    print('weak keywords of the ACL2 tables:', ', '.join(ours))
    print('  only in the table:', ', '.join(sorted(set(weak) - set(ours))) or 'none')
    print('  only in the ACL2 tables:', ', '.join(sorted(set(ours) - set(weak))) or 'none')
    print(f'\n{len([w for _, w in entries if IDENT.match(w)])} keywords and '
          f'{len(symbols)} other symbols, in editions 2021 and 2024: '
          f'{checks} checks, {len(problems)} problems')
    for p in problems:
        print('  ' + p)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('words')
    p.add_argument('symbol_rs')
    p.add_argument('out')
    p = sub.add_parser('rustc')
    p.add_argument('symbol_rs')
    p.add_argument('out')
    p.add_argument('--toolchain', default='1.87.0')
    p = sub.add_parser('compare')
    p.add_argument('symbol_rs')
    p.add_argument('acl2')
    p.add_argument('rustc_results')
    a = ap.parse_args()
    {'words': cmd_words, 'rustc': cmd_rustc, 'compare': cmd_compare}[a.cmd](a)


main()
