#!/usr/bin/env python3
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Compare the lexemes of the ACL2 lexer with the tokens of rustc's lexer.

usage: compare_kinds.py [--deep] [--lexer-verdicts] [--examples N]
                        TESTS RUSTC LEXER ACL2KINDS.lsp [CATEGORY...]

TESTS is a directory of test files (gen_tests.py), and RUSTC and LEXER
are directories of results; or TESTS is a JSON file of tests, and RUSTC
and LEXER are files of results.  RUSTC holds the results of run_rustc.py,
LEXER those of rustc-lexer-driver, in the same edition, and ACL2KINDS.lsp
is written by rust$::rv-go-kinds, in that edition too.

With --lexer-verdicts, RUSTC holds results of rustc-lexer-driver too (it
can be LEXER itself), and the verdict of rustc on each input is taken
from them: accepted when the driver finds no error, with the driver's
count.  This is for inputs too many to run through rustc, such as the
code points of gen_tests.py --identcheck.  The driver does not check
delimiters, so an input with unbalanced delimiters counts as accepted.

On each input that rustc and the ACL2 lexer and tokenizer accept, this
compares the lexemes, whitespace and comments included: where each one
starts and ends, its kind, where the suffix of a literal starts, and the
number of # of a raw string literal.  A keyword is compared as an
identifier, since rustc's lexer does not tell them apart.

It also checks rustc-lexer-driver, which does some of what rustc does
after rustc_lexer: on each input that rustc accepts, the driver should
find no error and count as many token trees as rustc (all the tokens
with --deep, for results of run_rustc.py --deep).

Prints the totals, the lexemes compared by kind, then the disagreements
in groups, with a few examples each.
"""
import argparse, collections, json, os, re

SEXP = re.compile(r'\(|\)|"(?:[^"\\]|\\.)*"|[^\s()]+')


def read_acl2(path):
    """The forms of rv-go-kinds, as {id: [lexeme, ...] or None}.

    A form is ("id" . :ERR) for an input that the lexer or the tokenizer
    rejects, or ("id" (:KIND start end suffix hashes) ...).
    """
    out, stack = {}, [[]]
    for tok in SEXP.findall(open(path, encoding='utf-8').read()):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            form = stack.pop()
            if len(stack) > 1:
                stack[-1].append(form)
                continue
            tid = form[0][1:-1]
            if len(form) == 3 and form[1] == '.':
                out[tid] = None
            else:
                out[tid] = [lexeme(l) for l in form[1:]]
        else:
            stack[-1].append(tok)
    return out


def lexeme(l):
    kind = l[0][1:].lower()
    num = lambda s: None if s == 'NIL' else int(s)
    return (int(l[1]), int(l[2]), 'ident' if kind == 'keyword' else kind,
            num(l[3]), num(l[4]))


def difference(ours, theirs):
    """A name for the first difference between two lists of lexemes."""
    i = next((i for i, (x, y) in enumerate(zip(ours, theirs)) if x != y),
             min(len(ours), len(theirs)))
    x = ours[i] if i < len(ours) else None
    y = theirs[i] if i < len(theirs) else None
    if x and y and x[:2] == y[:2] and x[2] != y[2]:
        return f'kinds differ: ACL2 {x[2]}, rustc {y[2]}'
    if x and y and x[:3] == y[:3]:
        return f'suffix or # of {x[2]} differ'
    return 'boundaries differ'


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('tests')
    ap.add_argument('rustc')
    ap.add_argument('lexer')
    ap.add_argument('acl2_kinds')
    ap.add_argument('--deep', action='store_true')
    ap.add_argument('--lexer-verdicts', action='store_true')
    ap.add_argument('--examples', type=int, default=6)
    ap.add_argument('categories', nargs='*')
    a = ap.parse_args()

    if os.path.isfile(a.tests):
        files = [(a.tests, a.rustc, a.lexer)]
    else:
        files = [(os.path.join(a.tests, fn), os.path.join(a.rustc, fn), os.path.join(a.lexer, fn))
                 for fn in sorted(os.listdir(a.tests))
                 if fn.endswith('.json') and (not a.categories or fn[:-5] in a.categories)]
    acl2 = read_acl2(a.acl2_kinds)
    count = 'deep' if a.deep else 'n'
    totals, kinds = collections.Counter(), collections.Counter()
    groups = collections.defaultdict(list)
    for tests_file, rustc_file, lexer_file in files:
        texts = {t['id']: t['text'] for t in json.load(open(tests_file, encoding='utf-8'))}
        rustc = json.load(open(rustc_file))
        if a.lexer_verdicts:
            rustc = {tid: {'ok': not r['errs'], 'n': None if r['errs'] else r[count]}
                     for tid, r in rustc.items()}
        lexer = json.load(open(lexer_file))
        for tid, r in rustc.items():
            lx = lexer[tid]
            if r['ok'] and lx['errs']:
                groups['the driver finds an error where rustc accepts'].append(
                    (tid, texts[tid], [f'driver: {lx["errs"]}']))
            elif r['ok'] and lx[count] != r['n']:
                groups['the driver counts differently from rustc'].append(
                    (tid, texts[tid], [f'driver: {lx[count]}, rustc: {r["n"]}']))
            if tid not in acl2:
                kind = 'missing from the ACL2 results'
            elif not r['ok'] and acl2[tid] is None:
                kind = 'not compared: both reject'
            elif not r['ok']:
                # The delimiters, which rv-go-kinds does not check,
                # or a later phase (see compare.py).
                kind = 'not compared: rustc rejects, the ACL2 lexer and tokenizer accept'
            elif acl2[tid] is None:
                kind = 'not compared: rustc accepts, the ACL2 lexer or tokenizer rejects'
            else:
                ours = acl2[tid]
                theirs = [tuple(t) for t in lx['toks']]
                if ours == theirs:
                    kind = 'agree'
                    kinds.update(l[2] for l in ours)
                else:
                    kind = 'differ'
                    groups[difference(ours, theirs)].append(
                        (tid, texts[tid], [f'ACL2:  {ours}', f'rustc: {theirs}']))
            totals[kind] += 1

    print(sum(totals.values()), 'tests')
    for kind, n in totals.most_common():
        print(f'{n:8d}  {kind}')
    print(f'\n{sum(kinds.values())} lexemes in the inputs that agree:')
    for kind, n in sorted(kinds.items()):
        print(f'{n:10d}  {kind}')
    for name, g in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        print(f'\n{len(g)}  {name}')
        for tid, text, details in g[:a.examples]:
            print(f'      {tid:16s} {text[:200]!r}')
            for d in details:
                print(f'          {d}')
    print(f'\n{sum(len(g) for g in groups.values())} disagreements')


main()
