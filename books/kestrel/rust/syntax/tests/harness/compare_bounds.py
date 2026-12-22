#!/usr/bin/env python3
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Compare the token boundaries of the ACL2 lexer with those of the
Reference's interpreter, or of lexeywan.

usage: compare_bounds.py [--fine] [--examples N] TESTSDIR REFDIR
                         ACL2BOUNDS.lsp [CATEGORY...]

REFDIR holds the results of the reference-driver, or, with --fine,
those of the command dump that lexeywan.patch adds to lexeywan;
ACL2BOUNDS.lsp is written by rust$::rv-go-bounds.  Compares, per test,
whether both sides accept the input and, if so, whether their tokens
start and end at the same places.  Prints the totals, then the
disagreements grouped by kind and known gap (as in compare.py), with a
few examples each.

lexeywan's punctuation tokens are single characters, so with --fine
each ACL2 token made only of punctuation characters (and not a comment)
is split into its characters before comparing.  The offsets are those
of the input with a line feed appended and each CR LF pair replaced by
LF, on both sides.
"""
import argparse, collections, json, os, re

PUNCT = set('!#$%&*+,-./:;<=>?@^|~()[]{}')


def known_gaps(text, fine):
    # The characters of identifiers depend on the version of Unicode:
    # the ACL2 lexer uses that of the version of Rust that it is given,
    # 17.0.0 for Rust 1.100.0, and the Reference's interpreter
    # a later version (that of its crate unicode-ident).
    # lexeywan's implementation uses 17.0.0, so with it there is no gap.
    tags = []
    if not fine and any(ord(ch) > 127 for ch in text):
        tags.append('unicode-version')
    return tags


def split_punctuation(text, bounds):
    """BOUNDS, with each token of TEXT made only of punctuation characters
    (and not a comment) split into its characters."""
    out = []
    for s, e in bounds:
        tok = text[s:e]
        if len(tok) > 1 and all(c in PUNCT for c in tok) and not tok.startswith(('//', '/*')):
            out.extend([i, i + 1] for i in range(s, e))
        else:
            out.append([s, e])
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('tests_dir')
    ap.add_argument('ref_dir')
    ap.add_argument('acl2_bounds')
    ap.add_argument('--fine', action='store_true')
    ap.add_argument('--examples', type=int, default=6)
    ap.add_argument('categories', nargs='*')
    a = ap.parse_args()
    other = 'lexeywan' if a.fine else 'Reference'

    acl2 = {}
    # A rejected input is printed as a dotted pair: ("id" . :ERR).
    form = re.compile(r'\("([^"]+)"((?:\s+\(\d+ \. \d+\))*|\s+\.\s+:ERR|\s+\.\s+:UNBAL)\s*\)')
    for m in form.finditer(open(a.acl2_bounds).read()):
        body = m.group(2).strip(' .\n')
        acl2[m.group(1)] = (None if body in (':ERR', ':UNBAL') else
                            [[int(s), int(e)] for s, e in re.findall(r'\((\d+) \. (\d+)\)', body)])

    totals, groups = collections.Counter(), collections.defaultdict(list)
    for fn in sorted(os.listdir(a.ref_dir)):
        cat = fn[:-5]
        if not fn.endswith('.json') or (a.categories and cat not in a.categories):
            continue
        texts = {t['id']: t['text']
                 for t in json.load(open(os.path.join(a.tests_dir, fn), encoding='utf-8'))}
        for tid, r in json.load(open(os.path.join(a.ref_dir, fn))).items():
            if tid not in acl2:
                kind = 'missing from the ACL2 results'
            else:
                ours = acl2[tid]
                if ours is not None and a.fine:
                    ours = split_punctuation((texts[tid] + '\n').replace('\r\n', '\n'), ours)
                theirs = [t[:2] for t in r['toks']] if r['ok'] else None
                if ours is None and theirs is None:
                    kind = 'agree'
                elif ours is None:
                    kind = f'{other} accepts, ACL2 rejects'
                elif theirs is None:
                    kind = f'{other} rejects, ACL2 accepts'
                else:
                    kind = 'agree' if ours == theirs else 'boundaries differ'
            totals[kind] += 1
            if kind != 'agree':
                shown = (r['toks'] or r.get('errs')) if a.fine else r['toks']
                groups[(kind, ' '.join(known_gaps(texts[tid], a.fine)) or '-')].append(
                    (tid, texts[tid], shown, acl2.get(tid)))

    print(sum(totals.values()), 'tests')
    for kind, n in totals.most_common():
        print(f'{n:8d}  {kind}')
    untagged = 0
    for (kind, known), g in sorted(groups.items(), key=lambda kv: (kv[0][1] != '-', -len(kv[1]))):
        untagged += len(g) if known == '-' else 0
        print(f'\n{len(g)}  {kind}  [known gap: {known}]')
        for tid, text, toks, ours in g[:a.examples]:
            print(f'      {tid:16s} {text!r}\n          {other + ":":11s}{toks}\n'
                  f'          {"ACL2:":11s}{ours}')
    print(f'\n{sum(len(g) for g in groups.values())} disagreements, '
          f'{untagged} of them outside the known gaps')


main()
