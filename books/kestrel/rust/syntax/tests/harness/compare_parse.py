#!/usr/bin/env python3
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Compare the results of run_rustc_parse.py with those of the ACL2 parser.

usage: compare_parse.py TESTSDIR RUSTCDIR ACL2OUT.lsp [--out FILE] [--examples N]
                        [CATEGORY...]

Compares, per test, whether rustc and the ACL2 parser accept the input.
The ACL2 parser accepts it when it returns a tree from all its token
trees, without lifetimes or labels whose names are reserved in the
edition, and without constructs that the version, in the edition,
does not allow (the driver writes :ok, or the name of a check that
fails); it rejects it when the driver writes :lex, :unbal, :parse,
:reserved, or :restricted.
An input on which the parser returns a tree that fails a check of the
specification (:glue, :grammatical, :reparse, or :derivation),
or that the printers do not print (:print, or :print-tokens for the
tokens of the input), is reported whatever rustc does: there should be
none.
Prints the totals, then the disagreements grouped by kind, known gap,
and rustc's first error, with a few examples each; --out also writes
all of them as JSON.

A disagreement is tagged as a known gap when the input contains
something on which the two sides are known to differ (see known_gaps
below).  The tags are heuristics on the input text, so read the
examples of a tagged group before trusting it.
"""
import argparse, collections, json, os, re


# Patterns of unstable features that rustc's parser accepts,
# leaving them to a later check: box patterns, and `mut ref`
# in the shorthand of a field of a struct pattern.
UNSTABLE_PATTERN = re.compile(r'\bbox\b|\bmut\s+ref\b')

# Expressions of unstable features that rustc's parser accepts,
# leaving them to a later check: static closures (coroutines),
# and try blocks, with a warning.
UNSTABLE_EXPRESSION = re.compile(r'\bstatic\s+(move\s+)?(\||\|\|)|\btry\s*\{')

# Items of unstable features that rustc's parser accepts, leaving them
# to a later check: `default` before an item (specialization), auto
# traits, trait aliases, and `macro` definitions (decl_macro), the last
# three with a warning; and, in an extern block, types (extern_types),
# where the place is an extern block or the input has one.
UNSTABLE_ITEM = re.compile(r'\bdefault\s+[a-z]|\bauto\s+trait\b|\btrait\b[^{;]*=|\bmacro\s+\w')
UNSTABLE_EXTERN_ITEM = re.compile(r'\btype\b')
UNSTABLE_EXTERN_BLOCK = re.compile(r'\bextern\b[^{};]*\{[^}]*\btype\b')


def known_gaps(place, text):
    # Syntax of unstable features, which the parser does not cover.
    if place.startswith('pattern'):
        unstable = UNSTABLE_PATTERN.search(text)
    else:
        unstable = (UNSTABLE_EXPRESSION.search(text) or UNSTABLE_ITEM.search(text)
                    or UNSTABLE_EXTERN_BLOCK.search(text)
                    or (place == 'extern-items' and UNSTABLE_EXTERN_ITEM.search(text)))
    return ['unstable'] if unstable else []


REJECTED = (':LEX', ':UNBAL', ':PARSE', ':RESERVED', ':RESTRICTED')
CHECKS = (':GLUE', ':GRAMMATICAL', ':REPARSE', ':DERIVATION',
          ':PRINT', ':PRINT-TOKENS')


def compare(ours, r):
    """How the driver's result compares with rustc's result r."""
    if ours is None:
        return 'missing from the ACL2 results'
    if ours in CHECKS:
        return 'the check %s fails' % ours[1:].lower()
    if ours in REJECTED:
        if not r['ok']:
            return 'agree'
        return {':LEX': 'rustc accepts, the ACL2 lexer or tokenizer rejects',
                ':UNBAL': 'rustc accepts, the ACL2 token-tree builder rejects',
                ':PARSE': 'rustc accepts, the ACL2 parser rejects',
                ':RESERVED': 'rustc accepts, the ACL2 check of reserved lifetimes rejects',
                ':RESTRICTED': 'rustc accepts, the ACL2 check of the version rejects'}[ours]
    if ours == ':OK':
        return 'agree' if r['ok'] else 'rustc rejects, the ACL2 parser accepts'
    return 'unexpected ACL2 result'


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('tests_dir')
    ap.add_argument('rustc_dir')
    ap.add_argument('acl2_out')
    ap.add_argument('--out')
    ap.add_argument('--examples', type=int, default=6)
    ap.add_argument('categories', nargs='*')
    a = ap.parse_args()

    acl2 = {}
    for m in re.finditer(r'\("([^"]+)"\s+(:[A-Z-]+)\)', open(a.acl2_out).read()):
        acl2[m.group(1)] = m.group(2)

    totals, accepted, rows = collections.Counter(), collections.Counter(), []
    for fn in sorted(os.listdir(a.rustc_dir)):
        cat = fn[:-5]
        if not fn.endswith('.json') or (a.categories and cat not in a.categories):
            continue
        tests = {t['id']: t for t in json.load(open(os.path.join(a.tests_dir, fn),
                                                    encoding='utf-8'))}
        for tid, r in json.load(open(os.path.join(a.rustc_dir, fn))).items():
            t = tests[tid]
            ours = acl2.get(tid)
            kind = compare(ours, r)
            totals[kind] += 1
            if kind == 'agree' and r['ok']:
                accepted[t['place']] += 1
            if kind != 'agree':
                rows.append({'cat': cat, 'kind': kind,
                             'known': known_gaps(t['place'], t['text']),
                             'id': tid, 'place': t['place'], 'text': t['text'],
                             'rustc': r, 'acl2': ours})

    print(sum(totals.values()), 'tests')
    for kind, n in totals.most_common():
        print(f'{n:8d}  {kind}')
    print('accepted by both, by place:',
          ', '.join(f'{p} {n}' for p, n in sorted(accepted.items())))

    groups = collections.defaultdict(list)
    for row in rows:
        r = row['rustc']
        msg = r['errs'][0] if r['errs'] else 'accepted'
        msg = re.sub(r'`[^`]*`', '`..`', msg)
        groups[(row['kind'], ' '.join(row['known']) or '-', msg)].append(row)
    for (kind, known, msg), g in sorted(groups.items(),
                                        key=lambda kv: (kv[0][1] != '-', -len(kv[1]))):
        print(f'\n{len(g)}  {kind}  [known gap: {known}]  [rustc: {msg}]')
        for row in g[:a.examples]:
            print(f"      {row['id']:20s} {row['place']:15s} {row['text']!r}  ACL2: {row['acl2']}")

    untagged = sum(1 for row in rows if not row['known'])
    print(f'\n{len(rows)} disagreements, {untagged} of them outside the known gaps')
    if a.out:
        json.dump(rows, open(a.out, 'w'), ensure_ascii=True, indent=0)


main()
