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
trees (the driver writes :ok, or the name of a check that fails);
it rejects it when the driver writes :lex, :unbal, or :parse.
An input on which the parser returns a tree that fails a check of the
specification (:glue, :grammatical, :reparse, or :derivation) is
reported whatever rustc does: there should be none.
Prints the totals, then the disagreements grouped by kind, known gap,
and rustc's first error, with a few examples each; --out also writes
all of them as JSON.

A disagreement is tagged as a known gap when the input contains
something on which the two sides are known to differ (see known_gaps
below).  The tags are heuristics on the input text, so read the
examples of a tagged group before trusting it.
"""
import argparse, collections, json, os, re


def expression_texts(text):
    """The texts of the expressions that the inputs of types have:
    the length of each array type (what follows a `;` that is right
    inside brackets, up to the bracket), and what each block has
    between its braces (a group in braces is a block unless it follows
    `!`, which makes it the argument of a macro invocation)."""
    texts, stack = [], []
    for i, ch in enumerate(text):
        if ch in '([{':
            block = ch == '{' and not text[:i].rstrip().endswith('!')
            stack.append([ch, None, block, i])
        elif ch in ')]}':
            if stack:
                open_ch, semi, block, start = stack.pop()
                if open_ch == '[' and semi is not None:
                    texts.append(text[semi + 1:i])
                elif block:
                    texts.append(text[start + 1:i])
        elif ch == ';' and stack and stack[-1][0] == '[' and stack[-1][1] is None:
            stack[-1][1] = i
    return texts


# The expressions that the parser covers before those of P4:
# a literal, a negated literal, a block (also empty), a path
# (with arguments after `::`, or qualified), and a macro invocation.
P2_EXPRESSION = re.compile(r'^$'
                           r'|^(-\s*)?(\d+|true|false)$'
                           r'|^\{.*\}$'
                           r'|^(::\s*|<.*>\s*::\s*)?\w+'
                           r'(\s*::\s*(\w+|<.*>|\(.*\)(\s*->\s*\w+)?))*'
                           r'(\s*!\s*(\(.*\)|\[.*\]|\{.*\}))?$')


# Patterns of unstable features that rustc's parser accepts,
# leaving them to a later check: box patterns, and `mut ref`
# in the shorthand of a field of a struct pattern.
UNSTABLE_PATTERN = re.compile(r'\bbox\b|\bmut\s+ref\b')


def known_gaps(place, text):
    tags = []
    # An array length or a block that is an expression
    # that the parser does not cover yet (P4).
    # In a pattern, a group in braces holds the fields of a struct pattern.
    if (not place.startswith('pattern')
            and any(not P2_EXPRESSION.match(e.strip()) for e in expression_texts(text))):
        tags.append('expression')
    # Syntax of unstable features, which the parser does not cover.
    if place.startswith('pattern') and UNSTABLE_PATTERN.search(text):
        tags.append('unstable')
    return tags


REJECTED = (':LEX', ':UNBAL', ':PARSE')
CHECKS = (':GLUE', ':GRAMMATICAL', ':REPARSE', ':DERIVATION')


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
                ':PARSE': 'rustc accepts, the ACL2 parser rejects'}[ours]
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
