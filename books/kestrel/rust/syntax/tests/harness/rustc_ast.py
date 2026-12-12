#!/usr/bin/env python3
#
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Read the abstract syntax tree that rustc prints.

rustc prints the tree that its parser makes of a file, before macro
expansion and before code is removed by cfg, with

    RUSTC_BOOTSTRAP=1 rustc --edition E -Zunpretty=ast-tree FILE

(the variable lets the released compiler take the option).  The output
is the tree in Rust's pretty debug format, one component on each line.

    rustc_ast.py census FILES.json [--edition E] [--jobs N]

prints, for the files of FILES.json (as gen_files.py writes them) that
rustc parses, every struct with its fields, every variant of an enum
with the number of its arguments, and how many times each occurs.
It says which of the types of rustc_ast, and which of their variants,
the parser makes of real code.

As a module, parse(text) returns the tree: a struct is
('struct', name, [(field, value), ...]), a tuple struct or a variant
with arguments is ('tuple', name, [value, ...]) (the name is '' for a
plain tuple), a list is ('list', [value, ...]), and anything else is
('atom', text): a name, a number, a string, a span, an identifier.

The compiler is the one that `rustup which --toolchain TOOLCHAIN rustc`
names, unless the environment variable RUSTC gives a path.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import subprocess
import sys
import tempfile

TOOLCHAIN = '1.87.0'

OPEN = {'{': 'struct', '(': 'tuple', '[': 'list'}
CLOSE = {'}': 'struct', ')': 'tuple', ']': 'list'}


def find_rustc():
    if os.environ.get('RUSTC'):
        return os.environ['RUSTC']
    return subprocess.run(['rustup', 'which', '--toolchain', TOOLCHAIN, 'rustc'],
                          capture_output=True, text=True, check=True).stdout.strip()


def parse(text):
    """The tree of rustc's pretty debug output."""
    lines = [l.strip() for l in text.split('\n') if l.strip()]
    pos = 0

    def value(first):
        """The value that starts with the text first, at lines[pos - 1]."""
        nonlocal pos
        if first and first[-1] in OPEN and not first.endswith("'('") \
           and not first.endswith('"'):
            kind = OPEN[first[-1]]
            name = first[:-1].strip()
            items = []
            while True:
                line = lines[pos]
                pos += 1
                stripped = line.rstrip(',')
                if stripped in CLOSE and CLOSE[stripped] == kind:
                    break
                if kind == 'struct':
                    field, _, rest = line.partition(': ')
                    items.append((field, value(rest)))
                else:
                    items.append(value(line))
            if kind == 'struct':
                return ('struct', name, items)
            if kind == 'tuple':
                return ('tuple', name, items)
            return ('list', items)
        return ('atom', first.rstrip(','))

    pos = 1
    return value(lines[0])


def rustc_ast(source, edition, rustc):
    """rustc's tree of a source text, or None if rustc does not parse it."""
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, 'lib.rs')
        with open(path, 'w', encoding='utf-8', newline='') as f:
            f.write(source)
        env = dict(os.environ, RUSTC_BOOTSTRAP='1')
        r = subprocess.run([rustc, '--edition', edition,
                            '-Zunpretty=ast-tree', path],
                           capture_output=True, text=True, env=env)
    if r.returncode != 0 or not r.stdout.startswith('Crate'):
        return None
    return parse(r.stdout)


def census(tree, counts):
    """Count the structs, with their fields, and the variants of a tree."""
    kind = tree[0]
    if kind == 'struct':
        counts[('struct', tree[1], tuple(f for f, _ in tree[2]))] += 1
        for _, v in tree[2]:
            census(v, counts)
    elif kind == 'tuple':
        counts[('tuple', tree[1], len(tree[2]))] += 1
        for v in tree[2]:
            census(v, counts)
    elif kind == 'list':
        for v in tree[1]:
            census(v, counts)
    else:
        text = tree[1]
        if text and (text[0].isalpha() or text[0] == '_') \
           and text.replace('_', '').isalnum():
            counts[('atom', text, 0)] += 1


def census_of(args):
    source, edition, rustc = args
    tree = rustc_ast(source, edition, rustc)
    counts = collections.Counter()
    if tree is not None:
        census(tree, counts)
    return tree is not None, counts


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=['census'])
    ap.add_argument('files')
    ap.add_argument('--edition', default='2021')
    ap.add_argument('--jobs', type=int, default=4)
    a = ap.parse_args()

    tests = json.load(open(a.files))
    rustc = find_rustc()
    sources = [(t['text'], a.edition, rustc) for t in tests]
    total = collections.Counter()
    parsed = 0
    with concurrent.futures.ProcessPoolExecutor(a.jobs) as pool:
        for ok, counts in pool.map(census_of, sources, chunksize=4):
            parsed += ok
            total.update(counts)
    print('%d files, %d parsed by rustc' % (len(sources), parsed))
    for kind in ('struct', 'tuple', 'atom'):
        print()
        print({'struct': 'Structs and their fields',
               'tuple': 'Tuple structs and variants, with their arity',
               'atom': 'Names alone: variants without arguments'}[kind])
        for (k, name, shape), n in sorted(total.items()):
            if k != kind:
                continue
            if kind == 'struct':
                print('%9d  %s { %s }' % (n, name, ', '.join(shape)))
            elif kind == 'tuple':
                print('%9d  %s/%d' % (n, name or '(tuple)', shape))
            else:
                print('%9d  %s' % (n, name))


if __name__ == '__main__':
    sys.exit(main())
