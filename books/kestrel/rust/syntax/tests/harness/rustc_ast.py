#!/usr/bin/env python3
#
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Get the abstract syntax tree of rustc's parser, in two ways.

rustc prints the tree that its parser makes of a file, before macro
expansion and before code is removed by cfg, with

    RUSTC_BOOTSTRAP=1 rustc --edition E -Zunpretty=ast-tree FILE

(the variable lets the released compiler take the option).  The output
is the tree in Rust's pretty debug format, one component on each line.
The program rustc-ast-driver, which is linked with the same compiler,
writes the same tree as an S-expression, without the debug code.

    rustc_ast.py trees FILES.json OUT --driver DRIVER [--edition E] [--jobs N]

runs both on each source text of FILES.json (as gen_files.py writes
them).  OUT gets a directory for each, named by its position (0000,
0001, ...), with four files:

    lib.rs       the source text
    debug.txt    what rustc printed, as rustc wrote it
    export.lsp   what the driver wrote, as the driver wrote it
    debug.lsp    debug.txt as this script reads it (see below)

and the file OUT/index.lsp, a list with an entry ("id" "0000" STATUS)
for each: :both if both programs gave a tree, :neither if rustc
rejected the text (debug.txt may then hold the tree that the parser
made while recovering from the error, which is not used, and
debug.lsp is empty), :debug-only or :export-only if only one gave a
tree, which should not happen.  The ACL2 driver takes it from there
(rv-go-rustc-trees): it checks that debug.lsp, printed back, is
debug.txt, and that the two trees agree.

    rustc_ast.py census FILES.json [--edition E] [--jobs N]

prints, for the source texts that rustc parses, every struct with its
fields, every variant of an enum with the number of its arguments, and
how many times each occurs.  It says which of the types of rustc_ast,
and which of their variants, the parser makes of real code.

As a module, parse(text) returns the tree: a struct is
('struct', name, [(field, value), ...]), a tuple struct or a variant
with arguments is ('tuple', name, [value, ...]) (the name is '' for a
plain tuple), a list is ('list', [value, ...]), and anything else is
('atom', text): a name, a number, a string, a span, an identifier.

debug.lsp holds that tree as one S-expression:

    (:s "Name" ("field" VALUE) ...)   a struct
    (:t "Name" VALUE ...)             a tuple struct or a variant
    (:l VALUE ...)                    a list
    (:a STRING)                       anything else, as it is printed
    (:compact VALUE)                  a value printed on one line

A STRING is "..." when all its characters are printable ASCII (with \\"
and \\\\), and otherwise (:chars CODE ...), the code points.  The
pretty format prints the tokens that a node keeps on one line, in the
format of {:?}; parse_compact reads that line.

The compiler is the one that `rustup which --toolchain TOOLCHAIN rustc`
names, unless the environment variable RUSTC gives a path.
"""

import argparse
import collections
import concurrent.futures
import json
import os
import re
import subprocess
import sys
import tempfile

TOOLCHAIN = '1.87.0'

# The trees are deep, and the functions below follow them.
sys.setrecursionlimit(100000)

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


NAME = re.compile(r'[A-Za-z_][A-Za-z0-9_]*')

# What the debug code prints on one line in the pretty format too:
# these are leaves for parse, and so for parse_compact.
ONE_LINE = {'NodeId', 'AttrId', 'lifetime', 'label'}


def parse_compact(text, file_name):
    """The tree of a value that the debug code printed on one line.

    The result has the form that parse gives.  A span starts with the
    name of the source file, file_name, and ends with its `)`."""
    pos = 0

    def closing(i):
        """The index of the parenthesis that closes the one at i."""
        depth = 0
        while True:
            if text[i] == '(':
                depth += 1
            elif text[i] == ')':
                depth -= 1
                if depth == 0:
                    return i
            i += 1

    def spaces():
        nonlocal pos
        while text[pos] == ' ':
            pos += 1

    def sequence(closer):
        nonlocal pos
        items = []
        while True:
            spaces()
            if text[pos] == closer:
                pos += 1
                return items
            items.append(value())
            spaces()
            if text[pos] == ',':
                pos += 1

    def value():
        nonlocal pos
        start = pos
        c = text[pos]
        if c == '[':
            pos += 1
            return ('list', sequence(']'))
        if c in '"\'':
            pos += 1
            while text[pos] != c:
                pos += 2 if text[pos] == '\\' else 1
            pos += 1
            return ('atom', text[start:pos])
        if text.startswith(file_name + ':', pos) \
           or text.startswith('no-location', pos):
            pos = text.index(')', pos) + 1
            return ('atom', text[start:pos])
        m = NAME.match(text, pos)
        if m and text.startswith('(', m.end()):
            if m.group(0) in ONE_LINE:
                pos = closing(m.end()) + 1
                return ('atom', text[start:pos])
            pos = m.end() + 1
            return ('tuple', m.group(0), sequence(')'))
        if m and text.startswith(' {', m.end()):
            pos = m.end() + 2
            fields = []
            while True:
                spaces()
                if text[pos] == '}':
                    pos += 1
                    return ('struct', m.group(0), fields)
                f = NAME.match(text, pos)
                if not text.startswith(': ', f.end()):
                    raise ValueError('a field without its value')
                pos = f.end() + 2
                fields.append((f.group(0), value()))
                spaces()
                if text[pos] == ',':
                    pos += 1
        while text[pos] not in ',)]}':
            pos += 1
        return ('atom', text[start:pos].rstrip())

    v = value()
    if pos != len(text):
        raise ValueError('text after the value')
    return v


def lisp_string(text):
    """text as a STRING of debug.lsp."""
    if all(' ' <= c <= '~' for c in text):
        return '"%s"' % text.replace('\\', '\\\\').replace('"', '\\"')
    return '(:chars %s)' % ' '.join(str(ord(c)) for c in text)


def to_lisp(tree, file_name, out):
    """Append to the list out the pieces of the S-expression of tree."""
    kind = tree[0]
    if kind == 'struct':
        out.append('(:s %s' % lisp_string(tree[1]))
        for field, value in tree[2]:
            out.append('\n(%s ' % lisp_string(field))
            to_lisp(value, file_name, out)
            out.append(')')
        out.append(')')
    elif kind == 'tuple':
        out.append('(:t %s' % lisp_string(tree[1]))
        for value in tree[2]:
            out.append(' ')
            to_lisp(value, file_name, out)
        out.append(')')
    elif kind == 'list':
        out.append('(:l')
        for value in tree[1]:
            out.append(' ')
            to_lisp(value, file_name, out)
        out.append(')')
    elif tree[1] == '[]':
        out.append('(:l)')
    elif tree[1].startswith('LazyAttrTokenStream('):
        # The tokens that a node keeps, printed on one line.
        out.append('(:compact ')
        to_lisp(parse_compact(tree[1], file_name), file_name, out)
        out.append(')')
    else:
        out.append('(:a %s)' % lisp_string(tree[1]))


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


STATUS = {(True, True): ':both', (False, False): ':neither',
          (True, False): ':debug-only', (False, True): ':export-only'}


def trees_of(args):
    """Write the four files of one source text; return its status."""
    number, source, edition, rustc, driver, lib_dir, out = args
    d = os.path.join(out, number)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, 'lib.rs'), 'w', encoding='utf-8', newline='') as f:
        f.write(source)
    # Each program writes its own file: nothing here touches what it wrote.
    with open(os.path.join(d, 'debug.txt'), 'wb') as f:
        r1 = subprocess.run([rustc, '--edition', edition,
                             '-Zunpretty=ast-tree', 'lib.rs'],
                            stdout=f, stderr=subprocess.DEVNULL, cwd=d,
                            env=dict(os.environ, RUSTC_BOOTSTRAP='1'))
    with open(os.path.join(d, 'export.lsp'), 'wb') as f:
        r2 = subprocess.run([driver, '--edition', edition, 'lib.rs'],
                            stdout=f, stderr=subprocess.DEVNULL, cwd=d,
                            env=dict(os.environ, DYLD_LIBRARY_PATH=lib_dir,
                                     LD_LIBRARY_PATH=lib_dir))
    with open(os.path.join(d, 'debug.txt'), encoding='utf-8', newline='') as f:
        text = f.read()
    debug = r1.returncode == 0 and text.startswith('Crate')
    export = r2.returncode == 0 \
        and os.path.getsize(os.path.join(d, 'export.lsp')) > 0
    with open(os.path.join(d, 'debug.lsp'), 'w', encoding='ascii') as f:
        if debug:
            pieces = []
            to_lisp(parse(text), 'lib.rs', pieces)
            f.write(''.join(pieces) + '\n')
    return STATUS[(debug, export)]


def trees(a, tests):
    if not a.out or not a.driver:
        sys.exit('trees needs OUT and --driver')
    rustc = find_rustc()
    # The driver loads the libraries of the compiler from its toolchain.
    sysroot = subprocess.run([rustc, '--print', 'sysroot'], capture_output=True,
                             text=True, check=True).stdout.strip()
    os.makedirs(a.out, exist_ok=True)
    work = [('%04d' % i, t['text'], a.edition, rustc, os.path.abspath(a.driver),
             os.path.join(sysroot, 'lib'), a.out) for i, t in enumerate(tests)]
    counts = collections.Counter()
    with concurrent.futures.ProcessPoolExecutor(a.jobs) as pool, \
         open(os.path.join(a.out, 'index.lsp'), 'w', encoding='ascii') as index:
        index.write('(')
        for (number, *_), t, status in zip(work, tests,
                                           pool.map(trees_of, work, chunksize=2)):
            index.write('(%s "%s" %s)\n ' % (lisp_string(str(t.get('id', number))),
                                            number, status))
            counts[status] += 1
        index.write(')\n')
    print('%d source texts, edition %s' % (len(work), a.edition))
    for status, n in sorted(counts.items()):
        print('%7d  %s' % (n, status))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('command', choices=['census', 'trees'])
    ap.add_argument('files')
    ap.add_argument('out', nargs='?')
    ap.add_argument('--driver')
    ap.add_argument('--edition', default='2021')
    ap.add_argument('--jobs', type=int, default=4)
    a = ap.parse_args()

    tests = json.load(open(a.files))
    if a.command == 'trees':
        return trees(a, tests)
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
