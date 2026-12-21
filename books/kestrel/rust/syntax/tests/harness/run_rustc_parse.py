#!/usr/bin/env python3
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Run the inputs of the parser tests through rustc, in an item under #[cfg(any())].

usage: run_rustc_parse.py TESTS OUT [--toolchain T] [--edition 2021|2024] [--jobs N]

TESTS is a JSON file holding a list of {"id": str, "place": str,
"text": str}, as gen_parse_tests.py writes them, or a directory of such
files; OUT is a JSON file, or a directory (one result file per test
file; files already there are skipped, so an interrupted run can be
resumed).

Each result is {"ok": bool, "errs": [str]}: "ok" says that rustc
reported no error, and "errs" has rustc's errors.

The input goes in an item, at the place of the test (see PROBES), and
the item has the attribute #[cfg(any())].  rustc parses the item and
then removes it, before the phases after its parser see it, so the
errors are those of its parser, and those of the check of unstable
features that rustc makes on all the code that it parsed.  A line feed
after the input ends a line comment at its end.

The compiler is the one that `rustup which --toolchain T rustc` names,
with T the toolchain of --toolchain (by default TOOLCHAIN, 1.87.0),
unless the environment variable RUSTC gives a path.
"""
import argparse, json, os, subprocess, tempfile
from concurrent.futures import ThreadPoolExecutor

TOOLCHAIN = '1.87.0'

# For each place, the text before the input and the text after it.
PROBES = {
    'type': ('#[cfg(any())] type T = ', '\n;\n'),
    'type-no-bounds': ('#[cfg(any())] type T = *const ', '\n;\n'),
    'generic-params': ('#[cfg(any())] fn f ', '\n() {}\n'),
    'where-clause': ('#[cfg(any())] fn f() ', '\n{}\n'),
    'pattern': ('#[cfg(any())] fn f() { match x { ', '\n => {} } }\n'),
    'pattern-no-top-alt': ('#[cfg(any())] fn f() { let ', '\n; }\n'),
    'expression': ('#[cfg(any())] const C: () = ', '\n;\n'),
    'statements': ('#[cfg(any())] fn f() { ', '\n}\n'),
    'items': ('#[cfg(any())] mod m { ', '\n}\n'),
    'trait-items': ('#[cfg(any())] trait T { ', '\n}\n'),
    'impl-items': ('#[cfg(any())] impl T { ', '\n}\n'),
    'extern-items': ('#[cfg(any())] extern "C" { ', '\n}\n'),
}


def find_rustc(toolchain=TOOLCHAIN):
    if os.environ.get('RUSTC'):
        return os.environ['RUSTC']
    return subprocess.run(['rustup', 'which', '--toolchain', toolchain, 'rustc'],
                          capture_output=True, text=True, check=True).stdout.strip()


def run_one(args):
    test, rustc, edition, workdir = args
    before, after = PROBES[test['place']]
    d = tempfile.mkdtemp(dir=workdir)
    src = os.path.join(d, 't.rs')
    with open(src, 'w', encoding='utf-8', newline='') as f:
        f.write(before + test['text'] + after)
    p = subprocess.run([rustc, '--edition', edition, '--crate-type', 'lib',
                        '--emit=metadata', '--error-format=json', '--out-dir', d, src],
                       capture_output=True, text=True)
    errs = []
    # Not splitlines: it also splits at characters that a message can quote.
    for line in p.stderr.split('\n'):
        if not line.startswith('{'):
            continue
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if not j.get('level', '').startswith('error'):
            continue
        msg = j.get('message', '')
        if msg.startswith('aborting due to'):
            continue
        code = (j.get('code') or {}).get('code')
        errs.append((code + ': ' if code else '') + msg)
    if p.returncode != 0 and not errs:
        errs.append('rustc failed with no error message')
    for fn in os.listdir(d):
        os.remove(os.path.join(d, fn))
    os.rmdir(d)
    return test['id'], {'ok': not errs, 'errs': errs}


def run_file(tests_file, out_file, rustc, edition, jobs):
    tests = json.load(open(tests_file, encoding='utf-8'))
    workdir = tempfile.mkdtemp(prefix='rustc-parse-probe-')
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        res = dict(ex.map(run_one, [(t, rustc, edition, workdir) for t in tests]))
    os.rmdir(workdir)
    json.dump(res, open(out_file, 'w', encoding='utf-8'), ensure_ascii=True, indent=0)
    print(f'{os.path.basename(tests_file)}: {len(res)} tests, edition {edition}, '
          f'{sum(r["ok"] for r in res.values())} accepted', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('tests')
    ap.add_argument('out')
    ap.add_argument('--toolchain', default=TOOLCHAIN)
    ap.add_argument('--edition', default='2021', choices=['2021', '2024'])
    ap.add_argument('--jobs', type=int, default=4)
    a = ap.parse_args()
    rustc = find_rustc(a.toolchain)
    if os.path.isdir(a.tests):
        os.makedirs(a.out, exist_ok=True)
        for fn in sorted(os.listdir(a.tests)):
            if fn.endswith('.json') and not os.path.exists(os.path.join(a.out, fn)):
                run_file(os.path.join(a.tests, fn), os.path.join(a.out, fn),
                         rustc, a.edition, a.jobs)
    else:
        run_file(a.tests, a.out, rustc, a.edition, a.jobs)


if __name__ == '__main__':
    main()
