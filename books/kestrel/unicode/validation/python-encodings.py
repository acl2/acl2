#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Compare the UTF-16 and UTF-32 encoders and decoders of the ACL2 library
with the codecs of Python, together with compare-encodings.lisp.

Usage:

    python-encodings.py cases COUNT SEED > FILE
    python-encodings.py check DIR

The first form writes one ACL2 object: a list of 4 * COUNT cases, each of
the form (kind input scalar-values), where kind is one of the symbols
UTF-16, UTF-32, UTF-16-SCHEME and UTF-32-SCHEME, input is a list of
numbers, and scalar-values is the list of the code points that Python
decodes from the input with the error handler 'replace', which puts one
U+FFFD for each ill-formed part:

  - UTF-16: input is a list of one to twelve 16-bit code units, drawn so
    that about half of them are surrogates; Python decodes the bytes of
    the code units in big-endian order with the codec 'utf-16-be'.
  - UTF-32: input is a list of one to twelve 32-bit code units, drawn so
    that some are surrogates or above #x10FFFF; Python decodes them with
    the codec 'utf-32-be'.
  - UTF-16-SCHEME: input is the bytes of one to twelve 16-bit code units,
    after a byte order mark, in either byte order; Python decodes them
    with the codec 'utf-16', which reads the byte order mark.
  - UTF-32-SCHEME: the same with 32-bit code units and the codec 'utf-32'.

The schemes are given a byte order mark because Python reads bytes
without one in the byte order of the machine, where the Unicode Standard
says big-endian (D98, D101); the codecs 'utf-16-be' and 'utf-32-be' are
the encoding schemes without a byte order mark.

The second form checks the four files that write-encodings, in
compare-encodings.lisp, writes in DIR: the bytes of all the scalar values,
from 0 to #x10FFFF in order, in UTF-16BE, UTF-16LE, UTF-32BE and UTF-32LE.
It compares them with what Python's codecs 'utf-16-be', 'utf-16-le',
'utf-32-be' and 'utf-32-le' give, and exits with status 1 if one differs.
"""

import pathlib
import random
import sys


def scalar_values():
    return [cp for cp in range(0x110000) if not 0xD800 <= cp <= 0xDFFF]


def draw_unit16(rng):
    kind = rng.randrange(6)
    if kind == 0:
        return rng.randrange(0x80)
    if kind == 1:
        return rng.choice([0x0000, 0xD7FF, 0xE000, 0xFEFF, 0xFFFE, 0xFFFF])
    if kind == 2:
        return rng.choice([rng.randrange(0xD800),
                           rng.randrange(0xE000, 0x10000)])
    if kind == 3:
        return rng.randrange(0xD800, 0xDC00)  # high surrogate
    if kind == 4:
        return rng.randrange(0xDC00, 0xE000)  # low surrogate
    return rng.choice([0xD800, 0xDBFF, 0xDC00, 0xDFFF])


def draw_unit32(rng):
    kind = rng.randrange(6)
    if kind == 0:
        return rng.randrange(0x80)
    if kind == 1:
        return rng.choice([0x0000, 0xD7FF, 0xE000, 0xFFFF, 0x10000, 0x10FFFF])
    if kind == 2:
        return rng.choice([rng.randrange(0xD800),
                           rng.randrange(0xE000, 0x110000)])
    if kind == 3:
        return rng.randrange(0xD800, 0xE000)  # surrogate
    if kind == 4:
        return rng.randrange(0x110000, 0x100000000)  # above #x10FFFF
    return rng.choice([0x110000, 0xFFFFFFFF, 0xD800, 0xDFFF])


def be16(units):
    return b''.join(u.to_bytes(2, 'big') for u in units)


def le16(units):
    return b''.join(u.to_bytes(2, 'little') for u in units)


def be32(units):
    return b''.join(u.to_bytes(4, 'big') for u in units)


def le32(units):
    return b''.join(u.to_bytes(4, 'little') for u in units)


def lisp_list(numbers):
    return '(' + ' '.join(str(n) for n in numbers) + ')'


def decoded(data, codec):
    return [ord(c) for c in data.decode(codec, 'replace')]


def cases(count, seed):
    rng = random.Random(seed)
    out = sys.stdout
    out.write('(\n')
    for _ in range(count):
        units = [draw_unit16(rng) for _ in range(rng.randrange(1, 13))]
        out.write('(UTF-16 %s %s)\n'
                  % (lisp_list(units),
                     lisp_list(decoded(be16(units), 'utf-16-be'))))
        units = [draw_unit32(rng) for _ in range(rng.randrange(1, 13))]
        out.write('(UTF-32 %s %s)\n'
                  % (lisp_list(units),
                     lisp_list(decoded(be32(units), 'utf-32-be'))))
        units = [draw_unit16(rng) for _ in range(rng.randrange(1, 13))]
        if rng.randrange(2):
            data = b'\xfe\xff' + be16(units)
        else:
            data = b'\xff\xfe' + le16(units)
        out.write('(UTF-16-SCHEME %s %s)\n'
                  % (lisp_list(data), lisp_list(decoded(data, 'utf-16'))))
        units = [draw_unit32(rng) for _ in range(rng.randrange(1, 13))]
        if rng.randrange(2):
            data = b'\x00\x00\xfe\xff' + be32(units)
        else:
            data = b'\xff\xfe\x00\x00' + le32(units)
        out.write('(UTF-32-SCHEME %s %s)\n'
                  % (lisp_list(data), lisp_list(decoded(data, 'utf-32'))))
    out.write(')\n')


def check(directory):
    text = ''.join(chr(cp) for cp in scalar_values())
    status = 0
    for name, codec in [('utf-16be', 'utf-16-be'), ('utf-16le', 'utf-16-le'),
                        ('utf-32be', 'utf-32-be'), ('utf-32le', 'utf-32-le')]:
        path = pathlib.Path(directory) / (name + '.bin')
        ours = path.read_bytes()
        theirs = text.encode(codec)
        if ours == theirs:
            print('%s: %d bytes, the same as Python' % (path, len(ours)))
        else:
            status = 1
            n = next((i for i in range(min(len(ours), len(theirs)))
                      if ours[i] != theirs[i]), min(len(ours), len(theirs)))
            print('%s: %d bytes, Python %d bytes, first difference at byte %d'
                  % (path, len(ours), len(theirs), n))
    return status


def main(argv):
    if len(argv) == 4 and argv[1] == 'cases':
        cases(int(argv[2]), int(argv[3]))
        return 0
    if len(argv) == 3 and argv[1] == 'check':
        return check(argv[2])
    sys.stderr.write(__doc__)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv))
