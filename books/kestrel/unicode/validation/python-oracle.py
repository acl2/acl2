#!/usr/bin/env python3
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Write what Python says about every code point, in the format of dump.lisp,
for comparison with the ACL2 library.

Usage:

    python-oracle.py VERSION code-points [UCD-DIR] > FILE
    python-oracle.py VERSION pairs PAIRS-FILE
    python-oracle.py VERSION named-sequences SEQUENCES-FILE
    python-oracle.py VERSION files UCD-DIR > FILE

For the first three forms, VERSION, e.g. 16.0.0, must be the version of
Unicode of the Python interpreter's unicodedata module
(unicodedata.unidata_version).  Python 3.14 has Unicode 16.0.0 and Python
3.15 has Unicode 17.0.0.  If it is another version, the script uses the
third-party module unicodedata2 in its place, if that module is installed
and is for VERSION (the release 18.0.0 of unicodedata2 has Unicode
18.0.0); otherwise it stops.  unicodedata2 has the functions of
unicodedata, with the tables of another version of Unicode.  With it,
the source of the columns is named `unicodedata2` and not `python`, and
there are no columns for XID_Start, XID_Continue, the case mappings and
the case folding, which come from the interpreter itself.

The first form writes a header line and one line for each code point.
Each column is named `property@source`, where the source is

    python   the interpreter itself: the unicodedata module,
             str.isidentifier for XID_Start and XID_Continue,
             str.upper, str.lower and str.title of the code point alone
             for Uppercase_Mapping, Lowercase_Mapping and
             Titlecase_Mapping, and str.casefold of the code point alone
             for Case_Folding.
             unicodedata.bidirectional gives the Bidi_Class of the
             assigned characters only; for the others the field is `!`,
             which means "cannot say".
             unicodedata.name gives the Name.  Where it gives none for a
             code point whose General_Category, by the same module, is
             not Cc, Cs, Co or Cn, the field is `!`: such a code point
             has a name [Unicode, Section 4.8], and the module does not
             say what it is.  The script reports how many there are.
             Python 3.14 gives no name for the Tangut ideographs.
             The Numeric_Type is Decimal if unicodedata.decimal gives a
             value, Digit if unicodedata.digit does and
             unicodedata.decimal does not, Numeric if only
             unicodedata.numeric does, and None otherwise.
             unicodedata.numeric gives the Numeric_Value as a floating
             point number; it is written as the fraction with a
             denominator of at most 1000 that is nearest to it, and
             the script stops if that fraction is not the number.
             unicodedata.mirrored gives Bidi_Mirrored.
             The Decomposition_Type is read from what
             unicodedata.decomposition gives: the tag before the
             mapping, with a capital first letter and the other letters
             small (<noBreak> is Nobreak); Canonical for a mapping
             without a tag; None if there is no mapping.
    regex    the third-party `regex` module, which has its own Unicode
             tables; its columns are written only if it is installed and
             its tables are for VERSION (it does not say which version
             they are for, so this is determined by asking it about two
             code points: see XID_START_PROBES)

    python-and-files
             the internal skeleton of UTS #39, computed here from
             unicodedata.normalize and from two files of VERSION that
             are read from UCD-DIR: security/confusables.txt for the
             prototypes, and DerivedCoreProperties.txt for
             Default_Ignorable_Code_Point.  These columns are written
             only if UCD-DIR is given; it is laid out as for
             tools/generate-ucd-books.py.
             Also the aliases of the name of each code point: the
             aliases that NameAliases.txt of VERSION lists for it, with
             their types, less the ones for which unicodedata.lookup
             does not give the code point.  The script reports how many
             of those there are.

    files    two files of VERSION alone, read from UCD-DIR.  The labels
             of the code points without a name, from the comments of
             extracted/DerivedGeneralCategory.txt, which give the label
             of the first and of the last code point of each range of
             such code points; for the code points inside a range the
             field is `!`.  A code point of another General_Category
             has no label.

Python strings may contain surrogates, so there is a line for every code
point.

The second form reads a file written by DUMP-PAIRS of dump.lisp, with lines
`first second composite nfc...`, and checks the NFC form of each pair
against unicodedata.normalize.  It exits with status 1 if any differs,
or if the file does not end with the line `#end`, which DUMP-PAIRS writes
last: such a file is not complete.

The third form reads a file written by DUMP-NAMED-SEQUENCES of dump.lisp,
with lines `name;code points`, and checks that unicodedata.lookup gives,
for each name, the string of those code points.  It exits with status 1
if any differs, or if the file does not end with the line `#end`.

The fourth form writes a header line and one line for each code point with
the columns of the source `files` only.  They do not depend on the
interpreter, so this form is for a version of Unicode that no Python has.
"""

import fractions
import sys
import unicodedata

# The name of the source of the columns that come from the module
# unicodedata, or from the module unicodedata2 in its place: see main.
SOURCE = "python"

BIDI_FORMATTING = {"LRE", "RLE", "LRO", "RLO", "PDF", "LRI", "RLI", "FSI",
                   "PDI"}

# The values of General_Category of the code points without a name
# [Unicode, Section 4.8, rule NR4].
NAMELESS_CATEGORIES = {"Cc", "Cs", "Co", "Cn"}


def die(message):
    sys.exit("python-oracle.py: error: " + message)


# The first code point that got XID_Start in each version of Unicode.
# The regex module does not say which version of Unicode its tables are
# for, and it does not have the Age property; so we ask it about these.
XID_START_PROBES = {16: 0x1C89, 17: 0x088F, 18: 0x0558}


def regex_sets(version):
    """Property sets from the regex module, or None if it is not installed
    or cannot be shown to be for this version of Unicode."""
    try:
        import regex
    except ImportError:
        print("python-oracle.py: the regex module is not installed",
              file=sys.stderr)
        return None
    xid_start = regex.compile(r"\p{XID_Start}")
    major = int(version.split(".")[0])
    this, following = (XID_START_PROBES.get(major),
                       XID_START_PROBES.get(major + 1))
    if (version != "%d.0.0" % major or this is None or following is None
            or not xid_start.match(chr(this))
            or xid_start.match(chr(following))):
        print("python-oracle.py: cannot tell that the regex module %s"
              " is for Unicode %s; not using it"
              % (regex.__version__, version), file=sys.stderr)
        return None
    print("python-oracle.py: the regex module %s is for Unicode %s"
          " (it has XID_Start for U+%04X and not for U+%04X)"
          % (regex.__version__, version, this, following), file=sys.stderr)
    sets = {}
    for column, prop in [("xids", "XID_Start"), ("xidc", "XID_Continue"),
                         ("pws", "Pattern_White_Space"),
                         ("bidic", "Bidi_Control")]:
        pattern = regex.compile(r"\p{%s}" % prop)
        sets[column] = [bool(pattern.match(chr(cp)))
                        for cp in range(0x110000)]
    return sets


def data_lines(path, version):
    """The data lines of a file of the Unicode Character Database or of
    UTS #39, as lists of fields, after a check of the version."""
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    head = "\n".join(lines[:12])
    if version not in head and version[:-2] not in head:
        die("%s is not for Unicode %s" % (path, version))
    for line in lines:
        line = line.split("#", 1)[0].strip()
        if line:
            yield [field.strip() for field in line.split(";")]


def skeleton_function(version, ucd_dir):
    """The internal skeleton of UTS #39, Section 4, as a function on
    strings, from the files of VERSION in UCD-DIR."""
    prototype = {}
    for fields in data_lines(ucd_dir + "/security/confusables.txt", version):
        prototype[chr(int(fields[0], 16))] = "".join(
            chr(int(cp, 16)) for cp in fields[1].split())
    ignorable = set()
    for fields in data_lines(ucd_dir + "/DerivedCoreProperties.txt",
                             version):
        if fields[1] == "Default_Ignorable_Code_Point":
            ends = [int(cp, 16) for cp in fields[0].split("..")]
            ignorable.update(chr(cp) for cp in range(ends[0], ends[-1] + 1))

    def skeleton(s):
        s = unicodedata.normalize("NFD", s)
        s = "".join(prototype.get(c, c) for c in s if c not in ignorable)
        return unicodedata.normalize("NFD", s)

    return skeleton


def name_aliases(version, ucd_dir):
    """The aliases of each code point in NameAliases.txt, as a dictionary
    from a code point to the list of its (alias, type)."""
    aliases = {}
    for fields in data_lines(ucd_dir + "/NameAliases.txt", version):
        aliases.setdefault(int(fields[0], 16), []).append(
            (fields[1], fields[2]))
    return aliases


def labels(version, ucd_dir):
    """The labels in the comments of extracted/DerivedGeneralCategory.txt,
    as a list indexed by code point: the label of the first and of the
    last code point of each range of Cc, Cs, Co or Cn, `!` for the code
    points inside such a range, and the empty string for the others."""
    label = [None] * 0x110000
    path = "%s/extracted/DerivedGeneralCategory.txt" % ucd_dir
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    if version not in lines[0]:
        die("%s is not a file of Unicode %s" % (path, version))
    for line in lines:
        data, _, comment = line.partition("#")
        fields = [f.strip() for f in data.split(";")]
        if len(fields) != 2 or not fields[0] or fields[0][0] == "@":
            continue
        first, _, last = fields[0].partition("..")
        first = int(first, 16)
        last = int(last, 16) if last else first
        if fields[1] not in NAMELESS_CATEGORIES:
            for cp in range(first, last + 1):
                label[cp] = ""
            continue
        found = [part[part.index("<") + 1:-1]
                 for part in comment.split()[-1].split("..")]
        if len(found) != (1 if first == last else 2):
            die("%s: unexpected comment in %r" % (path, line))
        for cp in range(first, last + 1):
            label[cp] = "!"
        label[first] = found[0]
        label[last] = found[-1]
    if None in label:
        die("%s: no line for U+%04X" % (path, label.index(None)))
    return label


def seq(s):
    return " ".join(str(ord(c)) for c in s)


def code_points(version, ucd_dir):
    sets = regex_sets(version)
    skeleton = skeleton_function(version, ucd_dir) if ucd_dir else None
    # str.isidentifier is the interpreter's, whatever SOURCE is.
    own = SOURCE == "python"
    columns = (["xids@python", "xidc@python", "uc@python", "lc@python",
                "tc@python", "cf@python"] if own else [])
    columns += [name + "@" + SOURCE
                for name in ("bidif", "ccc", "dm", "nfd", "nfc", "nfkd",
                             "nfkc", "gc", "bc", "dd", "name", "eaw",
                             "nt", "nv", "bidim", "dt")]
    if sets:
        columns += ["xids@regex", "xidc@regex", "pws@regex", "bidic@regex"]
    if skeleton:
        columns += [name + "@" + SOURCE + "-and-files"
                    for name in ("skel", "skelm", "aliases")]
        columns += ["label@files"]
        aliases = name_aliases(version, ucd_dir)
        label = labels(version, ucd_dir)
    alias_missing = []
    out = sys.stdout
    out.write("#cp;" + ";".join(columns) + "\n")
    name_missing = []
    for cp in range(0x110000):
        c = chr(cp)
        category = unicodedata.category(c)
        name = unicodedata.name(c, "")
        if not name and category not in NAMELESS_CATEGORIES:
            name = "!"
            name_missing.append(cp)
        # str.isidentifier: the first character must have XID_Start or be
        # an underscore, and the others must have XID_Continue.
        xids = c.isidentifier() and c != "_"
        xidc = ("a" + c).isidentifier()
        bidi = unicodedata.bidirectional(c)
        mapping = unicodedata.decomposition(c)
        if not mapping:
            dm, dt = "-", "None"
        else:
            parts = mapping.split(" ")
            kind, dt = "c:", "Canonical"
            if parts[0].startswith("<"):
                # <noBreak> is the value Nobreak
                dt = parts[0][1:-1].capitalize()
                kind, parts = "k:", parts[1:]
            dm = kind + " ".join(str(int(p, 16)) for p in parts)
        number = unicodedata.numeric(c, None)
        if number is None:
            nt, nv = "None", "-"
        else:
            if unicodedata.decimal(c, None) is not None:
                nt = "Decimal"
            elif unicodedata.digit(c, None) is not None:
                nt = "Digit"
            else:
                nt = "Numeric"
            fraction = fractions.Fraction(number).limit_denominator(1000)
            if float(fraction) != number:
                die("the numeric value %r of U+%04X is not a fraction with"
                    " a denominator of at most 1000" % (number, cp))
            nv = str(fraction)
        fields = [str(cp)]
        if own:
            fields += ["1" if xids else "0",
                       "1" if xidc else "0",
                       seq(c.upper()),
                       seq(c.lower()),
                       seq(c.title()),
                       seq(c.casefold())]
        fields += [bidi if bidi in BIDI_FORMATTING else "-",
                  str(unicodedata.combining(c)),
                  dm,
                  seq(unicodedata.normalize("NFD", c)),
                  seq(unicodedata.normalize("NFC", c)),
                  seq(unicodedata.normalize("NFKD", c)),
                  seq(unicodedata.normalize("NFKC", c)),
                  category,
                  bidi if bidi else "!",
                  str(unicodedata.decimal(c, "-")),
                  name,
                  unicodedata.east_asian_width(c),
                  nt,
                  nv,
                  str(unicodedata.mirrored(c)),
                  dt]
        if sets:
            fields += ["1" if sets[k][cp] else "0"
                       for k in ("xids", "xidc", "pws", "bidic")]
        if skeleton:
            found = []
            for alias, kind in aliases.get(cp, []):
                try:
                    known = unicodedata.lookup(alias) == c
                except KeyError:
                    known = False
                if known:
                    found.append("%s:%s" % (alias, kind))
                else:
                    alias_missing.append(alias)
            fields += [seq(skeleton(c)),
                       seq(skeleton("a" + c + "\u0301\u0327")),
                       "|".join(found),
                       label[cp]]
        out.write(";".join(fields) + "\n")
    if name_missing:
        print("python-oracle.py: unicodedata.name gives no name for %d code"
              " points that have one, from U+%04X to U+%04X"
              % (len(name_missing), name_missing[0], name_missing[-1]),
              file=sys.stderr)
    if alias_missing:
        print("python-oracle.py: unicodedata.lookup does not give the code"
              " point of %d aliases: %s"
              % (len(alias_missing), ", ".join(alias_missing)),
              file=sys.stderr)


def files(version, ucd_dir):
    """Write the columns that are read from the files of VERSION alone."""
    label = labels(version, ucd_dir)
    out = sys.stdout
    out.write("#cp;label@files\n")
    for cp in range(0x110000):
        out.write("%d;%s\n" % (cp, label[cp]))


def pairs(path):
    lines = differences = 0
    ended = False
    with open(path) as f:
        for line in f:
            line = line.rstrip("\n")
            if line.startswith("#"):
                ended = ended or line == "#end"
                continue
            if ended:
                sys.exit("python-oracle.py: error: %s has lines after #end"
                         % path)
            lines += 1
            fields = line.split(" ")
            first, second = int(fields[0]), int(fields[1])
            nfc = seq(unicodedata.normalize("NFC", chr(first) + chr(second)))
            if nfc != " ".join(fields[3:]):
                differences += 1
                if differences <= 20:
                    print("DIFFERENT: %s (here: %s)" % (line, nfc))
    if not ended:
        # dump-pairs of dump.lisp writes that line last
        sys.exit("python-oracle.py: error: %s does not end with the line"
                 " #end: it is not complete" % path)
    print("pairs@%s: %d pairs, %d different"
          % (SOURCE, lines, differences))
    return differences == 0


def named_sequences(path):
    lines = differences = 0
    ended = False
    with open(path) as f:
        for line in f:
            line = line.rstrip("\n")
            if line.startswith("#"):
                ended = ended or line == "#end"
                continue
            if ended:
                sys.exit("python-oracle.py: error: %s has lines after #end"
                         % path)
            lines += 1
            name, _, cps = line.partition(";")
            ours = "".join(chr(int(cp)) for cp in cps.split(" "))
            try:
                theirs = unicodedata.lookup(name)
            except KeyError:
                theirs = None
            if theirs != ours:
                differences += 1
                if differences <= 20:
                    print("DIFFERENT: %s (here: %s)"
                          % (line, "no such name" if theirs is None
                             else seq(theirs)))
    if not ended:
        # dump-named-sequences of dump.lisp writes that line last
        sys.exit("python-oracle.py: error: %s does not end with the line"
                 " #end: it is not complete" % path)
    print("named-sequences@%s: %d sequences, %d different"
          % (SOURCE, lines, differences))
    return differences == 0


def main():
    if len(sys.argv) < 3:
        die("usage: python-oracle.py VERSION code-points [UCD-DIR]"
            " | python-oracle.py VERSION pairs FILE"
            " | python-oracle.py VERSION named-sequences FILE"
            " | python-oracle.py VERSION files UCD-DIR")
    version = sys.argv[1]
    if sys.argv[2] == "files" and len(sys.argv) == 4:
        files(version, sys.argv[3])
        return
    global unicodedata, SOURCE
    if unicodedata.unidata_version == version:
        print("python-oracle.py: Python %s has Unicode %s"
              % (sys.version.split()[0], version), file=sys.stderr)
    else:
        own = unicodedata.unidata_version
        try:
            import unicodedata2
        except ImportError:
            die("this Python (%s) has Unicode %s, not %s, and the module"
                " unicodedata2 is not installed"
                % (sys.version.split()[0], own, version))
        if unicodedata2.unidata_version != version:
            die("this Python (%s) has Unicode %s, and its module"
                " unicodedata2 has Unicode %s, not %s"
                % (sys.version.split()[0], own,
                   unicodedata2.unidata_version, version))
        unicodedata, SOURCE = unicodedata2, "unicodedata2"
        print("python-oracle.py: the module unicodedata2 has Unicode %s"
              " (Python %s has Unicode %s)"
              % (version, sys.version.split()[0], own), file=sys.stderr)
    if sys.argv[2] == "code-points" and len(sys.argv) in (3, 4):
        code_points(version, sys.argv[3] if len(sys.argv) == 4 else None)
    elif sys.argv[2] == "pairs" and len(sys.argv) == 4:
        if not pairs(sys.argv[3]):
            sys.exit(1)
    elif sys.argv[2] == "named-sequences" and len(sys.argv) == 4:
        if not named_sequences(sys.argv[3]):
            sys.exit(1)
    else:
        die("bad arguments")


if __name__ == "__main__":
    main()
