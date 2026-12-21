#!/usr/bin/env python3
#
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Generate the fixtypes that mirror the syntax tree of rustc's parser.

    gen_rustc_ast.py COMPILER --rustc 1.87.0 \
        > ../../rustc-abstract-syntax-trees.lisp

COMPILER is the directory `compiler` of the sources of rustc at the
version that --rustc names, which the toolchain's component rustc-dev
installs:

    $(rustup run 1.87.0 rustc --print sysroot)/lib/rustlib/rustc-src/rust/compiler

The versions are 1.87.0 and 1.100.0.  The fixtypes of each version are
named after rustc's types with a prefix of their own: rustc- for 1.87.0,
and rustc100- for 1.100.0, whose books have the same names with that
prefix (../../rustc100-abstract-syntax-trees.lisp), so that the books of
both versions can be included together.

The definitions of the types are read from rustc_ast (ast.rs, token.rs,
tokenstream.rs) and rustc_ast_ir.  Each struct becomes a product and
each enum a tagged sum, named after rustc's; the fields and the variants
keep rustc's order.  The tables below say what is left out, and why.
The header of the generated book (HEADER, below) documents the choices.

    gen_rustc_ast.py COMPILER --rustc 1.87.0 \
        --check-driver rustc-ast-driver/src/ast_1_87_0.rs

writes no book: it compares the fixtypes with the declarations of
rustc-ast-driver for that version, which the Rust compiler checks against
the definitions of rustc's types, and prints the differences (there
should be none).

With --schema FILE, the description of every fixtype is also written to
FILE, as JSON, for other scripts that check the result.

    gen_rustc_ast.py COMPILER --rustc 1.87.0 --operations \
        > ../../rustc-abstract-syntax-operations.lisp

writes instead the book of the operations on the fixtypes: a witness of
each product and sum, and the erasure of spans (fty::deffold-map).

    gen_rustc_ast.py COMPILER --rustc 1.87.0 --conversion \
        > rustc-tree-to-ast.lisp

writes instead the book of the conversion: for each fixtype, the
function that turns a tree of rustc, as rustc-ast-driver writes it,
into a value of the fixtype.  The functions that do not depend on the
version are in rustc-tree.lisp, which the book includes.

Want to have: a better home for the conversion would be a generator in
kestrel/fty, the inverse of fty::defmake-self: from the definitions of
the fixtypes alone, it would define the functions that read a value of
each fixtype from a constructor form such as
(make-rustc-expr :kind ... :span ...), with the theorem that
fty::defmake-self inverts them.  Then this script would write only the
fixtypes, and any library of fixtypes could read its values from data.
The fold generators that exist (fty::deffold-map, fty::deffold-reduce)
go from a value of the fixtypes, not to one.
"""

import argparse
import json
import re
import sys

###############################################################################
#
# Reading the definitions of rustc's types.
#
# A type is ('path', name, [type arguments]), ('tuple', [types]),
# or ('slice', type).
# A definition is one of
#   ('struct', name, generics, [(field, type), ...])    named fields
#   ('tuple', name, generics, [type, ...])               a tuple struct
#   ('enum', name, generics, [(variant, shape, parts), ...])
#       with shape 'unit' (parts []), 'tuple' (parts [type, ...]),
#       or 'struct' (parts [(field, type), ...])
#   ('alias', name, generics, type)

OPEN = '([{<'
CLOSE = ')]}>'


def strip_comments(text):
    out = []
    i = 0
    n = len(text)
    while i < n:
        c = text[i]
        if text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
        elif text.startswith('/*', i):
            j = text.find('*/', i)
            i = n if j < 0 else j + 2
        elif c == "'" and (text.startswith('\\', i + 1)
                           or text.startswith("'", i + 2)):
            # A character literal, such as '"', whose character must not
            # start a string; a lifetime, such as 'a, has no quote after
            # its first character.  No definition has a character literal.
            j = text.index("'", i + 3) if text[i + 1] == '\\' else i + 2
            out.append("'c'")
            i = j + 1
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
        else:
            out.append(c)
            i += 1
    return ''.join(out)


def closes(text, j):
    """Whether text[j] closes a bracket: the > of -> and => does not."""
    return text[j] in CLOSE and not (text[j] == '>' and text[j - 1] in '-=')


def matching(text, i):
    """The index of the bracket that closes the one at text[i]."""
    depth = 0
    j = i
    while j < len(text):
        c = text[j]
        if c == '"':
            j += 1
            while text[j] != '"':
                j += 2 if text[j] == '\\' else 1
        elif c in OPEN:
            depth += 1
        elif closes(text, j):
            depth -= 1
            if depth == 0:
                return j
        j += 1
    raise ValueError('unbalanced')


def split_top(body):
    """The parts of body between its commas at depth 0."""
    parts = []
    depth = 0
    start = 0
    j = 0
    while j < len(body):
        c = body[j]
        if c == '"':
            j += 1
            while body[j] != '"':
                j += 2 if body[j] == '\\' else 1
        elif c in OPEN:
            depth += 1
        elif closes(body, j):
            depth -= 1
        elif c == ',' and depth == 0:
            parts.append(body[start:j])
            start = j + 1
        j += 1
    parts.append(body[start:])
    return [p.strip() for p in parts if p.strip()]


def strip_attrs(part):
    part = part.strip()
    while part.startswith('#'):
        k = part.index('[')
        part = part[matching(part, k) + 1:].strip()
    return part


def strip_vis(part):
    return re.sub(r'^pub(\s*\([^)]*\))?\s+', '', part)


def parse_type(text):
    text = text.strip()
    if text.startswith('('):
        assert matching(text, 0) == len(text) - 1, text
        return ('tuple', [parse_type(p) for p in split_top(text[1:-1])])
    if text.startswith('['):
        assert matching(text, 0) == len(text) - 1, text
        return ('slice', parse_type(text[1:-1]))
    if text.startswith('dyn '):
        return ('path', text, [])
    if text.startswith('&'):
        return parse_type(re.sub(r"^&\s*('\w+\s+)?", '', text))
    m = re.match(r"[\w:']+", text)
    assert m, text
    name = m.group(0).split('::')[-1]
    rest = text[m.end():].strip()
    args = []
    if rest:
        assert rest[0] == '<' and matching(rest, 0) == len(rest) - 1, text
        args = [parse_type(p) for p in split_top(rest[1:-1])
                if not p.startswith("'")]
    return ('path', name, args)


def show_type(t):
    if t[0] == 'tuple':
        return '(%s)' % ', '.join(show_type(x) for x in t[1])
    if t[0] == 'slice':
        return '[%s]' % show_type(t[1])
    return t[1] + ('<%s>' % ', '.join(show_type(x) for x in t[2])
                   if t[2] else '')


def named_fields(body):
    fields = []
    for part in split_top(body):
        part = strip_vis(strip_attrs(part))
        m = re.match(r'(\w+)\s*:\s*', part)
        fields.append((m.group(1), parse_type(part[m.end():])))
    return fields


def tuple_fields(body):
    return [parse_type(strip_vis(strip_attrs(p))) for p in split_top(body)]


def definitions(text):
    """The public structs, enums, and type aliases of a Rust source text."""
    text = strip_comments(text)
    for m in re.finditer(r'^pub (struct|enum|type) (\w+)', text, re.M):
        kind, name = m.groups()
        i = m.end()
        generics = []
        if text[i] == '<':
            j = matching(text, i)
            generics = [re.match(r'\w+', g).group(0)
                        for g in split_top(text[i + 1:j])
                        if not g.startswith("'")]
            i = j + 1
        i += len(text[i:]) - len(text[i:].lstrip())
        if kind == 'type':
            assert text[i] == '=', name
            j = text.index(';', i)
            yield 'alias', name, generics, parse_type(text[i + 1:j])
        elif text[i] == ';':
            yield 'tuple', name, generics, []
        elif text[i] == '(':
            j = matching(text, i)
            yield 'tuple', name, generics, tuple_fields(text[i + 1:j])
        else:
            i = text.index('{', i)
            j = matching(text, i)
            body = text[i + 1:j]
            if kind == 'struct':
                yield 'struct', name, generics, named_fields(body)
            else:
                variants = []
                for part in split_top(body):
                    part = strip_attrs(part)
                    v = re.match(r'\w+', part).group(0)
                    tail = part[len(v):].strip()
                    if tail.startswith('('):
                        inner = tail[1:matching(tail, 0)]
                        variants.append((v, 'tuple', tuple_fields(inner)))
                    elif tail.startswith('{'):
                        inner = tail[1:matching(tail, 0)]
                        variants.append((v, 'struct', named_fields(inner)))
                    else:
                        variants.append((v, 'unit', []))
                yield 'enum', name, generics, variants


###############################################################################
#
# What the mirror is made of, and what it leaves out.

MODULES = [('ast', 'rustc_ast/src/ast.rs'),
           ('token', 'rustc_ast/src/token.rs'),
           ('tokenstream', 'rustc_ast/src/tokenstream.rs'),
           ('ir', 'rustc_ast_ir/src/lib.rs')]

ROOT = ('ast', 'Crate')

# The versions of rustc, and the prefix of the names of their fixtypes.
PREFIXES = {'1.87.0': 'rustc-', '1.100.0': 'rustc100-'}

# Variants that the mirror does not have, with the reason for each group,
# by version.
# A variant that is wrongly left out shows when a tree of rustc is turned
# into a value of the mirror: a text that we accept then has it.
OMITTED_VARIANTS = {'1.87.0': {
    # Syntax of unstable features, which we reject.
    'unstable': {
        'ExprKind': ['TryBlock', 'Use', 'Yield', 'Yeet', 'Become',
                     'UnsafeBinderCast'],
        'TyKind': ['PinnedRef', 'UnsafeBinder', 'Pat'],
        'PatKind': ['Box', 'Deref', 'Never', 'Guard'],
        'ItemKind': ['TraitAlias', 'Delegation', 'DelegationMac'],
        'AssocItemKind': ['Delegation', 'DelegationMac'],
        'GenBlockKind': ['Gen', 'AsyncGen'],
        'CoroutineKind': ['Gen', 'AsyncGen'],
        'ForLoopKind': ['ForAwait'],
        'BoundPolarity': ['Negative'],
        'BoundConstness': ['Always', 'Maybe'],
        'BoundAsyncness': ['Async'],
        'Defaultness': ['Default'],
        'IsAuto': ['Yes'],
        'TraitObjectSyntax': ['DynStar'],
        'GenericArgs': ['ParenthesizedElided'],
        'CaptureBy': ['Use'],
        'ClosureBinder': ['For'],
        'Movability': ['Static'],
        'MatchKind': ['Postfix'],
    },
    # What the parser makes only while recovering from an error.
    # (TyKind::Dummy is not here: the parser also makes it, without an
    # error, for the obsolete `impl Tr for .. {}`, which a later check
    # rejects and which we accept as rustc's parser does.)
    'recovery': {
        'ExprKind': ['Err', 'Dummy'],
        'TyKind': ['Err'],
        'PatKind': ['Err'],
        'PatFieldsRest': ['Recovered'],
        'LitKind': ['Err'],
    },
    # What only macro expansion makes.
    'expansion': {
        'ExprKind': ['Type', 'InlineAsm', 'OffsetOf', 'IncludedBytes',
                     'FormatArgs'],
        'ItemKind': ['GlobalAsm'],
        'TokenKind': ['NtIdent', 'NtLifetime', 'Interpolated'],
        'Delimiter': ['Invisible'],
        'UnsafeSource': ['CompilerGenerated'],
    },
    # Tokens that are not in a token stream: the delimiters are the
    # groups of the stream, and the end of the file is not a token of it.
    'not-in-a-stream': {
        'TokenKind': ['OpenDelim', 'CloseDelim', 'Eof'],
    },
}, '1.100.0': {
    # As for 1.87.0, with the changes of rustc's tree: the generators,
    # Box patterns, and dyn* are gone; move(e), gca!, view types, items
    # that are const blocks, impl restrictions (impl(crate) trait), &pin,
    # final, and the tests of binders are new.
    'unstable': {
        'ExprKind': ['Move', 'TryBlock', 'Use', 'Yield', 'Yeet', 'Become',
                     'UnsafeBinderCast', 'GcaMacro'],
        'TyKind': ['PinnedRef', 'UnsafeBinder', 'Pat', 'View', 'GcaMacro'],
        'PatKind': ['Deref', 'Never', 'Guard'],
        'ItemKind': ['ConstBlock', 'TraitAlias', 'Delegation',
                     'DelegationMac', 'TestBinderConstraints'],
        'AssocItemKind': ['Delegation', 'DelegationMac'],
        'CoroutineKind': ['Gen', 'AsyncGen'],
        'ForLoopKind': ['ForAwait'],
        'BorrowKind': ['Pin'],
        'BoundPolarity': ['Negative'],
        'BoundConstness': ['Always', 'Maybe'],
        'BoundAsyncness': ['Async'],
        'Defaultness': ['Default', 'Final'],
        'IsAuto': ['Yes'],
        'RestrictionKind': ['Restricted'],
        'GenericArgs': ['ParenthesizedElided'],
        'CaptureBy': ['Use'],
        'ClosureBinder': ['For'],
        'Movability': ['Static'],
        'MatchKind': ['Postfix'],
    },
    'recovery': {
        'ExprKind': ['Err', 'Dummy'],
        'TyKind': ['Err'],
        'PatKind': ['Err'],
        'PatFieldsRest': ['Recovered'],
        'StructRest': ['NoneWithError'],
        'LitKind': ['Err'],
    },
    # FieldOf is the type that field_of! expands to (builtin # field_of),
    # as OffsetOf is the expression that offset_of! expands to; a synthetic
    # attribute is what the expansion of cfg and cfg_attr leaves.
    'expansion': {
        'ExprKind': ['Type', 'InlineAsm', 'OffsetOf', 'IncludedBytes',
                     'FormatArgs'],
        'TyKind': ['FieldOf'],
        'ItemKind': ['GlobalAsm'],
        'AttrKind': ['Synthetic'],
        'TokenKind': ['NtIdent', 'NtLifetime'],
        'Delimiter': ['Invisible'],
        'UnsafeSource': ['CompilerGenerated'],
    },
    # Each delimiter has a kind of token of its own in rustc 1.100.0.
    'not-in-a-stream': {
        'TokenKind': ['OpenParen', 'CloseParen', 'OpenBrace', 'CloseBrace',
                      'OpenBracket', 'CloseBracket', 'OpenInvisible',
                      'CloseInvisible', 'Eof'],
    },
}}

REASON_WORDS = {'unstable': 'syntax of unstable features',
                'recovery': 'made only while recovering from an error',
                'expansion': 'made only by macro expansion',
                'not-in-a-stream': 'not in a token stream'}

# Fields that the mirror does not have: each has the same value in every
# tree that the parser makes of what we accept, which is checked when a
# tree of rustc is turned into a value of the mirror.
#   'node-id'  the placeholder that the parser gives every node
#              (expansion numbers the nodes)
#   'false'    is_placeholder, which expansion uses
#   'none'     a part for an unstable feature, or that expansion fills
#   'ok'       Ok(()): no error was recovered from
#   'no'       Recovered::No: no error was recovered from
# The fields of structs that are left out, by version; the others are
# left out by their names and their types, in every version.
DROPPED_FIELDS = {'1.87.0': {
    ('Fn', 'contract'): 'none',
    ('Fn', 'define_opaque'): 'none',
    ('StaticItem', 'define_opaque'): 'none',
    ('ConstItem', 'define_opaque'): 'none',
    ('FieldDef', 'default'): 'none',
}, '1.100.0': {
    # As for 1.87.0, and the parts of unstable features that rustc 1.100.0
    # adds: super let; the externally implementable items; and the extras
    # of a field, its safety, default, and restriction of mutation
    # (unsafe fields, defaults of fields, mut restrictions).
    ('Local', 'super_'): 'none',
    ('Fn', 'contract'): 'none',
    ('Fn', 'define_opaque'): 'none',
    ('Fn', 'eii_impl'): 'none',
    ('StaticItem', 'define_opaque'): 'none',
    ('StaticItem', 'eii_impl'): 'none',
    ('ConstItem', 'define_opaque'): 'none',
    ('MacroDef', 'eii_declaration'): 'none',
    ('FieldDef', 'extras'): 'none',
}}
DROPPED_FIELD_NAMES = {'is_placeholder': 'false'}
DROPPED_TYPES = {'NodeId': 'node-id', 'Result': 'ok', 'Recovered': 'no'}

CHECK_WORDS = {'node-id': 'a node id', 'false': 'always false',
               'none': "always @('None')", 'ok': "always @('Ok(())')",
               'no': "always @('Recovered::No')"}

# rustc's types that are not structs or enums of the tree.
# A char and an AttrId are natural numbers too, but the driver writes them
# as leaves of their own, which the conversion expects.
# A ByteSymbol of rustc 1.100.0, an interned byte string, is its bytes,
# as a slice of bytes of rustc 1.87.0 is.
LEAVES = {
    'Span': 'span', 'Ident': 'ident', 'Symbol': 'symbol', 'bool': 'bool',
    'u8': 'nat', 'u16': 'nat', 'u32': 'nat', 'usize': 'nat', 'u128': 'nat',
    'Pu128': 'nat', 'char': 'char', 'AttrId': 'attr-id',
    'ByteSymbol': 'bytes',
}
LEAF_KIND_WORDS = {'span': 'spans', 'ident': 'identifiers',
                   'symbol': 'symbols', 'bool': 'booleans',
                   'nat': 'natural numbers', 'char': 'characters',
                   'attr-id': 'attribute ids', 'bytes': 'byte strings'}

# The version, the prefix of the names of its fixtypes, and the tables
# that depend on the prefix: set by configure.
VERSION = None
PREFIX = None
LEAF_FIXTYPE = None
LEAF_NAME = None
LEAF_WORDS = None
CLIQUE_NAMES = None
CONV_LEAF = None
IRR_LEAF = None
LEAF_PRED = None


def configure(version):
    """Set the version and the tables of names that depend on it."""
    global VERSION, PREFIX, LEAF_FIXTYPE, LEAF_NAME, LEAF_WORDS
    global CLIQUE_NAMES, CONV_LEAF, IRR_LEAF, LEAF_PRED
    VERSION = version
    PREFIX = p = PREFIXES[version]
    LEAF_FIXTYPE = {'span': p + 'span', 'ident': p + 'ident',
                    'symbol': 'nat-list', 'bool': 'bool', 'nat': 'nat',
                    'char': 'nat', 'attr-id': 'nat', 'bytes': 'nat-list'}
    # The name of a leaf in the name of a list or of an option of it.
    LEAF_NAME = {k: p + k for k in LEAF_KIND_WORDS}
    LEAF_WORDS = {p + k: v for k, v in LEAF_KIND_WORDS.items()}
    # The names of the cliques of mutually recursive fixtypes, by a member.
    CLIQUE_NAMES = {p + 'expr': p + 'syntax-trees',
                    p + 'token-tree': p + 'token-trees'}
    # The functions of the conversion for the leaves, their witnesses, and
    # their predicates.  Those of a span and of an identifier are in the
    # book of the conversion, the others in rustc-tree.lisp.
    CONV_LEAF = {'span': p + 'span-from-export-tree',
                 'ident': p + 'ident-from-export-tree',
                 'symbol': 'rv-symbol-from-export-tree',
                 'bool': 'rv-bool-from-export-tree',
                 'nat': 'rv-int-from-export-tree',
                 'char': 'rv-char-from-export-tree',
                 'attr-id': 'rv-attr-id-from-export-tree'}
    IRR_LEAF = {'span': ['irr-' + p + 'span'], 'ident': ['irr-' + p + 'ident'],
                'symbol': 'nil', 'bool': 'nil', 'nat': '0', 'char': '0',
                'attr-id': '0'}
    LEAF_PRED = {p + 'span': p + 'spanp', p + 'ident': p + 'identp',
                 'nat-list': 'nat-listp', 'bool': 'booleanp', 'nat': 'natp'}

WRAPPERS = {'P', 'Box', 'Arc'}
LISTS = {'ThinVec', 'Vec'}

# The instances of rustc's generic types, with the names that rustc's
# aliases give them (Item<AssocItemKind> is AssocItem), or a name of ours.
INSTANCES = {
    ('Item', ('ItemKind',)): 'Item',
    ('Item', ('AssocItemKind',)): 'AssocItem',
    ('Item', ('ForeignItemKind',)): 'ForeignItem',
    ('Spanned', ('BinOpKind',)): 'BinOp',
    ('Spanned', ('AssignOpKind',)): 'AssignOp',
    ('Spanned', ('RangeEnd',)): 'SpannedRangeEnd',
}
DEFAULT_ARGS = {'Item': [('path', 'ItemKind', [])]}

# Definitions that are not read from the sources.
# Spanned is in rustc_span.  The field of LazyAttrTokenStream is private:
# what it holds is the AttrTokenStream that its method gives, which is
# what rustc's debug code prints and what rustc-ast-driver writes.
EXTRA_DEFS = [
    ('span', ('struct', 'Spanned', ['T'],
              [('node', ('path', 'T', [])), ('span', ('path', 'Span', []))])),
]
REPLACED_DEFS = {
    ('tokenstream', 'LazyAttrTokenStream'):
        ('tuple', 'LazyAttrTokenStream', [],
         [('path', 'AttrTokenStream', [])]),
}


def kebab(name):
    """A name of rustc in lower case with hyphens: ExprKind is expr-kind,
    CVarArgs is c-var-args, and fn_decl_span is fn-decl-span."""
    s = re.sub(r'(?<=[a-z0-9])(?=[A-Z])', '-', name)
    s = re.sub(r'(?<=[A-Z])(?=[A-Z][a-z])', '-', s)
    return s.lower().replace('_', '-')


###############################################################################
#
# From rustc's types to the fixtypes.
#
# A mirror type is
#   ('drop', check)            left out: see DROPPED_FIELDS
#   ('leaf', kind)             see LEAVES
#   ('adt', fixtype name)      a struct or an enum
#   ('list', type)
#   ('option', type)
#   ('tuple1', checks, type)   a tuple of which one part is kept: the
#                              fixtype is that of the part, and checks
#                              has, for each part, None if it is the
#                              one kept, or what it must be

class Mirror:
    def __init__(self, sources):
        self.defs = {}
        for module, path in MODULES:
            text = open(sources + '/' + path).read()
            for d in definitions(text):
                self.defs[(module, d[1])] = d
        for module, d in EXTRA_DEFS:
            self.defs[(module, d[1])] = d
        self.defs.update(REPLACED_DEFS)
        self.omitted = {}
        for reason, table in OMITTED_VARIANTS[VERSION].items():
            for enum, variants in table.items():
                for v in variants:
                    self.omitted[(enum, v)] = reason
        self.used_omissions = set()
        self.used_drops = set()
        # name of a fixtype -> its description
        self.types = {}

    def find(self, module, name):
        """The module that defines name, as seen from module."""
        if (module, name) in self.defs:
            return module
        found = [m for (m, n) in self.defs if n == name]
        if len(found) != 1:
            raise ValueError('%s, used in %s, is defined in %s'
                             % (name, module, found))
        return found[0]

    def resolve(self, t, module, env):
        """The mirror type of the Rust type t."""
        if t[0] == 'tuple':
            parts = [self.resolve(x, module, env) for x in t[1]]
            kept = [p for p in parts if p[0] != 'drop']
            if len(kept) != 1:
                raise ValueError('a tuple without exactly one part to keep: '
                                 + show_type(t))
            return ('tuple1', [p[1] if p[0] == 'drop' else None for p in parts],
                    kept[0])
        if t[0] == 'slice':
            if t[1] == ('path', 'u8', []):
                return ('leaf', 'bytes')
            return ('list', self.resolve(t[1], module, env))
        name, args = t[1], t[2]
        if name in env:
            return env[name]
        if name in WRAPPERS:
            return self.resolve(args[0], module, env)
        if name in LISTS:
            return ('list', self.resolve(args[0], module, env))
        if name == 'Option':
            inner = self.resolve(args[0], module, env)
            if inner[0] == 'drop':
                return inner
            return ('option', inner)
        if name in DROPPED_TYPES:
            return ('drop', DROPPED_TYPES[name])
        if name in LEAVES:
            return ('leaf', LEAVES[name])
        m = self.find(module, name)
        d = self.defs[(m, name)]
        if d[0] == 'alias':
            return self.resolve(d[3], m, {})
        if d[2]:
            args = args or DEFAULT_ARGS[name]
            key = (name, tuple(show_type(a) for a in args))
            env2 = dict(zip(d[2], [self.resolve(a, module, env) for a in args]))
            written = '%s<%s>' % (name, ', '.join(key[1]))
            return ('adt', self.define(m, name, INSTANCES[key], env2, written))
        return ('adt', self.define(m, name, name, {}, name))

    def define(self, module, name, mirror_name, env, written):
        """Define the fixtype of a struct or enum; return its name.

        written is the type as rustc writes it (Item<AssocItemKind>), and
        mirror_name the name that the fixtype is named after (AssocItem)."""
        fixtype = PREFIX + kebab(mirror_name)
        if fixtype in self.types:
            if self.types[fixtype]['rust'] != (module, name, mirror_name):
                raise ValueError('two types named %s' % fixtype)
            return fixtype
        d = self.defs[(module, name)]
        alias = mirror_name if mirror_name != name and any(
            n == mirror_name and x[0] == 'alias'
            for (_, n), x in self.defs.items()) else None
        entry = {'rust': (module, name, mirror_name), 'name': fixtype,
                 'rust-name': name, 'written': written, 'alias': alias,
                 'dropped': [], 'omitted': []}
        self.types[fixtype] = entry
        if d[0] in ('struct', 'tuple'):
            entry['kind'] = 'prod'
            entry['tuple'] = d[0] == 'tuple'
            entry['fields'] = self.fields(name, None, d[0], d[3], module, env,
                                          entry)
            unique([f for f, t, _ in entry['fields'] if t], fixtype)
        else:
            entry['kind'] = 'sum'
            entry['variants'] = []
            for v, shape, parts in d[3]:
                if (name, v) in self.omitted:
                    self.used_omissions.add((name, v))
                    entry['omitted'].append((v, self.omitted[(name, v)]))
                    continue
                fields = self.fields(name, v, 'tuple' if shape == 'tuple'
                                     else 'struct', parts, module, env, entry)
                unique([f for f, t, _ in fields if t], fixtype + ' ' + v)
                entry['variants'].append((v, shape, fields))
            unique([kebab(v) for v, _, _ in entry['variants']], fixtype)
        return fixtype

    def fields(self, owner, variant, shape, parts, module, env, entry):
        """The fields of a struct or of a variant: (rustc's name, mirror
        type, None), or (rustc's name, None, check) if it is left out."""
        out = []
        for i, part in enumerate(parts):
            rust = 'a%d' % i if shape == 'tuple' else part[0]
            t = part if shape == 'tuple' else part[1]
            where = owner + ('::' + variant if variant else '')
            if (owner, rust) in DROPPED_FIELDS[VERSION] and variant is None:
                check = DROPPED_FIELDS[VERSION][(owner, rust)]
                self.used_drops.add((owner, rust))
            elif rust in DROPPED_FIELD_NAMES:
                check = DROPPED_FIELD_NAMES[rust]
            else:
                try:
                    r = self.resolve(t, module, env)
                except Exception as e:
                    raise ValueError('%s.%s: %s' % (where, rust, e))
                check = r[1] if r[0] == 'drop' else None
            if check:
                entry['dropped'].append((variant, rust, check, None))
                out.append((rust, None, check))
            else:
                self.tuple_drops(r, variant, rust, entry)
                out.append((rust, r, None))
        return out

    def tuple_drops(self, t, variant, rust, entry):
        """Record the parts of tuples that a field's type leaves out."""
        if t[0] == 'tuple1':
            for i, check in enumerate(t[1]):
                if check:
                    entry['dropped'].append((variant, rust, check, i))
            self.tuple_drops(t[2], variant, rust, entry)
        elif t[0] in ('list', 'option'):
            self.tuple_drops(t[1], variant, rust, entry)


def unique(names, where):
    if len(set(names)) != len(names):
        raise ValueError('names that are not distinct in %s: %s'
                         % (where, names))


def type_name(t):
    """The fixtype that a mirror type is, and the name for building on it."""
    if t[0] == 'leaf':
        return LEAF_FIXTYPE[t[1]], LEAF_NAME[t[1]]
    if t[0] == 'adt':
        return t[1], t[1]
    if t[0] == 'tuple1':
        return type_name(t[2])
    _, base = type_name(t[1])
    name = base + ('-list' if t[0] == 'list' else '-option')
    return name, name


def leaf_of(t):
    """The kind of leaf that a mirror type is, if it is one."""
    if t[0] == 'tuple1':
        return leaf_of(t[2])
    return t[1] if t[0] == 'leaf' else None


def collect(mirror):
    """Add the lists and options that the fields use; return all the
    fixtypes by name, each with the names that it depends on."""
    types = dict(mirror.types)

    def need(t):
        if t[0] == 'tuple1':
            need(t[2])
        if t[0] in ('list', 'option'):
            need(t[1])
            name, _ = type_name(t)
            if name not in types:
                types[name] = {'name': name, 'kind': t[0], 'of': t[1]}

    for entry in list(mirror.types.values()):
        groups = [entry['fields']] if entry['kind'] == 'prod' \
            else [f for _, _, f in entry['variants']]
        for fields in groups:
            for _, t, _ in fields:
                if t:
                    need(t)
    for entry in types.values():
        if entry['kind'] == 'prod':
            ts = [t for _, t, _ in entry['fields'] if t]
        elif entry['kind'] == 'sum':
            ts = [t for _, _, fs in entry['variants'] for _, t, _ in fs if t]
        else:
            ts = [entry['of']]
        entry['deps'] = [type_name(t)[0] for t in ts
                         if leaf_of(t) is None]
    return types


def components(types):
    """The strongly connected components, each after those it depends on."""
    index = {}
    low = {}
    stack = []
    on_stack = set()
    result = []
    counter = [0]

    def enter(v):
        index[v] = low[v] = counter[0]
        counter[0] += 1
        stack.append(v)
        on_stack.add(v)

    def visit(v):
        # Without recursion, since the chains of dependencies are long.
        enter(v)
        work = [(v, iter(types[v]['deps']))]
        while work:
            node, it = work[-1]
            for w in it:
                if w not in index:
                    enter(w)
                    work.append((w, iter(types[w]['deps'])))
                    break
                if w in on_stack:
                    low[node] = min(low[node], index[w])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[node])
                if low[node] == index[node]:
                    comp = []
                    while True:
                        w = stack.pop()
                        on_stack.discard(w)
                        comp.append(w)
                        if w == node:
                            break
                    result.append(comp)

    for v in types:
        if v not in index:
            visit(v)
    return result


def ranks(comp, types):
    """The second component of the measure of each fixtype of a clique,
    the base case of each sum that needs one to be named, and the base
    case of each sum.

    The fixing function of a product, given an atom, fixes each of its
    fields, and that of a sum fixes the fields of its base case, so the
    rank of a type is above the ranks of those; a list fixes nothing.
    A sum needs its base case named when each of its variants has a
    field in the clique.  The irrelevant values of the conversion are
    built in the same way, so in the order of the ranks."""
    members = set(comp)
    base = {}
    chosen = {}
    edges = {}
    for name in comp:
        entry = types[name]
        if entry['kind'] == 'prod':
            edges[name] = [type_name(t)[0] for _, t, _ in entry['fields']
                           if t and type_name(t)[0] in members]
        elif entry['kind'] == 'sum':
            best = None
            for v, _, fields in entry['variants']:
                inside = [type_name(t)[0] for _, t, _ in fields
                          if t and type_name(t)[0] in members]
                heavy = [x for x in inside if types[x]['kind'] != 'list']
                key = (len(heavy), len(inside))
                if best is None or key < best[0]:
                    best = (key, v, inside)
            edges[name] = best[2]
            chosen[name] = best[1]
            if best[2]:
                base[name] = best[1]
        else:
            edges[name] = []
    rank = {}

    def rank_of(name, path):
        if name in rank:
            return rank[name]
        if name in path:
            raise ValueError('no measure: %s' % ' -> '.join(path + [name]))
        if types[name]['kind'] == 'list':
            r = 0
        else:
            r = 1 + max([rank_of(x, path + [name]) for x in edges[name]],
                        default=0)
        rank[name] = r
        return r

    for name in comp:
        rank_of(name, [])
    return rank, base, chosen


###############################################################################
#
# Writing the book.

def code(text):
    return "@('%s')" % text


def short_of(entry):
    if entry['kind'] in ('prod', 'sum'):
        return 'The %s %s of rustc%s.' % (
            'struct' if entry['kind'] == 'prod' else 'enum',
            code(entry['written']),
            ', which rustc also calls %s' % code(entry['alias'])
            if entry['alias'] else '')
    fixtype, name = type_name(entry['of'])
    what = 'Lists of %s.' if entry['kind'] == 'list' else 'Optional %s.'
    if leaf_of(entry['of']):
        return what % LEAF_WORDS[name]
    return what % ('values of @(tsee %s)' % fixtype)


def long_of(entry):
    """Sentences about what the mirror leaves out of a struct or enum."""
    sentences = []
    dropped = entry.get('dropped', [])
    own = [(f, c) for v, f, c, i in dropped if v is None and i is None]
    if own:
        sentences.append("Without rustc's %s %s." % (
            'field' if len(own) == 1 else 'fields',
            ', '.join('%s (%s)' % (code(f), CHECK_WORDS[c]) for f, c in own)))
    inner = [(v, f, c) for v, f, c, i in dropped if v and i is None]
    if inner:
        sentences.append('Without %s.' % ', '.join(
            '%s of %s (%s)' % (
                'the argument %s' % f[1:] if re.fullmatch(r'a\d+', f)
                else 'the field %s' % code(f),
                code(v), CHECK_WORDS[c]) for v, f, c in inner))
    parts = [(v, f, c, i) for v, f, c, i in dropped if i is not None]
    for v, f, c, i in parts:
        sentences.append(
            'Each element of %s%s is a tuple in rustc: without its part %d '
            '(%s).' % (code(f), ' of %s' % code(v) if v else '', i,
                       CHECK_WORDS[c]))
    if entry.get('omitted'):
        by_reason = {}
        for v, reason in entry['omitted']:
            by_reason.setdefault(reason, []).append(v)
        sentences.append("Without rustc's %s." % '; '.join(
            '%s (%s)' % (', '.join(code(v) for v in vs), REASON_WORDS[r])
            for r, vs in by_reason.items()))
    return sentences


def wrap(prefix, text, width=79):
    """The lines of text, the first after prefix and the others after as
    many spaces, none longer than width."""
    lines = []
    line = prefix
    pad = ' ' * len(prefix)
    for w in text.split(' '):
        fresh = line == prefix or line.endswith(' ')
        if len(line) + len(w) + (0 if fresh else 1) > width and line.strip():
            lines.append(line.rstrip())
            line = pad + w
        else:
            line += ('' if fresh else ' ') + w
    lines.append(line.rstrip())
    return lines


def doc_lines(entry, indent):
    pad = ' ' * indent
    lines = wrap(pad + ':short "', short_of(entry) + '"')
    sentences = long_of(entry)
    if sentences:
        lines.append(pad + ':long')
        lines.append(pad + '(xdoc::topstring')
        body = wrap(pad + ' (xdoc::p "', ' '.join(sentences) + '"))')
        lines += [body[0]] + [pad + '  ' + l.strip() for l in body[1:]]
    return lines


def field_lines(fields, tuple_shape):
    out = []
    for rust, t, _ in fields:
        if t is not None:
            out.append('(%s %s)' % (rust if tuple_shape else kebab(rust),
                                    type_name(t)[0]))
    return out


def emit_type(entry, indent, measure):
    pad = ' ' * indent
    name = entry['name']
    lines = []
    if entry['kind'] == 'prod':
        lines.append('%s(fty::defprod %s' % (pad, name))
        lines += doc_lines(entry, indent + 2)
        fs = field_lines(entry['fields'], entry['tuple'])
        lines.append(pad + '  (' + (fs[0] if fs else ''))
        lines += [pad + '   ' + f for f in fs[1:]]
        lines[-1] += ')'
    elif entry['kind'] == 'sum':
        lines.append('%s(fty::deftagsum %s' % (pad, name))
        lines += doc_lines(entry, indent + 2)
        for v, shape, fields in entry['variants']:
            fs = field_lines(fields, shape == 'tuple')
            head = '%s  (:%s (' % (pad, kebab(v))
            lines.append(head + (fs[0] if fs else ''))
            lines += [' ' * len(head) + f for f in fs[1:]]
            lines[-1] += '))'
        if entry.get('base'):
            lines.append('%s  :base-case-override :%s'
                         % (pad, kebab(entry['base'])))
    elif entry['kind'] == 'list':
        lines.append('%s(fty::deflist %s' % (pad, name))
        lines += doc_lines(entry, indent + 2)
        lines.append('%s  :elt-type %s' % (pad, type_name(entry['of'])[0]))
        lines.append('%s  :true-listp t' % pad)
        lines.append('%s  :elementp-of-nil %s' % (
            pad, 't' if leaf_of(entry['of']) in ('symbol', 'bytes') else 'nil'))
    else:
        lines.append('%s(fty::deftagsum %s' % (pad, name))
        lines += doc_lines(entry, indent + 2)
        lines.append('%s  (:none ())' % pad)
        lines.append('%s  (:some ((value %s)))'
                     % (pad, type_name(entry['of'])[0]))
    lines.append('%s  :pred %sp' % (pad, name))
    if measure is not None:
        lines.append('%s  :measure (two-nats-measure (acl2-count x) %d)'
                     % (pad, measure))
    lines[-1] += ')'
    return lines


# The texts of the books that differ from one version to the other, which
# instantiate puts in the templates (HEADER and those below) for @NAME@,
# with the prefix of the names for @P@ and the version for @V@.
TEXTS = {
    '1.87.0': {
        'BOXES': "@('P<T>'), @('Box<T>'), @('Arc<T>')",
        'BYTES': '',
        'TUPLES': '''
    (xdoc::li
     "A tuple of which one part is left out (see below) is the other part:
      an element of the nested items of a @('use') declaration,
      a use tree with a node id, is the use tree.")''',
        'USE_TEST': '''
; Two nested items of a use declaration, each a tuple of a use tree (a glob)
; and a node id; the second has another node id, which the error places
; in the second element of the list.
(assert-event
 (equal (rv-conversion-error
         rustc-use-tree-list-from-export-tree
         (:l (:t "" (:s "UseTree"
                     ("prefix" (:s "Path"
                                ("span" (:span 4 5))
                                ("segments" (:l))
                                ("tokens" (:t "None"))))
                     ("kind" (:t "Glob"))
                     ("span" (:span 4 8)))
              (:node-id 4294967040))
             (:t "" (:s "UseTree"
                     ("prefix" (:s "Path"
                                ("span" (:span 10 11))
                                ("segments" (:l))
                                ("tokens" (:t "None"))))
                     ("kind" (:t "Glob"))
                     ("span" (:span 10 14)))
              (:node-id 7))))
        (list 1 "(UseTree, NodeId).1" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 7))))
''',
    },
    '1.100.0': {
        'BOXES': "@('Box<T>'), @('Arc<T>')",
        'BYTES': '''
      A @('ByteSymbol'), an interned byte string,
      is the list of its bytes.''',
        'TUPLES': '',
        'USE_TEST': '''
; Two nested items of a use declaration, each a use tree (a glob) with a
; node id; the second has another node id, which the error places
; in the second element of the list.
(assert-event
 (equal (rv-conversion-error
         rustc100-use-tree-and-id-list-from-export-tree
         (:l (:s "UseTreeAndId"
              ("inner" (:s "UseTree"
                        ("prefix" (:s "Path"
                                   ("span" (:span 4 4))
                                   ("segments" (:l))))
                        ("kind" (:t "Glob" (:span 4 5)))))
              ("id" (:node-id 4294967040)))
             (:s "UseTreeAndId"
              ("inner" (:s "UseTree"
                        ("prefix" (:s "Path"
                                   ("span" (:span 7 7))
                                   ("segments" (:l))))
                        ("kind" (:t "Glob" (:span 7 8)))))
              ("id" (:node-id 7)))))
        (list 1 "UseTreeAndId.id" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 7))))
''',
    },
}
NUMBER_WORDS = {3: 'three', 9: 'nine'}


def instantiate(text):
    """A template with the names and the texts of the version."""
    tokens = OMITTED_VARIANTS[VERSION]['not-in-a-stream']['TokenKind']
    text = text.replace('@P@', PREFIX).replace('@V@', VERSION)
    text = text.replace('@STREAM@', NUMBER_WORDS[len(tokens)])
    for key, value in TEXTS[VERSION].items():
        text = text.replace('@%s@' % key, value)
    return text


HEADER = r'''; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc @V@
; by the script tests/harness/gen_rustc_ast.py: it is not edited by hand.

(in-package "RUST$")

(include-book "centaur/fty/top" :dir :system)
(include-book "std/basic/controlled-configuration" :dir :system)
(include-book "std/basic/two-nats-measure" :dir :system)
(include-book "std/util/defval" :dir :system)

(local (include-book "kestrel/arithmetic-light/fix" :dir :system))
(local (include-book "kestrel/arithmetic-light/plus" :dir :system))
(local (include-book "kestrel/utilities/acl2-count" :dir :system))
(local (include-book "kestrel/utilities/nfix" :dir :system))

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ @P@abstract-syntax-trees
  :parents (syntax-for-tools)
  :short "The abstract syntax trees of the parser of rustc @V@."
  :long
  (xdoc::topstring
   (xdoc::p
    "rustc's parser builds a tree whose types are not those of
     the grammar of the Rust Reference,
     which our @(see abstract-syntax-trees) follow.
     We define fixtypes that mirror the types of rustc's tree,
     the crate @('rustc_ast') of rustc @V@,
     so that a tree of ours can be mapped to rustc's shape in ACL2
     and compared with the tree that rustc itself makes of the same text.")
   (xdoc::h3 "Names")
   (xdoc::p
    "Each struct of @('rustc_ast') is a product,
     and each enum a tagged sum.
     Its name is @('@P@') and rustc's name,
     written in lower case with hyphens,
     as the abstract syntax writes the names of the Reference's rules:
     the struct @('Expr') is @(tsee @P@expr),
     and the enum @('ExprKind') is @(tsee @P@expr-kind),
     whose variant @('MethodCall') is the kind @(':method-call').
     The fields of a struct keep rustc's names, with hyphens for underscores
     (@('fn_decl_span') is @('fn-decl-span')), and rustc's order;
     the variants of an enum keep rustc's order.")
   (xdoc::p
    "The fixtypes could instead have rustc's names as rustc spells them,
     between vertical bars.
     We keep the lower case, which the functions over these fixtypes
     are easier to read and write in,
     and we record rustc's spelling of each type and variant
     in @(tsee *@P@fixtype-names*) and @(tsee *@P@variant-names*),
     so that nothing depends on the rule that turns one spelling
     into the other.
     The generator checks that no two names become the same.")
   (xdoc::p
    "An argument of a variant has no name in rustc:
     the arguments are named @('a0'), @('a1'), and so on, by their position.
     The same holds for a struct without field names,
     such as @('TokenStream') or @('BindingMode').
     These are the names that the declarations of @('rustc-ast-driver'),
     the program that writes rustc's tree for us, give them.")
   (xdoc::h3 "The other types of rustc's tree")
   (xdoc::ul
    (xdoc::li
     "A box (@BOXES@) is its content.")
    (xdoc::li
     "A vector (@('ThinVec<T>'), @('Vec<T>')) is a list,
      whose fixtype has the name of the element's with @('-list').")
    (xdoc::li
     "An @('Option<T>') is a tagged sum with the kinds
      @(':none') and @(':some'), as rustc has it,
      whose fixtype has the name of the content's with @('-option').
      It is not made with @(tsee fty::defoption),
      whose absent value is @('nil'):
      some of the contents are lists or symbols,
      of which @('nil') is a value,
      and one way of writing options is simpler than two.")
    (xdoc::li
     "A @('Span') is a @(tsee @P@span):
      the offsets of its two ends in the source text, in bytes,
      as rustc counts them.
      Our own spans are not used here:
      turning one into the other is part of the comparison.")
    (xdoc::li
     "A @('Symbol'), an interned string, is the list of its code points.@BYTES@
      An @('Ident') is a @(tsee @P@ident), a symbol and a span.")
    (xdoc::li
     "A number is a natural number;
      so are a @('char'), by its code point,
      and the @('AttrId') of an attribute, which numbers the attributes
      of the file in the order in which the parser makes them.")
    (xdoc::li
     "An instance of a generic struct is a product of its own:
      @('Item<AssocItemKind>'), which rustc also calls @('AssocItem'),
      is @(tsee @P@assoc-item).")@TUPLES@)
   (xdoc::h3 "What is left out")
   (xdoc::p
    "The mirror is of the trees that rustc's parser makes
     of the syntax that we accept, not of all of @('rustc_ast').
     It leaves out the following;
     the topic of each fixtype says what it leaves out, if anything,
     and two constants list everything:
     @(tsee *@P@omitted-variants*) and @(tsee *@P@dropped-fields*).")
   (xdoc::ul
    (xdoc::li
     "The variants for the syntax of unstable features, which we reject;
      those that the parser makes only while recovering from an error;
      those that only macro expansion makes;
      and @STREAM@ kinds of tokens that are never in a token stream.")
    (xdoc::li
     "The fields that have the same value in every tree
      that the parser makes of what we accept:
      the node ids, which are placeholders until expansion numbers the nodes;
      @('is_placeholder'), which expansion uses;
      a few parts for unstable features, which are absent;
      and the marks that no error was recovered from.
      When a tree of rustc is turned into a value of these fixtypes,
      each of these fields is checked to have that value,
      so that leaving it out loses nothing.")
    (xdoc::li
     "The types that no remaining field or variant uses."))
   (xdoc::p
    "A variant that is wrongly left out does not go unnoticed:
     a text that we accept and that has it
     gives a tree of rustc that is not a value of these fixtypes.")
   (xdoc::h3 "How this book is made")
   (xdoc::p
    "This book is generated from rustc's sources
     by the script @('tests/harness/gen_rustc_ast.py'),
     which reads the definitions of the types
     and has the tables of what is left out, with the reason for each entry.
     The fixtypes are listed in an order in which
     each comes after those that it uses,
     but for the types that use each other,
     which are defined together:
     the token trees, and everything from attributes to items.
     The result is checked against the declarations of
     @('rustc-ast-driver'), which the Rust compiler
     checks against the definitions of rustc's types,
     and against the trees that rustc makes of a corpus of source files."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::deftagsum @P@span
  :short "The type @('Span') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "A span is the byte offsets of its two ends
     in the source text as rustc holds it
     (without a byte order mark, and with a line feed
     for each carriage return followed by a line feed),
     or nothing, where rustc has no location.
     Before macro expansion every span is in the source file,
     and has no syntax context."))
  (:none ())
  (:offsets ((lo nat)
             (hi nat)))
  :pred @P@spanp)

(fty::defprod @P@ident
  :short "The type @('Ident') of rustc."
  :long
  (xdoc::topstring
   (xdoc::p
    "An identifier is its name, as code points, and its span.
     rustc's tree does not record whether an identifier was written raw."))
  ((name nat-list)
   (span @P@span))
  :pred @P@identp)
'''

SEPARATOR = ';' * 80


def emit_tables(types, out):
    """The constants that record rustc's spelling of the names, and
    everything that is left out."""
    adts = [e for e in types.values() if e['kind'] in ('prod', 'sum')]
    out.write('\n' + SEPARATOR + '\n\n')
    out.write(instantiate('''(defval *@P@fixtype-names*
  :short "The fixtypes of rustc's structs and enums,
          each with the type as rustc writes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "An instance of a generic type is written with its argument,
     as in @('Item<AssocItemKind>').
     The lists and the options are not here:
     their names are those of their elements and contents,
     with @('-list') and @('-option')."))
'''))
    lines = ['  \'(' + '(%s . "%s")' % (adts[0]['name'], adts[0]['written'])]
    lines += ['    (%s . "%s")' % (e['name'], e['written']) for e in adts[1:]]
    out.write('\n'.join(lines) + '))\n')

    out.write('\n' + SEPARATOR + '\n\n')
    out.write(instantiate('''(defval *@P@variant-names*
  :short "The kinds of the tagged sums of rustc's enums,
          each with the variant as rustc writes it."
  :long
  (xdoc::topstring
   (xdoc::p
    "For each fixtype of an enum, in the order of rustc's definition.
     The kinds of the options, @(':none') and @(':some'), are not here."))
'''))
    sums = [e for e in adts if e['kind'] == 'sum']
    lines = []
    for n, e in enumerate(sums):
        lines.append(("  '((" if n == 0 else '    (') + e['name'])
        lines += ['     (:%s . "%s")' % (kebab(v), v)
                  for v, _, _ in e['variants']]
        lines[-1] += ')'
    out.write('\n'.join(lines) + '))\n')

    out.write('\n' + SEPARATOR + '\n\n')
    out.write(instantiate('''(defval *@P@omitted-variants*
  :short "The variants of rustc's enums that the fixtypes leave out."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry is rustc's enum, its variant, and the reason:
     @(':unstable') for the syntax of an unstable feature,
     which we reject;
     @(':recovery') for what the parser makes
     only while recovering from an error;
     @(':expansion') for what only macro expansion makes;
     and @(':not-in-a-stream') for a kind of token
     that is not in a token stream
     (a delimiter is a group of the stream,
     and the end of the file is not one of its tokens)."))
'''))
    rows = ['("%s" "%s" :%s)' % (e['written'], v, reason)
            for e in sums for v, reason in e['omitted']]
    out.write("  '(" + ('\n    '.join(rows)) + '))\n')

    out.write('\n' + SEPARATOR + '\n\n')
    out.write(instantiate('''(defval *@P@dropped-fields*
  :short "The fields of rustc's structs and variants
          that the fixtypes leave out."
  :long
  (xdoc::topstring
   (xdoc::p
    "Each entry is rustc's struct or enum; the variant, or @('nil')
     for a field of a struct; the field, or @('a0'), @('a1'), and so on
     for the arguments of a variant; and the value that the field has
     in every tree that the parser makes of what we accept:")
   (xdoc::ul
    (xdoc::li
     "@(':node-id'): the node id that the parser gives every node,
      4294967040, until expansion numbers the nodes.")
    (xdoc::li
     "@(':false'): @('is_placeholder'), which expansion uses.")
    (xdoc::li
     "@(':none'): @('None'), for a part that belongs to an unstable feature
      or that expansion fills.")
    (xdoc::li
     "@(':ok') and @(':no'): @('Ok(())') and @('Recovered::No'),
      which say that no error was recovered from."))
   (xdoc::p
    "An entry with a fifth component, a number,
     is for a field whose elements are tuples in rustc:
     the part of each tuple at that position (from 0) is left out,
     and the element is the other part."))
'''))
    rows = []
    for e in adts:
        for v, f, c, i in e['dropped']:
            rows.append('("%s" %s "%s" :%s%s)' % (
                e['written'], '"%s"' % v if v else 'nil', f, c,
                '' if i is None else ' %d' % i))
    out.write("  '(" + ('\n    '.join(rows)) + '))\n')
    return len(rows)


###############################################################################
#
# Writing the book of the conversion: for each fixtype, a function from
# a tree that rustc-ast-driver writes (rustc-export-tree, in
# rustc-tree.lisp) to a value of the fixtype.  The driver writes
#   a struct                (:s "Name" ("field" VALUE) ...)
#   a tuple struct          (:t "Name" VALUE ...)
#   a variant of an enum    (:t "Variant" VALUE ...), or, if its fields
#                           have names, (:s "Variant" ("field" VALUE) ...)
#   a list                  (:l VALUE ...)
#   an option               (:t "None") or (:t "Some" VALUE)
#   a tuple                 (:t "" VALUE ...)
# with every field, also those that the mirror leaves out, in rustc's
# order; a box is its content.  The functions are built as forms (nested
# lists of strings) and printed by pp.

# The functions for the leaves are in CONV_LEAF, set by configure.
# How rustc writes the type of a part of a tuple that is left out.
CHECK_TYPES = {'node-id': 'NodeId', 'false': 'bool', 'none': 'Option',
               'ok': 'Result', 'no': 'Recovered'}
# The variables of the functions of structs and enums, which no field may
# be named like, and the names that are not variables.
CONV_VARIABLES = {'x', 'erp', 'irr', 'name', 't', 'nil'}

WIDTH = 79


class Quote:
    """A quoted form."""
    def __init__(self, form):
        self.form = form


def lit(text):
    """An ACL2 string."""
    if '"' in text or '\\' in text:
        raise ValueError('a name with a quote or a backslash: ' + text)
    return '"%s"' % text


def flat(x):
    if isinstance(x, str):
        return x
    if isinstance(x, Quote):
        return "'" + flat(x.form)
    return '(' + ' '.join(flat(e) for e in x) + ')'


def pp(x, col, trail=0):
    """The lines of the form x, printed from column col, before trail
    closing parentheses: the first line without its indentation, the
    others with theirs."""
    f = flat(x)
    if isinstance(x, str) or col + len(f) + trail <= WIDTH:
        return [f]
    if isinstance(x, Quote):
        if x.form and all(isinstance(e, str) for e in x.form):
            return fill(x.form, col, trail)
        sub = pp(x.form, col + 1, trail)
        return ["'" + sub[0]] + sub[1:]
    head = x[0]
    if head == 'b*':
        return pp_bstar(x, col, trail)
    if head == 'cond':
        return pp_clauses('(cond ', x[1:], col, trail)
    if head == 'if':
        return pp_if(x, col, trail)
    return pp_call(x, col, trail)


def fill(atoms, col, trail):
    """A quoted list of atoms, from column col, as many on a line as fit."""
    lines = []
    line = "'(" + atoms[0]
    used = col
    for n, a in enumerate(atoms[1:]):
        last = n == len(atoms) - 2
        if used + len(line) + 1 + len(a) + (1 + trail if last else 0) \
           > WIDTH:
            lines.append(line)
            line = ' ' * (col + 2) + a
            used = 0
        else:
            line += ' ' + a
    lines.append(line + ')')
    return lines


def overflow(lines, col, trail):
    """How many of the lines, printed from column col before trail
    closing parentheses, are too long."""
    n = 0
    for k, line in enumerate(lines):
        width = (col if k == 0 else 0) + len(line) \
            + (trail if k == len(lines) - 1 else 0)
        n += width > WIDTH
    return n


def pp_call(x, col, trail):
    """(f a b ...) with the arguments under the first, or under f if that
    makes fewer lines too long; the arguments of a constructor in pairs."""
    head = x[0]
    args = x[1:]
    if not args:
        return [flat(x)]
    if head.startswith('make-') and len(args) > 1:
        groups = [args[k:k + 2] for k in range(0, len(args), 2)]
    else:
        groups = [[a] for a in args]

    def render(acol, alone):
        lines = ['(' + head] if alone else []
        for n, g in enumerate(groups):
            end = trail + 1 if n == len(groups) - 1 else 0
            prefix = g[0] + ' ' if len(g) == 2 else ''
            sub = pp(g[-1], acol + len(prefix), end)
            if not lines:
                lines = ['(' + head + ' ' + prefix + sub[0]] + sub[1:]
            else:
                lines += [' ' * acol + prefix + sub[0]] + sub[1:]
        lines[-1] += ')'
        return lines

    beside = render(col + len(head) + 2, False)
    if not overflow(beside, col, trail):
        return beside
    under = render(col + 1, True)
    if overflow(under, col, trail) < overflow(beside, col, trail):
        return under
    return beside


def pp_pair(x, col, trail):
    """A binding of b* or a clause of cond: (a e)."""
    f = flat(x)
    if col + len(f) + trail <= WIDTH:
        return [f]
    a, e = x
    sa = pp(a, col + 1)
    se = pp(e, col + 1, trail + 1)
    lines = ['(' + sa[0]] + sa[1:] + [' ' * (col + 1) + se[0]] + se[1:]
    lines[-1] += ')'
    return lines


def pp_clauses(opener, clauses, col, trail):
    ccol = col + len(opener)
    lines = []
    for n, c in enumerate(clauses):
        end = trail + 1 if n == len(clauses) - 1 else 0
        sub = pp_pair(c, ccol, end)
        if not lines:
            lines = [opener + sub[0]] + sub[1:]
        else:
            lines += [' ' * ccol + sub[0]] + sub[1:]
    lines[-1] += ')'
    return lines


def pp_bstar(x, col, trail):
    _, binds, body = x
    lines = pp_clauses('(b* (', binds, col, 0)
    sub = pp(body, col + 2, trail + 1)
    lines += [' ' * (col + 2) + sub[0]] + sub[1:]
    lines[-1] += ')'
    return lines


def pp_if(x, col, trail):
    _, test, then, other = x
    st = pp(test, col + 4)
    s1 = pp(then, col + 4)
    s2 = pp(other, col + 2, trail + 1)
    lines = ['(if ' + st[0]] + st[1:]
    lines += [' ' * (col + 4) + s1[0]] + s1[1:]
    lines += [' ' * (col + 2) + s2[0]] + s2[1:]
    lines[-1] += ')'
    return lines


def conv_fn(t):
    """The function that turns a tree into a value of the mirror type t."""
    if t[0] == 'leaf':
        if t[1] not in CONV_LEAF:
            raise ValueError('no conversion for the leaf ' + t[1])
        return CONV_LEAF[t[1]]
    if t[0] == 'tuple1':
        return type_name(t)[0] + '-from-export-tuple'
    return type_name(t)[0] + '-from-export-tree'


def pred_of(t):
    name = type_name(t)[0]
    return LEAF_PRED.get(name, name + 'p')


def irr_of(t):
    """A value of the mirror type t, for the result of an error."""
    if t[0] == 'leaf':
        return IRR_LEAF[t[1]]
    if t[0] == 'tuple1':
        return irr_of(t[2])
    if t[0] == 'list':
        return 'nil'
    if t[0] == 'option':
        return [type_name(t)[0] + '-none']
    return ['irr-' + t[1]]


def not_a(what):
    return ['mv', ['list', ':not-a', lit(what), ['rv-tree-summary', 'x']],
            'irr']


def field_steps(fields, tuple_shape, where):
    """The bindings of b* that turn the parts of x that the mirror keeps
    into values and check those that it leaves out, and the arguments of
    the constructor."""
    steps = []
    args = []
    for i, (rust, t, check) in enumerate(fields):
        at = lit('%s.%s' % (where, rust))
        part = ['rv-arg' if tuple_shape else 'rv-field', str(i), 'x']
        if t is None:
            steps.append([['unless', ['rv-left-out-p', part, ':' + check]],
                          ['mv', ['list', at, ':left-out-field-differs',
                                  ':' + check, ['rv-tree-summary', part]],
                           'irr']])
            continue
        var = rust if tuple_shape else kebab(rust)
        if var in CONV_VARIABLES:
            raise ValueError('a field named like a variable: %s.%s'
                             % (where, rust))
        steps.append([['mv', 'erp', var], [conv_fn(t), part]])
        steps.append([['when', 'erp'], ['mv', ['cons', at, 'erp'], 'irr']])
        args += [':' + var, var]
    return steps, args


def shape_test(name, fields, tuple_shape):
    if tuple_shape:
        return ['rv-tuple-shape-p', 'x', lit(name), str(len(fields))]
    return ['rv-struct-shape-p', 'x', lit(name),
            Quote([lit(f) for f, _, _ in fields])]


def tree_function(name, pred, body):
    return {'name': name, 'formals': [['x', 'rustc-export-treep']],
            'returns': ['mv', 'erp', ['value', pred]], 'body': body,
            'measure': '(rustc-export-tree-count x)', 'recursive': False}


def prod_function(entry):
    name = entry['name']
    where = entry['written']
    fields = entry['fields']
    steps, args = field_steps(fields, entry['tuple'], where)
    test = shape_test(entry['rust-name'], fields, entry['tuple'])
    body = ['b*', [['irr', ['irr-' + name]],
                   [['unless', test], not_a(where)]] + steps,
            ['mv', 'nil', ['make-' + name] + args]]
    return tree_function(name + '-from-export-tree', name + 'p', body)


def sum_function(entry):
    name = entry['name']
    rust = entry['rust-name']
    clauses = []
    for v, shape, fields in entry['variants']:
        where = '%s::%s' % (rust, v)
        maker = 'make-%s-%s' % (name, kebab(v))
        if shape == 'unit':
            body = ['if', ['rv-tuple-shape-p', 'x', lit(v), '0'],
                    ['mv', 'nil', [maker]], not_a(where)]
        else:
            steps, args = field_steps(fields, shape == 'tuple', where)
            test = shape_test(v, fields, shape == 'tuple')
            body = ['b*', [[['unless', test], not_a(where)]] + steps,
                    ['mv', 'nil', [maker] + args]]
        clauses.append([['equal', 'name', lit(v)], body])
    omitted = [v for v, _ in entry['omitted']]
    if omitted:
        clauses.append([['member-equal', 'name',
                         Quote([lit(v) for v in omitted])],
                        ['mv', ['list', ':left-out-variant', lit(rust),
                                'name'], 'irr']])
    clauses.append(['t', not_a(rust)])
    body = ['b*', [['irr', ['irr-' + name]],
                   ['name', ['rv-tree-name', 'x']]],
            ['cond'] + clauses]
    return tree_function(name + '-from-export-tree', name + 'p', body)


def list_functions(entry):
    """For a list: a function from the elements of (:l ...), which counts
    them for the errors, and a function from the tree."""
    name = entry['name']
    trees = name + '-from-export-trees'
    elements = {
        'name': trees,
        'formals': [['xs', 'rustc-export-tree-listp'], ['i', 'natp']],
        'returns': ['mv', 'erp', ['value', name + 'p']],
        'body': ['b*', [[['when', ['endp', 'xs']], ['mv', 'nil', 'nil']],
                        [['mv', 'erp', 'elem'],
                         [conv_fn(entry['of']), ['car', 'xs']]],
                        [['when', 'erp'],
                         ['mv', ['cons', ['lnfix', 'i'], 'erp'], 'nil']],
                        [['mv', 'erp', 'elems'],
                         [trees, ['cdr', 'xs'], ['1+', ['lnfix', 'i']]]],
                        [['when', 'erp'], ['mv', 'erp', 'nil']]],
                 ['mv', 'nil', ['cons', 'elem', 'elems']]],
        'measure': '(rustc-export-tree-list-count xs)', 'recursive': True}
    body = ['if', ['rustc-export-tree-case', 'x', ':seq'],
            [trees, ['rustc-export-tree-seq->elements', 'x'], '0'],
            ['mv', ['list', ':not-a', lit('list'), ['rv-tree-summary', 'x']],
             'nil']]
    return [elements,
            tree_function(name + '-from-export-tree', name + 'p', body)]


def option_function(entry):
    name = entry['name']
    body = ['b*', [['irr', [name + '-none']],
                   [['when', ['rv-tuple-shape-p', 'x', lit('None'), '0']],
                    ['mv', 'nil', 'irr']],
                   [['unless', ['rv-tuple-shape-p', 'x', lit('Some'), '1']],
                    not_a('Option')],
                   [['mv', 'erp', 'value'],
                    [conv_fn(entry['of']), ['rv-arg', '0', 'x']]],
                   [['when', 'erp'],
                    ['mv', ['cons', lit('Some'), 'erp'], 'irr']]],
            ['mv', 'nil', [name + '-some', 'value']]]
    return tree_function(name + '-from-export-tree', name + 'p', body)


def tuple_function(t, types):
    """For a tuple of which one part is kept: the value of that part."""
    checks, kept = t[1], t[2]
    kept_name = type_name(kept)[0]
    shown = types[kept_name]['written'] if kept[0] == 'adt' else kept_name
    where = '(%s)' % ', '.join(shown if c is None else CHECK_TYPES[c]
                               for c in checks)
    steps = []
    for i, c in enumerate(checks):
        at = lit('%s.%d' % (where, i))
        part = ['rv-arg', str(i), 'x']
        if c is None:
            steps.append([['mv', 'erp', 'value'], [conv_fn(kept), part]])
            steps.append([['when', 'erp'],
                          ['mv', ['cons', at, 'erp'], 'irr']])
        else:
            steps.append([['unless', ['rv-left-out-p', part, ':' + c]],
                          ['mv', ['list', at, ':left-out-field-differs',
                                  ':' + c, ['rv-tree-summary', part]],
                           'irr']])
    test = ['rv-tuple-shape-p', 'x', lit(''), str(len(checks))]
    body = ['b*', [['irr', irr_of(kept)],
                   [['unless', test], not_a(where)]] + steps,
            ['mv', 'nil', 'value']]
    return tree_function(conv_fn(t), pred_of(kept), body)


def irr_function(entry, variant):
    """The irrelevant value of a product, or of a sum by the variant."""
    name = entry['name']
    if entry['kind'] == 'prod':
        fields = entry['fields']
        tuple_shape = entry['tuple']
        maker = 'make-' + name
    else:
        v, shape, fields = next(x for x in entry['variants']
                                if x[0] == variant)
        tuple_shape = shape == 'tuple'
        maker = 'make-%s-%s' % (name, kebab(v))
    args = []
    for rust, t, _ in fields:
        if t is not None:
            args += [':' + (rust if tuple_shape else kebab(rust)), irr_of(t)]
    return {'name': 'irr-' + name, 'formals': [],
            'returns': ['value', name + 'p'], 'body': [maker] + args,
            'measure': None, 'recursive': False}


def define_lines(fn, indent, measure):
    pad = ' ' * indent
    head = '%s(define %s %s' % (pad, fn['name'], flat(fn['formals']))
    if len(head) <= WIDTH:
        lines = [head]
    else:
        lines = ['%s(define %s' % (pad, fn['name']),
                 '%s  %s' % (pad, flat(fn['formals']))]
    lines.append('%s  :returns %s' % (pad, flat(fn['returns'])))
    lines.append('%s  :parents nil' % pad)
    body = pp(fn['body'], indent + 2, 0 if measure else 1)
    lines += [pad + '  ' + body[0]] + body[1:]
    if measure:
        lines.append('%s  :measure %s' % (pad, fn['measure']))
    lines[-1] += ')'
    return lines


def type_functions(entry, types, tuples):
    """The functions of the conversion for a fixtype, after those for the
    tuples that are its parts."""
    if entry['kind'] == 'prod':
        parts = [t for _, t, _ in entry['fields'] if t]
    elif entry['kind'] == 'sum':
        parts = [t for _, _, fs in entry['variants'] for _, t, _ in fs if t]
    else:
        parts = [entry['of']]
    fns = []
    for t in parts:
        if t[0] == 'tuple1':
            name = conv_fn(t)
            if name in tuples:
                if tuples[name] != t:
                    raise ValueError('two tuples for ' + name)
                continue
            tuples[name] = t
            fns.append(tuple_function(t, types))
    if entry['kind'] == 'prod':
        fns.append(prod_function(entry))
    elif entry['kind'] == 'sum':
        fns.append(sum_function(entry))
    elif entry['kind'] == 'list':
        fns += list_functions(entry)
    else:
        fns.append(option_function(entry))
    return fns


CONV_HEADER = r'''; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc @V@
; by the script gen_rustc_ast.py in this directory: it is not edited by hand.

(in-package "RUST$")

(include-book "rustc-tree")
(include-book "../../@P@abstract-syntax-operations")

(local (include-book "kestrel/utilities/ordinals" :dir :system))

; The tree that rustc-ast-driver writes of a source file
; (rustc-export-tree, in rustc-tree.lisp), turned into a value
; of the fixtypes that mirror the syntax tree of the parser of rustc @V@
; (@P@abstract-syntax-trees.lisp).
; For each fixtype there is a function from a tree to a value of it,
; such as @P@expr-from-export-tree for @P@expr.
; It returns nil and the value, or an error and an irrelevant value
; (a witness of @P@abstract-syntax-operations.lisp).
; An error is the places on the way to what is wrong, from the outside in
; (a field, as "Expr.kind", or a position in a list),
; then a keyword that says what is wrong:
; :not-a, with what the tree should be and what it is;
; :left-out-field-differs, for a field that the fixtypes leave out
; and that does not have the value that it always has
; (see *@P@dropped-fields*);
; or :left-out-variant, for a variant that the fixtypes leave out
; (see *@P@omitted-variants*).
; What does not depend on the version is in rustc-tree.lisp:
; the functions on the parts of a tree, and those of the leaves
; but for spans and identifiers, which are below.
;
; Want to have: a generator in kestrel/fty, the inverse of fty::defmake-self,
; that would define such functions from the fixtypes alone,
; for constructor forms such as (make-@P@expr :kind ... :span ...),
; with the theorem that fty::defmake-self inverts them
; (see the documentation of gen_rustc_ast.py).
;
; The functions are not in the manual (:parents nil):
; they are tools for testing, not part of the library.

(acl2::controlled-configuration :hooks nil)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The facts about the parts of a tree (see rustc-tree.lisp)
; on which the functions below rely:
; what a tree that has a shape is, and that a part of a tree is smaller.

(local
 (defthm rv-struct-shape-p-forward
   (implies (rv-struct-shape-p x name field-names)
            (equal (rustc-export-tree-kind x) :struct))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable rv-struct-shape-p)))))

(local
 (defthm rv-tuple-shape-p-forward
   (implies (rv-tuple-shape-p x name n)
            (equal (rustc-export-tree-kind x) :tuple))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable rv-tuple-shape-p)))))

(local
 (defthm rv-nth-field-value-count
   (<= (rustc-export-tree-count (rv-nth-field-value n fields))
       (rustc-export-field-list-count fields))
   :rule-classes :linear
   :hints (("Goal"
            :induct (rv-nth-field-value n fields)
            :in-theory (enable rv-nth-field-value)))))

(local
 (defthm rv-nth-tree-count
   (<= (rustc-export-tree-count (rv-nth-tree n trees))
       (rustc-export-tree-list-count trees))
   :rule-classes :linear
   :hints (("Goal"
            :induct (rv-nth-tree n trees)
            :in-theory (enable rv-nth-tree)))))

(local
 (defthm rv-field-count
   (implies (equal (rustc-export-tree-kind x) :struct)
            (< (rustc-export-tree-count (rv-field n x))
               (rustc-export-tree-count x)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable rv-field)))))

(local
 (defthm rv-arg-count
   (implies (equal (rustc-export-tree-kind x) :tuple)
            (< (rustc-export-tree-count (rv-arg n x))
               (rustc-export-tree-count x)))
   :rule-classes :linear
   :hints (("Goal" :in-theory (enable rv-arg)))))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; The leaves whose fixtypes are those of this version: spans and
; identifiers.  A span of the driver's tree is a value of rustc-span
; (see rustc-tree.lisp), which has the same form in every version.

(define @P@span-of-export-span ((span rustc-spanp))
  :returns (value @P@spanp)
  :parents nil
  (rustc-span-case span
    :none (@P@span-none)
    :offsets (make-@P@span-offsets :lo span.lo :hi span.hi)))

(define @P@span-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value @P@spanp))
  :parents nil
  (if (rustc-export-tree-case x :span)
      (mv nil (@P@span-of-export-span (rustc-export-tree-span->span x)))
    (mv (list :not-a "Span" (rv-tree-summary x)) (@P@span-none))))

(define @P@ident-from-export-tree ((x rustc-export-treep))
  :returns (mv erp (value @P@identp))
  :parents nil
  (if (rustc-export-tree-case x :ident)
      (mv nil (make-@P@ident
               :name (rustc-export-tree-ident->name x)
               :span (@P@span-of-export-span
                      (rustc-export-tree-ident->span x))))
    (mv (list :not-a "Ident" (rv-tree-summary x))
        (make-@P@ident :name nil :span (@P@span-none)))))
'''


CONV_FOOTER = r'''
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; Checks on small trees, written as rustc-ast-driver writes them:
; the error of the conversion, or nil
; (see rv-conversion-error in rustc-tree.lisp).

; The path segment f of x.f(1).
(assert-event
 (null (rv-conversion-error
        @P@path-segment-from-export-tree
        (:s "PathSegment"
         ("ident" (:ident "f" (:span 11 12)))
         ("id" (:node-id 4294967040))
         ("args" (:t "None"))))))

; A node id other than the one that the parser gives every node.
(assert-event
 (equal (rv-conversion-error
         @P@path-segment-from-export-tree
         (:s "PathSegment"
          ("ident" (:ident "f" (:span 11 12)))
          ("id" (:node-id 5))
          ("args" (:t "None"))))
        (list "PathSegment.id" :left-out-field-differs
              :node-id (rustc-export-tree-node-id 5))))

; The fields in another order.
(assert-event
 (equal (rv-conversion-error
         @P@path-segment-from-export-tree
         (:s "PathSegment"
          ("id" (:node-id 4294967040))
          ("ident" (:ident "f" (:span 11 12)))
          ("args" (:t "None"))))
        '(:not-a "PathSegment"
                 (:struct "PathSegment" ("id" "ident" "args")))))

; A variant that rustc does not have, and one that the fixtypes leave out.
(assert-event
 (equal (rv-conversion-error @P@expr-kind-from-export-tree (:t "Foo"))
        '(:not-a "ExprKind" (:tuple "Foo" 0))))

(assert-event
 (equal (rv-conversion-error
         @P@expr-kind-from-export-tree
         (:t "TryBlock" (:int 0)))
        '(:left-out-variant "ExprKind" "TryBlock")))

; An option without its value, and a variant without arguments.
(assert-event
 (equal (rv-conversion-error
         @P@generic-args-option-from-export-tree
         (:t "Some"))
        '(:not-a "Option" (:tuple "Some" 0))))

(assert-event
 (null (rv-conversion-error @P@spacing-from-export-tree (:t "Alone"))))
@USE_TEST@'''


def emit_conversion(types, out):
    """The book of the conversion; return the number of its functions."""
    out.write(instantiate(CONV_HEADER))
    tuples = {}
    n_functions = 0
    for comp in components(types):
        members = set(comp)
        comp = [n for n in types if n in members]    # in order of definition
        recursive = len(comp) > 1 or comp[0] in types[comp[0]]['deps']
        fns = []
        for n in comp:
            fns += type_functions(types[n], types, tuples)
        n_functions += len(fns)
        out.write('\n' + SEPARATOR + '\n')
        if recursive:
            clique = next(CLIQUE_NAMES[n] for n in comp if n in CLIQUE_NAMES)
            out.write('\n(defines %s-from-export-trees\n' % clique)
            for f in fns:
                out.write('\n' + '\n'.join(define_lines(f, 2, True)) + '\n')
            out.write('\n  :verify-guards :after-returns)\n')
        else:
            for f in fns:
                out.write('\n' + '\n'.join(define_lines(f, 0, f['recursive']))
                          + '\n')
    out.write(instantiate(CONV_FOOTER))
    return n_functions


###############################################################################
#
# Writing the book of the operations on the fixtypes: a witness of each
# product and sum (defirrelevant), and the erasure of spans
# (fty::deffold-map), modulo which a tree of ours, mapped to rustc's
# shape, is compared with rustc's tree.  The witnesses of the products
# and sums of a clique are written in an order in which each uses only
# those before it (see ranks).

OPS_HEADER = r'''; Rust Library
;
; Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
;
; License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
;
; Author: Eric McCarthy (bendyarm on GitHub)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

; This file is generated from the sources of rustc @V@
; by the script tests/harness/gen_rustc_ast.py: it is not edited by hand.

(in-package "RUST$")

(include-book "@P@abstract-syntax-trees")

(include-book "kestrel/fty/deffold-map" :dir :system)
(include-book "kestrel/fty/deffold-reduce" :dir :system)
(include-book "std/util/defirrelevant" :dir :system)

(acl2::controlled-configuration)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ @P@abstract-syntax-operations
  :parents (syntax-for-tools)
  :short "Operations on the fixtypes that mirror
          the syntax tree of rustc @V@."
  :long
  (xdoc::topstring
   (xdoc::p
    "We define a witness of each fixtype of the
     @(see @P@abstract-syntax-trees) that is a product or a sum;
     the erasure of node information,
     modulo which a tree of ours, mapped to rustc's shape,
     is compared with the tree that rustc makes of the same text;
     and the spans of a tree in order,
     with which the spans of the two trees are compared."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defxdoc+ @P@abstract-syntax-witnesses
  :parents (@P@abstract-syntax-operations)
  :short "Witnesses of the fixtypes that mirror rustc's syntax tree."
  :long
  (xdoc::topstring
   (xdoc::p
    "There is one for each fixtype that is a product or a sum.
     The witness of a list fixtype is @('nil'),
     and that of an option fixtype is its @(':none').
     See @(see rust::irr-edition) for the purpose of these witnesses."))
  :order-subtopics t
  :default-parent t)

;;;;;;;;;;;;;;;;;;;;

(defirrelevant irr-@P@span
  :short "A witness of @(tsee @P@span)."
  :type @P@spanp
  :body (@P@span-none))

(defirrelevant irr-@P@ident
  :short "A witness of @(tsee @P@ident)."
  :type @P@identp
  :body (make-@P@ident :name nil :span (@P@span-none)))
'''

OPS_ERASURE = r'''
  :override ((@P@span (@P@span-none))
             (@P@lazy-attr-token-stream-option
              (@P@lazy-attr-token-stream-option-none))
             (@P@attribute
              (change-@P@attribute
               @P@attribute
               :kind (@P@attr-kind-erase-info
                      (@P@attribute->kind @P@attribute))
               :id 0
               :span (@P@span-none))))
  :name @P@abstract-syntax-erasure
  :parents (@P@abstract-syntax-operations)
  :short "Erasure of node information."
  :long
  (xdoc::topstring
   (xdoc::p
    "These functions replace every span by @(':none'),
     the tokens that a node keeps by @(':none'),
     and the id of every attribute by 0,
     leaving the rest unchanged.
     Two values of these fixtypes are equal modulo node information
     when their erasures are equal.")
   (xdoc::p
    "The spans say where the nodes come from,
     as the node information of our abstract syntax does.
     The tokens that a node keeps (its field @('tokens'))
     are the tokens of its text, each with its span and its spacing,
     which rustc's parser keeps for expansion:
     for every attribute that is not a doc comment,
     and for the nodes that such an attribute is on
     when expansion needs their tokens.
     Like the spans, they say how the node is written:
     the spacing of the last one depends on the text after the node.
     The tokens of the argument of a macro or of an attribute,
     which are the argument itself, are not erased.
     The id of an attribute numbers it in the order in which
     rustc's parser makes the attributes of a file,
     so it depends on what comes before the attribute.
     A tree of ours, mapped to rustc's shape,
     is compared with the tree that rustc makes of the same text
     modulo all three.")
   (xdoc::p
    "There is a function @('<type>-erase-info') for each fixtype;
     the function for @(tsee @P@span) returns @(':none'),
     and so does the function for
     @(tsee @P@lazy-attr-token-stream-option).")))
'''

OPS_SPANS = r'''
(fty::deflist @P@span-list
  :short "Fixtype of lists of spans of rustc's syntax tree."
  :elt-type @P@span
  :true-listp t
  :elementp-of-nil nil
  :pred @P@span-listp)

;;;;;;;;;;;;;;;;;;;;

(fty::deffold-reduce collect-spans
  :types %s
  :result @P@span-listp
  :default nil
  :combine append
  :override ((@P@span (list (@P@span-fix @P@span)))
             (@P@lazy-attr-token-stream nil))
  :name @P@abstract-syntax-span-collection
  :parents (@P@abstract-syntax-operations)
  :short "The spans of a value, in order."
  :long
  (xdoc::topstring
   (xdoc::p
    "These functions list the spans of a value,
     in the order of its fields and of its lists,
     but for the spans in the tokens that a node keeps
     (its field @('tokens')), which are left out,
     as the erasure of node information erases them
     (see @(see @P@abstract-syntax-erasure)).
     Two values that are equal modulo node information
     have spans in the same places,
     so their lists of spans can be compared one by one.")))
'''


def witness_lines(entry, variant):
    """The witness of a product, or of a sum by the variant."""
    fn = irr_function(entry, variant)
    name = entry['name']
    body = pp(fn['body'], 8, 1)
    lines = ['(defirrelevant %s' % fn['name'],
             '  :short "A witness of @(tsee %s)."' % name,
             '  :type %sp' % name,
             '  :body ' + body[0]] + body[1:]
    lines[-1] += ')'
    return lines


def emit_operations(types, out):
    """The book of the operations; return the number of witnesses."""
    out.write(instantiate(OPS_HEADER))
    leaves = [PREFIX + 'span', PREFIX + 'ident']
    folded = list(leaves)
    # The fixtypes that hold spans, in their fields or in their parts:
    # the folds over spans cover only these, and leave the others as they are.
    def part_types(e):
        """The names of the types of the parts of an entry, leaves too."""
        if e['kind'] == 'prod':
            ts = [t for _, t, _ in e['fields'] if t]
        elif e['kind'] == 'sum':
            ts = [t for _, _, fs in e['variants'] for _, t, _ in fs if t]
        else:
            ts = [e['of']]
        return {type_name(t)[0] for t in ts}
    spanful = set(leaves)
    changed = True
    while changed:
        changed = False
        for n in types:
            if n not in spanful and spanful & part_types(types[n]):
                spanful.add(n)
                changed = True
    folded_spanful = list(leaves)
    n_witnesses = 2
    for comp in components(types):
        members = set(comp)
        comp = [n for n in types if n in members]    # in order of definition
        recursive = len(comp) > 1 or comp[0] in types[comp[0]]['deps']
        if recursive:
            rank, _, chosen = ranks(comp, types)
            folded.append(next(CLIQUE_NAMES[n] for n in comp
                               if n in CLIQUE_NAMES))
        else:
            rank, chosen = {comp[0]: 0}, {}
            folded.append(comp[0])
        if members & spanful:
            folded_spanful.append(folded[-1])
        witnesses = []
        for n in sorted(comp, key=lambda n: rank[n]):
            e = types[n]
            if e['kind'] == 'prod':
                witnesses.append(witness_lines(e, None))
            elif e['kind'] == 'sum':
                witnesses.append(witness_lines(
                    e, chosen.get(n, e['variants'][0][0])))
        if witnesses:
            out.write('\n;;;;;;;;;;;;;;;;;;;;\n')
            for w in witnesses:
                out.write('\n' + '\n'.join(w) + '\n')
        n_witnesses += len(witnesses)
    out.write('\n' + SEPARATOR + '\n\n')
    out.write('(fty::deffold-map erase-info\n')
    out.write('  :types (' + ('\n' + ' ' * 10).join(folded) + ')')
    out.write(instantiate(OPS_ERASURE))
    out.write('\n' + SEPARATOR + '\n\n')
    out.write('; The fixtypes, and the cliques of fixtypes, that hold spans,\n'
              '; in their fields or in their parts:\n'
              '; the folds over the spans of a tree cover these.\n\n')
    out.write('(defconst *%sabstract-syntax-span-types*\n' % PREFIX)
    out.write("  '(" + ('\n' + ' ' * 4).join(folded_spanful) + '))\n')
    out.write('\n' + SEPARATOR + '\n')
    out.write(instantiate(OPS_SPANS)
              % ('(' + ('\n' + ' ' * 10).join(folded_spanful) + ')'))
    return n_witnesses


###############################################################################
#
# Checking the fixtypes against the declarations of rustc-ast-driver.
#
# The driver declares each type that it writes with its fields, or its
# variants and their arguments (st!, tu!, and en! in its main.rs), and
# the Rust compiler checks each declaration against the definition of
# the type.  So this reading of rustc's sources is checked against the
# compiler's: for every struct and enum of the mirror, the fields (kept
# and left out) and the variants (kept and left out), with the numbers
# of their arguments, must be those of the driver's declaration, in order.

DRIVER_MODULES = {'ast': 'ast_types', 'ir': 'ast_types',
                  'token': 'token_types', 'tokenstream': 'tokenstream_types'}
# Written by hand in the driver, without a declaration.
DRIVER_BY_HAND = {'Spanned', 'LazyAttrTokenStream', 'TokenStream'}


def driver_declarations(text):
    decls = {}
    for m in re.finditer(r'^\s*(st|tu|en)!\((\w+)(?:<\w+>)?\s*([({])', text,
                         re.M):
        kind, name = m.group(1), m.group(2)
        i = m.end() - 1
        body = text[i + 1:matching(text, i)]
        start = text.rfind('\nmod ', 0, m.start())
        module = re.match(r'\nmod (\w+)', text[start:]).group(1)
        if kind == 'en':
            variants = []
            for part in split_top(body):
                v = re.match(r'\w+', part).group(0)
                tail = part[len(v):].strip()
                variants.append((v, split_top(tail[1:-1]) if tail else []))
            decls[(module, name)] = variants
        else:
            decls[(module, name)] = split_top(body)
    return decls


def check_driver(mirror, path):
    decls = driver_declarations(open(path).read())
    problems = 0
    checked = 0
    for entry in mirror.types.values():
        module, name, _ = entry['rust']
        if name in DRIVER_BY_HAND:
            continue
        d = decls.get((DRIVER_MODULES[module], name))
        checked += 1
        if d is None:
            problems += 1
            print('%s: not declared in the driver' % name)
        elif entry['kind'] == 'prod':
            mine = [f for f, _, _ in entry['fields']]
            if mine != d:
                problems += 1
                print('%s: fields %s, in the driver %s' % (name, mine, d))
        else:
            mine = {v: [f for f, _, _ in fs] for v, _, fs in entry['variants']}
            omitted = [v for v, _ in entry['omitted']]
            if [v for v, _ in d if v not in omitted] != list(mine) \
               or sorted(list(mine) + omitted) != sorted(v for v, _ in d):
                problems += 1
                print('%s: variants %s, left out %s, in the driver %s'
                      % (name, list(mine), omitted, [v for v, _ in d]))
            for v, fs in d:
                if v in mine and mine[v] != fs:
                    problems += 1
                    print('%s::%s: arguments %s, in the driver %s'
                          % (name, v, mine[v], fs))
    print("%d structs and enums compared with the driver's declarations: "
          '%d problems' % (checked, problems))
    return problems


def generate(sources, out, schema_path=None, driver_path=None,
             conversion=False, operations=False):
    mirror = Mirror(sources)
    mirror.resolve(('path', ROOT[1], []), ROOT[0], {})
    for key in mirror.omitted:
        if key not in mirror.used_omissions:
            sys.exit('an omitted variant that rustc does not have: %s::%s'
                     % key)
    for key in DROPPED_FIELDS[VERSION]:
        if key not in mirror.used_drops:
            sys.exit('a dropped field that rustc does not have: %s.%s' % key)
    if driver_path:
        sys.exit(1 if check_driver(mirror, driver_path) else 0)
    types = collect(mirror)
    unique([n + 'p' for n in types] + list(types), 'the fixtypes')
    # The header says how a tuple with a part left out is mirrored, if
    # the version has one (TEXTS).

    def has_tuple(t):
        if t[0] == 'tuple1':
            return True
        return t[0] in ('list', 'option') and has_tuple(t[1])

    tuples = [t for e in mirror.types.values()
              for fs in ([e['fields']] if e['kind'] == 'prod'
                         else [f for _, _, f in e['variants']])
              for _, t, _ in fs if t and has_tuple(t)]
    if bool(tuples) != bool(TEXTS[VERSION]['TUPLES']):
        sys.exit('the text about tuples (TEXTS) does not fit the tuples '
                 'of rustc %s: %d' % (VERSION, len(tuples)))
    if conversion:
        n = emit_conversion(types, out)
        sys.stderr.write('%d functions of the conversion\n' % n)
        return
    if operations:
        n = emit_operations(types, out)
        sys.stderr.write('%d witnesses\n' % n)
        return
    out.write(instantiate(HEADER))
    n_cliques = 0
    for comp in components(types):
        members = set(comp)
        comp = [n for n in types if n in members]    # in order of definition
        recursive = len(comp) > 1 or comp[0] in types[comp[0]]['deps']
        out.write('\n' + SEPARATOR + '\n\n')
        if not recursive:
            out.write('\n'.join(emit_type(types[comp[0]], 0, None)) + '\n')
            continue
        n_cliques += 1
        rank, base, _ = ranks(comp, types)
        for name, v in base.items():
            types[name]['base'] = v
        clique = next(CLIQUE_NAMES[n] for n in comp if n in CLIQUE_NAMES)
        out.write('(fty::deftypes %s\n' % clique)
        blocks = ['\n'.join(emit_type(types[n], 2, rank[n])) for n in comp]
        out.write('\n\n'.join(blocks) + ')\n')
    n_dropped = emit_tables(types, out)
    adts = [e for e in types.values() if e['kind'] in ('prod', 'sum')]
    sys.stderr.write(
        '%d fixtypes: %d products, %d sums with %d variants, %d lists, '
        '%d options; %d cliques; left out: %d variants, %d fields\n'
        % (len(types), sum(e['kind'] == 'prod' for e in adts),
           sum(e['kind'] == 'sum' for e in adts),
           sum(len(e['variants']) for e in adts if e['kind'] == 'sum'),
           sum(e['kind'] == 'list' for e in types.values()),
           sum(e['kind'] == 'option' for e in types.values()), n_cliques,
           sum(len(e['omitted']) for e in adts), n_dropped))
    if schema_path:
        with open(schema_path, 'w') as f:
            json.dump({n: {k: v for k, v in e.items() if k != 'deps'}
                       for n, e in types.items()}, f, indent=1)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('compiler', help="the directory `compiler` of rustc's "
                    'sources')
    ap.add_argument('--rustc', required=True, choices=sorted(PREFIXES),
                    help='the version of rustc whose sources these are')
    ap.add_argument('--schema', help='also write the fixtypes as JSON')
    ap.add_argument('--check-driver', metavar='DECLARATIONS',
                    help="instead of writing the book, compare the fixtypes "
                    "with the declarations of rustc-ast-driver for the "
                    "version (src/ast_1_87_0.rs or src/ast_1_100_0.rs)")
    ap.add_argument('--conversion', action='store_true',
                    help='instead of the book of the fixtypes, write the '
                    'book of the conversion from the trees of '
                    'rustc-ast-driver (rustc-tree-to-ast.lisp)')
    ap.add_argument('--operations', action='store_true',
                    help='instead of the book of the fixtypes, write the '
                    'book of the operations on them, the witnesses and the '
                    'erasure (rustc-abstract-syntax-operations.lisp)')
    a = ap.parse_args()
    configure(a.rustc)
    generate(a.compiler, sys.stdout, a.schema, a.check_driver, a.conversion,
             a.operations)


if __name__ == '__main__':
    main()
