#!/usr/bin/env python3
# Rust Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

"""Generate the inputs of the parser differential tests.

usage: gen_parse_tests.py OUTDIR [FILES]

Writes OUTDIR/<category>.json, each a list of {"id": "<category>:<i>",
"place": str, "text": str}.  The place says what the input is parsed
as, and where run_rustc_parse.py puts it:

  type                a type: the type of a type alias
  type-no-bounds      a type where bounds are not allowed:
                      the type after `*const` in a type alias
  generic-params      generic parameters, from `<`: those of a function
  where-clause        a where clause, from `where`: that of a function
  pattern             a pattern: the pattern of a match arm
  pattern-no-top-alt  a pattern without alternatives at the top:
                      the pattern of a let statement
  expression          an expression: the expression of a const item
  statements          the statements of a block: the body of a function
  items               inner attributes and items: those of a module
  trait-items         associated items: those of a trait
  impl-items          associated items: those of an implementation
  extern-items        external items: those of an extern block

Most categories enumerate all the sequences up to some length over a
small alphabet of tokens, or of pieces of a few tokens, chosen to
exercise one area of the syntactic grammar, with a space between two
pieces.  The others combine hand-picked pieces.  Sequences whose
delimiters do not match are left out (the tests of the lexer cover
those), and so are those that the probe would read as more than the
construct of their place: a `;` outside delimiters, which would end
the probe's item; in a type, `where`, which a type alias may have after
its type; in a match arm, `=>` or `if` outside delimiters, and `#` at
the start, which starts an attribute of the arm; and in a let
statement, `=`, `:`, or `else` outside delimiters.  In the statements
of a block and in the places of items, the input is in braces, and a
`;` outside delimiters stays.  The categories of expressions,
statements, and items also take the strings of the unit tests of
tests/parser.lisp in those places.  The categories of
types whose pieces can make a type with bounds, or a type followed by
`+`, come in two: <name> in the place type, and <name>-nb in the place
type-no-bounds; those of patterns come in two too: <name> in the place
pattern, and <name>-nta in the place pattern-no-top-alt.

The categories lt-* have lifetimes and labels with the names of
keywords, in the places where the grammar has a lifetime or a label;
the categories lt-nfc-* have lifetimes and labels whose spellings are
not in Unicode Normalization Form C, and pairs of spellings with the
same NFC form, whose names rustc 1.100.0 normalizes and rustc 1.87.0
does not; and the categories id-nfc-* have identifiers written the
same ways, whose names both versions normalize.

With FILES, the file that gen_files.py writes, the category files has
each of its whole files, in the place items: a source file is inner
attributes and items, as the contents of a module are.

The ids index the cached rustc results, so changing a category
invalidates its results: prefer adding a new category.
"""
import itertools, json, os, re, sys


def seqs(alphabet, lo, hi):
    for n in range(lo, hi + 1):
        for t in itertools.product(alphabet, repeat=n):
            yield ' '.join(t)


OPEN, CLOSE = '([{', ')]}'

# The tokens of a text, roughly: enough to find the tokens outside
# delimiters that would make a probe read more than its construct.
TOKEN = re.compile(r"\.\.\.|\.\.=|\.\.|::|=>|==|!=|<=|>=|->|<<=|>>=|&&|\|\||<<|>>"
                   r"|'(?:[^'\\]|\\.)'|'\w+|\"(?:[^\"\\]|\\.)*\"|\w+|[^\s\w]")


def outer_tokens(text):
    """The tokens of text outside delimiters."""
    depth, out = 0, []
    for tok in TOKEN.findall(text):
        if tok in OPEN:
            depth += 1
        elif tok in CLOSE:
            depth -= 1
        elif depth == 0:
            out.append(tok)
    return out


# The places where the input is in braces, so that a `;` outside
# delimiters stays in it.
BRACED = {'statements', 'items', 'trait-items', 'impl-items', 'extern-items'}


def keep(place, text):
    """Whether the delimiters of text match, with no `;` outside them
    but in the places in braces, and whether the probe of the place
    reads text as its construct alone (see the docstring of the
    module)."""
    if place.startswith('type') and 'where' in text.split():
        return False
    if place == 'pattern':
        outer = outer_tokens(text)
        if text.lstrip().startswith('#') or '=>' in outer or 'if' in outer:
            return False
    if place == 'pattern-no-top-alt':
        if set(outer_tokens(text)) & {'=', ':', 'else'}:
            return False
    stack, in_string = [], False
    for ch in text:
        if in_string:
            in_string = ch != '"'
        elif ch == '"':
            in_string = True
        elif ch in OPEN:
            stack.append(CLOSE[OPEN.index(ch)])
        elif ch in CLOSE:
            if not stack or stack.pop() != ch:
                return False
        elif ch == ';' and not stack and place not in BRACED:
            return False
    return not stack


cats = {}


def category(name, place, texts):
    cats[name] = (place, list(texts))


def types(name, texts):
    """A category of types in the place type."""
    category(name, 'type', texts)


def types2(name, texts):
    """A category of types in the places type and type-no-bounds."""
    texts = list(texts)
    category(name, 'type', texts)
    category(name + '-nb', 'type-no-bounds', texts)


def params(name, texts):
    """A category of generic parameters, after `<`."""
    category(name, 'generic-params', ['<' + (' ' + t if t else '') for t in texts])


def wheres(name, texts):
    """A category of where clauses, after `where`."""
    category(name, 'where-clause', ['where' + (' ' + t if t else '') for t in texts])


def pats2(name, texts):
    """A category of patterns in the places pattern and pattern-no-top-alt."""
    texts = list(texts)
    category(name, 'pattern', texts)
    category(name + '-nta', 'pattern-no-top-alt', texts)


# Paths, and generic arguments closed by `>` and by `>>`.
types('path5', seqs(['a', '::', '<', '>', '>>', ','], 1, 5))

# Generic arguments of each kind: lifetimes, types, constants
# (literals, negated literals, blocks), bindings, and bounds.
types('arg4', seqs(['a<', '>', "'a", 'a', '1', '-', '{1}', ',', '=', ':'], 1, 4))

# Associated item constraints, whose name is a type path segment
# in rustc's parser (S16).
types2('assoc4', seqs(['a<A', '=', ':', '>', '+', 'u8', ',', '::<', '()'], 1, 4))

# Qualified paths.
types('qpath5', seqs(['<a', 'as', 'a>', '>', '::a', '::'], 1, 5))

# The arguments of function traits, in paths.
types2('fn-trait5', seqs(['a', '(', ')', '->', ',', '::'], 1, 5))

# Reference types, and what follows them.
types2('ref5', seqs(['&', '&&', "'a", 'mut', 'a', '+'], 1, 5))

# Raw pointer types.
types2('ptr5', seqs(['*', 'const', 'mut', 'a', '+', '&'], 1, 5))

# Trait objects and impl trait types, with and without `dyn`.
types2('bounds5', seqs(['dyn', 'impl', 'a', '+', "'a", '?'], 1, 5))

# Bounds and types in parentheses.
types2('paren5', seqs(['dyn', 'a', '+', '(', ')', '?'], 1, 5))

# Higher-ranked types and bounds.
types2('for4', seqs(['for', '<', '>', "'a", 'a', 'dyn', '+', 'fn()'], 1, 4))

# Use bounds.
types2('use4', seqs(['use', '<', '>', "'a", 'a', 'impl', '+', '(', ')'], 1, 4))

# Bare function types.
types2('fn5', seqs(['fn', '(', ')', '->', 'a', ','], 1, 5))

# The parameters of bare function types, with names, patterns,
# self parameters, and `...` (S16).
types('fn-param4', seqs(['fn(', ')', 'a', ':', '_', '...', ',', 'mut', '&', 'self'], 1, 4))

# The qualifiers of bare function types.
types('fn-qual4', seqs(['unsafe', 'extern', '"C"', 'fn()', "for<'a>", 'const', 'async',
                        'safe'], 1, 4))

# Tuple, parenthesized, array, and slice types.
types('tuple5', seqs(['(', ')', '[', ']', ';', 'a', ','], 1, 5))

# The lengths of array types.
types('array4', seqs(['[a;', ']', '1', '-', '{1}', 'a', '!', '()', '::'], 1, 4))

# The never type, the inferred type, and the keywords of paths.
types('atom4', seqs(['!', '_', 'Self', 'self', 'crate', 'super', '::', 'a'], 1, 4))

# typeof, and $crate, which is not a path segment in source text.
types('typeof3', seqs(['typeof', '(1)', '(', ')', '1', 'a', '$crate', '::'], 1, 3))

# Macro invocations.
types('mac4', seqs(['a', '!', '()', '[]', '{}', '::', '!()'], 1, 4))

# Types made from a few atoms and bounds with the type constructors,
# to two levels, as in the generated types of tests/parser.lisp:
# the constructors whose last part is a type where `+` is not allowed
# (the output of a function trait, the type after `&` and after `*`,
# the return type of a bare function type), also as the first bound
# of a trait object with a bound after it, and the generic arguments,
# paths, and parameters that hold a type.

ATOMS = ['u8', '!', '_', '()', 'T::A', 'Self', 'self::A']
BOUNDS = ['Tr', '?Sized', "for<'a> Tr", '(Tr)', "use<'a>", "'a", "(use<'a>)"]


def bound_lists():
    # Lists of zero, one, and two bounds, each without and with a final +.
    for bs in [[]] + [[b] for b in BOUNDS] + [[b, c] for b in BOUNDS for c in BOUNDS]:
        text = ' + '.join(bs)
        yield text
        yield (text + ' +') if text else '+'


def trait_objects(bound_texts):
    for b in bound_texts:
        yield ('impl ' + b).rstrip()
        yield ('dyn ' + b).rstrip()
        if b:
            yield b


def wrap(x):
    return ['(%s)' % x, '(%s,)' % x, '*const %s' % x, '*mut %s' % x, '[%s]' % x,
            'fn() -> %s' % x, 'fn(%s)' % x, '<%s>::A' % x,
            '&%s' % x, '&mut %s' % x, "&'a %s" % x, "&'a mut %s" % x,
            '&&%s' % x, '&&mut %s' % x, "&&'a %s" % x, "&&'a mut %s" % x]


def holders(x):
    fb = 'Fn() -> %s' % x
    return (list(trait_objects([fb + ' + Send', fb + ' +', fb])) +
            ['Foo<%s>' % x, 'Foo<%s,>' % x, 'Foo<A = %s>' % x, 'Fn() -> %s::b' % x,
             '<%s as Tr>::A' % x, 'fn(p: %s)' % x, 'fn(self: %s)' % x])


LEVEL1 = [w for a in ATOMS for w in wrap(a)] + list(trait_objects(bound_lists()))
types2('struct', LEVEL1 + [w for x in LEVEL1 for w in wrap(x)] +
       [h for x in LEVEL1 for h in holders(x)])

# Generic parameters: lifetimes, types, bounds, and defaults.
params('gp5', seqs(['T', "'a", ':', ',', '>', '+'], 0, 5))

# Const parameters and their defaults.
params('gp-const4', seqs(['const', 'N', ':', 'u8', '=', '1', '{1}', '-', '>', ','], 0, 4))

# Defaults of type parameters, and relaxed bounds.
params('gp-default4', seqs(['T', '=', 'u8', ':', 'Tr', '>', ',', "'a", '?'], 0, 4))

# Attributes on generic parameters.
params('gp-attr4', seqs(['#[a]', 'T', "'a", 'const N: u8', ',', '>'], 0, 4))

# Lists of up to two parameters from a set, with and without a final comma.
PARAMS = ["'a", "'a: 'b", "'a: 'b + 'c", "'a:", "'a: 'b +", 'T', 'T: Tr', "T: Tr + 'a",
          'T: ?Sized', 'T = u8', 'T: Tr = u8', 'T:', 'T: Tr +', 'const N: u8',
          'const N: u8 = 1', 'const N: u8 = {1}', 'const N: u8 = -1', 'const N: u8 = a',
          'const N: u8 = a::b', 'const N: u8 = a::<u8>', '#[a] T', "#[a] 'a",
          '#[a] const N: u8']
params('gp-struct', [(', '.join(ps) + c + ' >').strip()
                     for ps in [[]] + [[p] for p in PARAMS] +
                     [[p, q] for p in PARAMS for q in PARAMS]
                     for c in ['', ',']])

# Where clauses: bounds of types and of lifetimes.
wheres('wc5', seqs(['T', ':', 'Tr', '+', ',', "'a"], 0, 5))

# Higher-ranked items, and equality of types (S16).
wheres('wc-for4', seqs(["for<'a>", 'T', ':', 'Tr', "&'a T", ',', '=', '==', '+'], 0, 4))

# Qualified paths in where clauses, and generic parameters after `where`.
wheres('wc-path4', seqs(['<', '>', 'T', 'as', '::', ':', 'Tr', 'A'], 0, 4))

# Lists of up to two items from a set, with and without a final comma.
ITEMS = ['T: Tr', 'T:', "'a: 'b", "'a:", "T: Tr + 'a", 'T: Tr +', "for<'a> T: Tr",
         "T: for<'a> Tr<'a>", "for<'a> &'a T: Tr", "&'a T: Tr", '<T as Tr>::A: Tr',
         'T::A: Tr', 'T = u8', 'T == u8', 'T: ?Sized', "T: use<'a>", '[T; 1]: Tr',
         'T: Fn() -> u8', 'T: Fn() -> u8 + Send', '(T): Tr', "'a: 'b + 'c", "T: 'a",
         'Vec<T>: Tr', 'dyn Tr: Tr', 'fn(): Tr', 'T: (Tr)', 'T: (Tr) + Send',
         "T: ?for<'a> Tr", '#[a] T: Tr']
wheres('wc-struct', [', '.join(its) + c
                     for its in [[]] + [[i] for i in ITEMS] +
                     [[i, j] for i in ITEMS for j in ITEMS]
                     for c in ['', ',']])

# Macro invocations with paths of each kind, with arguments or not:
# in a type, where rustc's parser reads a type path, and in the length
# of an array type and in a block that is a const argument, which are
# expressions, where it reads a path in an expression.
MAC_PATHS = ['a', 'a::b', '::a', 'Self', 'self::a', 'a<u8>', 'a::<u8>', 'a<u8>::b',
             'a::<u8>::b', "a<'x>", 'a<A = u8>', 'a()', 'a::()', 'a(u8) -> u8', 'a::(u8)',
             '<T>::a', '<T as Tr>::a', 'a::b<u8>']
types('mac-path', [t for p in MAC_PATHS for d in ['()', '[]', '{}']
                   for t in [p + '!' + d, '[u8; ' + p + '!' + d + ']',
                             'Foo<{' + p + '!' + d + '}>']])

# Hand-picked cases: those of tests/parser.lisp, those where rustc's
# parser accepts more than the Reference (S16 and R7), and forms of
# unstable features, which rustc rejects before expansion.
HAND_TYPES = [
    'u8', 'std::vec::Vec<T>', '::std::Vec<T>', 'Self', 'self::T', 'crate::m::T', 'super::T',
    'T::A<u8>', 'Foo::<u8>', 'Foo<a::b>', 'Vec<u8>', 'Vec<Vec<u8>>', 'Vec<Vec<Vec<u8>>>',
    'Vec<u8>>', "Foo<'a>", "Foo<'a, T, 3, {N}, -1, true>", 'Foo<-1>', 'Foo<>', 'Foo<u8,>',
    'Iterator<Item = u8>', 'Iterator<Item: Clone + Send>', 'Iterator<Item:>',
    "Tr<A<'a> = u8>", "Foo<'a, T, 3, Item = u8, Item: Clone>", "Box<'a + Send>",
    'Fn(u8, u16) -> bool', 'FnOnce()', 'Foo::(u8)', 'Tr<A::<u8>: Send>',
    "Tr<A::<'static> = u8>", 'Tr<Self = u8>', 'Tr<self = u8>', 'Tr<A(u8) = u8>',
    'Tr<::A = u8>', '<T as Trait>::Assoc', '<T>::Assoc', '<Vec<T> as IntoIterator>::Item',
    '<<A as B>::C as D>::E', '<T as Tr>', "&'a mut T", "&&'a mut T", '*const T',
    '*mut [u8; 4]', "&mut 'a T", '*T', '&&T', '[u8]', '[u8; N]', '[u8; {N}]', '()',
    '(u8,)', '(u8, u16)', '(u8)', '!', '_', 'fn()', 'fn(u8) -> u8',
    'unsafe extern "C" fn(i32, ...)', "for<'a> fn(&'a u8) -> &'a u8",
    'extern fn(x: u8, _: u16,)', "fn<'a>()", 'unsafe extern "C" fn(...)',
    'unsafe extern "C" fn(_: u8, x: ...)', 'unsafe extern "C" fn(u8, ...,)', 'fn(_: ...)',
    'fn(mut x: u8)', 'fn(&x: u8)', 'fn(&&x: u8)', 'fn(r#fn: u8)', 'fn(crate: u8)',
    'fn(Self: u8)', 'fn(true: u8)', 'fn(&&self: u8)', 'fn(&&self)', 'fn(self)',
    'fn(&self)', "fn(&'a mut self, u8)", 'fn(self: u8)', 'fn(mut self: Box<Self>)',
    'fn(#[a] self)', 'fn(self,)', 'fn(self, u8,)', 'fn(u8, self)', 'fn(*mut self)',
    'fn(&self: u8)', 'fn(mut true: u8)', 'fn(ref x: u8)', 'fn(&mut x: u8)',
    'fn((a, b): u8)', 'fn(self self)', "fn(&'a mut self, x: ...)", 'typeof(x)',
    'typeof(1)', 'typeof x', 'impl Trait', "impl Trait + 'a", "impl Sized + use<'a, T>",
    "dyn Trait + Send + 'static", "dyn for<'a> Fn(&'a u8) -> u8 + Send",
    'Box<dyn Fn() + Send>', 'Box<dyn Send +>', 'dyn (Send) + Sync', 'Trait + Send',
    '?Sized + Send', "'a + Send", "for<'a> Trait<'a> + Send", "use<'a>", 'impl', "'a",
    "for<'a> 'a", "for<'a> ?Sized", "?for<'a> T", 'dyn (A + B)', '(Send) + Sync',
    '(?Sized) + Sync', "(for<'a> Fn(&'a u8)) + Sync", '((T)) + U', '(T +) + U',
    "(use<'a>) + Send", "Box<(use<'a>) + Send>", '&T + Send', 'impl A', "&dyn 'a",
    'impl A + B', 'dyn A + B', 'dyn A +', 'T + U', 'm!()', 'a::b![x]', 'a::b!{x}', 'T<=',
    "dyn Fn() -> &mut 'a + Send", "Box<dyn Fn() -> *const 'a + Send>",
    "dyn Fn() -> fn() -> *const 'b + Send", "dyn Fn() -> &mut 'a",
    'dyn Fn() -> dyn A + Send', "dyn Fn() -> fn() -> &'a dyn 'b + Send", 'Fn() -> T::b',
    "for<'a> T + U", 'a::b', 'fn(self::A)', 'fn(x: u8)',
    "dyn 'static", "&dyn 'static", 'dyn', 'impl +', 'dyn +', 'Iterator<Item: Send +>',
    "dyn ~const Tr", 'impl const Tr', 'impl async Fn()', 'Tr<N = 3>', 'dyn* Tr',
    'Tr<f(..): Send>', "unsafe<'a> &'a u8", '&pin mut u8', '&pin const u8', 'for<T> fn()',
    'impl !Tr', 'dyn !Tr', "impl ?Sized", "dyn for<'a> ?Tr", 'impl use<>', "use<'a> + Tr",
]
types2('hand', HAND_TYPES)

params('hand-gp', [t[1:].strip() for t in [
    '<>', '<T,>', "<'a,>", '<#[attr] T>', "<'a: 'b + 'c>", "<'a:>", '<T:>', '<T: ?Sized>',
    "<T: for<'a> Fn(&'a u8)>", '<T: (Send) + (?Sized)>', '<const N: usize = { 1 }>',
    '<const N: usize = -1>', '<const N: usize = N>', '<const N: usize = crate>',
    '<const N: usize = a::b>', '<Self>', "<'a = 'b>", '<T: A += B>', '<T: A + B += C>',
    '<const N: usize = M::()>', "<'a, T>", "<T, 'a>", '<const N: u8, T>',
    '<T: ~const Tr>', '<const N: u8 = true>', "<const N: u8 = 'a'>", '<const N: u8 = "a">',
    '<const N: u8 = -a>', '<const N: u8 = {}>', '<const N: u8 = 1 + 1>',
    '<const N: u8 = a!()>', '<const N: u8 = r#a>', '<const N: u8 = self>',
    '<const N: u8 = Self>', '<const N: u8 = super>', '<const N: u8 = ::a>',
    '<const N: u8 = <a>::b>', '<const N>', '<const N: u8 =>', '<T: async Fn()>',
    "<'a: 'b +>", "<'static>", "<'_>", "<r#T>", '<_>', '<T: Tr<A = u8>>',
    '<T: Tr<A = u8>>>', "<T: 'a + Tr>",
]])

wheres('hand-wc', [t[5:].strip() for t in [
    'where', 'where T:', 'where T: Send +', "where for<'a> for<'b> T: Copy",
    'where ?Sized: Copy', "where 'a + Send: Copy", 'where T', 'where <T>::A: Copy',
    "where <'a>", 'where T = U', 'where T == U', "where for<'a> T = U,",
    'where T = U, V: Copy', 'where <T as Tr>::A: Copy', 'where T: ~const Tr',
    'where T: async Fn()', "where 'a: 'b +", "where 'a: Tr", "where 'a", 'where ,',
    'where T: Tr,,', "where for<'a> 'a: 'b", "where T: for<'a> 'a", 'where #[a] T: Tr',
    'where T: Tr<A = u8>', "where <T as Tr<'a>>::A: Copy", 'where T: Iterator<Item:>',
    'where dyn Tr + Send: Copy', 'where impl Tr: Copy', 'where T: !Tr', 'where T: ?Tr',
]])

# Patterns, in a match arm, where they can have alternatives,
# and in a let statement, where they cannot.

# Literals, with and without `-`, and range operators; `-` before any
# literal and any literal as a bound (S16); a number with an invalid
# suffix (SC26).
pats2('pat-lit4', seqs(['1', '-', "'a'", 'true', '..', '..=', '...', 'x', '1x'], 1, 4))

# Identifier patterns: `ref`, `mut`, `@`, and rest patterns after `@`.
pats2('pat-ident5', seqs(['x', 'ref', 'mut', '@', '_', '..'], 1, 5))

# Tuple and grouped patterns, and rest patterns in them (SC25).
pats2('pat-tuple5', seqs(['(', ')', ',', 'x', '..', '|'], 1, 5))

# Slice patterns.
pats2('pat-slice5', seqs(['[', ']', ',', 'x', '..', '@'], 1, 5))

# Reference patterns, and range patterns after `&` (S16).
pats2('pat-ref4', seqs(['&', '&&', 'mut', 'x', '0', '..=', '...', '(', ')'], 1, 4))

# Paths, struct and tuple struct patterns, and macro invocations.
pats2('pat-path4', seqs(['a', '::', '::<u8>', '{', '}', '(', ')', '!', 'x', ','], 1, 4))

# Qualified paths, as path patterns and as bounds of range patterns.
pats2('pat-qpath4', seqs(['<T>', '<T as Tr>', '::', 'A', '..', '..=', '{}', '()'], 1, 4))

# Alternatives, and `||`, which does not separate them.
pats2('pat-alt4', seqs(['|', '||', 'a', '(', ')', ',', '1', '..'], 1, 4))

# Bounds of range patterns, and the tokens after `..` at which rustc's
# parser reads a bound in order to report an error (SC23).
pats2('pat-range4', seqs(['a', '..', '..=', '...', '-', '1', "'a", '.', '(1)'], 1, 4))

# Numbers with suffixes, at the start of a pattern and elsewhere (SC26).
NUMBERS = ['1', '1u8', '1i128', '1usize', '1f32', '1f16', '1x', '1e5', '1e5x', '1.0',
           '1.0f64', '1.0x', '0b1', '0b1u8', '0b1f32', '0x1f32', '0xfu8', '0o7f32',
           '1_000u8', '340282366920938463463374607431768211455u128',
           '340282366920938463463374607431768211456u128',
           '340282366920938463463374607431768211456', '"s"x', "'a'x"]
pats2('pat-num', [c.replace('N', n) for n in NUMBERS
                  for c in ['N', '-N', 'N..', 'N..=9', '0..N', '..N', 'N...9', '&N', '(N)',
                            'x @ N', 'S { N: x }', 'S { N }']])

# Fields of struct patterns: a tuple index alone (S16), the suffixes of
# tuple indices (SC27), `..`, and forms of unstable features.
FIELDS = ['x', 'ref x', 'mut x', 'ref mut x', 'mut ref x', 'box x', 'x: y', 'x: A | B',
          '0: y', '0', 'ref 0', '0u32: y', '0u8: y', '0x1: y', '00: y', '#[a] x',
          '#[a] x: y', '..', '#[a] ..', '_', '...', 'ref x: y', 'r#fn: y', 'fn: y', 'x: ..']
pats2('pat-struct', ['S { %s%s }' % (', '.join(fs), c) if fs else 'S {}'
                     for fs in [[]] + [[f] for f in FIELDS] +
                     [[f, g] for f in FIELDS for g in FIELDS]
                     for c in ['', ',']])

# Macro invocations with paths of each kind, with arguments or not:
# rustc's parser reads them as paths in an expression (S16).
pats2('pat-mac', [p + '!' + d for p in MAC_PATHS for d in ['()', '[]', '{}']])

# Hand-picked cases: those of tests/parser.lisp, and forms of
# unstable features, some of which rustc rejects before expansion.
HAND_PATTERNS = [
    '1', '-1', '- 1.5', "'a'", "b'a'", '"s"', 'r#"s"#', 'true', 'x', 'r#match', 'ref x',
    'mut x', 'ref mut x', 'x @ 1..=5', 'x @ Some(y)', 'mut x @ y @ z', '_', '..', 'match',
    'mut mut x', 'mut (a, b)', 'mut _', 'mut self', 'ref self', 'ref x(y)', 'x @ 1 @ y',
    '-x', '--1', "'a", 'let x', '-true', '-"a"', "-'a'", '0..5', '0..=5', '0..', '..5',
    '..=5', '0...5', "'a'..='z'", '-5..=-1', 'A..=B', 'a::B..', '<T>::A..=<T as Tr>::B',
    '...5', '(1)..2', "0..'a", 'true..=false', '"a".."b"', 'b"a"..', '&x', '&&x', '& &x',
    '&mut x', '&mut mut x', '&&mut x', '&(0..=5)', '&..', '&0...5', '&0..=5', '&0..',
    '&..5', "&'a x", '()', '(x,)', '(x, y)', '(x, y,)', '(..)', '(..,)', '(x, ..)', '(x)',
    '(|x)', '(|..)', '(a | b)', '[]', '[x, .., y]', '[x @ .., y,]', '[a.., b]', '(,)',
    '[,]', 'S {}', 'S { .. }', 'S { x, .. }', 'S { ref mut x, y: Some(z), 0: w }',
    'S { #[a] x, #[b] y: A | B }', 'a::S::<u8> { x }', 'Self { .. }', 'S()', 'S(x, ..)',
    'S(x,)', 'a::b::<u8>(x)', 'self::A(x)', 'S { .., }', 'S { .., x }', '<T>::A { }',
    '<T>::A(x)', '::x', 'a::b', 'x::<u8>', '<T>::A', '<T as Tr>::A::B', 'Self', 'self',
    'crate', 'super::A', 'a::(b)', 'a::(b)(c)', 'x<u8>', 'x::', 'x::*', 'm!()',
    'a::b!{x}', 'a::<u8>!()', 'deref!(x)', 'a<u8>!()', '<T>::m!()', 'm!', 'a | b',
    '|a | b', '| a', '0..=1 | 5..', 'a |', 'a || b', '|| a', 'mut ref x', 'box x',
    'box (a, b)', '!', 'Some(!)', '(x if true)', 'Some(x if true)', 'const { 1 }',
    'const { 1 }..=2', 'builtin # deref(x)', 'yield', 'gen', 'async', 'dyn', 'union',
    'safe', 'raw', 'default', 'macro_rules', 'x y', 'x, y', 'S { x } { y }',
]
pats2('pat-hand', HAND_PATTERNS)

# Expressions, in a const item, and statements, in the body of a
# function.


def exprs(name, texts):
    """A category of expressions."""
    category(name, 'expression', texts)


def stmts(name, texts):
    """A category of the statements of a block."""
    category(name, 'statements', texts)


# Binary operators, ranges, assignments, and their grouping by
# precedence climbing (SC28), with `-` as a unary operator too.
exprs('expr-binop5', seqs(['a', '+', '*', '=', '..', '<', '&&', '-'], 1, 5))

# Postfix operators: fields, tuple indices, method calls, calls,
# indexing, `?`, and `.await`.
exprs('expr-postfix5', seqs(['a', '.', 'b', '()', '[0]', '?', '0', 'await'], 1, 5))

# Unary operators, borrows, and ranges without a lower bound.
exprs('expr-unary4', seqs(['-', '!', '*', '&', '&&', 'mut', 'raw const', '..', '..=',
                           'a', '1'], 1, 4))

# Expressions with blocks, and what follows them in an expression.
exprs('expr-block5', seqs(['{}', 'if a', 'else', 'loop', 'match a', '+', '.f', '(1)'],
                          1, 5))

# Closures: `||`, parameters, `move`, `async`, and return types.
exprs('expr-closure4', seqs(['|', '||', 'a', 'move', 'async', '->', 'u8', '{}', '+'],
                            1, 4))

# Struct expressions, where they are allowed and in conditions,
# where they are not (SC23).
exprs('expr-struct4', seqs(['S', '{', '}', 'a', ':', ',', '..', 'if', 'x', '1'], 1, 4))

# return, break, continue, and labels.
exprs('expr-jump4', seqs(['return', 'break', 'continue', "'a", ':', 'loop', '{}', 'a', '+',
                          '='], 1, 4))

# Conditions with let: the whole condition only, and the bound of the
# scrutinee (SC23).
exprs('expr-cond4', seqs(['if let x =', 'while let x =', 'if', 'a', '&&', '||', '{}', '=',
                          '..', 'else', 'b'], 1, 4))

# The symbols of the conditions of let chains (SC32): let among other
# conditions, the operators that a condition and a scrutinee of a
# chain do not take, outer attributes before let, struct expressions,
# and parentheses.
CHAIN = ['let x =', 'a', '&&', '||', '..', '=', '#[a]', 'S {}', '(', ')']

# Let chains in the conditions of if and while (rustc 1.88.0 and
# later, in the edition 2024).
exprs('expr-chain4', ('%s %s {}' % (kw, t)
                      for kw in ('if', 'while')
                      for t in seqs(CHAIN, 1, 4)))

# Guards with let, alone or in a chain (rustc 1.95.0 and later); a
# struct expression is allowed there.
exprs('expr-guard4', ('match x { _ if %s => {} }' % t for t in seqs(CHAIN, 1, 4)))

# Loops and labeled blocks.
exprs('expr-loop4', seqs(["'a:", 'loop', 'while', 'for x in', 'a', '{}', 'break', "'a",
                          'let x ='], 1, 4))

# Outer attributes on the operands of operators.
exprs('expr-attr4', seqs(['#[a]', 'a', '+', '..', '-', '.f()', '(', ')'], 1, 4))

# Casts and comparisons, and what follows a cast (SC23).
exprs('expr-cast4', seqs(['a', 'as', 'u8', '<', '>', '==', '.0', '(', ')', '+'], 1, 4))

# Tuple indices, with float literals after `.` (SC27).
exprs('expr-tidx4', seqs(['t', '.', '0', '1.2', '1e2', '1.', 'f', '()'], 1, 4))

# Macro invocations in an expression, and what follows them.
exprs('expr-mac', [p + '!' + d + s for p in MAC_PATHS for d in ['()', '[]', '{}']
                   for s in ['', ' - 1', '.f()', '?']])

# The statements of a block: what ends an expression statement, the
# final operand, and an expression with a block that starts a
# statement (SC29).
stmts('stmt-seq5', seqs(['{}', 'a', ';', '-', '(1)', '.f', 'if a {}', '='], 1, 5))

# Let statements, with types and else.
stmts('stmt-let4', seqs(['let x', ':', 'u8', '=', '1', 'else', '{}', ';', '|', 'a && b'],
                        1, 4))

# The arms of a match expression, in a statement.
stmts('stmt-arms4', ['match x { %s }' % t
                     for t in seqs(['a', '=>', '{}', ',', '1', '-', '|', 'if b', '(a)'],
                                   1, 4)])

# Macro invocations at the start of a statement, which rustc's parser
# reads as macro invocation statements or as expressions (SC29).
stmts('stmt-mac4', seqs(['m!', '()', '{}', '[]', ';', '-', '1', '.f()', '?'], 1, 4))

# Outer attributes of statements.
stmts('stmt-attr4', seqs(['#[a]', 'a', ';', 'let x = 1;', '{}', '-', '1'], 1, 4))

# Items in the statements of a block: the items that rustc's parser
# reads at the start of a path (union, macro_rules), `safe`, and the
# macro invocation statements before `;` and other statements.
stmts('stmt-item4', seqs(['fn f() {}', 'struct S;', 'm!{}', 'm!()', ';', 'union U {}', 'union',
                          'safe fn f() {}', 'pub', 'macro_rules! m {}', 'a'], 1, 4))

# Items, in a module; associated items, in a trait and in an
# implementation; and external items, in an extern block.


def items(name, texts):
    """A category of items, in a module."""
    category(name, 'items', texts)


def assoc(name, texts):
    """A category of associated items, in a trait and in an
    implementation: <name>-trait and <name>-impl."""
    texts = list(texts)
    category(name + '-trait', 'trait-items', texts)
    category(name + '-impl', 'impl-items', texts)


def externs(name, texts):
    """A category of external items."""
    category(name, 'extern-items', texts)


# Visibility, with `pub` before a type in parentheses in a tuple field.
items('item-vis4', seqs(['pub', '(crate)', '(self)', '(in a)', '(a)', '(u8)', 'fn f() {}',
                         'struct S(', ')', ';', 'm!{}'], 1, 4))

# Function qualifiers, and the tokens that rustc's parser reads as the
# start of a function (check_fn_front_matter), with `safe`.
items('item-fn4', seqs(['const', 'async', 'unsafe', 'safe', 'extern', '"C"', 'fn f() {}',
                        'pub', 'fn'], 1, 4))

# The signature and body of a function: the self parameter, `...`,
# the return type, the where clause, and `;`.
items('item-sig4', ['fn f ' + t
                    for t in seqs(['()', '(self)', '(&mut self, x: u8)', '(x: u8, ...)',
                                   '(...)', '<T>', '-> u8', 'where T: A', '{}', ';'], 1, 4)])

# Type aliases: bounds, and where clauses before and after the type.
items('item-type4', ['type T ' + t + ';'
                     for t in seqs(['<A>', ':', 'B', '+', 'where', 'A: B', '=', 'u8', ','],
                                   0, 4)])

# Structs, unions, and enums.
items('item-adt4', seqs(['struct', 'union', 'enum', 'S', '<T>', '{}', '(u8)', ';',
                         'where T: A', '{ a: u8 }', '{ A, B = 1 }'], 1, 4))

# Static and constant items, with `unsafe` and `safe`: each part
# present, absent, or out of place.
items('item-static', [' '.join(p for p in t if p)
                      for t in itertools.product(['', 'unsafe', 'safe', 'pub', 'unsafe safe'],
                                                 ['static', 'const', 'static mut', 'const mut',
                                                  'mut static'],
                                                 ['X', '_', 'mut X'], [': u8', '', ':'],
                                                 ['', '= 1', '='], [';', ''])])

# Traits, with `auto` and trait aliases.
items('item-trait4', seqs(['unsafe', 'auto', 'trait', 'T', '<A>', ': B', '+', 'where A: B',
                           '{}', '= B', ';'], 1, 4))

# Implementations: `unsafe`, generic parameters, `!`, the trait,
# `for`, and `..`.
items('item-impl4', seqs(['unsafe', 'impl', '<T>', '!', 'Tr', 'for', 'S', '..', '{}',
                          'where T: A', 'dyn'], 1, 4))

# Modules, extern crates, and extern blocks.
items('item-mod4', seqs(['unsafe', 'mod', 'm', ';', '{}', 'extern', 'crate', 'as', '_',
                         '"C"', 'self'], 1, 4))

# Use declarations.
items('item-use4', ['use ' + t + ';'
                    for t in seqs(['a', '::', '*', '{', '}', 'as', 'b', '_', ',', 'self'],
                                  1, 4)])

# Macro invocations and macro_rules definitions.
items('item-mac4', seqs(['m!', 'macro_rules!', 'macro_rules', 'm', '()', '[]', '{}', ';',
                         'pub', '::', 'a'], 1, 4))

# Outer and inner attributes and doc comments, with items and modules.
items('item-attr4', seqs(['#[a]', '#![a]', '/** d */', '/*! d */', 'fn f() {}', ';',
                          'mod m {', '}', 'm!{}'], 1, 4))

HAND_ITEMS = [
    # Functions.
    'fn f() {}', 'fn f();', 'pub fn f() {}', 'const fn f() {}', 'async fn f() {}',
    'unsafe fn f() {}', 'extern fn f() {}', 'extern "C" fn f() {}',
    'const async unsafe extern "C" fn f() {}', 'safe fn f() {}', 'async safe fn f() {}',
    'pub async safe fn f() {}', 'pub(crate) async safe fn f() {}', 'const safe fn f() {}',
    'unsafe safe fn f() {}', 'extern "C" safe fn f() {}', 'async unsafe fn f() {}',
    'unsafe async fn f() {}', 'async const fn f() {}', 'extern "C" unsafe fn f() {}',
    'fn f(self) {}', 'fn f(&self) {}', 'fn f(&mut self) {}', "fn f(&'a self) {}",
    'fn f(self: Box<Self>) {}', 'fn f(mut self) {}', 'fn f(x: u8, y: u8,) {}',
    'fn f(x: u8, ...) {}', 'fn f(...) {}', 'fn f(#[a] x: u8) {}', 'fn f(u8) {}',
    'fn f(_: u8) {}', 'fn f((a, b): (u8, u8)) {}', 'fn f() -> u8 { 1 }',
    'fn f() -> impl A + B {}', 'fn f<T>() where T: A {}', 'fn f() where {}', 'fn f() = 1;',
    'fn f() { #![a] }', 'fn f(self, x: u8) {}', 'fn f(x: u8, self) {}', 'fn f(&self,) {}',
    # Type aliases.
    'type T = u8;', 'type T;', 'type T: A;', 'type T: A = u8;', 'type T<A> = u8;',
    'type T where A: B = u8;', 'type T = u8 where A: B;', 'type T where A: B = u8 where C: D;',
    'type T where where A: B;', 'type T: = u8;', 'type T where = u8;', 'pub type T = u8;',
    # Structs, unions, and enums.
    'struct S;', 'struct S {}', 'struct S { a: u8 }', 'struct S { a: u8, }',
    'struct S { pub a: u8 }', 'struct S { pub(crate) a: u8 }', 'struct S { #[a] a: u8 }',
    'struct S(u8);', 'struct S(u8,);', 'struct S();', 'struct S(pub u8);', 'struct S(pub (u8));',
    'struct S(pub(crate) u8);', 'struct S(pub (crate) u8);', 'struct S(pub (crate::a));',
    'struct S<T>(T) where T: A;', 'struct S<T> where T: A {}', 'struct S<T> where T: A (T);',
    'struct S<T> where T: A;', 'struct S { a: u8 = 1 }', 'struct S { unsafe a: u8 }',
    'struct S(u8) where;', 'union U {}', 'union U { a: u8 }', 'union U<T> where T: A { a: T }',
    'union U;', 'union U(u8);', 'enum E {}', 'enum E { A }', 'enum E { A, }', 'enum E { A, B }',
    'enum E { A(u8), B { a: u8 } }', 'enum E { A = 1 }', 'enum E { A(u8) = 1 }',
    'enum E { #[a] A }', 'enum E { pub A }', 'enum E<T> where T: A { A(T) }', 'enum E;',
    'enum E { A = 1, B = 2, }',
    # Constant and static items.
    'const X: u8 = 1;', 'const _: u8 = 1;', 'const X: u8;', 'const X = 1;',
    'const X: impl A = 1;', 'static X: u8 = 1;', 'static mut X: u8 = 1;', 'static X: u8;',
    'unsafe static X: u8 = 1;', 'safe static X: u8 = 1;', 'static _: u8 = 1;',
    'const X<T>: u8 = 1;', 'const fn X() {}',
    # Traits.
    'trait T {}', 'unsafe trait T {}', 'pub trait T {}', 'trait T: A + B {}', 'trait T: {}',
    'trait T<A> where A: B {}', 'trait T { fn f(); }', 'trait T { type A; }',
    'trait T { const X: u8; }', 'trait T { #![a] }', 'auto trait T {}', 'unsafe auto trait T {}',
    'trait T = A;', 'trait T: A = B;', 'const trait T {}', 'trait T { m!(); }',
    # Implementations.
    'impl S {}', 'impl<T> S<T> {}', 'impl Tr for S {}', 'unsafe impl Tr for S {}',
    'impl !Tr for S {}', 'impl<T> Tr for S<T> where T: A {}', 'impl Tr for .. {}',
    'unsafe impl S {}', 'impl !S {}', 'impl dyn Tr {}', 'impl (Tr) for S {}', 'impl &Tr for S {}',
    'impl Tr for {}', 'impl <T>::A for S {}', 'impl<T> <T>::A {}', 'impl ! for S {}',
    'impl !! for S {}', 'impl S { #![a] fn f() {} }', 'impl S { pub fn f() {} }',
    'impl const Tr for S {}', 'impl Tr for S where {}', 'impl Tr + Send for S {}',
    'impl fn() for S {}', 'impl dyn Tr for S {}',
    # Modules and extern crates.
    'mod m;', 'mod m {}', 'unsafe mod m {}', 'mod m { #![a] }', 'pub mod m;', 'extern crate a;',
    'extern crate a as b;', 'extern crate a as _;', 'extern crate self as a;',
    'extern crate self;', 'extern crate crate;',
    # Extern blocks.
    'extern {}', 'extern "C" {}', 'unsafe extern "C" {}', 'extern "C" { fn f(); }',
    'extern "C" { static X: u8; }', 'extern "C" { #![a] }', 'extern "C" { type T; }',
    'safe extern "C" {}', 'extern r"C" {}', 'extern "C" { pub fn f(x: u8, ...); }',
    # Use declarations.
    'use a;', 'use a::b;', 'use ::a;', 'use a::*;', 'use a::{b, c};', 'use a::{};', 'use {a, b};',
    'use *;', 'use ::*;', 'use a as b;', 'use a as _;', 'use a::{self, b::c as d};',
    'use self::a;', 'use super::a;', 'use crate::a;', 'use crate;', 'use self;', 'use a::{b,};',
    'use ::{a};', 'use {};', 'pub use a;',
    # Macro invocations and macro_rules definitions.
    'm!();', 'm![];', 'm!{}', 'm!{};', 'm!()', 'a::m!();', '::m!();', 'm! ();',
    'macro_rules! m {}', 'macro_rules! m ();', 'macro_rules! m [];', 'macro_rules! m ()',
    'pub macro_rules! m {}', 'macro_rules m {}', 'macro m() {}', 'pub m!();', 'm!{} m!{}',
    'macro_rules! m { () => {} }',
    # Attributes.
    '#![a]', '#![a] fn f() {}', 'fn f() {} #![a]', '#[a]', '#[a] fn f() {}',
    '#[a] #[b] struct S;',
]
items('item-hand', HAND_ITEMS)

# Associated items, in a trait and in an implementation.
assoc('assoc4', seqs(['pub', 'const X: u8', 'fn f()', 'type T', '= u8', ';', '{}', 'm!()',
                      'static X: u8', 'default'], 1, 4))

HAND_ASSOC = [
    'fn f();', 'fn f() {}', 'pub fn f() {}', 'const X: u8;', 'const X: u8 = 1;', 'type T;',
    'type T = u8;', 'type T: A;', 'type T<A> where A: B = u8;', 'type T: A = u8 where A: B;',
    'm!();', 'm!{}', 'm!()', 'default fn f() {}', 'default type T = u8;', 'static X: u8;',
    'struct S;', 'mod m {}', 'use a;', 'impl S {}', 'extern crate a;', 'trait T {}', 'enum E {}',
    'union U {}', 'macro_rules! m {}', 'pub(crate) fn f() {}', 'async fn f() {}',
    'unsafe fn f() {}', 'safe fn f() {}', 'const fn f() {}', 'extern "C" fn f() {}',
    'fn f(&self);', 'fn f(self: Box<Self>);', 'fn f(u8);', '#[a] fn f() {}', '#![a]',
    '#![a] fn f();', 'pub m!();', ';', 'const _: u8 = 1;',
]
assoc('assoc-hand', HAND_ASSOC)

# External items, in an extern block.
externs('extern4', seqs(['pub', 'static', 'safe', 'unsafe', 'fn f()', 'X: u8', 'mut', ';',
                         '{}', 'type T', 'm!()'], 1, 4))

HAND_EXTERN = [
    'fn f();', 'fn f() {}', 'pub fn f();', 'static X: u8;', 'static mut X: u8;',
    'static X: u8 = 1;', 'safe fn f();', 'unsafe fn f();', 'safe static X: u8;',
    'unsafe static X: u8;', 'type T;', 'const X: u8;', 'm!();', 'm!{}', 'fn f(x: u8, ...);',
    'fn f(...);', 'fn f(u8);', 'struct S;', 'async fn f();', 'const fn f();',
    'extern "C" fn f();', '#[a] fn f();', '#![a]', '#![a] fn f();', 'pub(crate) static X: u8;',
    ';', 'macro_rules! m {}',
]
externs('extern-hand', HAND_EXTERN)

# Lifetimes and labels whose names are keywords, of both editions or
# of the edition 2024 only (SC31), with 'static and '_, which are
# lifetimes and not labels, raw lifetimes, and weak keywords: in each
# place where the grammar has a lifetime or a label, and in the token
# trees of macro invocations and attributes, where a lifetime token is
# not checked.  %L in a template is each of LIFETIMES, the same at all
# its occurrences, and %M is each of the first five.
LIFETIMES = ["'a", "'fn", "'gen", "'static", "'_", "'r#fn", "'r#gen", "'r#static", "'union",
             "'async", "'await", "'dyn", "'try", "'self", "'Self", "'crate", "'super", "'true",
             "'abstract", "'yield", "'macro", "'safe", "'raw", "'auto", "'default",
             "'macro_rules"]


def lifetimes(templates):
    for t in templates:
        for l in LIFETIMES:
            if '%M' in t:
                for m in LIFETIMES[:5]:
                    yield t.replace('%L', l).replace('%M', m)
            else:
                yield t.replace('%L', l)


types2('lt-type', lifetimes([
    '&%L u8', '&%L mut u8', '& %L u8', 'dyn A + %L', 'dyn %L + A', 'impl A + %L', 'A + %L',
    '%L + A', 'S<%L>', 'S<%L, u8>', 'S<%L, %M>', '&%L S<%M>', 'for<%L> fn()',
    'for<%L> fn(&%L u8)', 'dyn for<%L> A', 'impl for<%L> A<%L>', 'impl Sized + use<%L>',
    'Box<dyn A + %L>', 'fn(&%L u8)', '[u8; f::<%L>()]', 'm!(%L)']))
params('lt-params', lifetimes([
    '%L>', '%L: %M>', '%L, %M>', '%L: %M + %L>', 'T: %L>', 'T: for<%L> A>', 'T = &%L u8>',
    'const N: S<%L>>', "#[a(%L)] 'a>"]))
wheres('lt-where', lifetimes([
    '%L: %M', '%L:', '%L: %M + %L,', 'T: %L', 'for<%L> T: A', 'T: for<%L> A<%L>',
    '&%L T: A']))
pats2('lt-pat', lifetimes([
    'S::<%L>::A', '<T as A<%L>>::B', 'S::<%L> { x }', 'S::<%L>(x)', 'm!(%L)']))
exprs('lt-expr', lifetimes([
    '%L: loop {}', '%L: while x {}', '%L: while let x = y {}', '%L: for x in y {}', '%L: {}',
    'break %L', 'break %L 1', 'continue %L', 'loop { break %L }', '%L: loop { break %M }',
    '%L: loop { continue %M }', '%L: { break %L 1 }', 'async { %L: loop {} }',
    '|| %L: loop {}', 'x as &%L u8', '|x: &%L u8| x', 'f::<%L>()', 'x.f::<%L>()',
    'S::<%L> {}', 'if let S::<%L>::A = x {}', 'match x { S::<%L>::A => {} }', 'm!(%L)',
    '#[a(%L)] x']))
stmts('lt-stmt', lifetimes([
    'let x: &%L u8;', '%L: loop {}', '%L: loop {} %M: loop {}',
    'let _ = %L: loop { break %L; };', 'break %L;', 'fn f<%L>() {}', 'impl<%L> S<%L> {}',
    'm!(%L);']))
items('lt-item', lifetimes([
    'fn f<%L>() {}', 'fn f(x: &%L u8) {}', 'fn f<%L>(x: &%L u8) -> &%L u8 {}',
    'fn f() where %L: %M {}', 'fn f() -> impl Sized + use<%L> {}',
    'fn f() { %L: loop { break %L; } }', 'impl<%L> S<%L> {}', 'impl<%L> A<%L> for S<%M> {}',
    'impl S { fn f(&%L self) {} }', 'impl S { fn f(&%L mut self) {} }',
    'struct S<%L>(&%L u8);', 'struct S<%L> { x: &%L u8 }', 'enum E<%L> { A(&%L u8) }',
    'union U<%L> { x: &%L u8 }', 'type T<%L> = &%L u8;', 'trait T<%L>: %L {}',
    'trait T: A<%L> + %M {}', 'const C: &%L u8 = x;', 'static S: &%L u8 = x;',
    'extern "C" { fn f(x: &%L u8); }', 'mod m { fn f<%L>() {} }', 'use a::%L;', 'm!(%L);',
    'macro_rules! m { (%L) => { %L }; }', '#[a(%L)] fn f() {}', '#![a(%L)]']))
assoc('lt-assoc', lifetimes([
    'fn f<%L>();', 'fn f(&%L self);', 'fn f(&%L mut self) {}', 'fn f(x: &%L u8) {}',
    'fn f() { %L: loop {} }', 'type A<%L>: %L;', 'type A<%L> = &%L u8;', 'const C: &%L u8;',
    'm!(%L);']))
externs('lt-extern', lifetimes([
    'fn f<%L>();', 'fn f(x: &%L u8);', 'static X: &%L u8;', 'm!(%L);']))

# Lifetimes and labels whose names change under Unicode Normalization
# Form C, which rustc 1.100.0 applies to the names of lifetimes and
# labels and rustc 1.87.0 does not; and identifiers written the same
# ways, whose names both versions normalize.
# Each pair in NFC_PAIRS is two spellings that have the same NFC form:
# a letter and a combining mark, and the precomposed letter (also raw);
# the Kelvin sign, and K; two Hangul jamo, and their syllable; and two
# orders of the same two combining marks.  The spelling in NFC_ALONE is
# in NFC already, though it has a combining mark.  %L in a template is
# each spelling, and %L and %M are the two spellings of a pair, in
# both orders.  The script stays in ASCII: the characters are given by
# their code points.


def lt(*cps):
    return "'" + ''.join(chr(c) for c in cps)


NFC_PAIRS = [(lt(0x65, 0x301), lt(0xe9)),
             ("'r#" + lt(0x65, 0x301)[1:], "'r#" + lt(0xe9)[1:]),
             (lt(0x61, 0x308), lt(0xe4)),
             (lt(0x212a), "'K"),
             (lt(0x1100, 0x1161), lt(0xac00)),
             (lt(0x61, 0x302, 0x323), lt(0x61, 0x323, 0x302))]
NFC_ALONE = [lt(0x78, 0x301)]


def nfc_names(templates, quote=True):
    """The templates with the spellings of NFC_PAIRS and NFC_ALONE,
    as lifetimes, or as identifiers if not quote."""
    def name(s):
        return s if quote else s[1:]
    for t in templates:
        if '%M' in t:
            for a, b in NFC_PAIRS:
                yield t.replace('%L', name(a)).replace('%M', name(b))
                yield t.replace('%L', name(b)).replace('%M', name(a))
        else:
            for l in [s for pair in NFC_PAIRS for s in pair] + NFC_ALONE:
                yield t.replace('%L', name(l))


def nfc_lifetimes(templates):
    return nfc_names(templates)


def nfc_identifiers(templates):
    return nfc_names(templates, quote=False)


types2('lt-nfc-type', nfc_lifetimes([
    '&%L u8', '&%L mut u8', 'dyn A + %L', 'S<%L>', 'S<%L, %M>', 'for<%L> fn(&%M u8)',
    'impl Sized + use<%L>', 'm!(%L)', 'm!(%L %M)']))
params('lt-nfc-params', nfc_lifetimes([
    '%L>', '%L: %M>', '%L, %M>', 'T: %L>', 'T: for<%L> A<%M>>']))
wheres('lt-nfc-where', nfc_lifetimes([
    '%L: %M', 'T: %L', 'for<%L> T: A<%M>']))
pats2('lt-nfc-pat', nfc_lifetimes([
    'S::<%L>::A', 'm!(%L %M)']))
exprs('lt-nfc-expr', nfc_lifetimes([
    '%L: loop {}', '%L: loop { break %M }', '%L: loop { continue %M }',
    '%L: { break %M 1 }', '%L: while x { break %L }', '%L: for x in y {}',
    'x as &%L u8', '|x: &%L u8| x', 'f::<%L>()', 'm!(%L %M)']))
stmts('lt-nfc-stmt', nfc_lifetimes([
    'let x: &%L u8;', '%L: loop { break %M; }', 'fn f<%L>(x: &%M u8) {}', 'm!(%L);']))
items('lt-nfc-item', nfc_lifetimes([
    'fn f<%L>(x: &%M u8) -> &%L u8 {}', 'struct S<%L>(&%M u8);', 'impl<%L> S<%M> {}',
    'fn f() { %L: loop { break %M; } }', 'macro_rules! m { (%L) => { %M }; }',
    '#[a(%L)] fn f() {}', 'm!(%L);']))
assoc('lt-nfc-assoc', nfc_lifetimes([
    'fn f<%L>(&%M self);', 'type A<%L> = &%M u8;']))
types('id-nfc-type', nfc_identifiers([
    '%L', 'S<%L>', '%L::%M', 'dyn %L', 'm!(%L %M)']))
pats2('id-nfc-pat', nfc_identifiers([
    '%L', 'S { %L }', '%L @ 1', 'S { %L: %M }']))
exprs('id-nfc-expr', nfc_identifiers([
    '%L + %M', 'f(%L)', 'x.%L', 'S { %L: 1 }', '|%L| %M', '%L::%M', 'm!(%L %M)']))
items('id-nfc-item', nfc_identifiers([
    'fn %L() {}', 'fn f(%L: u8) -> u8 { %M }', 'struct %L;', 'struct S { %L: u8 }',
    'enum E { %L }', 'mod %L {}', 'use a::%L;', 'fn f<%L>() {}', 'const %L: u8 = 0;',
    'macro_rules! %L { () => {} }', 'm!(%L %M);']))

# The strings of the unit tests of tests/parser.lisp
# in the places expression, statements, and items.
UNIT_TESTS = os.environ.get('UNIT_TESTS') or os.path.join(
    os.path.dirname(os.path.abspath(__file__)), '..', 'parser.lisp')
TEST_STRING = re.compile(
    r'\(test-parse(?:-fail)?\s+:(expression|block|crate)\s+"((?:[^"\\]|\\.)*)"\)')
unit = {'expression': [], 'block': [], 'crate': []}
for kind, s in TEST_STRING.findall(open(UNIT_TESTS, encoding='utf-8').read()):
    unit[kind].append(re.sub(r'\\(.)', r'\1', s))
exprs('expr-unit', unit['expression'])
stmts('stmt-unit', [s.strip()[1:-1].strip() for s in unit['block']
                    if s.strip().startswith('{') and s.strip().endswith('}')])
items('item-unit', unit['crate'])

# Whole files, each as the items of a module: those that gen_files.py
# selected, if their file is given.  They are taken as they are.
WHOLE = set()
if len(sys.argv) > 2:
    items('files', [t['text'] for t in json.load(open(sys.argv[2], encoding='utf-8'))])
    WHOLE.add('files')

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
total = 0
for name, (place, texts) in cats.items():
    seen, uniq = set(), []
    for t in texts:
        if (name in WHOLE or keep(place, t)) and t not in seen:
            seen.add(t)
            uniq.append(t)
    json.dump([{'id': f'{name}:{i}', 'place': place, 'text': t} for i, t in enumerate(uniq)],
              open(os.path.join(out, name + '.json'), 'w', encoding='utf-8'), ensure_ascii=True)
    print(f'{name:16s} {place:16s} {len(uniq):6d}')
    total += len(uniq)
print(f'{"total":33s} {total:6d}')
