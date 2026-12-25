#!/usr/bin/env perl
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Show which numerals Perl accepts as values of two numeric properties
# in \p{...}: Canonical_Combining_Class and Numeric_Value.
#
# Usage: perl perl-numerals.pl
#
# Each line of the output has a class, the code point on which it is
# tried, and one of: "match", "no match", and "rejected" if Perl does
# not accept the class.  The rule of UAX #44 for these values, UAX44-LM1
# (Section 5.9.1), has two examples and no syntax for the numerals; see
# the README of the library, "Issues found in the specifications and in
# other software".

use strict;
use warnings;
use Unicode::UCD;

# A numeral for a class, and a code point.
# U+0301 has the class 230; U+0061, 0; U+05B0, 10; U+0345, 240.
my @classes = (
  ["230", 0x0301], ["0230", 0x0301], ["+230", 0x0301],
  [" 230", 0x0301], ["2_3_0", 0x0301], ["230.0", 0x0301],
  ["460/2", 0x0301], ["230.", 0x0301], ["2.3e2", 0x0301],
  ["0", 0x0061], ["-0", 0x0061], ["10", 0x05B0], ["1 0", 0x05B0],
  ["is10", 0x05B0], ["240", 0x0345],
  # Numbers of lines of PropertyValueAliases.txt that no character has.
  ["84", 0x0301], ["133", 0x0301], ["200", 0x0301],
  # Numbers without a line in PropertyValueAliases.txt.
  ["2", 0x0301], ["199", 0x0301], ["254", 0x0301], ["255", 0x0301],
);

# A numeral for a value, and a code point.
# U+0031 has the value 1; U+2154, 2/3; U+00BD, 1/2; U+0F33, -1/2;
# U+2155, 1/5; U+3289, 10.
my @values = (
  ["1", 0x0031], ["01", 0x0031], ["1.0", 0x0031], ["01.00", 0x0031],
  ["+1", 0x0031], ["1/1", 0x0031], ["2/2", 0x0031],
  ["2/3", 0x2154], ["4/6", 0x2154], ["0.7", 0x2154], ["0.67", 0x2154],
  ["0.667", 0x2154], ["0.6667", 0x2154], ["0.666667", 0x2154],
  ["0.66666667", 0x2154], ["0.66", 0x2154],
  ["1/2", 0x00BD], ["2/4", 0x00BD], ["0.5", 0x00BD], ["0.50", 0x00BD],
  [".5", 0x00BD], ["5e-1", 0x00BD],
  ["-1/2", 0x0F33], ["-0.5", 0x0F33], ["- 1/2", 0x0F33],
  ["1/5", 0x2155], ["0.2", 0x2155], ["0.20", 0x2155],
  ["10", 0x3289], ["1_0", 0x3289], ["1e1", 0x3289], ["10.", 0x3289],
  ["20/2", 0x3289],
  # The example of the rule: no character has the value 5/3.
  ["5/3", 0x0031], ["10/6", 0x0031], ["1.666667", 0x0031],
);

sub try_class {
  my ($property, $numeral, $cp) = @_;
  my $class = "\\p{$property=$numeral}";
  my $result = eval { chr($cp) =~ /$class/ ? "match" : "no match" };
  $result = "rejected" unless defined $result;
  printf "%-22s U+%04X  %s\n", $class, $cp, $result;
}

printf STDERR "Perl %vd, Unicode %s\n", $^V, Unicode::UCD::UnicodeVersion();
try_class("ccc", @$_) for @classes;
try_class("nv", @$_) for @values;
