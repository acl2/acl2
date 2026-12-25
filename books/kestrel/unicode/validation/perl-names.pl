#!/usr/bin/env perl
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Say, for each string of a file, whether Perl accepts \p{na=...} with
# the string, and whether the class is a given code point.
#
# Usage: perl perl-names.pl < STRINGS > ENTRIES
#
# STRINGS is the file that the function write-perl-names of
# compare-perl-names.lisp writes: on each line a code point in
# hexadecimal or a hyphen-minus, a tab, and a string.  ENTRIES has one
# ACL2 object for each line: the string and
#   :rejected   if Perl does not accept the class;
#   :match      if the code point is in the class, and the code points
#               before and after it are not;
#   :no-match   if the code point is not in the class;
#   :others     if the code point and one next to it are in the class;
#   :accepted   if Perl accepts the class and the line has no code point.
# The version of Unicode of the tables of Perl is written on the
# standard error.

use strict;
use warnings;
no warnings 'utf8';
use Unicode::UCD;

sub lisp_string {
    my ($string) = @_;
    $string =~ s/\\/\\\\/g;
    $string =~ s/"/\\"/g;
    return "\"$string\"";
}

# Check if a code point is in a class.  A surrogate is not tried.
sub in_class {
    my ($cp, $class) = @_;
    return 0 if $cp < 0 || $cp > 0x10FFFF;
    return 0 if 0xD800 <= $cp && $cp <= 0xDFFF;
    return chr($cp) =~ $class ? 1 : 0;
}

printf STDERR "Perl %vd, Unicode %s\n", $^V, Unicode::UCD::UnicodeVersion();

while (my $line = <STDIN>) {
    chomp $line;
    my ($hex, $string) = split /\t/, $line, 2;
    next unless defined $string;
    my $class = eval { qr/\p{na=$string}/ };
    my $result;
    if (!defined $class) {
        $result = ":rejected";
    } elsif ($hex eq "-") {
        $result = ":accepted";
    } else {
        my $cp = hex($hex);
        if (!in_class($cp, $class)) {
            $result = ":no-match";
        } elsif (in_class($cp - 1, $class) || in_class($cp + 1, $class)) {
            $result = ":others";
        } else {
            $result = ":match";
        }
    }
    print "(", lisp_string($string), " $result)\n";
}
