#!/usr/bin/env perl
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the scalar values that Perl matches with \p{...} for each name
# of a file of names of properties and of their values.
#
# Usage: perl perl-properties.pl [PROPERTY ...] < NAMES > ENTRIES
#
# NAMES is the file that the function write-regex-property-names of
# compare-regex-properties.lisp writes: on each line a name alone, or
# the name of a property, a tab and the name of a value.  If there are
# arguments, only the lines with a value whose property is one of them
# are read.  ENTRIES has, for each line that is read, one ACL2 object
# in the form of the program regex-properties of the directory
# rust-regex: (name value :rejected) if Perl does not accept the name,
# and otherwise (name value (first . last) ...), with the ranges of the
# scalar values that match, in increasing order.  The value is nil for
# a name alone.  The version of Unicode of the tables of Perl is
# written on the standard error.
#
# The class is matched one character at a time: Perl 5.38.2 stops with
# an internal error on a repetition of a class that no code point is
# in, such as \p{ccc=133}+ (issue 22094 of Perl, which is closed).

use strict;
use warnings;
no warnings 'utf8';
use Unicode::UCD;

my %wanted = map { $_ => 1 } @ARGV;

sub lisp_string {
    my ($string) = @_;
    $string =~ s/\\/\\\\/g;
    $string =~ s/"/\\"/g;
    return "\"$string\"";
}

# The scalar values in order, and a string of one character for each.
my @scalars = (0 .. 0xD7FF, 0xE000 .. 0x10FFFF);
my @characters = map { chr } @scalars;

my ($accepted, $rejected) = (0, 0);
while (my $line = <STDIN>) {
    chomp $line;
    next if $line eq '';
    my ($name, $value) = split /\t/, $line, 2;
    next if %wanted && !(defined $value && $wanted{$name});
    my $class = defined $value ? "\\p{$name=$value}" : "\\p{$name}";
    my $printed = defined $value ? lisp_string($value) : 'nil';
    my $regex = eval { no warnings; qr/$class/ };
    if (!defined $regex) {
        $rejected++;
        print '(', lisp_string($name), " $printed :rejected)\n";
        next;
    }
    $accepted++;
    my @ranges;
    my ($first, $last);
    for my $index (0 .. $#scalars) {
        next unless $characters[$index] =~ $regex;
        my $cp = $scalars[$index];
        if (defined $last && $cp == $last + 1 && $cp != 0xE000) {
            $last = $cp;
            next;
        }
        push @ranges, "($first . $last)" if defined $last;
        ($first, $last) = ($cp, $cp);
    }
    push @ranges, "($first . $last)" if defined $last;
    print '(', lisp_string($name), " $printed", map({ " $_" } @ranges), ")\n";
}
my $version = Unicode::UCD::UnicodeVersion();
print STDERR "$accepted names accepted, $rejected rejected, ",
    "Unicode $version\n";
