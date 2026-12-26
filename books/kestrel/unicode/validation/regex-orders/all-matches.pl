#!/usr/bin/env perl
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the matches that Perl finds one after the other, with the
# modifier g, for each regular expression and each text of the file
# that generate.py writes.
#
# Usage: perl all-matches.pl < PATTERNS > RESULTS
#
# See generate.py for the lines of PATTERNS.  RESULTS has, for each
# line, one ACL2 object (number result ... result), where each result
# is the list of the matches in the text, each as (start end): nil if
# there is none.  The object is (number :rejected) for a pattern that
# Perl does not accept.

use strict;

while (my $line = <STDIN>) {
    chomp $line;
    my ($number, $pattern, @texts) = split /\t/, $line, -1;
    my $regex = eval { qr/$pattern/ };
    if (!defined $regex) {
        print "($number :rejected)\n";
        next;
    }
    my @results;
    for my $field (@texts) {
        my $text = substr($field, 1);
        my @matches;
        while ($text =~ /$regex/g) {
            push @matches, "($-[0] $+[0])";
        }
        push @results, @matches ? "(@matches)" : "nil";
    }
    print "($number @results)\n";
}
