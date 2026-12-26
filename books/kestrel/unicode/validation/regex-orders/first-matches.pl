#!/usr/bin/env perl
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the first match that Perl finds for each regular expression
# and each text of the file that generate.py writes.
#
# Usage: perl first-matches.pl < PATTERNS > RESULTS
#
# See generate.py for the lines of PATTERNS.  RESULTS has, for each
# line, one ACL2 object (number result ... result), where each result
# is nil, for no match, or (start end), the positions of the first
# match.  If the pattern has capturing groups, the two positions are
# followed by one item for each group, in the order of their numbers:
# (start end) for the stretch that the group has, or nil if it has
# none.  The object is (number :rejected) for a pattern that Perl
# does not accept.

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
        if ($text =~ $regex) {
            my $groups = "";
            for my $k (1 .. $#+) {
                $groups .= defined $-[$k] ? " ($-[$k] $+[$k])" : " nil";
            }
            push @results, "($-[0] $+[0]$groups)";
        } else {
            push @results, "nil";
        }
    }
    print "($number @results)\n";
}
