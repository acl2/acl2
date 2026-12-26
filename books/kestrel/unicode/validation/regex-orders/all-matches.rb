#!/usr/bin/env ruby
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the matches that the method scan of Ruby finds for each
# regular expression and each text of the file that generate.py writes.
#
# Usage: ruby all-matches.rb < PATTERNS > RESULTS
#
# See all-matches.pl for the two files.

# Without the warnings about the patterns.
$VERBOSE = nil

STDIN.each_line do |line|
  fields = line.chomp("\n").split("\t", -1)
  number = fields[0]
  begin
    regex = Regexp.new(fields[1])
  rescue RegexpError
    puts "(#{number} :rejected)"
    next
  end
  results = fields[2..].map do |field|
    matches = []
    field[1..].scan(regex) do
      matches << "(#{$~.begin(0)} #{$~.end(0)})"
    end
    matches.empty? ? "nil" : "(#{matches.join(' ')})"
  end
  puts "(#{number} #{results.join(' ')})"
end
