#!/usr/bin/env ruby
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the first match that the class Regexp of Ruby finds for each
# regular expression and each text of the file that generate.py writes.
#
# Usage: ruby first-matches.rb < PATTERNS > RESULTS
#
# See first-matches.pl for the two files.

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
    match = regex.match(field[1..])
    match ? "(#{match.begin(0)} #{match.end(0)})" : "nil"
  end
  puts "(#{number} #{results.join(' ')})"
end
