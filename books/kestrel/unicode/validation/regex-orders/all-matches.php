<?php
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the matches that PCRE2 finds one after the other, through the
# function preg_match_all of PHP, for each regular expression and each
# text of the file that generate.py writes.
#
# Usage: php all-matches.php < PATTERNS > RESULTS
#
# See all-matches.pl for the two files.

while (($line = fgets(STDIN)) !== false) {
    $fields = explode("\t", rtrim($line, "\n"));
    $number = $fields[0];
    // The patterns have no tilde.
    $regex = "~" . $fields[1] . "~";
    $results = [];
    for ($i = 2; $i < count($fields); $i++) {
        $text = substr($fields[$i], 1);
        $found = @preg_match_all($regex, $text, $match,
                                 PREG_OFFSET_CAPTURE);
        if ($found === false) {
            $results = [":rejected"];
            break;
        }
        $matches = [];
        foreach ($match[0] as $one) {
            $start = $one[1];
            $end = $start + strlen($one[0]);
            $matches[] = "($start $end)";
        }
        $results[] = $matches ? "(" . implode(" ", $matches) . ")" : "nil";
    }
    echo "($number " . implode(" ", $results) . ")\n";
}
