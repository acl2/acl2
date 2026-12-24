<?php
# Unicode Library
#
# Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
#
# License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
#
# Author: Eric McCarthy (bendyarm on GitHub)

# Write the first match that PCRE2 finds, through the function
# preg_match of PHP, for each regular expression and each text of the
# file that generate.py writes.
#
# Usage: php first-matches.php < PATTERNS > RESULTS
#
# See first-matches.pl for the two files.

while (($line = fgets(STDIN)) !== false) {
    $fields = explode("\t", rtrim($line, "\n"));
    $number = $fields[0];
    // The patterns have no tilde.
    $regex = "~" . $fields[1] . "~";
    $results = [];
    for ($i = 2; $i < count($fields); $i++) {
        $text = substr($fields[$i], 1);
        $found = @preg_match($regex, $text, $match, PREG_OFFSET_CAPTURE);
        if ($found === false) {
            $results = [":rejected"];
            break;
        }
        if ($found) {
            $start = $match[0][1];
            $end = $start + strlen($match[0][0]);
            $results[] = "($start $end)";
        } else {
            $results[] = "nil";
        }
    }
    echo "($number " . implode(" ", $results) . ")\n";
}
