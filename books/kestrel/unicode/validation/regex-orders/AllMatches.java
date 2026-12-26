// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

// Write the matches that the method find of the class
// java.util.regex.Matcher finds one after the other for each regular
// expression and each text of the file that generate.py writes.
//
// Usage: java AllMatches.java < PATTERNS > RESULTS
//
// See all-matches.pl for the two files.

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.nio.charset.StandardCharsets;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import java.util.regex.PatternSyntaxException;

public class AllMatches {
    public static void main(String[] args) throws IOException {
        BufferedReader in = new BufferedReader(
            new InputStreamReader(System.in, StandardCharsets.US_ASCII));
        PrintStream out = new PrintStream(System.out, false, "US-ASCII");
        String line;
        while ((line = in.readLine()) != null) {
            String[] fields = line.split("\t", -1);
            StringBuilder results = new StringBuilder("(" + fields[0]);
            Pattern regex;
            try {
                regex = Pattern.compile(fields[1]);
            } catch (PatternSyntaxException e) {
                out.println(results + " :rejected)");
                continue;
            }
            for (int i = 2; i < fields.length; i++) {
                Matcher matcher = regex.matcher(fields[i].substring(1));
                StringBuilder matches = new StringBuilder();
                while (matcher.find()) {
                    if (matches.length() > 0) {
                        matches.append(" ");
                    }
                    matches.append("(" + matcher.start() + " "
                                   + matcher.end() + ")");
                }
                if (matches.length() > 0) {
                    results.append(" (" + matches + ")");
                } else {
                    results.append(" nil");
                }
            }
            out.println(results + ")");
        }
        out.flush();
    }
}
