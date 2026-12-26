// Unicode Library
//
// Copyright (C) 2026 Kestrel Institute (http://www.kestrel.edu)
//
// License: A 3-clause BSD license. See the LICENSE file distributed with ACL2.
//
// Author: Eric McCarthy (bendyarm on GitHub)

// Write the matches that the method FindAllStringIndex of the package
// regexp of Go finds for each regular expression and each text of the
// file that generate.py writes.
//
// Usage: go run all-matches.go < PATTERNS > RESULTS
//
// See all-matches.pl for the two files.

package main

import (
	"bufio"
	"fmt"
	"os"
	"regexp"
	"strings"
)

func main() {
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(make([]byte, 1<<20), 1<<20)
	out := bufio.NewWriter(os.Stdout)
	defer out.Flush()
	for in.Scan() {
		fields := strings.Split(in.Text(), "\t")
		number := fields[0]
		regex, err := regexp.Compile(fields[1])
		if err != nil {
			fmt.Fprintf(out, "(%s :rejected)\n", number)
			continue
		}
		fmt.Fprintf(out, "(%s", number)
		for _, field := range fields[2:] {
			matches := regex.FindAllStringIndex(field[1:], -1)
			if matches == nil {
				fmt.Fprint(out, " nil")
				continue
			}
			fmt.Fprint(out, " (")
			for i, match := range matches {
				if i > 0 {
					fmt.Fprint(out, " ")
				}
				fmt.Fprintf(out, "(%d %d)", match[0], match[1])
			}
			fmt.Fprint(out, ")")
		}
		fmt.Fprint(out, ")\n")
	}
}
