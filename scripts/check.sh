#!/usr/bin/env bash
# Rebuild the library, then fail on an unexpected axiom or missing endpoint.
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
report=$(lake env lean Audit.lean)
printf '%s\n' "$report"
expected=$(grep -c '^#print axioms ' Audit.lean)
printf '%s\n' "$report" | awk -v expected="$expected" '
  /depends on axioms:/ {
    n++
    if ($0 !~ /depends on axioms: \[propext, Classical[.]choice, Quot[.]sound\]$/) bad=1
  }
  END {
    if (bad || n != expected || n == 0) {
      print "Unexpected axiom report or endpoint count" > "/dev/stderr"
      exit 1
    }
  }'
