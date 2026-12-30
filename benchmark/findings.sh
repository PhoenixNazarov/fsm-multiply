#!/bin/bash
# Runs src/Findings.kt on every system; the table goes to benchmark/FINDINGS.md, the numbers to findings.jsonl.
# usage: benchmark/findings.sh <jar with FindingsKt> [seconds per system]
JAR=$1; LIMIT=${2:-300}
cd "$(dirname "$0")"
one() { timeout "$LIMIT" java -Xmx6g -DmaxCases=${2:-4000000} -cp "$JAR" FindingsKt "$1" 2>/dev/null | grep '^STAT ' | sed 's/^STAT //'; }
export -f one; export JAR LIMIT
{ ls systems/*.json | xargs -P 3 -I{} bash -c 'one {}'
  for f in diesel_source diesel_reduced diesel_corrected; do one diesel/$f.json $([ $f = diesel_source ] && echo 1000 || echo 30000000) & done; wait; } | sort > findings.jsonl
python3 tools/findings_table.py findings.jsonl > FINDINGS.md
