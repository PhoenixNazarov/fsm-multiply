#!/bin/bash
# Runs every system of benchmark/systems in its own JVM with a time limit; results go to benchmark/results.jsonl.
# usage: benchmark/run_all.sh <bench.jar> [seconds]
JAR=$1; LIMIT=${2:-600}
cd "$(dirname "$0")"
: > results.jsonl
for f in systems/*.json; do
  s=$(basename "$f" .json)
  start=$(date +%s)
  line=$(timeout "$LIMIT" java -Xmx6g -cp "$JAR" BenchKt run "$f" 2>/dev/null | grep '^RESULT ' | sed 's/^RESULT //')
  [ -z "$line" ] && line="{\"system\": \"$s\", \"status\": \"timeout\", \"limit_s\": $LIMIT}"
  echo "$line" >> results.jsonl
  echo "$s $(( $(date +%s) - start ))s $(echo "$line" | cut -c1-160)"
done
