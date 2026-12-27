#!/bin/sh
# Stores one passed check in the branch lean-passes, as an empty-sized record: keep_pass.sh NAME-OR-FILE [DIR]
# Several jobs write at the same moment, so a refused write (the branch moved) is tried again.
name=$(basename "$1"); dir=${2:-passes}
url="repos/$GITHUB_REPOSITORY/contents/$dir/$name"
body=$( { [ -f "$1" ] && cat "$1" || echo "$name"; } | base64 | tr -d '\n')
for i in 1 2 3 4 5 6 7 8; do
  gh api "$url?ref=lean-passes" >/dev/null 2>&1 && exit 0
  gh api -X PUT "$url" -f branch=lean-passes -f message="pass $name [run $GITHUB_RUN_ID]" -f content="$body" >/dev/null 2>&1 && exit 0
  sleep $(( i * 2 + $(od -An -N1 -tu1 /dev/urandom) % 5 ))
done
exit 1
