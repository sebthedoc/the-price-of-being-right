#!/bin/sh
# Build the modules of this folder in dependency order, one Lean process at a time.
# usage: sh build.sh MATHLIB_PROJECT [--check]
# MATHLIB_PROJECT: a Lake project with Mathlib already built (Lean v4.36.0).
# --check: afterwards run leanchecker on the modules other than the box modules R_*.
set -eu
src=$(cd "$(dirname "$0")/lean" && pwd)
proj=$(cd "$1" && pwd)
out=$(mktemp -d "${TMPDIR:-.}/hotelling-build.XXXXXX")
cp "$src"/*.lean "$out"/
cd "$proj"
LP="$out:$(lake env printenv LEAN_PATH)"
while read -r m; do
  echo "build $m"
  lake env env LEAN_PATH="$LP" lean -R "$out" -o "$out/$m.olean" "$out/$m.lean"
done < "$src/../order.txt"
if [ "${2:-}" = "--check" ]; then
  grep -v '^R_' "$src/../order.txt" | while read -r m; do
    echo "leanchecker $m"
    lake env env LEAN_PATH="$LP" leanchecker "$m"
  done
fi
echo "done; build products are in $out"
