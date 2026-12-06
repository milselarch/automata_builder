#!/usr/bin/env bash
# Build *every* Lean module of the project.
#
# Why this exists: the lakefile declares `defaultTargets = ["AutomataBuilder"]`, and
# `AutomataBuilder` is *also* the name of the root module `lean/AutomataBuilder.lean`,
# which imports only `AutomataBuilder.Funs`.  Lake resolves the default target to that
# module, so plain `lake build` (or `lake-here build`) builds the `Funs` import closure
# (1801 jobs) and silently skips the hand-written specification modules that nothing
# imports -- e.g. `AutomataBuilder.SingleTapeCompilationModelCode`,
# `AutomataBuilder.TapeOverlapsSpecs`, `AutomataBuilder.IteratorCollectSpecs`.
#
# Building all 79 modules is 1874 jobs.  Use this script (or `lean-mod` for one module)
# as the authoritative check before committing.
set -euo pipefail
cd "$(dirname "$0")/../lean"

mods=$(find AutomataBuilder -maxdepth 1 -name '*.lean' -printf '%f\n' \
       | sed -e 's/\.lean$//' -e 's/^/AutomataBuilder./' | sort)
n=$(printf '%s\n' "$mods" | wc -l)
echo "building $n modules"
# shellcheck disable=SC2086
lake build $mods
echo "all $n modules built"
