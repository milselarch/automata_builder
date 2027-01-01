#!/usr/bin/env bash
# Build the single-tape compilation specification + audit its proofs.
#
# * `SingleTapeCompilation.lean` must type-check (it is Lean-core only);
# * none of the theorems may depend on `sorryAx`;
# * the file must contain no `sorry` at all: the refinement obligation to
#   `compile_tapes` is *stated* as the predicate `EmitsTableOf`, not asserted.
set -euo pipefail
cd "$(dirname "$0")/../lean"

lake build AutomataBuilder.SingleTapeCompilation AutomataBuilder.SingleTapeCompilationTable \
    AutomataBuilder.SingleTapeCompilationCoverage AutomataBuilder.SingleTapeCompilationRemap \
    AutomataBuilder.SingleTapeCompilationEmit AutomataBuilder.SingleTapeCompilationModelCode

out=$(lake env lean AutomataBuilder/SingleTapeCompilationAudit.lean)
echo "$out"
if grep -q 'sorryAx' <<<"$out"; then
  echo "::error::A proved theorem in AutomataBuilder.SingleTapeCompilation depends on sorryAx"
  exit 1
fi

# the coverage development must be completely sorry-free as well
cov=$(lake env lean AutomataBuilder/SingleTapeCompilationCoverageAudit.lean)
echo "$cov"
if grep -q 'sorryAx' <<<"$cov"; then
  echo "::error::A theorem in AutomataBuilder.SingleTapeCompilationCoverage depends on sorryAx"
  exit 1
fi

# the emitted-table development must be completely sorry-free
tbl=$(lake env lean AutomataBuilder/SingleTapeCompilationTableAudit.lean)
echo "$tbl"
if grep -q 'sorryAx' <<<"$tbl"; then
  echo "::error::A theorem in AutomataBuilder.SingleTapeCompilationTable depends on sorryAx"
  exit 1
fi

# the implementation-level connection (remap, loop folds, end-to-end theorem)
mc=$(lake env lean AutomataBuilder/SingleTapeCompilationModelCodeAudit.lean)
echo "$mc"
if grep -q 'sorryAx' <<<"$mc"; then
  echo "::error::A theorem in the implementation-level connection depends on sorryAx"
  exit 1
fi

sorries=$(cat AutomataBuilder/SingleTapeCompilation.lean \
    AutomataBuilder/SingleTapeCompilationTable.lean \
    AutomataBuilder/SingleTapeCompilationCoverage.lean \
    AutomataBuilder/SingleTapeCompilationRemap.lean \
    AutomataBuilder/SingleTapeCompilationEmit.lean \
    AutomataBuilder/SingleTapeCompilationModelCode.lean | grep -cE '^[[:space:]]*sorry[[:space:]]*$' || true)
if [ "$sorries" -ne 0 ]; then
  echo "::error::expected no 'sorry' in the compilation development, found $sorries"
  exit 1
fi
echo "OK: every theorem is sorry-free; the refinement obligation is stated, not assumed"
