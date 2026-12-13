#!/bin/sh
# Run `sh verify.sh` with Lean 4.36.0 (mise or elan) and Git.
# For a second replay, set LEAN4LEAN to a lean4lean executable for this toolchain.
set -eu
if [ "$#" -ne 0 ]; then
  echo "Usage: sh verify.sh" >&2
  exit 2
fi
cd "$(dirname "$0")"
if command -v mise >/dev/null 2>&1; then
  run_lake() { mise exec lean@4.36.0 -- lake "$@"; }
else
  run_lake() { lake "$@"; }
fi
run_lake env true
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  run_lake exe cache get
fi
run_lake build
run_lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Audit.olean Audit.lean

# Lean 4.36 can unmap one import environment while another worker is
# loading it. Isolate each module in its own checker process.
set -- Audit Martinet MartinetBase MartinetCirculant MartinetCriterion MartinetData \
  MartinetGraded MartinetInertia MartinetProgression MartinetSigns MartinetSteps \
  MartinetWords TowerTermination PaperLib.NumberTheory.Iwasawa.TwoHilbertField \
  TauCeti.NumberTheory.Multiquadratic.GenusField \
  TauCeti.NumberTheory.Multiquadratic.Quadratic.TwoRank
replay() {
  checker=$1
  shift
  printf '%s\n' "$@" | run_lake env xargs -P "${REPLAY_JOBS:-3}" -n 1 "$checker" -v
}
replay leanchecker "$@"
if [ -n "${LEAN4LEAN:-}" ]; then
  replay "$LEAN4LEAN" "$@"
fi
