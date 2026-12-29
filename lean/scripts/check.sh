#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Local source-hygiene and build verification script for LatticeVolumesIllumination.
set -euo pipefail

project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$project_dir"

echo "==> Checking for forbidden proof holes and escape hatches (excluding RegistryChallenge.lean for sorry)"
if rg --hidden --no-ignore -n -w --glob '*.lean' \
    --glob '!.lake/**' --glob '!.git/**' --glob '!RegistryChallenge.lean' \
    'sorry|admit|sorryAx|native_decide|implemented_by|extern|unsafe|debug[.]skipKernelTC|csimp' .; then
  echo "ERROR: forbidden proof construct found in local Lean sources." >&2
  exit 1
fi

echo "==> Checking for custom axioms across all local Lean sources (including RegistryChallenge.lean)"
if rg --hidden --no-ignore -n -w --glob '*.lean' \
    --glob '!.lake/**' --glob '!.git/**' \
    '^\s*axiom\b|\badmit\b|\bsorryAx\b|\bnative_decide\b|\bimplemented_by\b|\bextern\b|\bunsafe\b|debug[.]skipKernelTC|\bcsimp\b' .; then
  echo "ERROR: custom axiom or forbidden escape hatch found." >&2
  exit 1
fi

echo "==> Building LatticeVolumesIllumination and RegistrySolution"
lake build LatticeVolumesIllumination RegistrySolution

echo "==> Verifying axiom dependencies with PrintAxioms.lean"
lake env lean PrintAxioms.lean

echo "PASS: source hygiene, build, and axiom checks succeeded."
