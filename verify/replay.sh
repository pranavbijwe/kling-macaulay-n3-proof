#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Running exact pure-stdlib Python verification suite ==="
python3 -B verify/verify_macaulay_n3.py

echo ""
echo "=== 2. Type-checking standalone zero-Mathlib Lean 4 formalization ==="
if command -v lean >/dev/null 2>&1; then
    lean --version
    lean lean/KlingMacaulayN3.lean
    echo "Lean 4 type-check: PASS (0 errors)"
else
    echo "ERROR: lean not found in PATH" >&2
    exit 1
fi

echo ""
echo "=== REPLAY COMPLETE: ALL CHECKS PASSED ==="
