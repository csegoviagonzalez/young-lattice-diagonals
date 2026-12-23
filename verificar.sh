#!/bin/bash
set -eu
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then export PATH="$HOME/.elan/bin:$PATH"; fi
echo "Lean and Mathlib verification"
lake env lean --version
case "$(lake env lean --version)" in
  *"version 4.37.1,"*) ;;
  *) echo "Lean 4.37.1 is required"; exit 1 ;;
esac
out=.lake/build/lib/lean
mkdir -p "$out"
for mod in YoungLattice YoungAnalysis Bridge Audit; do
    echo "Compiling $mod.lean"
    lake env lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean"
    echo "$mod.lean OK"
done
echo "All four modules passed."
