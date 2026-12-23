#!/bin/bash
set -eu
cd "$(dirname "$0")"
if [ -d "$HOME/.elan/bin" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
    echo 'Lake was not found. See the Lean 4 and Elan installation instructions in README.md.' >&2
    exit 1
fi
if ! git --version; then
    echo 'Install Git (on macOS, the Apple command line tools) and rerun this script.' >&2
    exit 1
fi
echo 'Preparing Mathlib for this project. Internet access is required.'
lake exe cache get YoungAnalysis.lean
bash verificar.sh
