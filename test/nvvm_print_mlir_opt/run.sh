#!/bin/bash
# In-tree mlir-opt backing for the async-composite printers (KCert #1649).
#
#   test/nvvm_print_mlir_opt/run.sh
#
# Compiles PrintKernels.v, which vm_computes print_async_composite
# (emit/AsyncCompositePrinter.v) for its nine instances (cp.async ring, wgmma
# two-ring with and without the epilogue) and checks that other instances
# print nothing.  Then decodes each printed kernel and runs the pinned
# mlir-opt (LLVM 22.1.8) on it: parse + verify, then a generic-form round
# trip.  Exits non-zero on the first failure.
#
# Prerequisite: the .vo files of analyses/staged (NvvmOps ... AsyncOpConsistency,
# AsyncWgmmaEpilogue) and emit/AsyncCompositePrinter.
# Environment: KC_W     worktree root holding analyses/, forms/ (and optionally spec/, theory/, emit/) (default: repo root)
#              KC_MAIN  checkout holding spec/, theory/, ... (default: KC_W)
#              KC_TOOLCHAIN  optional activate script for pinned toolchain
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
W=${KC_W:-$(cd "$here/../.." && pwd)}
M=${KC_MAIN:-$W}
# shellcheck disable=SC1090
if [ -n "${KC_TOOLCHAIN:-}" ] && [ -f "${KC_TOOLCHAIN}" ]; then
  source "${KC_TOOLCHAIN}" >/dev/null 2>&1
fi
command -v mlir-opt >/dev/null || { echo "pinned mlir-opt not found"; exit 1; }
mlir-opt --version | grep -q "22.1.8" || { echo "mlir-opt is not LLVM 22.1.8"; mlir-opt --version; exit 1; }

tmp=$(mktemp -d "${TMPDIR:-/tmp}/kc-nvvm-print.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
Q=()
# src/spec/ and src/emit/ come from KC_W when it holds them (a snapshot with
# its own build products), else from KC_MAIN.
for d in spec:Spec framework:Framework domains:Domains core:Core emit:Emit; do
  b=$M; if [ -d "$W/src/${d%%:*}" ]; then b=$W; fi
  Q+=(-Q "$b/src/${d%%:*}" "Kcert.${d##*:}")
done
Q+=(-Q "$W/src/analyses" Kcert.Analyses -Q "$W/src/forms" Kcert.Forms)
if [ "$M" != "$W" ]; then Q+=(-Q "$M/src/forms" Kcert.Forms); fi
(cd "$tmp" && rocq compile -w -default-output-directory "${Q[@]}" -o "$tmp/PrintKernels.vo" \
   "$here/PrintKernels.v" > "$tmp/compile.log") || { cat "$tmp/compile.log"; exit 1; }
python3 -I "$here/check_kernels.py" "$tmp"
