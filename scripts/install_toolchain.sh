#!/usr/bin/env bash
# Install the recorded Linux tools in a directory chosen by the caller.
set -euo pipefail

phase=${1:-all}
case "$phase" in proof|llvm|python|configure|all) ;; *) echo "Usage: $0 [proof|llvm|python|configure|all]" >&2; exit 2 ;; esac
repo=$(cd "$(dirname "$0")/.." && pwd)
prefix=${KCERT_TOOLCHAIN_ROOT:-"$HOME/.local/share/kcert-toolchains"}
prefix=$(python3 -c 'import pathlib,sys; print(pathlib.Path(sys.argv[1]).expanduser().resolve())' "$prefix")
jobs=${KCERT_JOBS:-8}
cuda=${KCERT_CUDA_ROOT:-/usr/local/cuda-12.3}
mkdir -p "$prefix"/{bin,downloads,src,build,tmp}
export TMPDIR="$prefix/tmp"

download() {
    local url=$1 filename=$2 digest=$3
    if ! test -f "$filename" || ! echo "$digest  $filename" | sha256sum --check --status; then
        curl --fail --location --retry 3 "$url" --output "$filename.part"
        echo "$digest  $filename.part" | sha256sum --check
        mv "$filename.part" "$filename"
    fi
}

install_proof() {
    download https://github.com/ocaml/opam/releases/download/2.6.0/opam-2.6.0-x86_64-linux \
        "$prefix/downloads/opam-2.6.0-x86_64-linux" \
        a59184447f881005dae70b2ae455c3a7e9549834a41c635c49a5a28235eca758
    install -m 755 "$prefix/downloads/opam-2.6.0-x86_64-linux" "$prefix/bin/opam"
    export OPAMROOT="$prefix/opam"
    local sandbox=()
    if test "${KCERT_OPAM_NO_SANDBOX:-0}" = 1; then sandbox=(--disable-sandboxing); fi
    if ! test -f "$OPAMROOT/config"; then
        "$prefix/bin/opam" init --bare --no-setup --yes "${sandbox[@]}" default https://opam.ocaml.org
    elif test "${KCERT_OPAM_NO_SANDBOX:-0}" = 1; then
        "$prefix/bin/opam" init --reinit --bare --no-setup --yes --disable-sandboxing
    fi
    if ! "$prefix/bin/opam" switch list --short | grep -Fxq kcert; then
        "$prefix/bin/opam" switch create kcert ocaml-base-compiler.4.14.2 --yes --jobs="$jobs"
    fi
    "$prefix/bin/opam" repository add rocq-released https://rocq-prover.org/opam/released --switch=kcert --yes
    "$prefix/bin/opam" install --switch=kcert --yes --jobs="$jobs" \
        rocq-core.9.1.1 rocq-stdlib.9.1.0 coq-flocq.4.2.2 dune.3.23.1
    printf '%s\n' '#!/bin/sh' 'exec rocq makefile "$@"' > "$prefix/bin/coq_makefile"
    chmod 755 "$prefix/bin/coq_makefile"
    "$prefix/bin/opam" switch export --switch=kcert "$prefix/opam-switch.export"
}

install_llvm() {
    local archive="$prefix/downloads/llvm-project-22.1.8.src.tar.xz"
    download https://github.com/llvm/llvm-project/releases/download/llvmorg-22.1.8/llvm-project-22.1.8.src.tar.xz \
        "$archive" 922f1817a0df7b1489272d18134ee0087a8b068828f87ac63b9861b1a9965888
    if ! test -f "$prefix/src/llvm-project-22.1.8.src/.kcert-extracted"; then
        tar -xJf "$archive" -C "$prefix/src"
        touch "$prefix/src/llvm-project-22.1.8.src/.kcert-extracted"
    fi
    cmake -S "$prefix/src/llvm-project-22.1.8.src/llvm" -B "$prefix/build/llvm" -G Ninja \
        -DCMAKE_BUILD_TYPE=Release -DLLVM_ENABLE_PROJECTS=mlir \
        '-DLLVM_TARGETS_TO_BUILD=Native;NVPTX' -DLLVM_ENABLE_ASSERTIONS=ON \
        -DMLIR_ENABLE_CUDA_RUNNER=OFF -DCMAKE_INSTALL_PREFIX="$prefix/llvm"
    cmake --build "$prefix/build/llvm" --target mlir-opt llc --parallel "$jobs"
    # These tools have no LLVM shared-library dependency in this static build.
    mkdir -p "$prefix/llvm/bin"
    install -m 755 "$prefix/build/llvm/bin/mlir-opt" "$prefix/llvm/bin/mlir-opt"
    install -m 755 "$prefix/build/llvm/bin/llc" "$prefix/llvm/bin/llc"
    cp "$prefix/src/llvm-project-22.1.8.src/llvm/LICENSE.TXT" "$prefix/llvm/LICENSE.TXT"
}

install_python() {
    python3 -m venv "$prefix/python"
    "$prefix/python/bin/python" -m pip install numpy==1.26.4
}

configure() {
    python3 - "$repo" "$prefix" "$cuda" <<'PY'
import json, pathlib, shlex, sys
repo, prefix, cuda = map(pathlib.Path, sys.argv[1:])
pins = json.loads((repo / 'docs/toolchain_pins.json').read_text())
pins['paths'] = {'mlir_opt': str(prefix / 'llvm/bin/mlir-opt'),
                 'llc': str(prefix / 'llvm/bin/llc'), 'ptxas': str(cuda / 'bin/ptxas')}
# Pin the installed backend tools by content (#550); the backend checks these hashes.
import hashlib
pins['sha256'] = {name: hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() for name, path in (
    ('mlir_opt', pins['paths']['mlir_opt']), ('ptxas', pins['paths']['ptxas']), ('cuobjdump', str(cuda / 'bin/cuobjdump')))}
(prefix / 'toolchain_pins.json').write_text(json.dumps(pins, indent=2) + '\n')
q = lambda p: shlex.quote(str(p))
activation = '\n'.join([
    '# Source this file in each shell that builds or runs KCert.',
    'export KCERT_TOOLCHAIN_ROOT=' + q(prefix),
    'export OPAMROOT=' + q(prefix / 'opam'),
    'eval "$(' + q(prefix / 'bin/opam') + ' env --switch=kcert --set-switch --shell=sh)"',
    '. ' + q(prefix / 'python/bin/activate'),
    'export PATH=' + q(str(prefix / 'bin') + ':' + str(prefix / 'llvm/bin') + ':' + str(cuda / 'bin')) + ':"$PATH"',
    'export KCERT_TOOLCHAIN_PINS=' + q(prefix / 'toolchain_pins.json'),
    'export TMPDIR=' + q(prefix / 'tmp'), ''])
(prefix / 'activate').write_text(activation)
print('Activate with: . ' + q(prefix / 'activate'))
PY
}

if test "$(uname -s)-$(uname -m)" != Linux-x86_64; then
    echo 'This installer supports Linux x86_64. See docs/INSTALLATION.md for its prerequisites.' >&2
    exit 1
fi
case "$phase" in
    proof) install_proof ;;
    llvm) install_llvm ;;
    python) install_python ;;
    configure) configure ;;
    all) install_proof; install_llvm; install_python; configure ;;
esac
