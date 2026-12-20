#!/usr/bin/env python3
"""Build KCert's verified Multi-GPU Collective native OCaml CLI (outputs/public/multigpu_core)."""
from pathlib import Path
import os
import resource
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
OUT_MGPU = ROOT / "outputs" / "multigpu"
OUT_PUBLIC = ROOT / "outputs" / "public"

def raise_stack_limit() -> None:
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))


def find_tool(name: str, env_var: str) -> str:
    override = os.environ.get(env_var)
    if override:
        path = Path(override).expanduser()
        if path.is_file():
            return str(path)
        raise SystemExit(f"{env_var}={override!r} does not exist")
    found = shutil.which(name)
    if found:
        return found
    for base_var, rel in (
        ("OPAMROOT", Path("kdv") / "bin" / name),
        ("KCERT_TOOLCHAIN_ROOT", Path("opam") / "kdv" / "bin" / name),
        ("KDSL_TOOLCHAIN_ROOT", Path("opam") / "kdv" / "bin" / name),
    ):
        base = os.environ.get(base_var)
        if base:
            candidate = Path(base).expanduser() / rel
            if candidate.is_file():
                return str(candidate)
    raise SystemExit(
        f"Required tool '{name}' not found on PATH; activate the KCert toolchain or set {env_var}"
    )


def coqproject_flags() -> list[str]:
    flags: list[str] = []
    for line in (ROOT / "_CoqProject").read_text(encoding="utf-8").splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] in ("-Q", "-R"):
            flags.extend(parts)
    return flags


def run(*args: str) -> None:
    subprocess.run(args, cwd=ROOT, check=True, preexec_fn=raise_stack_limit)


def needs_compile(v_path: Path) -> bool:
    vo_path = v_path.with_suffix(".vo")
    if not vo_path.exists():
        return True
    return v_path.stat().st_mtime > vo_path.stat().st_mtime


def main() -> None:
    rocq = find_tool("rocq", "KCERT_ROCQ")
    ocamlopt = find_tool("ocamlopt", "KCERT_OCAMLOPT")
    qflags = coqproject_flags()

    OUT_MGPU.mkdir(parents=True, exist_ok=True)
    OUT_PUBLIC.mkdir(parents=True, exist_ok=True)

    any_rebuilt = False
    for dep_v in (
        ROOT / "src" / "spec" / "ir" / "ShardedPipelineProgram.v",
        ROOT / "src" / "analyses" / "collective" / "CollectiveProtocolLib.v",
        ROOT / "src" / "analyses" / "collective" / "BoundedRingPipelineProtocol.v",
        ROOT / "src" / "analyses" / "collective" / "CollectiveKernelIR.v",
        ROOT / "src" / "analyses" / "collective" / "IbgdaCollectiveBridge.v",
        ROOT / "src" / "analyses" / "collective" / "HostStreamBankReuse.v",
        ROOT / "src" / "analyses" / "collective" / "DeviceEpochGraphReuse.v",
        ROOT / "src" / "analyses" / "collective" / "MultimemCollectiveBridge.v",
        ROOT / "src" / "analyses" / "collective" / "DualStreamOverlap.v",
        ROOT / "src" / "analyses" / "collective" / "ShardedFusionPass.v",
        ROOT / "src" / "analyses" / "collective" / "GenericTileFusion.v",
        ROOT / "src" / "emit" / "MultiGpuCollectivePrinter.v",
        ROOT / "src" / "emit" / "CollectiveSyncAtoms.v",
        ROOT / "src" / "extract" / "Extraction.v",
        ROOT / "src" / "emit" / "MultiGpuKernelEmitter.v",
        ROOT / "src" / "emit" / "MultiGpuFusedKernels.v",
        ROOT / "src" / "emit" / "MultiGpuHopperKernels.v",
        ROOT / "src" / "emit" / "CollectiveIrPrinter.v",
    ):
        if any_rebuilt or needs_compile(dep_v):
            run(rocq, "c", *qflags, str(dep_v.relative_to(ROOT)))
            any_rebuilt = True

    export_v = ROOT / "src" / "extract" / "MultiGpuExport.v"
    run(rocq, "c", *qflags, str(export_v.relative_to(ROOT)))

    core_mli = OUT_MGPU / "kcert_multigpu_core.mli"
    core_ml = OUT_MGPU / "kcert_multigpu_core.ml"
    cli_ml = ROOT / "src" / "extract" / "multigpu" / "multigpu_cli.ml"
    cli_copy = OUT_MGPU / "multigpu_cli.ml"
    shutil.copyfile(cli_ml, cli_copy)

    if core_mli.exists():
        run(ocamlopt, "-I", str(OUT_MGPU), "-c", str(core_mli))
    run(ocamlopt, "-I", str(OUT_MGPU), "-c", str(core_ml))
    run(ocamlopt, "-I", str(OUT_MGPU), "-c", str(cli_copy))

    binary = OUT_PUBLIC / "multigpu_core"
    run(
        ocamlopt,
        "-I",
        str(OUT_MGPU),
        "unix.cmxa",
        str(OUT_MGPU / "kcert_multigpu_core.cmx"),
        str(OUT_MGPU / "multigpu_cli.cmx"),
        "-o",
        str(binary),
    )
    os.chmod(binary, 0o755)
    print(f"Built verified Multi-GPU CLI: {binary}")


if __name__ == "__main__":
    main()
