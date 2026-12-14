"""Locate the backend tools and record which ones a build trusted.

A pins file records versions and flags and may name host paths. Named paths are hints: they win over discovery
when they exist on this host and are skipped when they do not. (The tracked ``docs/toolchain_pins.json`` keeps
its bytes because recipes and receipts record its sha256; removing its host paths is a separate re-pin.)

Resolution, first match wins:

* ``mlir_opt`` / ``llc``: ``KCERT_MLIR_OPT`` / ``KCERT_LLC``, then the pins ``paths``, then ``mlir-opt-22`` /
  ``llc-22`` on ``PATH``, then ``/usr/lib/llvm-22/bin``, then unversioned ``mlir-opt`` / ``llc`` on ``PATH``.
  KCert accepts LLVM/MLIR 22.x only: the printed MLIR syntax changes across major versions, so other majors are
  refused.
* ``ptxas``: ``KCERT_PTXAS``, the pins ``paths``, ``CUDA_HOME`` / ``CUDA_PATH``, NVIDIA's ``nvidia-cuda-nvcc-cu12``
  wheel, ``/usr/local/cuda``, then ``PATH``. libdevice is the one in the ptxas toolkit root
  (``<root>/nvvm/libdevice/libdevice.10.bc``), the root the backend passes to ``mlir-opt``.
* ``cuobjdump``: ``KCERT_CUOBJDUMP``, the pins ``paths``, the resolved ptxas's sibling, ``CUDA_HOME`` /
  ``CUDA_PATH``, NVIDIA's ``nvidia-cuda-cuobjdump`` wheel, ``/usr/local/cuda``, then ``PATH``.

A path named in the environment that does not exist is an error, never a silent fall-through.

Tool contents are recorded, not enforced: :func:`record_tools` hashes each tool and marks it ``tested`` (its
sha256 is in the target profile's tested set, or the pins declare it) or ``untested``. With
``KCERT_STRICT_TOOLCHAIN=1`` an untested tool or a version other than the pinned one is refused, as before.
"""
from __future__ import annotations

import importlib.util
import os
from pathlib import Path
import re
import shutil
from typing import Any, Callable, Iterable

ROOT = Path(__file__).resolve().parents[1]
BUNDLED_PINS = Path(__file__).resolve().parent / 'toolchain_pins.json'


def default_pins_path() -> Path:
    """Resolve the default toolchain pins file: env override, repo docs/, or wheel-bundled runtime/ copy."""
    env = os.environ.get('KCERT_TOOLCHAIN_PINS')
    if env:
        return Path(env).expanduser().resolve()
    repo_pins = ROOT / 'docs/toolchain_pins.json'
    if repo_pins.is_file():
        return repo_pins.resolve()
    if BUNDLED_PINS.is_file():
        return BUNDLED_PINS.resolve()
    return repo_pins.resolve()


PINS = default_pins_path()

LLVM_MAJOR = 22
PTXAS_FLOOR = (12, 3)
STRICT_ENV = 'KCERT_STRICT_TOOLCHAIN'
TOOLS = ('mlir_opt', 'llc', 'ptxas', 'cuobjdump')
ENV_OVERRIDES = {'mlir_opt': 'KCERT_MLIR_OPT', 'llc': 'KCERT_LLC', 'ptxas': 'KCERT_PTXAS',
                 'cuobjdump': 'KCERT_CUOBJDUMP'}
_LLVM_NAMES = {'mlir_opt': 'mlir-opt', 'llc': 'llc'}
# Wheel layouts: nvidia-cuda-nvcc-cu12 installs nvidia/cuda_nvcc/{bin/ptxas,nvvm/libdevice};
# nvidia-cuda-cuobjdump (CUDA 13.x) installs nvidia/cu13/bin/cuobjdump.
_WHEEL_DIRS = {'ptxas': ('cuda_nvcc/bin', 'cu12/bin'), 'cuobjdump': ('cuda_cuobjdump/bin', 'cu13/bin', 'cu12/bin')}
LIBDEVICE = Path('nvvm/libdevice/libdevice.10.bc')
INSTALL_HINT = {
    'mlir_opt': 'install LLVM/MLIR 22.x (for example the mlir-22-tools package from apt.llvm.org) '
                'or set KCERT_MLIR_OPT to its mlir-opt',
    'llc': 'install LLVM 22.x with the NVPTX target (for example the llvm-22 package from apt.llvm.org) '
           'or set KCERT_LLC to its llc',
    'ptxas': 'pip install "nvidia-cuda-nvcc-cu12>=12.3", set CUDA_HOME to a CUDA >= 12.3 toolkit, '
             'or set KCERT_PTXAS',
    'cuobjdump': 'pip install nvidia-cuda-cuobjdump, set CUDA_HOME to a CUDA >= 12.3 toolkit, '
                 'or set KCERT_CUOBJDUMP',
}


class ToolchainError(ValueError):
    """A backend tool is missing, has an unsupported version, or (strict mode) is not a tested build."""


def strict() -> bool:
    """Whether ``KCERT_STRICT_TOOLCHAIN`` asks for the tested toolchain only."""
    return os.environ.get(STRICT_ENV, '').strip().lower() not in ('', '0', 'false', 'no')


def nvidia_package_dirs() -> list[Path]:
    """The directories of the installed ``nvidia`` namespace package (NVIDIA's CUDA wheels)."""
    try:
        spec = importlib.util.find_spec('nvidia')
    except (ImportError, ValueError):
        return []
    if spec is None or spec.submodule_search_locations is None:
        return []
    return [Path(location) for location in spec.submodule_search_locations]


def env_cuda_homes() -> list[tuple[str, Path]]:
    """Explicit CUDA toolkit environment variables: ``CUDA_HOME``, then ``CUDA_PATH``."""
    homes: list[tuple[str, Path]] = []
    seen: set[Path] = set()
    for var in ('CUDA_HOME', 'CUDA_PATH'):
        value = os.environ.get(var)
        if value:
            path = Path(value).expanduser()
            if path not in seen:
                seen.add(path)
                homes.append((var, path))
    return homes


def cuda_homes() -> list[Path]:
    """Default system CUDA toolkit fallback: ``/usr/local/cuda``."""
    return [Path('/usr/local/cuda')]


def llvm_system_bins() -> list[Path]:
    """Standard system directory for LLVM 22 packages (e.g. apt.llvm.org)."""
    return [Path(f'/usr/lib/llvm-{LLVM_MAJOR}/bin')]


def _executable(path: Path) -> bool:
    # A hint under a directory this user cannot read raises PermissionError from stat; treat it as absent.
    try:
        return path.is_file() and os.access(path, os.X_OK)
    except OSError:
        return False


def _candidates(name: str, paths: dict[str, Any]) -> Iterable[tuple[str, Path, bool]]:
    """(source, path, explicit) in resolution order; an explicit path must exist."""
    if os.environ.get(ENV_OVERRIDES[name]):
        yield 'env:' + ENV_OVERRIDES[name], Path(os.environ[ENV_OVERRIDES[name]]).expanduser(), True
    if isinstance(paths.get(name), str):
        # Pins paths are hints for the host that recorded them; a missing one falls through to discovery.
        yield 'pins', Path(paths[name]).expanduser(), False
    if name == 'cuobjdump':
        try:
            ptxas = locate('ptxas', {'paths': paths})
        except ToolchainError:
            ptxas = None
        if ptxas is not None:
            yield 'ptxas-sibling', ptxas[0].with_name('cuobjdump'), False
    if name in _LLVM_NAMES:
        base = _LLVM_NAMES[name]
        versioned = shutil.which(f'{base}-{LLVM_MAJOR}')
        if versioned:
            yield 'PATH', Path(versioned), False
        for directory in llvm_system_bins():
            yield 'llvm-' + str(LLVM_MAJOR), directory / base, False
        found = shutil.which(base)
        if found:
            yield 'PATH', Path(found), False
        return
    for var, home in env_cuda_homes():
        yield 'env:' + var, home / 'bin' / name, False
    for directory in nvidia_package_dirs():
        for relative in _WHEEL_DIRS[name]:
            yield 'nvidia-wheel', directory / relative / name, False
    for home in cuda_homes():
        yield 'cuda:' + str(home), home / 'bin' / name, False
    found = shutil.which(name)
    if found:
        yield 'PATH', Path(found), False


def locate(name: str, pins: dict[str, Any] | None = None) -> tuple[Path, str] | None:
    """The first ``(path, source)`` for tool ``name``, or ``None`` when no candidate exists."""
    if name not in TOOLS:
        raise ValueError(f'unknown backend tool: {name}')
    paths = (pins or {}).get('paths') or {}
    if not isinstance(paths, dict):
        raise ToolchainError('the toolchain pins paths are malformed')
    for source, path, explicit in _candidates(name, paths):
        if _executable(path):
            return path, source
        if explicit:
            raise ToolchainError(f'{name} at {path} (from {source}) is not an executable file')
    return None


def tool_path(name: str, pins: dict[str, Any] | None = None) -> Path:
    """The resolved path of tool ``name``; a missing tool is refused with an install hint."""
    found = locate(name, pins)
    if found is None:
        raise ToolchainError(f'{name.replace("_", "-")} was not found: {INSTALL_HINT[name]}')
    return found[0]


def resolve_tools(pins: dict[str, Any] | None = None, names: Iterable[str] = TOOLS) -> dict[str, dict[str, Any]]:
    """``{name: {"path", "source"}}`` for each tool found; missing tools are left out."""
    result = {}
    for name in names:
        found = locate(name, pins)
        if found is not None:
            result[name] = {'path': found[0], 'source': found[1]}
    return result


def with_resolved_paths(resolved: dict[str, Any]) -> dict[str, Any]:
    """A copy of resolved pins whose ``paths`` name every tool found on this host, in resolution order."""
    result = dict(resolved)
    result['paths'] = {**(resolved.get('paths') or {}),
                       **{name: str(entry['path']) for name, entry in resolve_tools(resolved).items()}}
    return result


def libdevice_path(ptxas: Path) -> Path:
    """libdevice of the toolkit that ``ptxas`` belongs to (``<root>/bin/ptxas``)."""
    return Path(ptxas).parent.parent / LIBDEVICE


_LLVM_VERSION = re.compile(r'LLVM version (\d+)\.(\d+)\.(\d+)')
_PTXAS_VERSION = re.compile(r'\bV(\d+)\.(\d+)\.(\d+)\b')


def llvm_version(text: str) -> str | None:
    match = _LLVM_VERSION.search(text)
    return '.'.join(match.groups()) if match else None


def ptxas_version(text: str) -> str | None:
    match = _PTXAS_VERSION.search(text)
    return '.'.join(match.groups()) if match else None


def check_llvm_version(text: str, pinned: str | None, tool: str = 'mlir_opt', path: Any = None,
                       *, strict_mode: bool | None = None) -> str:
    """The LLVM version that ``--version`` output ``text`` reports; refuse majors other than 22.

    Strict mode also refuses a 22.x other than the pinned release.
    """
    version = llvm_version(text)
    where = f' at {path}' if path is not None else ''
    if version is None:
        raise ToolchainError(f'{tool}{where} does not report an LLVM version')
    if int(version.split('.')[0]) != LLVM_MAJOR:
        raise ToolchainError(f'{tool}{where} is LLVM {version}; KCert requires LLVM/MLIR {LLVM_MAJOR}.x because the '
                             f'printed MLIR syntax changes across major versions: {INSTALL_HINT[tool]}')
    enforce = strict() if strict_mode is None else strict_mode
    if enforce and pinned is not None and version != pinned:
        raise ToolchainError(f'{tool}{where} is LLVM {version}, not the pinned {pinned} '
                             f'({STRICT_ENV} is set)')
    return version


def check_ptxas_version(text: str, pinned: str | None, path: Any = None,
                        *, strict_mode: bool | None = None) -> str:
    """The ptxas release in ``--version`` output ``text``; refuse releases before 12.3 (strict: the pinned one)."""
    version = ptxas_version(text)
    where = f' at {path}' if path is not None else ''
    if version is None:
        raise ToolchainError(f'ptxas{where} does not report a version')
    if tuple(int(part) for part in version.split('.')[:2]) < PTXAS_FLOOR:
        raise ToolchainError(f'ptxas{where} is {version}; KCert requires CUDA ptxas >= '
                             f'{PTXAS_FLOOR[0]}.{PTXAS_FLOOR[1]}: {INSTALL_HINT["ptxas"]}')
    enforce = strict() if strict_mode is None else strict_mode
    if enforce and pinned is not None and version != pinned:
        raise ToolchainError(f'ptxas{where} is {version}, not the pinned {pinned} ({STRICT_ENV} is set)')
    return version


def classify(digest: str, tested: Iterable[str]) -> str:
    return 'tested' if digest in frozenset(tested) else 'untested'


def record_tools(tools: dict[str, dict[str, Any]], tested: Callable[[str], Iterable[str]],
                 enforce: bool | None = None) -> dict[str, Any]:
    """Hash each tool and label it ``tested`` or ``untested``; strict mode refuses an untested tool.

    ``tools`` maps a name to ``{"path", ...}`` (other fields, such as ``source`` and ``version``, are kept);
    ``tested(name)`` gives the tested sha256 set of that tool. ``enforce`` defaults to :func:`strict`.
    """
    from runtime.file_digest import file_sha256

    records = {}
    for name, entry in tools.items():
        record = {key: (str(value) if isinstance(value, Path) else value) for key, value in entry.items()}
        record['sha256'] = file_sha256(entry['path'])
        record['status'] = classify(record['sha256'], tested(name))
        records[name] = record
    enforce = strict() if enforce is None else enforce
    untested = sorted(name for name, record in records.items() if record['status'] != 'tested')
    if untested and enforce:
        raise ToolchainError(f'the {", ".join(untested)} contents differ from the tested toolchain '
                             f'({STRICT_ENV} is set); record their sha256 in the pins or unset {STRICT_ENV}')
    return {'policy': 'strict' if enforce else 'recorded', 'tools': records}


BUILD_TOOLS = ('mlir_opt', 'ptxas', 'cuobjdump')


def backend_toolchain(resolved: dict[str, Any], tested: Callable[[str], Iterable[str]],
                      version_output: Callable[[Path], str],
                      tools: Iterable[str] = BUILD_TOOLS) -> tuple[dict[str, Path], dict[str, str], dict[str, Any]]:
    """Locate and check the tools one backend build runs; return ``(paths, --version outputs, record)``.

    ``record`` is the receipt's ``toolchain`` section (:func:`record_tools`): each requested build tool
    (by default mlir-opt, ptxas, cuobjdump) and the ptxas toolkit's libdevice (when present), each with
    path, source, version, sha256 and tested/untested. Missing tools, LLVM majors other than 22 and ptxas
    before 12.3 are refused; strict mode also refuses untested contents and versions other than the pinned ones.
    """
    names = tuple(tools)
    located: dict[str, tuple[Path, str]] = {}
    for name in names:
        found = locate(name, resolved)
        if found is None:
            raise ToolchainError(f'{name.replace("_", "-")} was not found: {INSTALL_HINT[name]}')
        located[name] = found
    paths = {name: located[name][0] for name in names}
    outputs = {name: version_output(paths[name]) for name in names if name in ('mlir_opt', 'ptxas')}
    versions: dict[str, str] = {}
    if 'mlir_opt' in outputs:
        versions['mlir_opt'] = check_llvm_version(outputs['mlir_opt'], resolved['tools'].get('llvm_mlir'),
                                                  'mlir_opt', paths['mlir_opt'])
    if 'ptxas' in outputs:
        versions['ptxas'] = check_ptxas_version(outputs['ptxas'], resolved['tools'].get('ptxas'), paths['ptxas'])
    entries = {name: {'path': paths[name], 'source': located[name][1], 'version': versions.get(name)}
               for name in names}
    if 'ptxas' in paths:
        library = libdevice_path(paths['ptxas'])
        if library.is_file():
            entries['libdevice'] = {'path': library, 'source': 'ptxas-toolkit', 'version': versions['ptxas']}
    return paths, outputs, record_tools(entries, tested)
