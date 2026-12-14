"""Pluggable arm registry (`kcert`, `cuda`, `kcert_json`)."""
from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class ArmPlugin:
    """Descriptor for an optimization arm supported by `examples.agents`."""

    name: str
    loop_arm: str
    description: str
    requires_pipeline: bool = False


_ARMS: dict[str, ArmPlugin] = {
    "kcert": ArmPlugin(
        name="kcert",
        loop_arm="kcert_py",
        description="KCert verified pass schedules (Python `Session` action space with `Session.replay()` certification)",
        requires_pipeline=True,
    ),
    "cuda": ArmPlugin(
        name="cuda",
        loop_arm="cuda",
        description="Raw CUDA C++ kernels compiled via PyTorch `load_inline` (supports `--ban-delegation`)",
        requires_pipeline=False,
    ),
    "kcert_json": ArmPlugin(
        name="kcert_json",
        loop_arm="kcert",
        description="KCert JSON-action schedule arm",
        requires_pipeline=True,
    ),
}


def register_arm(plugin: ArmPlugin) -> None:
    _ARMS[plugin.name] = plugin


def get_arm(name: str) -> ArmPlugin:
    if name not in _ARMS:
        raise KeyError(f"Unknown arm {name!r}; available: {sorted(_ARMS)}")
    return _ARMS[name]


def list_arms() -> list[ArmPlugin]:
    return [_ARMS[k] for k in sorted(_ARMS)]


__all__ = ["ArmPlugin", "get_arm", "list_arms", "register_arm"]
