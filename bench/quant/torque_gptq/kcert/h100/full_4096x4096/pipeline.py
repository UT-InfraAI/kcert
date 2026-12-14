"""KCert pass schedule for torque_gptq_pipeline_k4096_n4096 (h100@v0, full_4096x4096)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('pass1', 'integer.pack_int4_fp32', at=[])
    session = session.lower('pass1', 'loop.unroll_hint', at=[25, 2, 5], integers=[16])
    session = session.lower('pass1', 'loop.map_output_folds_tiled', at=[25], integers=[32, 32, 128], strings=['static_launch'])
    session = session.lower('reduce', 'loop.map_output_folds_tiled', at=[5], integers=[1, 256, 16], strings=['static_launch'])
    return session


def run(*, executable: Path | str | None = None, device: str = "kcert-materialize") -> Session:
    """Admit `source.mlir` + `contract.json` and apply the pass schedule."""
    contract = json.loads((HERE / "contract.json").read_text(encoding="utf-8"))
    kwargs = {"target": TARGET, "allowed_policies": ALLOWED_POLICIES, "device": device}
    if executable is not None:
        kwargs["executable"] = executable
    session = Session(HERE / "source.mlir", contract, **kwargs)
    return apply(session)


if __name__ == "__main__":
    print(run().mlir())
