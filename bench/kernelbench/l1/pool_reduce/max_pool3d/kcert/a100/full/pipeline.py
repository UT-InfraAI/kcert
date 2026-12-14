"""KCert pass schedule for max_pool3d_full (a100@v0, full)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('max_pool3d', 'index.narrow_readonly', at=[26, 2, 0], integers=[32])
    session = session.lower('max_pool3d', 'floating.ordered_max', at=[26, 2, 0])
    session = session.lower('max_pool3d', 'loop.unroll_hint', at=[26, 2, 0], integers=[27])
    session = session.lower('max_pool3d', 'loop.map_output_folds_tiled', at=[26], integers=[512, 512, 32], strings=['static_launch'])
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
