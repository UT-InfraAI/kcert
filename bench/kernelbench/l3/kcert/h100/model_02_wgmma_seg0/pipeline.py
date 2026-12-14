"""KCert pass schedule for l3_model_02 (h100@v0, model_02_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact', 'tf32-rne/v1')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s0_addmm'], 'contraction.strided_leaf', names=['s0_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s2_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s2_addmm'], 'contraction.strided_leaf', names=['s2_addmm_partials', 's2_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'split_k': 4, 'workspace': 'split_partials_s2'})
    session = session.lower('s4_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s4_addmm'], 'contraction.strided_leaf', names=['s4_addmm_partials', 's4_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128, 'split_k': 4, 'workspace': 'split_partials_s4'})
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
