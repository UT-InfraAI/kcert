"""KCert pass schedule for l3_model_03 (h100@v0, model_03_wgmma_seg0)."""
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
    session = session.lower(['s2_addmm'], 'contraction.strided_leaf', names=['s2_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s4_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s4_addmm'], 'contraction.strided_leaf', names=['s4_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s6_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s6_addmm'], 'contraction.strided_leaf', names=['s6_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s8_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s8_addmm'], 'contraction.strided_leaf', names=['s8_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s10_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s10_addmm'], 'contraction.strided_leaf', names=['s10_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s12_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s12_addmm'], 'contraction.strided_leaf', names=['s12_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s14_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s14_addmm'], 'contraction.strided_leaf', names=['s14_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s16_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s16_addmm'], 'contraction.strided_leaf', names=['s16_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s18_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s18_addmm'], 'contraction.strided_leaf', names=['s18_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s20_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s20_addmm'], 'contraction.strided_leaf', names=['s20_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s22_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s22_addmm'], 'contraction.strided_leaf', names=['s22_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s24_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s24_addmm'], 'contraction.strided_leaf', names=['s24_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s26_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s26_addmm'], 'contraction.strided_leaf', names=['s26_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s28_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s28_addmm'], 'contraction.strided_leaf', names=['s28_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s30_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s30_addmm'], 'contraction.strided_leaf', names=['s30_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
    session = session.lower('s32_addmm', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower(['s32_addmm'], 'contraction.strided_leaf', names=['s32_addmm'], policy='tf32-rne/v1', version=1, **{'variant': 'direct_rne_epilogue', 'grid': 128})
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
