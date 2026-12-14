"""KCert pass schedule for l3_model_41 (a100@v0, model_41_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_persistent_gru_0', 'loop.parallelize', at=[7], integers=[768, 256])
    session = session.lower('s0_persistent_gru_1', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s0_persistent_gru_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s0_persistent_gru_3', 'loop.parallelize', at=[7], integers=[1536, 256])
    session = session.lower('s0_persistent_gru_4', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s0_persistent_gru_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s0_persistent_gru_6', 'loop.persistent_rnn', at=[], integers=[4, 2, 256])
    session = session.lower('s0_persistent_gru_7', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s0_persistent_gru_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s8197_persistent_gru_0', 'loop.parallelize', at=[7], integers=[3072, 256])
    session = session.lower('s8197_persistent_gru_1', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s8197_persistent_gru_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s8197_persistent_gru_3', 'loop.parallelize', at=[7], integers=[1536, 256])
    session = session.lower('s8197_persistent_gru_4', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s8197_persistent_gru_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s8197_persistent_gru_6', 'loop.persistent_rnn', at=[], integers=[4, 2, 256])
    session = session.lower('s8197_persistent_gru_7', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s8197_persistent_gru_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s16394_persistent_gru_0', 'loop.parallelize', at=[7], integers=[3072, 256])
    session = session.lower('s16394_persistent_gru_1', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s16394_persistent_gru_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s16394_persistent_gru_3', 'loop.parallelize', at=[7], integers=[1536, 256])
    session = session.lower('s16394_persistent_gru_4', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s16394_persistent_gru_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s16394_persistent_gru_6', 'loop.persistent_rnn', at=[], integers=[4, 2, 256])
    session = session.lower('s16394_persistent_gru_7', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s16394_persistent_gru_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s24591_persistent_gru_0', 'loop.parallelize', at=[7], integers=[3072, 256])
    session = session.lower('s24591_persistent_gru_1', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s24591_persistent_gru_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s24591_persistent_gru_3', 'loop.parallelize', at=[7], integers=[1536, 256])
    session = session.lower('s24591_persistent_gru_4', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s24591_persistent_gru_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s24591_persistent_gru_6', 'loop.persistent_rnn', at=[], integers=[4, 2, 256])
    session = session.lower('s24591_persistent_gru_7', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s24591_persistent_gru_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s32788_persistent_gru_0', 'loop.parallelize', at=[7], integers=[3072, 256])
    session = session.lower('s32788_persistent_gru_1', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s32788_persistent_gru_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s32788_persistent_gru_3', 'loop.parallelize', at=[7], integers=[1536, 256])
    session = session.lower('s32788_persistent_gru_4', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s32788_persistent_gru_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s32788_persistent_gru_6', 'loop.persistent_rnn', at=[], integers=[4, 2, 256])
    session = session.lower('s32788_persistent_gru_7', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s32788_persistent_gru_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s40985_persistent_gru_0', 'loop.parallelize', at=[7], integers=[3072, 256])
    session = session.lower('s40985_persistent_gru_1', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s40985_persistent_gru_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s40985_persistent_gru_3', 'loop.parallelize', at=[7], integers=[1536, 256])
    session = session.lower('s40985_persistent_gru_4', 'loop.parallelize', at=[5], integers=[6, 256])
    session = session.lower('s40985_persistent_gru_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s40985_persistent_gru_6', 'loop.persistent_rnn', at=[], integers=[4, 2, 256])
    session = session.lower('s40985_persistent_gru_7', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s40985_persistent_gru_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s49182_stack', 'loop.parallelize', at=[16], integers=[120, 256])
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
