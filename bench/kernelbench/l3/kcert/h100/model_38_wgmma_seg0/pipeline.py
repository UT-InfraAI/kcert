"""KCert pass schedule for l3_model_38 (h100@v0, model_38_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_persistent_lstm_0', 'loop.parallelize', at=[8], integers=[2560, 256])
    session = session.lower('s0_persistent_lstm_1', 'loop.parallelize', at=[7], integers=[1024, 256])
    session = session.lower('s0_persistent_lstm_2', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s0_persistent_lstm_3', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s0_persistent_lstm_4', 'loop.parallelize', at=[7], integers=[2048, 256])
    session = session.lower('s0_persistent_lstm_5', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s0_persistent_lstm_6', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s0_persistent_lstm_7', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s0_persistent_lstm_8', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s0_persistent_lstm_9', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s0_persistent_lstm_10', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s0_persistent_lstm_11', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s0_persistent_lstm_12', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7173_persistent_lstm_0', 'loop.parallelize', at=[7], integers=[4096, 256])
    session = session.lower('s7173_persistent_lstm_1', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s7173_persistent_lstm_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 8, 32, 64, 4, 2])
    session = session.lower('s7173_persistent_lstm_3', 'loop.parallelize', at=[7], integers=[2048, 256])
    session = session.lower('s7173_persistent_lstm_4', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s7173_persistent_lstm_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s7173_persistent_lstm_6', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s7173_persistent_lstm_7', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s7173_persistent_lstm_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7173_persistent_lstm_9', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7173_persistent_lstm_10', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7173_persistent_lstm_11', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14346_persistent_lstm_0', 'loop.parallelize', at=[7], integers=[4096, 256])
    session = session.lower('s14346_persistent_lstm_1', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s14346_persistent_lstm_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 8, 32, 64, 4, 2])
    session = session.lower('s14346_persistent_lstm_3', 'loop.parallelize', at=[7], integers=[2048, 256])
    session = session.lower('s14346_persistent_lstm_4', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s14346_persistent_lstm_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s14346_persistent_lstm_6', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s14346_persistent_lstm_7', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s14346_persistent_lstm_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14346_persistent_lstm_9', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14346_persistent_lstm_10', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14346_persistent_lstm_11', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s21519_persistent_lstm_0', 'loop.parallelize', at=[7], integers=[4096, 256])
    session = session.lower('s21519_persistent_lstm_1', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s21519_persistent_lstm_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 8, 32, 64, 4, 2])
    session = session.lower('s21519_persistent_lstm_3', 'loop.parallelize', at=[7], integers=[2048, 256])
    session = session.lower('s21519_persistent_lstm_4', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s21519_persistent_lstm_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s21519_persistent_lstm_6', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s21519_persistent_lstm_7', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s21519_persistent_lstm_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s21519_persistent_lstm_9', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s21519_persistent_lstm_10', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s21519_persistent_lstm_11', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s28692_persistent_lstm_0', 'loop.parallelize', at=[7], integers=[4096, 256])
    session = session.lower('s28692_persistent_lstm_1', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s28692_persistent_lstm_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 8, 32, 64, 4, 2])
    session = session.lower('s28692_persistent_lstm_3', 'loop.parallelize', at=[7], integers=[2048, 256])
    session = session.lower('s28692_persistent_lstm_4', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s28692_persistent_lstm_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s28692_persistent_lstm_6', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s28692_persistent_lstm_7', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s28692_persistent_lstm_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s28692_persistent_lstm_9', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s28692_persistent_lstm_10', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s28692_persistent_lstm_11', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s35865_persistent_lstm_0', 'loop.parallelize', at=[7], integers=[4096, 256])
    session = session.lower('s35865_persistent_lstm_1', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s35865_persistent_lstm_2', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 8, 32, 64, 4, 2])
    session = session.lower('s35865_persistent_lstm_3', 'loop.parallelize', at=[7], integers=[2048, 256])
    session = session.lower('s35865_persistent_lstm_4', 'loop.parallelize', at=[5], integers=[8, 256])
    session = session.lower('s35865_persistent_lstm_5', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s35865_persistent_lstm_6', 'loop.parallelize', at=[2], integers=[20, 256])
    session = session.lower('s35865_persistent_lstm_7', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s35865_persistent_lstm_8', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s35865_persistent_lstm_9', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s35865_persistent_lstm_10', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s35865_persistent_lstm_11', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s43038_stack', 'loop.parallelize', at=[16], integers=[120, 256])
    session = session.lower('s43039_stack', 'loop.parallelize', at=[16], integers=[120, 256])
    session = session.lower('s43040_addmm_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s43040_addmm_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s43040_addmm_1', 'loop.map_output_folds', at=[7], integers=[1, 256])
    session = session.lower('s43040_addmm_0', 'loop.map_output_folds', at=[14], integers=[128, 128])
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
