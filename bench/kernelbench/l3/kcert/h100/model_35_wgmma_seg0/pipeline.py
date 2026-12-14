"""KCert pass schedule for l3_model_35 (h100@v0, model_35_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_randn', 'loop.parallelize', at=[2], integers=[60, 256])
    session = session.lower('s1_randn', 'loop.parallelize', at=[2], integers=[60, 256])
    session = session.lower('s2_persistent_lstm_0', 'loop.parallelize', at=[8], integers=[2560, 256])
    session = session.lower('s2_persistent_lstm_1', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s2_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s2_persistent_lstm_3', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s2_persistent_lstm_4', 'loop.persistent_rnn', at=[], integers=[2, 10, 256])
    session = session.lower('s3588_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s3588_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s3588_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s3588_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[2, 10, 256])
    session = session.lower('s7174_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s7174_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7174_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7174_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[2, 10, 256])
    session = session.lower('s10760_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s10760_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s10760_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s10760_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[2, 10, 256])
    session = session.lower('s14346_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s14346_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14346_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14346_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[2, 10, 256])
    session = session.lower('s17932_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 64, 16, 32, 32, 4, 2])
    session = session.lower('s17932_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s17932_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s17932_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[2, 5, 256])
    session = session.lower('s21518_stack', 'loop.parallelize', at=[10], integers=[60, 256])
    session = session.lower('s21519_stack', 'loop.parallelize', at=[10], integers=[60, 256])
    session = session.lower('s21520_addmm_1', 'index.narrow_readonly', at=[7, 1, 0], integers=[32])
    session = session.lower('s21520_addmm_1', 'loop.unroll_hint', at=[7, 1, 0], integers=[2])
    session = session.lower('s21520_addmm_1', 'loop.map_output_folds', at=[7], integers=[1, 256])
    session = session.lower('s21520_addmm_0', 'loop.map_output_folds', at=[14], integers=[128, 128])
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
