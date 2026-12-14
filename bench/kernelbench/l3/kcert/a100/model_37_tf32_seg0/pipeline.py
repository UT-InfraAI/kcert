"""KCert pass schedule for l3_model_37 (a100@v0, model_37_tf32_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_persistent_lstm_0', 'loop.parallelize', at=[8], integers=[2560, 256])
    session = session.lower('s0_persistent_lstm_1', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s0_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s0_persistent_lstm_3', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s0_persistent_lstm_4', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s3586_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s3586_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s3586_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s3586_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s7172_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s7172_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7172_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s7172_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s10758_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s10758_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s10758_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s10758_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s14344_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s14344_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14344_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s14344_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s17930_persistent_lstm_0', 'contraction.ordered_fp32_tiles_epilogue', at=[], integers=[128, 128, 16, 32, 64, 4, 2])
    session = session.lower('s17930_persistent_lstm_1', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s17930_persistent_lstm_2', 'loop.parallelize', at=[2], integers=[10, 256])
    session = session.lower('s17930_persistent_lstm_3', 'loop.persistent_rnn', at=[], integers=[4, 5, 256])
    session = session.lower('s21516_stack', 'loop.parallelize', at=[10], integers=[60, 256])
    session = session.lower('s21517_stack', 'loop.parallelize', at=[10], integers=[60, 256])
    session = session.lower('s21518_addmm', 'loop.map_output_folds', at=[6], integers=[1, 256])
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
