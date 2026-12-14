"""KCert pass schedule for l3_model_49 (a100@v0, model_49_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'a100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_cumsum_0', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('s0_cumsum_1', 'loop.stage_row_scans', at=[4], integers=[2, 1])
    session = session.lower('s1_sub_Tensor', 'loop.parallelize', at=[8], integers=[8192, 256])
    session = session.lower('s2_exp', 'loop.parallelize', at=[2], integers=[8192, 256])
    session = session.lower('s3_mul_Tensor', 'loop.parallelize', at=[14], integers=[65535, 256])
    session = session.lower('s4_clone', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s5_clone', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s6_bmm', 'loop.map_output_folds', at=[7], integers=[65535, 128])
    session = session.lower('s7_zeros_like', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s8_cat', 'loop.parallelize', at=[8], integers=[65535, 256])
    session = session.lower('s9_constant_pad_nd', 'loop.parallelize', at=[10], integers=[192, 256])
    session = session.lower('s10_cumsum', 'loop.parallelize', at=[5], integers=[192, 256])
    session = session.lower('s11_sub_Tensor', 'loop.parallelize', at=[9], integers=[576, 256])
    session = session.lower('s12_ones', 'loop.parallelize', at=[3], integers=[1, 256])
    session = session.lower('s13_tril', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s14_bitwise_not', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s15_masked_fill_Scalar', 'loop.parallelize', at=[6], integers=[576, 256])
    session = session.lower('s16_exp', 'loop.parallelize', at=[2], integers=[576, 256])
    session = session.lower('s17_clone', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s18_bmm', 'loop.map_output_folds', at=[7], integers=[65535, 128])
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
