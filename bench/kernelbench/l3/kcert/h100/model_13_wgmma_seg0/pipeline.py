"""KCert pass schedule for l3_model_13 (h100@v0, model_13_wgmma_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('a100-tf32-mma/v1', 'exact')


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.fuse(['s2_native_batch_norm', 's3_relu'], via='same_index', name='s2_native_batch_norm', mode='inplace')
    session = session.lower('s0_add_Tensor', 'loop.parallelize', at=[3], integers=[1, 256])
    session = session.lower('s1_native_batch_norm_0', 'index.narrow_readonly', at=[8, 2, 2], integers=[32])
    session = session.lower('s1_native_batch_norm_0', 'loop.unroll_hint', at=[8, 2, 2], integers=[16])
    session = session.lower('s1_native_batch_norm_0', 'loop.map_output_folds_tiled', at=[8], integers=[32, 32, 128], strings=['static_launch'])
    session = session.lower('s1_native_batch_norm_1', 'index.narrow_readonly', at=[11, 1, 2], integers=[32])
    session = session.lower('s1_native_batch_norm_1', 'loop.map_output_folds', at=[11], integers=[32, 32])
    session = session.lower('s1_native_batch_norm_2', 'loop.parallelize', at=[9], integers=[1, 32])
    session = session.lower('s2_native_batch_norm', 'loop.parallelize', at=[7], integers=[65535, 512])
    session = session.lower('s2_native_batch_norm', 'loop.vectorize', at=[14], integers=[4])
    session = session.lower('s4_convolution', 'contraction.tf32_mma', at=[], integers=[1728], policy='a100-tf32-mma/v1')
    session = session.lower('s5_avg_pool2d', 'index.narrow_readonly', at=[17, 2, 0], integers=[32])
    session = session.lower('s5_avg_pool2d', 'loop.unroll_hint', at=[17, 2, 0], integers=[4])
    session = session.lower('s5_avg_pool2d', 'loop.map_output_folds_tiled', at=[17], integers=[128, 256, 64], strings=['static_launch'])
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
