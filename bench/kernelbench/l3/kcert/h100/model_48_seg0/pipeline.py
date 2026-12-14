"""KCert pass schedule for l3_model_48 (h100@v0, model_48_seg0)."""
from __future__ import annotations

import json
from pathlib import Path

from kcert import Session

HERE = Path(__file__).resolve().parent
TARGET = 'h100@v0'
ALLOWED_POLICIES = ('exact',)


def apply(session: Session) -> Session:
    """Apply the KCert optimization pass schedule."""
    session = session.lower('s0_archived_scan_0', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('s0_archived_scan_1', 'loop.stage_row_scans', at=[4], integers=[8, 2])
    session = session.lower('s1_archived_scan_0', 'loop.parallelize', at=[10], integers=[8192, 256])
    session = session.lower('s1_archived_scan_1', 'loop.stage_row_scans', at=[4], integers=[8, 2])
    session = session.lower('s2_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s3_archived_misc', 'loop.parallelize', at=[3], integers=[8, 512])
    session = session.lower('s4_archived_misc', 'loop.parallelize', at=[4], integers=[16, 256])
    session = session.lower('s5_archived_misc', 'loop.parallelize', at=[4], integers=[32, 128])
    session = session.lower('s6_archived_elementwise', 'loop.parallelize', at=[6], integers=[65535, 256])
    session = session.lower('s7_archived_elementwise', 'loop.parallelize', at=[2], integers=[65535, 256])
    session = session.lower('s8_archived_elementwise', 'loop.parallelize', at=[12], integers=[216, 1024])
    session = session.lower('s9_archived_elementwise', 'loop.parallelize', at=[12], integers=[216, 1024])
    session = session.lower('s10_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[32, 64, 16, 32, 32, 4, 1])
    session = session.lower('s11_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s12_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s13_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s14_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 64, 16, 32, 32, 4, 2])
    session = session.lower('s15_archived_elementwise', 'loop.parallelize', at=[8], integers=[1728, 128])
    session = session.lower('s16_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s17_archived_elementwise', 'loop.parallelize', at=[14], integers=[65535, 256])
    session = session.lower('s18_archived_elementwise', 'loop.parallelize', at=[11], integers=[65535, 256])
    session = session.lower('s19_archived_elementwise', 'loop.parallelize', at=[12], integers=[216, 1024])
    session = session.lower('s20_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[64, 16, 16, 32, 16, 8, 2])
    session = session.lower('s21_archived_misc', 'loop.parallelize', at=[8], integers=[32768, 512])
    session = session.lower('s22_archived_cat', 'loop.parallelize', at=[8], integers=[6912, 256])
    session = session.lower('s23_archived_misc', 'loop.parallelize', at=[10], integers=[192, 256])
    session = session.lower('s24_archived_misc', 'loop.parallelize', at=[5], integers=[192, 256])
    session = session.lower('s25_archived_elementwise', 'loop.parallelize', at=[9], integers=[576, 256])
    session = session.lower('s26_archived_misc', 'loop.parallelize', at=[3], integers=[1, 256])
    session = session.lower('s27_archived_misc', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s28_archived_misc', 'loop.parallelize', at=[4], integers=[1, 256])
    session = session.lower('s29_archived_elementwise', 'loop.parallelize', at=[6], integers=[576, 256])
    session = session.lower('s30_archived_elementwise', 'loop.parallelize', at=[2], integers=[576, 256])
    session = session.lower('s31_archived_elementwise', 'loop.parallelize', at=[12], integers=[65535, 256])
    session = session.lower('s32_archived_bmm_folds', 'loop.map_output_folds', at=[7], integers=[65535, 64])
    session = session.lower('s33_archived_elementwise', 'loop.parallelize', at=[2], integers=[864, 512])
    session = session.lower('s34_archived_elementwise', 'loop.parallelize', at=[12], integers=[1728, 128])
    session = session.lower('s35_archived_elementwise', 'loop.parallelize', at=[12], integers=[216, 1024])
    session = session.lower('s36_archived_elementwise', 'loop.parallelize', at=[13], integers=[216, 1024])
    session = session.lower('s37_archived_bmm_tiles', 'contraction.ordered_fp32_tiles', at=[], integers=[32, 64, 16, 32, 32, 4, 1])
    session = session.lower('s38_archived_elementwise', 'loop.parallelize', at=[10], integers=[65535, 256])
    session = session.lower('s39_archived_elementwise', 'loop.parallelize', at=[11], integers=[1728, 128])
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
