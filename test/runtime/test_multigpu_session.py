"""Unit tests for ``kcert.multigpu_session.ShardedSession`` fail-closed verification."""
from __future__ import annotations

import json
import stat
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import kcert.multigpu_session as multigpu_session
from kcert.distributed import default_multigpu_core_path
from kcert.multigpu_session import (
    RECEIPT_SCHEMA,
    ShardedSession,
    ShardedVerificationError,
)


MULTIGPU_CORE = default_multigpu_core_path()

FUSABLE_SPEC = {
    "name": "tp_gemm_rs_pipeline",
    "stages": [
        {
            "id": "s0_mm",
            "kind": "compute",
            "op": "matmul",
            "params": {"M": 256, "N": 256, "K": 128, "BM": 64, "BN": 64, "blocks": 16},
        },
        {
            "id": "s1_rs",
            "kind": "collective",
            "op": "reduce_scatter_tensor",
            "params": {"reduce_op": "SUM"},
        },
    ],
}


def _write_fake_core(path: Path, script_body: str) -> Path:
    path.write_text("#!/bin/sh\n" + script_body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    return path


def test_python_fusion_mirror_removed():
    """TCB Hole #2 regression guard: unverified Python mirror must not exist."""
    assert not hasattr(multigpu_session, "_fuse_stages_python_mirror")
    assert issubclass(ShardedVerificationError, RuntimeError)


def test_verify_and_fuse_fails_closed_when_core_missing(tmp_path: Path):
    missing = tmp_path / "nonexistent_multigpu_core"
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=missing)
    with pytest.raises(ShardedVerificationError, match="not found"):
        sess.verify_and_fuse()
    assert sess.plan is None

    # compile() triggers verify_and_fuse() and must also fail closed
    with pytest.raises(RuntimeError, match="not found"):
        sess.compile(destination=tmp_path / "out")
    assert sess.plan is None


def test_verify_and_fuse_fails_closed_when_subcommand_missing(tmp_path: Path):
    core = _write_fake_core(
        tmp_path / "core_no_compile_pipeline.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile twoshot_allreduce"; exit 0; fi\n'
        "exit 2\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    with pytest.raises(ShardedVerificationError, match="does not support 'compile-pipeline'"):
        sess.verify_and_fuse()
    assert sess.plan is None


def test_verify_and_fuse_fails_closed_on_nonzero_exit(tmp_path: Path):
    core = _write_fake_core(
        tmp_path / "core_nonzero.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\n'
        'echo "simulated verification failure" >&2\n'
        "exit 2\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    with pytest.raises(ShardedVerificationError, match="rc=2.*simulated verification failure"):
        sess.verify_and_fuse()
    assert sess.plan is None


def test_verify_and_fuse_fails_closed_on_invalid_json(tmp_path: Path):
    core = _write_fake_core(
        tmp_path / "core_bad_json.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\n'
        'echo "not-valid-json"\n'
        "exit 0\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    with pytest.raises(ShardedVerificationError, match="invalid JSON"):
        sess.verify_and_fuse()
    assert sess.plan is None


def test_verify_and_fuse_fails_closed_on_malformed_stages(tmp_path: Path):
    core = _write_fake_core(
        tmp_path / "core_malformed.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\n'
        'echo \'{"status": "verified", "stages": "not-a-list"}\'\n'
        "exit 0\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    with pytest.raises(ShardedVerificationError, match="malformed 'stages'"):
        sess.verify_and_fuse()
    assert sess.plan is None


def test_verify_and_fuse_fails_closed_on_rejected_status(tmp_path: Path):
    payload = json.dumps({"status": "rejected", "reason": "bad sharding layout", "stages": []})
    core = _write_fake_core(
        tmp_path / "core_rejected.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\n'
        f"printf '%s\\n' '{payload}'\n"
        "exit 0\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    with pytest.raises(ShardedVerificationError, match="rejected pipeline.*bad sharding layout"):
        sess.verify_and_fuse()
    assert sess.plan is None


def test_verify_and_fuse_fails_closed_on_unverified_fused_stages(tmp_path: Path):
    payload = json.dumps(
        {
            "status": "unverified",
            "pipeline_ok": False,
            "stages": [
                {
                    "id": "fused_0_gemm_rs",
                    "kind": "fused",
                    "op": "FsFusedGemmRS",
                    "params": {},
                    "source_stages": ["s0_mm", "s1_rs"],
                }
            ],
            "fusion_refusals": [],
        }
    )
    core = _write_fake_core(
        tmp_path / "core_unverified_fused.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\n'
        f"printf '%s\\n' '{payload}'\n"
        "exit 0\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    with pytest.raises(ShardedVerificationError, match="pipeline_ok=False"):
        sess.verify_and_fuse()
    assert sess.plan is None


def test_verify_and_fuse_real_multigpu_core_positive_and_refusal(tmp_path: Path):
    if not MULTIGPU_CORE.is_file():
        pytest.skip(f"multigpu_core not found at {MULTIGPU_CORE}")

    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, target="a100@v0", world_size=2)
    plan = sess.verify_and_fuse()
    assert plan.verified_by == "multigpu_core:compile-pipeline"
    assert len(plan.fused_stages) == 1
    assert plan.fused_stages[0].op == "FsFusedGemmRS"
    assert plan.unfused_stages == ()
    assert sess.plan == plan

    refused_spec = {
        "name": "refused_dim1_ag_gemm",
        "stages": [
            {"id": "s0_ag", "kind": "collective", "op": "all_gather", "params": {"cat_dim": 1, "N": 1024}},
            {"id": "s1_mm", "kind": "compute", "op": "matmul", "params": {}},
        ],
    }
    sess_refused = ShardedSession.from_pipeline(refused_spec, target="a100@v0", world_size=2)
    plan_refused = sess_refused.verify_and_fuse()
    assert plan_refused.verified_by == "multigpu_core:compile-pipeline"
    assert plan_refused.fused_stages == ()
    assert len(plan_refused.unfused_stages) == 2
    assert len(plan_refused.fusion_refusals) == 1
    assert "cat_dim=1" in plan_refused.fusion_refusals[0]["reason"]

    rec = sess_refused.receipt()
    assert rec["schema"] == RECEIPT_SCHEMA
    assert rec["overall_assurance"] == "uncompiled"
    assert rec["pipeline_ok"] is True
    assert rec["plan"]["pipeline_ok"] is True
    assert rec["plan"]["verified_by"] == "multigpu_core:compile-pipeline"


def test_verify_and_fuse_surfaces_unverified_when_pipeline_ok_false(tmp_path: Path):
    """P1-5 regression: pipeline_ok=False with unfused stages must be marked unverified."""
    payload = json.dumps(
        {
            "status": "unverified",
            "pipeline_ok": False,
            "stages": [
                {
                    "id": "s0_mm",
                    "kind": "compute",
                    "op": "matmul",
                    "params": {},
                    "source_stages": ["s0_mm"],
                },
                {
                    "id": "s1_rs",
                    "kind": "collective",
                    "op": "reduce_scatter_tensor",
                    "params": {"reduce_op": "SUM"},
                    "source_stages": ["s1_rs"],
                },
            ],
            "fusion_refusals": [{"stage": "s0_mm", "reason": "pipeline check failed"}],
        }
    )
    core = _write_fake_core(
        tmp_path / "core_unverified_unfused.sh",
        'if [ "$1" = "--help" ]; then echo "multigpu_core compile-pipeline"; exit 0; fi\n'
        f"printf '%s\\n' '{payload}'\n"
        "exit 0\n",
    )
    sess = ShardedSession.from_pipeline(FUSABLE_SPEC, world_size=2, core_path=core)
    plan = sess.verify_and_fuse()
    assert plan.pipeline_ok is False
    assert plan.verified_by.startswith("unverified:")
    assert plan.verified_by == "unverified:multigpu_core:compile-pipeline"
    assert plan.fused_stages == ()
    assert len(plan.unfused_stages) == 2

    rec = sess.receipt()
    assert rec["pipeline_ok"] is False
    assert rec["plan"]["pipeline_ok"] is False
    assert rec["plan"]["verified_by"].startswith("unverified:")
