"""Benchmark and study exporters to `kcert.program/v1` + `kcert.program-contract/v1`.

Houses all workload-specific adapters (`l1`, `l2`, `l3`, `quant`) so core `kcert/`
and generic `runtime/export/program_builder.py` stay free of `bench/` and `study/`
dependencies.
"""
from __future__ import annotations

from bench.export.l1 import (
    L1StageSpec,
    apply_stage_hints,
    export_l1_kernel,
    export_l1_stages,
)
from bench.export.l2 import (
    export_l2_chain,
    export_l2_gemm_problem,
    export_l2_pipeline,
)
from bench.export.l3 import export_l3_model
from bench.export.quant import (
    QuantStageSpec,
    export_quant_kernel,
    export_quant_pipeline,
    export_quant_problem,
    list_quant_problems,
)
from runtime.export.program_builder import (
    ExportedProgram,
    ExternalOpBoundary,
    ProgramBuilder,
    StageScheduleHint,
)

__all__ = [
    "ExportedProgram",
    "ExternalOpBoundary",
    "L1StageSpec",
    "ProgramBuilder",
    "QuantStageSpec",
    "StageScheduleHint",
    "apply_stage_hints",
    "export_l1_kernel",
    "export_l1_stages",
    "export_l2_chain",
    "export_l2_gemm_problem",
    "export_l2_pipeline",
    "export_l3_model",
    "export_quant_kernel",
    "export_quant_pipeline",
    "export_quant_problem",
    "list_quant_problems",
]
