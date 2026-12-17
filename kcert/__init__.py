"""KCert Unified Pipeline Session API (kcert.session/v1).

The stable surface, versioning and deprecation policy are in docs/API_STABILITY.md.
"""
from __future__ import annotations

# Semantic version of the kcert package (PEP 440), kept in sync with pyproject.toml.
__version__ = "0.1.0"
SESSION_API = "kcert.session/v1"

from kcert import emitters
from kcert.build import BuildReceipt
from kcert.diagnostics import InternalError, Rejected
from kcert.emitters import ProvedEmission, emit_proved
from kcert.extended import ExtendedAdmissionResult, admit_extended_mlir
from kcert.program import LaunchShape, StageInfo
from kcert.session import Session
from kcert.subgraphs import SUBGRAPH_REGISTRY, SubgraphMatch, SubgraphSpec, discover_subgraphs

__all__ = [
    "BuildReceipt",
    "ExtendedAdmissionResult",
    "InternalError",
    "LaunchShape",
    "ProvedEmission",
    "Rejected",
    "SUBGRAPH_REGISTRY",
    "Session",
    "StageInfo",
    "SubgraphMatch",
    "SubgraphSpec",
    "admit_extended_mlir",
    "discover_subgraphs",
    "emit_proved",
    "emitters",
]
