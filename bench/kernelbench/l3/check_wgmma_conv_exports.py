"""Check native Hopper convolution emission for the CNNs from GH200 L3 issue #1593."""
import argparse
from collections import Counter
import json
from pathlib import Path

from bench.export.l3 import export_l3_model
from bench.export.materialize import apply_hints_or_auto_lower

MODELS = (5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 27, 45)


def check(model):
    program = export_l3_model(model, target_profile="h100@v0", tf32=True, prefer_wgmma=True)
    nodes = {hint.notes["node_index"] for hint in program.stage_hints if "convolution" in hint.notes.get("op", "")}
    selected = [hint for hint in program.stage_hints if hint.notes.get("family") == "conv_wgmma"]
    row = dict(model=model, convolution_nodes=len(nodes), native_layers=0, native_launches=0, tile_widths={})
    if selected:
        initial = program.open_session(target="h100@v0", device="wgmma-conv-export")
        scheduled = apply_hints_or_auto_lower(initial, program)
        for hint in selected:
            mlir = scheduled.emit_one(hint.stage_id)
            for marker in (b"nvvm.wgmma.mma_async", b"nvvm.cp.async.bulk.tensor", b"kcert.dynamic_smem_bytes"):
                if marker not in mlir:
                    raise ValueError(f"Model {model}, stage {hint.stage_id} lacks {marker!r}")
        row.update(native_layers=len({hint.notes["node_index"] for hint in selected}),
                   native_launches=len(selected), candidate=scheduled.candidate_identity,
                   tile_widths=dict(Counter(hint.notes["tile_oc"] for hint in selected)))
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--models", nargs="+", type=int, choices=MODELS, default=MODELS)
    args = parser.parse_args()
    rows = []
    for model in args.models:
        row = check(model)
        rows.append(row)
        print(json.dumps(row), flush=True)
    args.output.write_text(json.dumps(rows, indent=2) + "\n")


if __name__ == "__main__":
    main()
