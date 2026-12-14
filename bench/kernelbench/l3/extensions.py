"""Registry of operator-family modules (DESIGN.md, "GPU sources are written along the sweep").

gemm and single-input elementwise live in lower.py and plans.py. Every other family is a module
`family_<name>.py` in this directory, listed in MODULES, with this interface:

  FAMILY: str                                   the family name, the `family` field of its stage infos
  LOWERINGS: {aten op name: lower(node, values) -> lower.Kernel}
      the baseline kernel of one graph node; raise lower.Unsupported(op, reason) for shapes it does not cover.
  info(kernel) -> dict                          stage facts: 'family', 'out' (storage, element offset),
                                                'out_elements', the operands' (storage, offset), shape notes
  baseline(info) -> plan                        the first plan (a JSON-able dict with a 'kind')
  KINDS: set of plan kinds the module owns
  kernels(info, plan, tail, out) -> ([lower.Kernel], {workspace name: FP32 elements})
      the group's kernels; `tail` lists the fused elementwise ops after the anchor (names of TAIL_OPS),
      `out` is the (storage, offset) the group's last stage writes.
  moves(info, plan, tf32) -> [plan]             plans one move away (one parameter, or another lowering);
                                                TF32 lowerings only when tf32 is true
  numerics(plan) -> 'ordered' | 'reordered' | 'tf32'
      'ordered' only when the plan applies the same FP32 operations, in the same order, as the family's
      baseline plan (the beam checks its output bit for bit against the baseline's); 'reordered' for other
      strict FP32 orders; 'tf32' for declared a100-tf32-mma/v1 budget stages
  TAIL_OPS: set of elementwise op names (lower.UNARY keys) the family can fuse after its anchor

Optional: PARTS = True when the node has several construction stages (sequence entries); the lowering is then
called as lower(node, values, part=p), p counting the node's earlier entries. WRITES: {aten op: [argument
positions]} the op updates in place when the captured graph does not list them (writes_arguments).
WHOLE: {aten op} the family lowers as one stage although the construction has several entries for the node
(lower.stages merges them; the lowering is called without a part). family_cat: a cat's per-input slot copies
store at addresses no mapping pass admits, and one gather over the output does.
Optional for PARTS families: whole_info(info) -> info of the whole node from its first stage's info (role
'whole'), and whole_plan(info) -> plan or None. The beam then offers a *join* move (engine.join): one group over
all of a node's construction stages, lowered by kernels(whole info, plan, [], out of the last stage), which may
leave the intermediate storages between the parts unwritten (family_softmax: softmax_row writes only the output).
info may list 'unwritten': value names of the stage's outputs the family does not write (for example
max-pool indices that no later stage reads); the runner must then never need them.

Testing: check_stage.py runs single stages against their ATen operation. A family under development is enabled
for a process with KCERT_L3_FAMILIES=family_conv,family_pool (comma-separated), without editing MODULES.
"""
from __future__ import annotations

import importlib
import os

MODULES = ['family_pool', 'family_bn', 'family_conv', 'family_cat', 'family_softmax', 'family_bmm', 'family_span', 'family_cell',
           'family_layernorm', 'family_reduce', 'family_misc', 'family_tconv', 'family_rnnstep',
           'family_catslots', 'family_persistent']          # append as families land

_loaded = None


def modules():
    global _loaded
    if _loaded is None:
        extra = [n for n in os.environ.get('KCERT_L3_FAMILIES', '').split(',') if n and n not in MODULES]
        _loaded = [importlib.import_module(name) for name in MODULES + extra]
    return _loaded


def for_op(op):
    return next((m for m in modules() if op in m.LOWERINGS), None)


def for_family(family):
    return next((m for m in modules() if m.FAMILY == family), None)


def for_kind(kind):
    return next((m for m in modules() if kind in m.KINDS), None)
