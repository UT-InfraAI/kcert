# KCert Arm Prompts & Pass Catalog

- `catalog.md` is generated: `KCERT_SOURCE_CORE=<source_core> python -m examples.agents.prompts_kcert.gen_catalog`
  (`--check` fails if stale). Pass names/versions, families, limits come from `Session.registry()`; subgraph
  variants/arity/params from `kcert.subgraphs.SUBGRAPH_REGISTRY`; keyword spellings from `PARAM_HINTS` in the generator
  (asserted against the live registry).
- `prompts.py`: Coder seed/repair/optimization, Judge problem-identify (repair) and optimization prompts; same call types
  as the CUDA arm so `usage.jsonl` rows are comparable.
- Real Session API used by `arm_kcert.py` / `arm_kcert_py.py`: `Session(mlir, contract, target="a100@v0", allowed_policies=...)`,
  `.lower(stage(s), pass_or_family, at=, names=, policy=, **params)`, `.fuse`, `.expand`, `.reorder`, `.prune_dead`,
  `.stages()/.labels()/.summary()/.recipe()/.mlir()`, `Session.replay(mlir, contract, recipe)`, `.build(out_dir)`;
  failures are `kcert.Rejected(.code, .diagnostic, .reason)`. In `lower`, the first argument is the stage id(s), not a GPU target.
- Action schema (JSON arm): `{"actions":[{"op":"lower|fuse|expand|reorder|prune_dead", ...}]}`, the full schedule each round.
- Smoke test: `python3 -m unittest examples/agents/tests/test_arm_kcert.py -v` (stub harness, scripted Coder).
