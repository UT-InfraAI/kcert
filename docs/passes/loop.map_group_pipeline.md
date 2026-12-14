---
name: loop.map_group_pipeline
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

# `loop.map_group_pipeline`

**Status: registered** in `core/StrictPassCatalog.v` as the exact pass `loop.map_group_pipeline`
version 1 (`NormalizedGpuStage`), with rule `ExactStepPass false group_pipeline_rule_final`
(`forms/loop_map_group_pipeline/GroupPipelineClosed.v`). `group_pipeline_rule_final_refines` is closed under the
global context: no section hypothesis, axiom or `Admitted`. The v1 input form is the `keep`-mode output of
[`fuse.same_group`](fuse.same_group.md).

This pass is the GPU lowering for a group-form stage whose group body runs several inner loops in sequence. The main
input is the output of [`fuse.same_group`](fuse.same_group.md): a producer fold followed by a consumer store loop
over the group's slice. No existing mapping accepts such a body. On a hand-fused L2_3 `stats_normalize` stage,
`loop.map_output_folds`, `loop.map_output_folds_tiled`, `loop.output-group` and `loop.map_rectangular` all refuse
with `unproved-premise`.

```python
s = s.lower("stats_norm_pool", "loop.map_group_pipeline", at=[39], integers=[256, 0, 0])  # L2_3: row loop, 256 threads
```

## Parameters

| Parameter | Meaning |
| --- | --- |
| site | The row (group) loop: `at=[i]`, its top-level position in the stage (39 on L2_3) |
| `integers[0]` `threads` | Block size, 32 to 1024, a whole number of warps |
| `integers[1]` `staged_input` | Parameter position of the readonly view whose group slices are staged in workgroup memory |
| `integers[2]` `pad_width` | Workgroup row padding; v1 supports 0 only |

The row bound `Rm` comes from the input contract (`gp_row_limit`), and the grid is `Rm * D`.

## Mapping

The pass maps a group-form stage in three phases:

1. **Stage.** The block copies the union of its groups' slices of `staged_input` into a workgroup attribution, with
   coalesced cooperative reads, then runs `gpu.barrier`.
2. **Producer phase.** Thread `t < groups_per_block` runs the producer part of `body(g0 + t)` serially in source
   order and reads the workgroup copy. Per-group scalars go to a workgroup array of `groups_per_block` words.
   Then the block runs `gpu.barrier`.
3. **Consumer phase.** The block splits the consumer loops' output words across its threads. Each word is
   computed by one thread with the source arithmetic and order.

The mapping changes no fold order or arithmetic, so it is exact (`bitwise`). The CUDA prototype is bitwise equal to
the unfused chain.

## Proof obligations

* Disjoint output ownership across blocks and threads, as in `loop.map_output_folds_tiled`.
* Every workgroup read equals the corresponding source read, as in `memory.readonly_cache`.
* Barrier-separated data-race freedom on the general target model (uniform full-block barriers, DRF visibility).
* Complete caller-memory refinement against the serial group-form source.

## Trust boundary

The planned design needs no new device premise or spec, and no new printer for the shared-memory buffer.
`emit/NormalizedPrinter.v` already prints workgroup memrefs (`memref<…, 3>`), `workgroup_attributions` and
`gpu.barrier`.

A plain workgroup-copy loop prints through the generic path without a dedicated macro: the `loop.stage_row_scans`
emission (no dedicated printer) shows a workgroup block argument, `workgroup_attributions = 1`, `memref.store` /
`memref.load` on `memref<…, 3>` inside `scf.for`/`scf.if`, and `gpu.barrier`. If a future variant requires a dedicated macro, that would be a protected `emit/` change.

Group-local buffers in **registers** (private attributions) are out of scope. The printer refuses functions with
private attributions, and the prototype register mapping was slower than today's route (3.5 ms and 9.7 ms against
1.06 ms). Per-group scalars stay SSA values instead.

## L2_3 measurements

A100, standalone CUDA prototype, bitwise equal to the unfused chain.

| Stages | Today's KCert | Group pipeline |
| --- | ---: | ---: |
| stats + normalize | 2.59 ms | 1.73 ms |
| stats + normalize + pool + gelu | 3.49 ms | 1.06 ms |

## Proof interface

The pass is proven against the following theorem in `forms/loop_map_group_pipeline/Stage.v`, following `forms/row_scan_stage/StagedStage.v`:

```coq
Section Stage.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variables (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan).
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector (gp_launch grid threads).
Local Notation kernel:=(source_stage_kernel _ _ _ _ (SerialSourceStage serial)).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Local Notation params:=(decoded_function_parameters kernel).
Hypothesis source_check:group_pipeline_check Index64 params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Hypothesis pass_check:gp_pass_checkb schema params plan Rm threads grid=true.
Hypothesis candidate_body:decoded_body (decoded_function_region owned_kernel)=gp_expected plan threads Index64.
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=params.
Hypothesis candidate_attributions:decoded_function_attributions owned_kernel=gp_declarations plan.
Hypothesis index:source_contract_index target=Index64.
Hypothesis alignment:config_alignment (source_contract_memory target) Store32=4.

Definition group_pipeline_owned : admitted_owned_source_stage target source selector schema (SerialSourceStage serial)
  candidate selector (gp_launch grid threads).
Theorem group_pipeline_refines : execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage (SerialSourceStage serial))
  (OwnedExecutionStage source selector (SerialSourceStage serial) (gp_launch grid threads) group_pipeline_owned).
End Stage.
```

- `gp_candidate_module`, `gp_expected` and `gp_shape` already exist in `Candidate.v`. `gp_launch grid threads` (the
  launch built from `gp_shape`) and `gp_declarations plan` (the workgroup attributions of `gn_workgroup`) will be added
  there.
- `PassCheck.v` (landed) exports `gp_row_limit : input_contract_schema -> option Z`, the row bound `Rm`: the contract
  must have exactly one scalar requirement, with a nonnegative lower bound; `Rm` is its upper bound. The pass reads
  `Rm` from it.
- `gp_pass_checkb schema params plan Rm threads grid` (in `PassCheck.v`) is one boolean, which the pass treats as
  opaque. `gp_pass_check_sound` unpacks it into the record `gp_pass_facts`. It combines:
  - `gp_contract_checkb`;
  - `gp_row_limit schema = Some Rm`, and `gp_row_slotb`: the source's row upper bound is the `index` parameter at that
    requirement's position;
  - `gp_staged_inputb`: the staged input is declared `rank_one_constraints Store32 E` (FP32), and its contract entry is
    readable, 4-byte aligned and fully initialized, with `4*E` below the index half range;
  - `gp_injectiveb`, `gp_createb` on the duplicated intermediates, and the identity-free bodies;
  - `gp_unit_strideb` on the kept intermediates and `gp_copy_extentb`, which requires
    `CR*(Rm-1) + CD*(D-1) + SZ <= E` from the staged input's declared flat type;
  - `NoDup` checks on the definitions of the redirected bodies;
  - `gp_totalsb`: the prefix, setup and column code is total under static typing (it also runs in inactive blocks);
  - `gp_workgroupb`: the workgroup copies have distinct identifiers and `4*SZ < 2^63`;
  - `phase_fixed_views_region (gp_expected plan threads Index64)`: the kernel has no `Cast`/`SubView` instruction
    (prefix, setup and bodies), so every view a thread holds is fixed for the whole launch (`gpf_fixed`);
  - `gp_idsb`: the parameters, the workgroup copies and every identifier the kernel binds outside the redirected
    bodies (prefix, launch decomposition, setup, slice bases, copy bound, copy loop, phase bounds) are pairwise
    distinct (`gpf_ids`; `Fresh.v` turns it into the run lemmas' freshness hypotheses);
  - `gp_sourceb`: each stored view of the source bodies is stored through the same affine index as in the kernel
    bodies, and the source bodies are injective on it (`gpf_source`);
  - `gp_flatb`: every stage parameter is a scalar or a dense rank-one FP32 view (extent and unit stride known), so
    every view a thread binds is dense (`gpf_flat`; `Dense.v`);
  - `gp_rangeb plan Rm`: for each stored view of phase A (`ts`, `K = KA*D`, body 1) and phase B (`outs`, `K = KB*D`,
    body 2), its affine store index has `0 <= constant`, `0 <= row` and `row*(Rm-1) + K - 1 + constant < 2^63`, so
    the wrapped 64-bit index of every in-range group equals the exact `affine_value` (`gpf_range`; `gp_range_value`);
  - `gp_body_viewsb`: every view the source bodies load or store is a flat FP32 parameter (`gp_param_flat`), so it
    is bound to a view in the argument environment (`gpf_views`);
  - `gp_defsb`: no identifier a kernel body binds (`gr_defs`) is in `gp_all_ids` or is its phase's loop induction
    (`i1` for body A, `i2` for body B), so `GroupRedirect.gr_dfree` holds in every phase-loop iteration environment
    (`gpf_defs`; L2_3: 95 kernel ids, 40 and 45 body definitions);
  - `gp_colsb plan threads`: `0 <= KA`, `0 <= KB`, `KA*D + 2*threads < 2^62` and `KB*D + 2*threads < 2^62`, so the
    phase loops' column values `K*d + o` (strided by `threads`) stay inside the 64-bit index range (`gpf_cols`;
    L2_3: KA 128, KB 1024, D 16, threads 256);
  - `threads` in `[32, 1024]` and a multiple of 32, `grid = Rm * D`, and `grid < 2^31`.
  - `gp_dupsb`: for every phase-A duplicate (a kept intermediate phase B reads), the source view, like the staged
    input, has a readable contract entry with `Store32`-compatible alignment, a flat extent `E` with `4*E < 2^63`,
    and `CR*(Rm-1) + CD*(D-1) + SZ <= E`, so every block's slice lies inside the view (`gpf_dups`; read-readiness
    of the duplicate views in phase B; L2_3: mean/denom, CR 2048, CD 128, SZ 128, D 16, true at Rm 2048, false at 2049).
- Pass parameters: `sites=[i]` (the row loop's path: its top-level position, e.g. `at="row"` or `at=[39]` on L2_3) and `integers=[threads, staged_input_position, pad_width]`. `Rm` comes from the
  contract (`gp_row_limit`).
