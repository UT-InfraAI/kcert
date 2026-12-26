(** * Strict exact passes and the strict source workflow.
    Every catalog includes these records first, in this order. They depend on
    no numerical foundation, so the strict workflow stays axiom-free. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourcePass SourceApi SourceProposal.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceSubgroupAdmission SourceSubgroupSelection.
From Kcert.Core Require Import PassRecord.
From Kcert.Forms.integer_operands Require Import Add Multiply.
From Kcert.Forms.loop_parallelize Require Import Extension.
From Kcert.Forms.depthwise_nhwc Require Import Extension.
From Kcert.Forms.loop_vectorize Require Import Extension.
From Kcert.Forms.loop_register_product Require Import Extension.
From Kcert.Forms.loop_rectangular Require Import Extension.
From Kcert.Forms.loop_output_fold Require Import Extension.
From Kcert.Forms.loop_output_fold_tiled Require Import Extension.
From Kcert.Forms.loop_output_fold_lanes Require Import Extension.
From Kcert.Forms.loop_output_group Require Import Extension.
From Kcert.Forms.fp16_packet Require Import Extension.
From Kcert.Forms.store_schedule Require Import Extension.
From Kcert.Forms.load_schedule Require Import Extension.
From Kcert.Forms.batch_schedule Require Import Extension.
From Kcert.Forms.index_zero Require Import Extension.
From Kcert.Forms.index_lanes Require Import Extension.
From Kcert.Forms.loop_unroll_hint Require Import Extension.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_reindex Require Import Extension.
From Kcert.Forms.ordered_max Require Import Extension.
From Kcert.Forms.index_narrow Require Import Extension.
From Kcert.Forms.floating_half2 Require Import Extension.
From Kcert.Forms.half_dot_fma Require Import BFloatExtension.
From Kcert.Forms.integer_int4_pair Require Import Extension.
From Kcert.Forms.integer_int4_raw_pair Require Import Extension.
From Kcert.Forms.fp16_vector_load Require Import Extension.
From Kcert.Forms.integer_ternary_dot Require Import Extension.
From Kcert.Forms.constant_lookup Require Import Extension.
From Kcert.Forms.integer_packed_dot4 Require Import Extension.
From Kcert.Forms.integer_subgroup Require Import Extension.
From Kcert.Forms.warp_fold_tree Require Import Extension.
From Kcert.Forms.warp_row_softmax Require Import Extension.
From Kcert.Forms.warp_row_layernorm Require Import Extension.
From Kcert.Forms.tf32_mma Require Import Extension.
From Kcert.Forms.tf32_phase_staged Require Import Extension.
From Kcert.Forms.tf32_phase_blocktap Require Import Extension.
From Kcert.Forms.tf32_row_packed Require Import Extension.
From Kcert.Forms.split_tf32_conv Require Import Extension.
From Kcert.Forms.tf32_window_narrow Require Import Extension.
From Kcert.Forms.tf32_window_prerounded Require Import Extension.
From Kcert.Forms.source_sequence Require Import Extension.
From Kcert.Forms.ordered_shared_tree Require Import Extension.
From Kcert.Forms.readonly_cache Require Import Extension.
From Kcert.Forms.own_complete_launch Require Import Extension.
From Kcert.Forms.ordered_tile_gemm Require Import Extension.
From Kcert.Forms.ordered_tile_balanced Require Import Extension.
From Kcert.Forms.split_tf32_mma Require Import Extension.
From Kcert.Forms.tf32_mma_gemm Require Import Extension.
From Kcert.Forms.tf32_wgmma Require Import Extension.
From Kcert.Forms.ordered_tile_conv Require Import Extension.
From Kcert.Forms.ordered_conv_epilogue Require Import Extension.
From Kcert.Forms.ordered_gemm_epilogue Require Import Extension.
From Kcert.Forms.tf32_phase_epilogue Require Import Extension.
From Kcert.Forms.tf32_mma_gemm_epilogue Require Import Extension.
From Kcert.Forms.tf32_row_conv_epilogue Require Import Extension.
From Kcert.Forms.tf32_row_conv_interleave Require Import Extension.
From Kcert.Forms.ordered_conv_tail Require Import Extension.
From Kcert.Forms.loop_map_group_pipeline Require Import GroupPipelineClosed.
From Kcert.Forms.loop_specialize_aligned Require Import Extension.
From Kcert.Forms.loop_interchange Require Import Extension.
From Kcert.Forms.loop_hoist_invariant Require Import Extension.
From Kcert.Forms.loop_unroll_and_jam Require Import Extension.
From Kcert.Forms.loop_narrow_causal_domain Require Import Extension.
From Kcert.Forms.pipeline_fuse_stages Require Import Extension.
From Kcert.Core Require Import OwnedUnrollRule OwnedOperandRule OwnedScheduleRule OwnedHalf2Rule OwnedInt4PairRule OwnedRawInt4Rule OwnedFp16VectorLoadRule OwnedTernaryDotRule OwnedConstantLookupRule OwnedPackedDot4Rule OwnedOrderedSharedTreeRule OwnedReadonlyCacheRule CacheHintEmission.
Import ListNotations.
Open Scope string_scope.

Definition exact_pass name exact owned:kdsl_pass:=
  {|kdsl_pass_name:=name;kdsl_pass_version:=1;kdsl_pass_stage:=NormalizedGpuStage;
    kdsl_pass_rule:=ExactPass exact owned|}.

Definition kdsl_strict_base_passes:list kdsl_pass:=[
  {|kdsl_pass_name:="source.own_complete_launch";kdsl_pass_version:=1;kdsl_pass_stage:=NormalizedGpuStage;
    kdsl_pass_rule:=ExactStepPass false prepare_complete_owned_exact_step|};

  exact_pass "integer.add.swap" add_operand_extension
    (Some(fun _ _ _ _ context=>owned_operand_rule context "arith.addi"));
  exact_pass "integer.multiply.swap" multiply_operand_extension
    (Some(fun _ _ _ _ context=>owned_operand_rule context "arith.muli"));
  exact_pass "loop.parallelize" parallel_extension None;
  exact_pass "loop.vectorize" vector_extension None;
  exact_pass "loop.map_rectangular" rectangular_extension None;
  exact_pass "loop.map_output_folds" output_fold_extension None;
  exact_pass "loop.map_output_folds_tiled" tiled_output_fold_extension None;
  exact_pass "loop.map_output_folds_lanes" lane_output_extension None;
  exact_pass "loop.output-group" grouped_extension None;
  exact_pass "memory.fp16.pack" packet_extension None;
  exact_pass "memory.store.sink" store_scheduling_extension None;
  exact_pass "memory.load.hoist" load_scheduling_extension
    (Some(fun _ _ _ _ context=>owned_schedule_rule context true));
  exact_pass "sequence.readonly.swap" sequence_scheduling_extension
    (Some(fun _ _ _ _ context=>owned_schedule_rule context false));
  exact_pass "sequence.schedule" batch_scheduling_extension None;
  exact_pass "index.zero.replace" zero_index_extension None;
  exact_pass "index.lanes.rematerialize" lane_replay_extension None;
  exact_pass "loop.unroll_hint" unroll_hint_extension
    (Some(fun _ _ _ _ context=>owned_unroll_rule context));
  exact_pass "loop.tile_serial" serial_tile_extension None;
  exact_pass "loop.reindex" reindex_extension None;
  {|kdsl_pass_name:="loop.map_group_pipeline";kdsl_pass_version:=1;kdsl_pass_stage:=NormalizedGpuStage;
    kdsl_pass_rule:=ExactStepPass false group_pipeline_rule_final|};
  exact_pass "floating.ordered_max" ordered_max_extension None;
  exact_pass "index.narrow_readonly" readonly_index_narrow_extension None;
  exact_pass "floating.pack_half2" half2_extension
    (Some(fun _ _ _ _ context=>owned_half2_rule context));
  exact_pass "floating.bf16-dot.fma" bfloat_fma_extension None;
  exact_pass "integer.pack_int4_decode" int4_pair_extension
    (Some(fun _ _ _ _ context=>owned_int4_pair_rule context));
  exact_pass "integer.pack_int4_fp32" raw_int4_extension
    (Some(fun _ _ _ _ context=>owned_raw_int4_rule context));
  exact_pass "memory.fp16.vector_load" fp16_vector_load_extension
    (Some(fun _ _ _ _ context=>owned_fp16_vector_load_rule context));
  exact_pass "integer.ternary_dot16" ternary_dot_extension
    (Some(fun _ _ _ _ context=>owned_ternary_dot_rule context));
  exact_pass "memory.constant_lookup" constant_lookup_extension
    (Some(fun _ _ _ _ context=>owned_constant_lookup_rule context));
  exact_pass "integer.packed_dot4" packed_dot4_extension
    (Some(fun _ _ _ _ context=>owned_packed_dot4_rule context));
  exact_pass "loop.reduce_i32_subgroup" i32_subgroup_extension None;
  exact_pass "loop.warp_fold_tree" warp_fold_tree_extension None;
  exact_pass "loop.warp_row_softmax" warp_row_softmax_extension None;
  exact_pass "loop.warp_row_layernorm" warp_row_layernorm_extension None;
  exact_pass "contraction.tf32_mma" tf32_mma_extension None;
  exact_pass "contraction.tf32_phase_staged" tf32_phase_staged_extension None;
  exact_pass "contraction.tf32_phase_blocktap" tf32_phase_blocktap_extension None;
  exact_pass "contraction.tf32_row_packed" tf32_row_packed_extension None;
  exact_pass "contraction.split_tf32_conv" split_tf32_conv_extension None;
  exact_pass "contraction.tf32_window_narrow" tf32_window_narrow_extension None;
  exact_pass "contraction.tf32_window_prerounded" tf32_window_prerounded_extension None;
  exact_pass "contraction.tf32_window_prerounded_periodic" tf32_window_prerounded_periodic_extension None;
  exact_pass "memory.readonly_cache" readonly_cache_extension
    (Some(fun _ _ _ _ context=>owned_readonly_cache_rule context));
  exact_pass "floating.ordered_shared_tree" ordered_shared_tree_extension
    (Some(fun _ _ _ _ context=>owned_ordered_shared_tree_rule context));
  exact_pass "loop.register_product" register_product_extension None;
  exact_pass "contraction.ordered_fp32_tiles" ordered_tile_extension None;
  exact_pass "contraction.ordered_fp32_tiles_balanced" ordered_tile_balanced_extension None;
  exact_pass "contraction.split_tf32_mma" split_tf32_extension None;
  exact_pass "contraction.tf32_mma_gemm" tf32_mma_gemm_extension None;
  exact_pass "contraction.tf32_wgmma" tf32_wgmma_extension None;
  exact_pass "contraction.ordered_fp32_conv" ordered_conv_extension None;
  exact_pass "contraction.ordered_fp32_conv_epilogue" ordered_conv_epilogue_extension None;
  exact_pass "contraction.ordered_fp32_tiles_epilogue" ordered_gemm_epilogue_extension None;
  exact_pass "contraction.tf32_phase_epilogue" tf32_phase_epilogue_extension None;
  exact_pass "contraction.tf32_mma_gemm_epilogue" tf32_mma_gemm_epilogue_extension None;
  exact_pass "contraction.tf32_row_conv_epilogue" tf32_row_conv_epilogue_extension None;
  exact_pass "contraction.tf32_row_conv_interleave" tf32_row_conv_interleave_extension None;
  exact_pass "contraction.ordered_fp32_conv_tail" ordered_conv_tail_extension None;
  exact_pass "conv.depthwise_nhwc" depthwise_nhwc_extension None;
  exact_pass "memory.cache_hint" cache_hint_extension
    (Some(fun _ _ _ _ context=>owned_cache_hint_rule context));
  exact_pass "loop.specialize_aligned" specialize_aligned_extension None;
  exact_pass "loop.interchange" loop_interchange_extension None;
  exact_pass "loop.hoist_invariant" loop_hoist_invariant_extension None;
  exact_pass "loop.unroll_and_jam" loop_unroll_and_jam_extension None;
  exact_pass "loop.narrow_causal_domain" narrow_causal_domain_extension None;
  exact_pass "pipeline.fuse_tile_stages" fuse_tile_stages_extension None].

(** A transform sequence composes passes of the base list in one step. *)
Definition source_extension_base_registry target selector schema:=exact_pass_extensions kdsl_strict_base_passes target selector schema.
Definition kdsl_strict_passes:list kdsl_pass:=List.app kdsl_strict_base_passes
  [exact_pass "source.transform_sequence"
    (fun target selector schema=>source_sequence_extension target selector schema
      (source_extension_base_registry target selector schema))None].

Theorem kdsl_strict_identities:exact_identities_agree kdsl_strict_passes.
Proof. intros target selector schema;repeat constructor. Qed.

Definition source_extension_registry target selector schema:=exact_pass_extensions kdsl_strict_passes target selector schema.
Definition source_stage_apply target original selector schema initial current proposal:=
  source_catalog_stage_apply target original selector schema initial(source_extension_registry target selector schema)current proposal.
Definition replay_source_passes target original selector schema initial current schedule:=
  replay_source_catalog target original selector schema initial(source_extension_registry target selector schema)current schedule.
Definition source_api_apply target(session:source_session target)handle proposal:=
  source_catalog_api_apply target session
    (source_extension_registry target(session_selector _ session)(session_schema _ session))handle proposal.
Definition source_api_replay target(session:source_session target)schedule:=
  source_catalog_api_replay target session
    (source_extension_registry target(session_selector _ session)(session_schema _ session))schedule.
Definition strict_source_catalog_identity:string:="kcert.exact-source-strict-catalog/v1".
Definition source_api_descriptions target(session:source_session target):=
  source_catalog_api_descriptions target session
    (source_extension_registry target(session_selector _ session)(session_schema _ session)).

(** The terminal grid slot (framework/GridSourceStage.v): applied only as the last step of a schedule,
    after a checked serial prefix. *)
From Kcert.Framework Require Import GridSourceStage.
From Kcert.Forms.rnn_persistent Require Import Extension.
Definition kdsl_grid_passes target selector schema : list (grid_source_extension target selector schema) :=
 [rnn_terminal_extension target selector schema].
Definition source_grid_apply target original selector schema initial current extension parameters :=
  @apply_grid_extension target original selector schema initial current extension parameters.


Definition source_api_rnn_grid_apply target (session:source_session target) (handle:source_handle target session) parameters :=
 @apply_grid_extension target _ _ _ _ handle (rnn_terminal_extension target (session_selector _ session) (session_schema _ session)) parameters.
Definition source_api_grid_module target (session:source_session target)
 (candidate:grid_stage_candidate target _ _ _ (session_admission _ session)) :=
 grid_step_module _ _ _ _ _ (grid_last _ _ _ _ _ candidate).
Definition source_api_grid_plan target (session:source_session target)
 (candidate:grid_stage_candidate target _ _ _ (session_admission _ session)) :=
 grid_source_plan (grid_step_checked _ _ _ _ _ (grid_last _ _ _ _ _ candidate)).

Definition source_api_grid_resource_check target (session:source_session target)
 (candidate:grid_stage_candidate target _ _ _ (session_admission _ session)) digest receipt :=
 let checked:=grid_step_checked _ _ _ _ _ (grid_last _ _ _ _ _ candidate) in
 SourceLaunch.source_launch_request target (grid_source_plan checked)
   (SourceInputContract.contract_decoded_kernel _ _ _ _ (grid_source_contract checked)) digest receipt.
