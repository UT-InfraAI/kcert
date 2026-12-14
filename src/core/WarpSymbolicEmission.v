(** * Proved native emission of warp folds and warp rows (#1701)

    [source_api_emit_native_warp] prints the first warp program candidate in
    the order of the legacy selector. It returns no text unless [wp_checkb] and
    [wsy_checkb] accept the decoded typing module. A warp fold then has no
    text at all: emit/TargetMacroPrinter.v refuses it
    ([wf_print_function_refuses_proved_stages]), and so does every warp row
    ([wf_print_function_refuses_warp_rows]): the legacy row printers were
    deleted (#1701). [warp_emit_proved_sound]: every maximal run of the printed
    program finishes with the bytes of the session's original serial source, on
    a device that satisfies [ptx_shfl_sync_bfly]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations NormalizedStructured ExecutionOutcome WarpProgram.
From Kcert.Spec.target Require Import Launch Baseline PtxShflSync.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import base.NativeArgumentSeparation integer.SubgroupNativeOrigin.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Analyses.warprow Require Import WarpRowNative WarpRowCheck WarpRowNormalized.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Analyses.warprow Require Import WarpRowPacketNormalized WarpRowPacketCheck WarpRowLayerNormPlan WarpRowLayerNormNormalized
  WarpRowLayerNormShiftedPlan WarpRowLayerNormShiftedNormalized WarpRowLayerNormGatherPlan WarpRowLayerNormGatherNormalized
  WarpRowGatherPlan WarpRowGatherNormalized.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext TrackedExecutionHistory.
From Kcert.Forms.warp_exchange Require Import FoldProgram RowProgram WarpSymbolicCheck WarpSymbolicRefinement.
From Kcert.Core Require Import TrackedExecutionFacade OrderedTileSyncEmission WarpSubgroupEmission.
Import ListNotations.
Open Scope string_scope.

Definition warp_stage_function source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>Some function | _=>None end | _=>None end.
Definition warp_address_bits target := match config_address_width (source_contract_memory target) GlobalDomain with Index32=>32%Z | Index64=>64%Z end.
(** Whether the target prints a wide transport of the packet row: a step it cannot print stays scalar. Moved from
    the deleted emit/WarpRowPacketPrinter.v (#1701). *)
Definition wrp_render_transport bits capabilities transport:=match capabilities with
 | Some checked=>normalized_print_vector_transport bits checked transport|None=>None end.
(** The candidates, in the order of the selector [wf_print_function] of emit/TargetMacroPrinter.v: a stage that a
    row printer without a builder would take has none. *)
Definition warp_candidates target session (handle:source_handle target session) sites function : list (bool*nat*warp_program) :=
  let source:=stage_source _ _ _ _ _ handle in
  let origin:=Some (source_api_native_origin target session) in let flags:=source_api_native_noalias_mask target session handle in
  match rlgb_native_plan_of origin 64 flags sites function,rlnhb_native_plan_of origin 64 flags sites function,
    rlnb_native_plan_of origin 64 flags sites function with
  | Some native,_,_=>[(false,warp_row_width (rlgp_levels (rlgn_plan (rlgb_recipe native))),rb_rlgb_program source native)]
  | None,Some native,_=>[(false,warp_row_width (rlnp_levels (rlnhp_base (rlnhn_plan (rlnhb_recipe native)))),rb_rlnhb_program source native)]
  | None,None,Some native=>[(false,warp_row_width (rlnp_levels (rlnn_plan (rlnb_recipe native))),rb_rlnb_program source native)]
  | None,None,None=>match wrp_native_plan_of origin 64 flags sites function with
    | Some native=>match rb_packet_program (fun transport=>match wrp_render_transport (warp_address_bits target)
        (baseline_vector_transport (selected_contract target)) transport with Some _=>true | None=>false end) source native with
      | Some program=>[(false,warp_row_width (wpp_levels (wpr_plan (wpn_recipe native))),program)] | None=>[] end
    | None=>match wrgb_native_plan_of origin 64 flags sites function,wrs_native_plan_of origin 64 flags sites function,
        wr_native_plan_of origin 64 flags sites function with
      | Some native,_,_=>match rb_gather_program source native with
        | Some program=>[(false,warp_row_width (wrgp_levels (wrgn_plan (wrgb_recipe native))),program)] | None=>[] end
      | None,None,None=>match wf_native_plan_of origin 64 flags sites function with
        | Some native=>match wfb_program source function native with Some program=>[(true,32%nat,program)] | None=>[] end
        | None=>[] end
      | None,None,Some native=>match rb_wr_program source native with
        | Some program=>[(false,warp_row_width (wrp_levels (wrr_plan (wrn_recipe native))),program)] | None=>[] end
      | _,_,_=>[] end end end.
Definition source_api_emit_native_warp target session (handle:source_handle target session) : option string :=
  match source_api_native_bound_plan target session handle,warp_stage_function (stage_source _ _ _ _ _ handle) with
  | Some sites,Some function=>match warp_candidates target session handle sites function with
    | (fold,width,program)::_=>match wp_typing_module program with
      | Some typed=>if wp_checkb program && wsy_checkb fold width (source_api_native_origin target session) (source_api_native_noalias_mask target session handle) sites program typed
        then subgroup_emit_text target session handle sites program else None
      | None=>None end
    | []=>None end
  | _,_=>None end.

Theorem warp_emit_proved_sound : forall target session (handle:source_handle target session) text,
  source_api_emit_native_warp target session handle=Some text ->
  exists sites function fold width program typed,
    source_api_native_bound_plan target session handle=Some sites /\
    warp_stage_function (stage_source _ _ _ _ _ handle)=Some function /\
    hd_error (warp_candidates target session handle sites function)=Some (fold,width,program) /\
    subgroup_emit_text target session handle sites program=Some text /\
    wp_typing_module program=Some typed /\ subgroup_program_refines target session program typed.
Proof.
  intros target session handle text Emitted;unfold source_api_emit_native_warp in Emitted.
  destruct (source_api_native_bound_plan target session handle) as [sites|] eqn:Bounds;[|discriminate].
  destruct (warp_stage_function _) as [function|] eqn:Function;[|discriminate].
  destruct (warp_candidates target session handle sites function) as [|[[fold width] program] rest] eqn:Candidates;[discriminate|].
  destruct (wp_typing_module program) as [typed|] eqn:Typed;[|discriminate].
  destruct (wp_checkb program && wsy_checkb _ _ _ _ _ _ _) eqn:Checked;[|discriminate].
  apply Bool.andb_true_iff in Checked as [Whole Symbolic].
  exists sites,function,fold,width,program,typed.
  split;[reflexivity|split;[reflexivity|split;[rewrite Candidates;reflexivity|split;[exact Emitted|split;[exact Typed|]]]]].
  intros values entries Input.
  assert (Wide:source_contract_index target=Index64).
  { unfold wsy_checkb in Symbolic;change (subgroup_origin_index (source_api_native_origin target session)) with (source_contract_index target) in Symbolic.
    destruct (source_contract_index target);try reflexivity;discriminate. }
  unfold source_api_native_bound_plan in Bounds;rewrite <-(stage_parameters _ _ _ _ _ handle),Wide in Bounds.
  unfold source_api_native_noalias_mask in Symbolic;rewrite <-(stage_parameters _ _ _ _ _ handle) in Symbolic.
  exact (wsy_refines _ _ _ _ _ _ _ _ _ _ Bounds Whole Symbolic Input).
Qed.

Section Tracked.
Context {target:baseline_target} {session:source_session target}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session) (session_schema _ session) (session_admission _ session)}
  {relations:source_numerical_context_relations} (context:source_numerical_context target session policy relations).
Definition tracked_emit_native_warp (handle:tracked_execution_handle context) : option string :=
  match ots_tracked_source_handle context handle with
  | Some current=>source_api_emit_native_warp target session current | None=>None end.
Theorem tracked_warp_emit_proved_sound : forall handle text,
  tracked_emit_native_warp handle=Some text ->
  exists current sites function fold width program typed,
    ots_tracked_source_handle context handle=Some current /\
    stage_source _ _ _ _ _ current=tracked_execution_source context handle /\
    source_api_native_bound_plan target session current=Some sites /\
    warp_stage_function (tracked_execution_source context handle)=Some function /\
    hd_error (warp_candidates target session current sites function)=Some (fold,width,program) /\
    subgroup_emit_text target session current sites program=Some text /\
    wp_typing_module program=Some typed /\ subgroup_program_refines target session program typed.
Proof.
  intros handle text Emitted;unfold tracked_emit_native_warp in Emitted.
  destruct (ots_tracked_source_handle context handle) as [current|] eqn:Found;[|discriminate].
  destruct (ots_tracked_source_handle_stage context handle current Found) as [_ [Source _]].
  destruct (warp_emit_proved_sound _ _ _ _ Emitted) as [sites [function [fold [width [program [typed [Bounds [Function [Head [Text [Typed Refines]]]]]]]]]]].
  exists current,sites,function,fold,width,program,typed;rewrite <-Source;repeat split;assumption.
Qed.
End Tracked.
