(** Zero-synchronization binding, schedule, and caller checks for the ordered row
    reduction pipeline (#1701 Wave 5).
    Verified row kernel emission lives in [core/WgmmaOrderedRowNwpEmission.v]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat NArith.NArith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR NormalizedTypes.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf OrderedRowReduction.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaTmaRnePointwise WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource WgmmaStridedReductionFusion.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Record orp_plan := {
  orp_base:gr_plan;
  orp_lanes:warp_fold_syntax;
  orp_lane_input:nat;
  orp_final:orr_final;
  orp_depth:nat;
  orp_physical:nat;
  orp_warp_scratch:nat;
  orp_output:nat;
  orp_lane_rows:source_pipeline_argument;
  orp_final_rows:source_pipeline_argument
}.

Definition orp_logical plan := Nat.pow 2 (orp_depth plan).
Definition orp_rows_cap plan := gt_rows_cap (wwp_shape (gr_gemm (orp_base plan))).
Definition orp_stage_view params bindings name words :=
  match wf_parameter_position params name with
  | Some position=>match wgn_pointer_arg bindings position,gfw_parameter_extent params position with
    | Some argument,Some extent=>if Nat.eqb extent words then Some argument else None
    | _,_=>None end
  | None=>None end.
Definition orp_stage_rows params (bindings:list source_pipeline_argument) name :=
  match wf_parameter_position params name with
  | Some position=>nth_error bindings position
  | None=>None end.

Definition orp_link target (lanes final:source_pipeline_component target)
    base depth physical lane_syntax lane_input final_syntax :=
  let lane_origin:=source_api_native_origin target (pipeline_session _ lanes) in
  let final_origin:=source_api_native_origin target (pipeline_session _ final) in
  let lp:=subgroup_origin_parameters lane_origin in let fp:=subgroup_origin_parameters final_origin in
  let lb:=pipeline_arguments _ lanes in let fb:=pipeline_arguments _ final in
  let final_loop:=orr_loop final_syntax in
  let m:=gt_rows_cap (wwp_shape (gr_gemm base)) in let warps:=Nat.pow 2 depth in
  match orp_stage_view lp lb lane_input (gr_extent base),
        orp_stage_view lp lb (wf_view lane_syntax) (m*warps),
        orp_stage_view fp fb (orr_final_input final_syntax) (m*warps),
        orp_stage_view fp fb (sl_view final_loop) m,
        orp_stage_rows lp lb (wf_rows lane_syntax),orp_stage_rows fp fb (sl_upper final_loop) with
  | Some leaf,Some warp,Some consumed,Some out,Some lr,Some fr=>
    if Nat.eqb leaf (gr_output base) && Nat.eqb warp consumed then
      Some {|orp_base:=base;orp_lanes:=lane_syntax;orp_lane_input:=lane_input;orp_final:=final_syntax;
        orp_depth:=depth;orp_physical:=physical;orp_warp_scratch:=warp;orp_output:=out;
        orp_lane_rows:=lr;orp_final_rows:=fr|}
    else None
  | _,_,_,_,_,_=>None end.

Definition orp_scheduleb leaves warps physical :=
  Nat.eqb leaves (128*warps) && (0<?warps)%nat && (warps<=?32)%nat &&
  Nat.eqb warps (Nat.pow 2 (Nat.log2 warps)) &&
  (0<?physical)%nat && (physical<=?warps)%nat && Nat.eqb (warps mod physical) 0.

Definition orp_bind target (gemm leaf lanes final:source_pipeline_component target)
    powers normals grid leaves order physical :=
  let warps:=leaves/128 in let depth:=Nat.log2 warps in
  if orp_scheduleb leaves warps physical then
    let lane_origin:=source_api_native_origin target (pipeline_session _ lanes) in
    let final_origin:=source_api_native_origin target (pipeline_session _ final) in
    match gr_bind target gemm leaf powers normals grid leaves order,
          orr_lane_decode warps (subgroup_origin_body lane_origin),
          orr_final_decode depth (subgroup_origin_body final_origin) with
    | Some base,Some (syntax,input),Some tree=>orp_link target lanes final base depth physical syntax input tree
    | _,_,_=>None end
  else None.

Definition orp_caller_check target plan (retained:list (source_pipeline_component target)) values entries :=
  let base:=orp_base plan in let wide:=gr_gemm base in let m:=orp_rows_cap plan in
  let positions:=[gr_dropped base;gr_output base;orp_warp_scratch plan;orp_output plan] in
  let extents:=[Z.to_nat (wwp_c_extent wide);gr_extent base;m*orp_logical plan;m] in
  let reads:=gr_input_a base::gr_input_b base::map gfw_view_argument (gr_reads base) in
  let sizes:=Z.to_nat (wwp_a_extent wide)::Z.to_nat (wwp_b_extent wide)::map gfw_view_words (gr_reads base) in
  gr_caller_check base values entries &&
  match wgn_bound_index values (gr_rows base),wgn_bound_index values (orp_lane_rows plan),
        wgn_bound_index values (orp_final_rows plan),
        wgn_pointer_ranges entries values positions extents,wgn_pointer_ranges entries values reads sizes with
  | Some rows,Some lane_rows,Some final_rows,Some writes,Some read_views=>
    Z.eqb rows lane_rows && Z.eqb rows final_rows && wgn_ranges_disjoint writes &&
    forallb (fun write=>forallb (wgn_ranges_separate write) read_views) writes &&
    forallb (fun stage=>forallb (fun binding=>
      gr_dead_binding values entries (gr_output base) binding &&
      gr_dead_binding values entries (orp_warp_scratch plan) binding)
      (pipeline_arguments _ stage)) retained
  | _,_,_,_,_=>false end.

Definition orp_gemm_arguments_for base :=
  [PipelineArgument (gr_input_a base);PipelineArgument (gr_input_b base);PipelineArgument (gr_dropped base);
    gr_rows base;gr_depth base].
Definition orp_gemm_arguments plan := orp_gemm_arguments_for (orp_base plan).
Definition orp_row_arguments plan :=
  let base:=orp_base plan in
  ([PipelineArgument (gr_dropped base);PipelineArgument (orp_output plan);gr_rows base] ++
   map (fun view=>PipelineArgument (gfw_view_argument view)) (gr_reads base))%list.

Definition orp_row_entry := "ordered_row_reduce".
Definition orp_gemm_maps_for base := orp_wide_maps (gr_gemm base).
Definition orp_gemm_maps plan := orp_gemm_maps_for (orp_base plan).
Definition orp_row_shared_bytes plan := 4*orp_logical plan.
Definition orp_row_reads plan := combine (gr_reads (orp_base plan)) (seq 3 (List.length (gr_reads (orp_base plan)))).

Lemma orp_link_fields : forall target lanes final base depth physical syntax input tree plan,
  orp_link target lanes final base depth physical syntax input tree=Some plan ->
  orp_base plan=base /\ orp_lanes plan=syntax /\ orp_lane_input plan=input /\
  orp_final plan=tree /\ orp_depth plan=depth /\ orp_physical plan=physical.
Proof.
  intros target lanes final base depth physical syntax input tree plan Linked.
  unfold orp_link in Linked.
  repeat match type of Linked with
    | context[orp_stage_view ?params ?bindings ?name ?size]=>
      destruct (orp_stage_view params bindings name size);[|discriminate]
    | context[orp_stage_rows ?params ?bindings ?name]=>
      destruct (orp_stage_rows params bindings name);[|discriminate]
    | (if ?gate then _ else _)=_ => destruct gate;[|discriminate]
    end.
  now injection Linked as <-.
Qed.

Theorem orp_bound_sources : forall target gemm leaf lanes final powers normals grid leaves order physical plan,
  orp_bind target gemm leaf lanes final powers normals grid leaves order physical=Some plan ->
  gr_bind target gemm leaf powers normals grid leaves order=Some (orp_base plan) /\
  orp_scheduleb leaves (leaves/128) physical=true /\
  orr_lane_decode (leaves/128)
    (subgroup_origin_body (source_api_native_origin target (pipeline_session _ lanes)))=
    Some (orp_lanes plan,orp_lane_input plan) /\
  orr_final_decode (orp_depth plan)
    (subgroup_origin_body (source_api_native_origin target (pipeline_session _ final)))=Some (orp_final plan) /\
  orp_depth plan=Nat.log2 (leaves/128) /\ orp_physical plan=physical.
Proof.
  intros target gemm leaf lanes final powers normals grid leaves order physical plan Bound.
  unfold orp_bind in Bound.
  destruct (orp_scheduleb _ _ _) eqn:Schedule;[|discriminate].
  destruct (gr_bind _ _ _ _ _ _ _ _) as [base|] eqn:Checked;[|discriminate].
  destruct (orr_lane_decode _ _) as [[syntax input]|] eqn:Lane;[|discriminate].
  destruct (orr_final_decode _ _) as [tree|] eqn:Final;[|discriminate].
  destruct (orp_link_fields _ _ _ _ _ _ _ _ _ _ Bound) as [A [B [C [D [E F]]]]].
  now rewrite A,B,C,D,E,F.
Qed.

Theorem orp_logical_warp_coverage : forall leaves warps physical,
  orp_scheduleb leaves warps physical=true ->
  forall logical, logical<warps ->
  exists batch thread_warp, batch<warps/physical /\ thread_warp<physical /\
    logical=batch*physical+thread_warp /\
    forall b t,b<warps/physical -> t<physical -> logical=b*physical+t ->
      b=batch /\ t=thread_warp.
Proof.
  intros leaves warps physical Schedule logical Logical.
  unfold orp_scheduleb in Schedule;repeat rewrite andb_true_iff in Schedule.
  destruct Schedule as [[[[[[_ _] _] _] Positive] _] Divides].
  apply Nat.ltb_lt in Positive. apply Nat.eqb_eq in Divides.
  pose proof (Nat.div_mod warps physical ltac:(lia)) as Flatten.
  pose proof (Nat.div_mod logical physical ltac:(lia)) as Slot.
  pose proof (Nat.mod_upper_bound logical physical ltac:(lia)) as Thread.
  exists (logical/physical),(logical mod physical).
  split;[nia|]. split;[exact Thread|]. split;[nia|].
  intros b t _ T Same. split.
  - apply (Nat.div_unique logical physical b t T). nia.
  - apply (Nat.mod_unique logical physical b t T). nia.
Qed.

Lemma orp_lane_vector_covers_four_columns : forall leaves warps physical logical lane component,
  orp_scheduleb leaves warps physical=true -> logical<warps -> lane<32 -> component<4 ->
  let column:=128*logical+4*lane in
  column mod 4=0 /\ column+component<leaves.
Proof.
  intros leaves warps physical logical lane component Schedule Warp Lane Component column.
  unfold orp_scheduleb in Schedule;repeat rewrite andb_true_iff in Schedule.
  destruct Schedule as [[[[[[Columns _] _] _] _] _] _].
  apply Nat.eqb_eq in Columns. subst leaves. unfold column.
  split;[|lia].
  replace (128*logical+4*lane) with ((32*logical+lane)*4) by lia.
  apply Nat.mod_mul. discriminate.
Qed.

Theorem orp_caller_activity_and_liveness : forall target plan retained values entries,
  orp_caller_check target plan retained values entries=true ->
  gr_caller_check (orp_base plan) values entries=true /\
  (exists rows,wgn_bound_index values (gr_rows (orp_base plan))=Some rows /\
    wgn_bound_index values (orp_lane_rows plan)=Some rows /\
    wgn_bound_index values (orp_final_rows plan)=Some rows) /\
  forall stage binding,In stage retained -> In binding (pipeline_arguments _ stage) ->
    gr_dead_binding values entries (gr_output (orp_base plan)) binding=true /\
    gr_dead_binding values entries (orp_warp_scratch plan) binding=true.
Proof.
  intros target plan retained values entries Check.
  unfold orp_caller_check in Check;apply andb_true_iff in Check as [Caller Check].
  split;[exact Caller|].
  destruct (wgn_bound_index _ (gr_rows _)) as [rows|] eqn:Rows;[|discriminate].
  destruct (wgn_bound_index _ (orp_lane_rows _)) as [lanes|] eqn:Lane;[|discriminate].
  destruct (wgn_bound_index _ (orp_final_rows _)) as [tree|] eqn:Final;[|discriminate].
  repeat match type of Check with context[wgn_pointer_ranges ?entries ?values ?ids ?sizes] =>
    destruct (wgn_pointer_ranges entries values ids sizes);[|discriminate] end.
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[LaneEq TreeEq] _] _] Live].
  apply Z.eqb_eq in LaneEq,TreeEq;subst lanes tree.
  split;[exists rows;auto|].
  intros stage binding Member Bound.
  apply forallb_forall with (x:=stage) in Live;[|exact Member].
  apply forallb_forall with (x:=binding) in Live;[|exact Bound].
  now apply andb_true_iff in Live.
Qed.
