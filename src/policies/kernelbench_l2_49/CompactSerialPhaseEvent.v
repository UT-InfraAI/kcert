(** One event of the checked serial convolution with a compact store. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome NormalizedDeclarations RuntimeBinding RuntimeStructured
  StructuredIR FloatingBits FloatingValue RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupEpilogue I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourceFold.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvRecipe Tf32ConvEvent Tf32ConvEpilogueTemplate
  Tf32ConvInterleaveTemplate Tf32ConvInterleaveEvent Tf32ConvInterleaveKernel CompactVolumeSource.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactShape.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactSerialCropEvent.
Import ListNotations.
Local Open Scope Z_scope.

Definition wcvs_crop_address shape row position :=
  let flat:=row*wcvs_plane shape+position in
  if wcvs_ready shape flat then Some (pg_eval flat (wcvs_word shape)) else None.

Theorem wcvs_convolution_event syntax ids shape cfg ctx sink :
  wcvc_layoutb shape=true ->
  tg_source_facts syntax ids shape ->
  tg_source_facts (tge_projection syntax ids) ids shape ->
  wcvs_check syntax shape sink=true ->
  tg_scatter_event syntax ids shape cfg ctx [] (wcvs_crop_address shape)
    (fun syntax=>wf_column_with syntax (wf_after_fold_with syntax (wcvs_finish syntax sink)))
    (fun rows=>0<=rows<=1024).
Proof.
  intros Shape Facts Projection Checked rows parent fuel memory after base wbase obase r j xview wview oview
    Room Row Obase Context Constant Constants Hzero Hone Hterms Hbase Hwbase Hobase Hj Hr Hch Hinit Hx Hw Hout
    Element Offset Strides Literals Views B0 W0 O0 J0 R0 AddressBound WeightBound OutputBound PlaneBound LoutBound OcBound Run.
  pose proof (l49_checked_shape_canonical shape Shape) as [pd [ph [pw [D [H [W S]]]]]].
  assert (Nobias: tgi_has_bias ids=false).
  { rewrite (tgf_bias _ _ _ Facts), S. reflexivity. }
  pose proof (tgf_value _ _ _ Facts) as Value. rewrite Nobias in Value.
  change (wf_value syntax=tge_dot syntax) in Value.
  destruct (tgi_event_fold syntax ids shape cfg ctx Projection Context (wcvs_finish syntax sink) parent fuel memory after base wbase j
    xview wview Constant Constants Hzero Hone Hterms Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound
    PlaneBound LoutBound Run) as [f1 [e1 [K1 [_ [Dot After]]]]].
  pose proof (tgf_tail _ _ _ Facts) as Tail. unfold tg_tail_template in Tail. rewrite Nobias in Tail. cbn [app] in Tail.
  unfold wf_after_fold_with in After.
  destruct (wf_tail syntax) as [|action [|other rest]]; try discriminate.
  cbn [map] in Tail. injection Tail as Action. cbn [wf_after_fold_with fold_right] in After.
  destruct (tgi_index_step cfg ctx f1 e1 memory [] after action (wcvs_finish syntax sink)
    (tid_outidx (tgi_base ids)) Add (tid_obase (tgi_base ids)) (wf_column syntax) obase j Context Action
    ltac:(cbn;auto) (K1 _ _ Hobase) (K1 _ _ Hj)
    ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808 in *; lia) After)
    as [f2 [e2 [K2 [Index Finish]]]].
  cbn [tc_binary_value] in Index.
  rewrite <- (tgf_index _ _ _ Facts), Obase in Index. fold (wcvs_plane shape) in Index.
  assert (Range:0<=r*wcvs_plane shape+j<=wcvs_limit shape).
  { unfold wcvs_limit. unfold wcvs_plane in *. nia. }
  pose proof (wcvs_finish_run syntax sink shape cfg ctx f2 e2 memory after (r*wcvs_plane shape+j)
    Checked Context Range Index (fun id z C R=>K2 _ _ (K1 _ _ (Constant id z C R))) Finish) as Access.
  unfold wcvs_crop_address. destruct (wcvs_ready shape (r*wcvs_plane shape+j)); [|exact Access].
  destruct Access as [f3 [e3 [Keep [Addr Write]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Write) as [f4 [e4 [m4 [_ [Store End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold eval_instruction_in_context in Store. rewrite Context in Store. cbn [bind_execution] in Store.
  unfold lookup_runtime_view in Store. rewrite (Keep _ _ (K2 _ _ (K1 _ _ Hout))) in Store.
  cbn [bind_execution] in Store. unfold lookup_binding in Store. rewrite Value, (Keep _ _ (K2 _ _ Dot)) in Store.
  cbn [bind_execution lookup_scalars] in Store. rewrite Addr in Store.
  cbn [bind_execution tc_word_binding] in Store.
  match type of Store with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
    cbn [bind_execution] in Store; try discriminate.
  injection Store as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Valid [Present Final]]]]].
  injection Binding as ->. exists allocation. split; [exact Present|].
  rewrite Final. reflexivity.
Qed.

Theorem l49_checked_phase_event function compact cfg ctx :
  wcv_check_recipe function=Some compact ->
  let recipe:=wcv_dense compact in
  let syntax:=tgr_syntax recipe in let ids:=tgr_ids recipe in let shape:=tgr_shape recipe in
  tg_scatter_event syntax ids shape cfg ctx [] (wcvs_crop_address shape)
    (fun s=>wcv_column s (wcv_crop compact)) (fun rows=>0<=rows<=1024).
Proof.
  intros Check recipe syntax ids shape.
  destruct (wcv_check_recipe_sound _ _ Check) as [_ [Layout [Source [Projected [Crop _]]]]].
  apply wcvs_convolution_event; [exact Layout| | |exact Crop]; apply tg_source_checkb_sound; assumption.
Qed.
