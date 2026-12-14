(** Binding of [contraction.tf32_mma_bmm] (#1688) in a source pipeline: one admitted batched product stage becomes one
    A100 launch of emit/Tf32MmaBmmPrinter.v. The stage's own admitted source is recognized; the caller check repeats
    the facts the kernel relies on (live, 16-byte aligned views of the recognized extents, C apart from A and B, a batch
    count within the bound). *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32bmm Require Import BmmSourceTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmRecipe.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Framework Require Import SourceApi SourcePass SourcePipeline SourceInputContract.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.plans Require Import Tf32MmaPlan.
From Kcert.Emit Require Import Tf32MmaCompositeText.
From Kcert.Core Require Import MixedSourcePipeline Tf32NativeEmission WgmmaTmaRnePointwise WgmmaRnaGroupNormSource.
Import ListNotations.

(** Targets with TF32 mma.sync.m16n8k8 (A100 and Hopper). *)
Definition bmm_targetb target :=
  source_tf32_mma_policy_targetb target.

Record bmm_binding := {bmb_plan:bmm_plan;bmb_a:nat;bmb_b:nat;bmb_c:nat;bmb_batches:source_pipeline_argument}.

(** A guard-free kernel needs the range and no-subnormal clauses on both operands. *)
Definition bmm_domainb powers normals (plan:bmm_plan) :=
  gfr_has_domain powers normals (bv_a (bmp_views plan)) && gfr_has_domain powers normals (bv_b (bmp_views plan)).
Definition bmm_link bindings plan : option bmm_binding :=
  let v:=bmp_views plan in
  match wgn_pointer_arg bindings (bv_a v),wgn_pointer_arg bindings (bv_b v),wgn_pointer_arg bindings (bv_c v),
    match bmp_batches plan with BmmConstant batches=>Some (PipelineIndex batches) | BmmArgument position=>nth_error bindings position end with
  | Some a,Some b,Some c,Some batches=>Some {|bmb_plan:=plan;bmb_a:=a;bmb_b:=b;bmb_c:=c;bmb_batches:=batches|}
  | _,_,_,_=>None end.
Definition bmm_bind target (component:source_pipeline_component target) powers normals free schedule grid : option bmm_binding :=
  let session:=pipeline_session _ component in
  if bmm_targetb target && Z.eqb (tc_pipeline_bits target) 64 then
    match bmm_plan_of free schedule grid (source_api_native_origin target session) (session_schema _ session) with
    | Some plan=>if (negb free || bmm_domainb powers normals plan) && bmm_composite_okb plan
      then bmm_link (pipeline_arguments _ component) plan else None
    | None=>None end
  else None.

Definition bmm_caller_check binding values entries :=
  let plan:=bmb_plan binding in let v:=bmp_views plan in
  match wgn_bound_index values (bmb_batches binding),wgn_view_bytes entries values (bmb_a binding) (Z.to_nat (bv_ea v)),
    wgn_view_bytes entries values (bmb_b binding) (Z.to_nat (bv_eb v)),wgn_view_bytes entries values (bmb_c binding) (Z.to_nat (bv_ec v)) with
  | Some batches,Some a,Some b,Some c=>
    (0<=?batches)%Z && (batches<=?bmp_cap plan)%Z && wgn_ranges_separate c a && wgn_ranges_separate c b
  | _,_,_,_=>false end.
Definition bmm_launch_arguments binding :=
  (PipelineArgument (bmb_a binding)::PipelineArgument (bmb_b binding)::PipelineArgument (bmb_c binding)::
  match bmp_batches (bmb_plan binding) with BmmConstant _=>[] | BmmArgument _=>[bmb_batches binding] end).
(** An FP32 source: the lowering also rounds its operands ([tf32-rna/v1]). *)
Definition bmm_fp32_sourceb binding := match br_arith (bmp_recipe (bmb_plan binding)) with GtFma=>true | _=>false end.
Definition bmm_launch_grid binding := tmp_grid (bmp_print (bmb_plan binding)).
Definition bmm_schedule_of (name:string) : option (option tm_schedule) :=
  if String.eqb name "auto" then Some None else if String.eqb name "default" then Some (Some TmDefault)
  else if String.eqb name "small-64x64w2" then Some (Some TmSmall64) else None.

Theorem bmm_bind_sound : forall target component powers normals free schedule grid binding,
  bmm_bind target component powers normals free schedule grid=Some binding ->
  let session:=pipeline_session _ component in let plan:=bmb_plan binding in
  bmm_targetb target=true /\
  bmm_plan_of free schedule grid (source_api_native_origin target session) (session_schema _ session)=Some plan /\
  (free=true -> bmm_domainb powers normals plan=true) /\ bmm_composite_okb plan=true /\
  wgn_pointer_arg (pipeline_arguments _ component) (bv_a (bmp_views plan))=Some (bmb_a binding) /\
  wgn_pointer_arg (pipeline_arguments _ component) (bv_b (bmp_views plan))=Some (bmb_b binding) /\
  wgn_pointer_arg (pipeline_arguments _ component) (bv_c (bmp_views plan))=Some (bmb_c binding) /\
  match bmp_batches plan with
  | BmmConstant batches=>bmb_batches binding=PipelineIndex batches
  | BmmArgument position=>nth_error (pipeline_arguments _ component) position=Some (bmb_batches binding) end.
Proof.
  intros target component powers normals free schedule grid binding Bind;unfold bmm_bind in Bind;cbv zeta in Bind.
  destruct (bmm_targetb target && _) eqn:Target;[|discriminate];apply Bool.andb_true_iff in Target as [Target _].
  destruct (bmm_plan_of _ _ _ _ _) as [plan|] eqn:Plan;[|discriminate].
  destruct (negb free || bmm_domainb powers normals plan) eqn:Domain;[|discriminate].
  destruct (bmm_composite_okb plan) eqn:Composite;[|discriminate].
  unfold bmm_link in Bind;cbv zeta in Bind.
  destruct (wgn_pointer_arg _ (bv_a _)) as [a|] eqn:A;[|discriminate].
  destruct (wgn_pointer_arg _ (bv_b _)) as [b|] eqn:B;[|discriminate].
  destruct (wgn_pointer_arg _ (bv_c _)) as [c|] eqn:C;[|discriminate].
  destruct (bmp_batches plan) as [batches|position] eqn:Batches.
  - injection Bind as <-;cbn [bmb_plan bmb_a bmb_b bmb_c bmb_batches];rewrite Batches.
    split;[exact Target|split;[exact Plan|split;[intros ->;exact Domain|split;[exact Composite|repeat split;assumption]]]].
  - destruct (nth_error _ position) as [argument|] eqn:At;[|discriminate].
    injection Bind as <-;cbn [bmb_plan bmb_a bmb_b bmb_c bmb_batches];rewrite Batches.
    split;[exact Target|split;[exact Plan|split;[intros ->;exact Domain|split;[exact Composite|repeat split;assumption]]]].
Qed.

Definition bmm_bind_pred target (component:source_pipeline_component target) powers normals free schedule grid : option bmm_binding :=
  let session:=pipeline_session _ component in
  if bmm_targetb target && Z.eqb (tc_pipeline_bits target) 64 then
    match bmm_pred_plan_of free schedule grid (source_api_native_origin target session) (session_schema _ session) with
    | Some plan=>if (negb free || bmm_domainb powers normals plan) && bmm_composite_okb plan
      then bmm_link (pipeline_arguments _ component) plan else None
    | None=>None end
  else None.

Theorem bmm_bind_pred_sound : forall target component powers normals free schedule grid binding,
  bmm_bind_pred target component powers normals free schedule grid=Some binding ->
  let session:=pipeline_session _ component in let plan:=bmb_plan binding in
  bmm_targetb target=true /\
  bmm_pred_plan_of free schedule grid (source_api_native_origin target session) (session_schema _ session)=Some plan /\
  (free=true -> bmm_domainb powers normals plan=true) /\ bmm_composite_okb plan=true /\
  wgn_pointer_arg (pipeline_arguments _ component) (bv_a (bmp_views plan))=Some (bmb_a binding) /\
  wgn_pointer_arg (pipeline_arguments _ component) (bv_b (bmp_views plan))=Some (bmb_b binding) /\
  wgn_pointer_arg (pipeline_arguments _ component) (bv_c (bmp_views plan))=Some (bmb_c binding) /\
  match bmp_batches plan with
  | BmmConstant batches=>bmb_batches binding=PipelineIndex batches
  | BmmArgument position=>nth_error (pipeline_arguments _ component) position=Some (bmb_batches binding) end.
Proof.
  intros target component powers normals free schedule grid binding Bind;unfold bmm_bind_pred in Bind;cbv zeta in Bind.
  destruct (bmm_targetb target && _) eqn:Target;[|discriminate];apply Bool.andb_true_iff in Target as [Target _].
  destruct (bmm_pred_plan_of _ _ _ _ _) as [plan|] eqn:Plan;[|discriminate].
  destruct (negb free || bmm_domainb powers normals plan) eqn:Domain;[|discriminate].
  destruct (bmm_composite_okb plan) eqn:Composite;[|discriminate].
  unfold bmm_link in Bind;cbv zeta in Bind.
  destruct (wgn_pointer_arg _ (bv_a _)) as [a|] eqn:A;[|discriminate].
  destruct (wgn_pointer_arg _ (bv_b _)) as [b|] eqn:B;[|discriminate].
  destruct (wgn_pointer_arg _ (bv_c _)) as [c|] eqn:C;[|discriminate].
  destruct (bmp_batches plan) as [batches|position] eqn:Batches.
  - injection Bind as <-;cbn [bmb_plan bmb_a bmb_b bmb_c bmb_batches];rewrite Batches.
    split;[exact Target|split;[exact Plan|split;[intros ->;exact Domain|split;[exact Composite|repeat split;assumption]]]].
  - destruct (nth_error _ position) as [argument|] eqn:At;[|discriminate].
    injection Bind as <-;cbn [bmb_plan bmb_a bmb_b bmb_c bmb_batches];rewrite Batches.
    split;[exact Target|split;[exact Plan|split;[intros ->;exact Domain|split;[exact Composite|repeat split;assumption]]]].
Qed.
