(** Under the two declared value premises every actual source load is finite
    and in the domain of the per-output Winograd and direct FMA bounds. *)
From Stdlib Require Import Reals.Reals ZArith.ZArith Lists.List Bool.Bool Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingNumericalBudget RuntimeBinding.
From Kcert.Spec.machine Require Import AccessEvents LaunchContext OrderedPhaseConv Tf32PhaseConvContraction WinogradConv.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingUnits PolicyOperations PolicyWinograd.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseFacts OrderedPhaseRecipe OrderedPhaseTemplate OrderedPhaseKernel.
From Kcert.Analyses.winograd Require Import WinogradKernel DirectShape.
From Kcert.Analyses.numerics Require Import Tf32SourceChain DirectWinograd WinogradGatherRefinement.
From Kcert.Forms.winograd_f2x2_3x3 Require Import Validator Extension.
Open Scope R_scope.

Lemma winograd_zero_bounded : policy_finite 0%Z /\ Rabs (fp32_word_real 0%Z)<=wg_L.
Proof. destruct policy_zero_finite as [F E];split;[exact F|rewrite E,Rabs_R0;unfold wg_L;lra]. Qed.

Lemma winograd_premise_bounded : forall power raw,
  (power<=20)%Z -> value_premise_wordb power raw=true ->
  policy_finite raw /\ Rabs (fp32_word_real raw)<=wg_L.
Proof.
  intros power raw Power. unfold value_premise_wordb.
  destruct (floating_finite_units Binary32 raw) as [units|] eqn:U;[|discriminate].
  intro Size. apply Z.ltb_lt in Size. destruct (fp32_units_real _ _ U) as [F E].
  split;[split;[eapply finite_units_valid;eassumption|exact F]|].
  assert (A:(Z.abs units<=2^169)%Z).
  { eapply Z.le_trans;[apply Z.lt_le_incl;exact Size|]. apply Z.pow_le_mono_r;lia. }
  apply IZR_le in A. rewrite IZR_pow2 in A by lia.
  rewrite E,Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
  rewrite <-abs_IZR. change wg_L with (bpow radix2 20).
  replace 20%Z with (169+-149)%Z by reflexivity. rewrite bpow_plus.
  apply Rmult_le_compat_r;[apply Rlt_le,bpow_gt_0|exact A].
Qed.

Lemma winograd_view_bounded : forall cfg context memory values premises position view,
  value_premises_valid Index64 cfg (execution_access_context context) memory values premises ->
  winograd_range_at premises position=true -> argument_view values position=Some view ->
  forall i, let raw:=tc_view_words cfg context memory view i in policy_finite raw /\ Rabs (fp32_word_real raw)<=wg_L.
Proof.
  intros cfg context memory values premises position view Valid Covers View i.
  unfold winograd_range_at in Covers. apply existsb_exists in Covers as [p [InP Match]].
  apply Bool.andb_true_iff in Match as [Same Power]. apply Nat.eqb_eq in Same. apply Z.leb_le in Power.
  unfold value_premises_valid in Valid;rewrite Forall_forall in Valid.
  destruct (Valid p InP) as [other [Other Words]]. rewrite Same,View in Other;injection Other as <-.
  unfold tc_view_words. rewrite tc_load_word_premise. destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word.
  - exact (winograd_premise_bounded _ _ Power (Words _ _ Word)).
  - exact winograd_zero_bounded.
Qed.

Open Scope nat_scope.
Definition winograd_pixel_budget s W X idx :=
  let row:=idx/wg_out_plane s in let pos:=idx mod wg_out_plane s in
  let oh:=pos/wg_out_w s in let ow:=pos mod wg_out_w s in
  let d:=wg_patch s X (row/wg_oc s) (oh/2) (ow/2) in let g:=wg_filter s W (row mod wg_oc s) in
  (winograd_error_budget d g (wg_ic s) (oh mod 2) (ow mod 2)+
     direct_error_budget d g (wg_ic s) (oh mod 2) (ow mod 2))%R.

Theorem winograd_gather_source_refinement : forall original candidate s syntax ids shape x w y rows
    cfg ctx memory values premises xview wview idx,
  winograd_validate_pair original candidate=inl s ->
  xq_source_recipe original=Some (syntax,ids,shape,(x,w,y,rows)) ->
  value_premises_valid Index64 cfg (execution_access_context ctx) memory values premises ->
  winograd_range_at premises x && winograd_range_at premises w=true ->
  argument_view values x=Some xview -> argument_view values w=Some wview ->
  let direct:=xq_source_word syntax ids shape cfg ctx memory xview wview idx in
  let fused:=wg_source_word s cfg ctx memory xview wview idx in
  policy_finite direct /\ policy_finite fused /\
  (Rabs (fp32_word_real fused-fp32_word_real direct)<=
    winograd_pixel_budget s (tc_view_words cfg ctx memory wview) (tc_view_words cfg ctx memory xview) idx)%R.
Proof.
  intros original candidate s syntax ids shape x w y rows cfg ctx memory values premises xview wview idx Pair Direct Premises Covers X W.
  destruct (winograd_validate_pair_sound _ _ _ Pair) as [sy [id [sh [args [_ [_ [Source [Shape _]]]]]]]].
  rewrite Direct in Source. injection Source as <- <- <- <-.
  destruct (xq_source_recipe_sound _ _ _ _ _ _ _ _ Direct) as [_ [_ [_ [Checked _]]]].
  pose proof (xq_source_checkb_sound _ _ _ Checked) as Facts.
  destruct (winograd_check_shape_sound _ _ _ Shape) as [_ [Same [Valid _]]].
  rewrite (xq_source_word_value _ _ _ _ _ _ _ _ _ Facts),(wg_source_word_value _ _ _ _ _ _ _ Valid).
  assert (Plane:xq_out_plane shape=wg_out_plane s).
  { rewrite Same. unfold xq_out_plane,tq_out_plane,winograd_gather_shape,wg_out_plane;cbn;rewrite Nat.add_0_r;reflexivity. }
  rewrite Plane. unfold winograd_pixel_budget. apply (checked_gather_winograd_error _ _ _ _ _ _ Shape).
  apply Bool.andb_true_iff in Covers as [Cx Cw]. intros ic IC. split;intros i j I J.
  - unfold wg_patch,wg_input_at. destruct (_ && _ && _ && _)%bool;[|exact winograd_zero_bounded].
    exact (winograd_view_bounded cfg ctx memory values premises x xview Premises Cx X _).
  - unfold wg_filter. exact (winograd_view_bounded cfg ctx memory values premises w wview Premises Cw W _).
Qed.

From Kcert.Spec.machine Require Import OrderedTileConv Tf32ConvContraction.
From Kcert.Analyses.ordered_conv Require Import ConvRecipe ConvSourceTemplate ConvSourceFacts ConvSourceKernel.
From Kcert.Analyses.numerics Require Import WinogradForwardRefinement.

(** The consumer sees the packed filter and the original input image. The
    physical packing equation is [winograd_pack_consumer_words]. *)
Theorem winograd_forward_source_refinement : forall original s syntax ids shape x w y rows
    cfg ctx memory values premises xview wview packed idx,
  cs_source_recipe original=Some (syntax,ids,shape,(x,w,y,rows)) ->
  winograd_check_shape (csi_dims ids) (winograd_forward_geometry shape)=inl s ->
  value_premises_valid Index64 cfg (execution_access_context ctx) memory values premises ->
  winograd_range_at premises x && winograd_range_at premises w=true ->
  argument_view values x=Some xview -> argument_view values w=Some wview ->
  let W:=tc_view_words cfg ctx memory wview in let X:=tc_view_words cfg ctx memory xview in
  (forall oc ic k l,oc<wg_oc s -> ic<wg_ic s -> k<3 -> l<3 ->
    wg_filter s packed oc ic k l=winograd_forward_word s W oc ic k l) ->
  let direct:=cs_source_word ids shape cfg ctx memory xview wview idx in let fused:=wg_value s packed X idx in
  policy_finite direct /\ policy_finite fused /\
  (Rabs (fp32_word_real fused-fp32_word_real direct)<=winograd_pixel_budget s packed X idx)%R.
Proof.
  intros original s syntax ids shape x w y rows cfg ctx memory values premises xview wview packed idx
    Direct Shape Premises Covers Xview Wview W X Packed.
  destruct (cs_source_recipe_sound _ _ _ _ _ _ _ _ Direct) as [_ [_ [_ [Checked _]]]].
  rewrite (cs_source_word_value _ _ _ _ _ _ _ _ _ (cs_source_checkb_sound _ _ _ Checked)).
  destruct (winograd_forward_shape_sound _ _ _ Shape) as [Geometry [Ph Pw]].
  destruct (winograd_check_shape_sound _ _ _ Shape) as [_ [Same [Valid _]]].
  assert (Plane:oc_out_plane shape=wg_out_plane s).
  { change (oc_out_plane shape) with (xq_out_plane (winograd_forward_geometry shape)).
    rewrite Same. unfold xq_out_plane,tq_out_plane,winograd_gather_shape,wg_out_plane;cbn;rewrite Nat.add_0_r;reflexivity. }
  assert (OC:0<wg_oc s).
  { unfold wg_shape_validb in Valid. repeat rewrite Bool.andb_true_iff in Valid.
    apply Nat.ltb_lt;tauto. }
  rewrite Plane. fold X W. unfold winograd_pixel_budget. apply (checked_forward_winograd_error _ _ _ _ _ _ _ Shape).
  - intros. apply Packed;try assumption;apply Nat.mod_upper_bound;lia.
  - apply Bool.andb_true_iff in Covers as [Cx Cw]. intros ic IC. split;intros i j I J.
    + unfold wg_patch,wg_input_at. destruct (_ && _ && _ && _)%bool;[|exact winograd_zero_bounded].
      exact (winograd_view_bounded cfg ctx memory values premises x xview Premises Cx Xview _).
    + rewrite Packed by (try assumption;apply Nat.mod_upper_bound;lia).
      exact (winograd_view_bounded cfg ctx memory values premises w wview Premises Cw Wview _).
Qed.

(** Bind the original decoded source and its emitted consumer in a prepared
    transposed plan. Each word published by a completed #466 run has the
    proved input-dependent error against the original source word. *)
Theorem winograd_prepared_gather_outputs : forall target original selector schema initial premises
    (c:winograd_candidate target original selector schema initial premises) x w y r,
  wc_layout _ _ _ _ _ _ c=WinogradTransposed -> wc_roles _ _ _ _ _ _ c=(x,w,y,r) ->
  let s:=wc_shape _ _ _ _ _ _ c in
  exists syntax ids shape,xq_source_recipe (winograd_serial_kernel _ _ _ _ initial)=Some (syntax,ids,shape,(x,w,y,r)) /\
  forall cfg ctx memory values xview wview rows state,
    value_premises_valid Index64 cfg (execution_access_context ctx) memory values premises ->
    argument_view values x=Some xview -> argument_view values w=Some wview ->
    let W:=tc_view_words cfg ctx memory wview in let X:=tc_view_words cfg ctx memory xview in
    wg_outputs_source s rows (wg_value s W X) state ->
    forall idx word,In (idx,word) (tg_log state) ->
    (Rabs (fp32_word_real word-fp32_word_real (xq_source_word syntax ids shape cfg ctx memory xview wview idx))
     <=winograd_pixel_budget s W X idx)%R.
Proof.
  intros * Layout Roles s.
  pose proof (wc_original _ _ _ _ _ _ c) as Origin. rewrite Layout,Roles in Origin. fold s in Origin.
  unfold winograd_original_recipe in Origin.
  destruct (winograd_direct_recipe _) as [[found args]|reason] eqn:Direct.
  2:{ destruct reason;try discriminate. destruct (winograd_forward_recipe _);discriminate. }
  injection Origin as Fo Ar. subst found args. unfold winograd_direct_recipe in Direct.
  destruct (xq_source_recipe _) as [[[[syntax ids] shape] positions]|] eqn:Recipe;[|discriminate].
  destruct (winograd_check_shape _ _) as [s'|reason] eqn:Shape;[|discriminate].
  injection Direct as Sh Po. subst s' positions. exists syntax,ids,shape;split;[reflexivity|].
  intros cfg ctx memory values xview wview rows state V Xv Wv W X [_ [_ Log]] idx word InLog.
  rewrite (Log _ _ InLog). destruct (wc_consumer _ _ _ _ _ _ c) as [sy [id Consumer]].
  rewrite Roles in Consumer. pose proof (wc_range _ _ _ _ _ _ c) as Rng. rewrite Roles in Rng.
  fold s in Consumer.
  assert (Pair:winograd_validate_pair (winograd_serial_kernel _ _ _ _ initial)
    (winograd_serial_kernel _ _ _ _ (wc_serial _ _ _ _ _ _ c))=inl s).
  { unfold winograd_validate_pair,winograd_direct_recipe. rewrite Recipe,Shape,Consumer.
    destruct (winograd_shape_eq_dec _ _);[|congruence]. destruct (winograd_arguments_eq_dec _ _);congruence. }
  pose proof (winograd_gather_source_refinement _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ idx Pair Recipe V Rng Xv Wv) as [_ [_ E]].
  destruct (winograd_check_shape_sound _ _ _ Shape) as [_ [_ [Valid _]]].
  rewrite (wg_source_word_value _ _ _ _ _ _ _ Valid) in E. exact E.
Qed.

From Stdlib Require Import Logic.FunctionalExtensionality.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR RuntimeStructured RuntimeMemory NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref FiniteMemory ByteEncoding.
From Kcert.Analyses.tf32mma Require Import Tf32SourceKernel Tf32SourceTemplate.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.transpose Require Import PhaseGatherContract.
From Kcert.Analyses.winograd Require Import PackedFilter WeightPacking.
From Kcert.Forms.winograd_f2x2_3x3 Require Import WeightPack.
Import ListNotations.

(** Compose the actual producer's execution, the original forward source
    word, and every published output of the fused consumer. The workspace is
    distinct from the caller's input and readable at all packed indices. *)
Theorem winograd_prepared_forward_outputs : forall target original selector schema initial premises
    (c:winograd_candidate target original selector schema initial premises) x w y r,
  wc_layout _ _ _ _ _ _ c=WinogradForward -> wc_roles _ _ _ _ _ _ c=(x,w,y,r) ->
  let s:=wc_shape _ _ _ _ _ _ c in let ni:=Z.of_nat (wg_ic s) in let no:=Z.of_nat (wg_oc s) in
  exists syntax ids shape producer,
    cs_source_recipe (winograd_serial_kernel _ _ _ _ initial)=Some (syntax,ids,shape,(x,w,y,r)) /\
    decode_normalized_function Index64 (winograd_pack_function ni no)=Some producer /\
    forall cfg ctx entries pack_values env fuel returned final,
    let memory:=listed_memory entries in let params:=decoded_function_parameters producer in
    input_contract_valid Index64 cfg (map snd params) winograd_pack_schema pack_values entries ->
    parameter_environment params pack_values env -> check_execution_context Index64 ctx=Returned tt ->
    eval_region_in_context fuel Index64 cfg ctx ReturnExit [] (decoded_body (decoded_function_region producer))
      env memory=Returned (returned,final) ->
    exists src dst,env 0=Some (FloatingMemrefBinding Binary32 src) /\ env 1=Some (FloatingMemrefBinding Binary32 dst) /\
    (forall allocation, allocation<>view_allocation dst -> final allocation=memory allocation) /\
    forall values xview rows state,
    value_premises_valid Index64 cfg (execution_access_context ctx) memory values premises ->
    argument_view values x=Some xview -> argument_view values w=Some src ->
    view_allocation xview<>view_allocation dst ->
    view_offset dst=0%Z -> view_strides dst=cons 1%Z nil -> view_extents dst=cons (ni*no*9)%Z nil -> view_element dst=Store32 ->
    (forall i,(0<=i<ni*no*9)%Z -> exists v,eval_runtime_memref_load Index64 cfg (execution_access_context ctx) final
       (FloatingMemrefBinding Binary32 dst) (cons (Bits Index i) nil)=Returned v) ->
    let P:=tc_view_words cfg ctx final dst in let X:=tc_view_words cfg ctx final xview in
    wg_outputs_source s rows (wg_value s P X) state -> forall idx word,In (idx,word) (tg_log state) ->
    (Rabs (fp32_word_real word-fp32_word_real (cs_source_word ids shape cfg ctx memory xview src idx))
      <=winograd_pixel_budget s P X idx)%R.
Proof.
  intros * Layout Roles s ni no.
  pose proof (wc_original _ _ _ _ _ _ c) as Origin. rewrite Layout,Roles in Origin. fold s in Origin.
  unfold winograd_original_recipe in Origin.
  destruct (winograd_direct_recipe _) as [found|reason];[discriminate|]. destruct reason;try discriminate.
  unfold winograd_forward_recipe in Origin.
  destruct (cs_source_recipe _) as [[[[syntax ids] shape] positions]|] eqn:Recipe;[|discriminate].
  destruct (winograd_check_shape _ _) as [found|reason] eqn:Shape;[|discriminate]. injection Origin as Sh Po;subst found positions.
  pose proof (wc_pack _ _ _ _ _ _ c) as Pack. rewrite Layout in Pack;fold s in Pack.
  rewrite !tc_fast_z_spec in Pack. fold ni no in Pack. unfold winograd_pack_check in Pack.
  destruct (decode_normalized_function _ _) as [producer|] eqn:Decoded;[|discriminate].
  exists syntax,ids,shape,producer;split;[reflexivity|];split;[reflexivity|].
  intros cfg ctx entries pack_values env fuel returned final memory params Contract Env ContextOK Run.
  destruct (winograd_pack_consumer_words cfg ctx ctx params winograd_pack_schema s 0 1 _ _ _ _ _ _ _
       Pack Contract Env ContextOK Run) as [src [dst [Src [Dst [Frame Packed]]]]].
  exists src,dst;split;[exact Src|];split;[exact Dst|];split;[exact Frame|].
  intros values xview rows state Premises Xv Wv Apart Off Stride Extent Width Loads P X [_ [_ Log]] idx word InLog.
  assert (Image:X=tc_view_words cfg ctx memory xview).
  { apply functional_extensionality;intro i. apply tc_load_word_frame,Frame,Apart. }
  rewrite (Log _ _ InLog),Image. pose proof (wc_range _ _ _ _ _ _ c) as Rng. rewrite Roles in Rng.
  apply (proj2 (proj2 (winograd_forward_source_refinement _ _ _ _ _ _ _ _ _ cfg ctx memory values premises xview src P idx
     Recipe Shape Premises Rng Xv Wv (Packed Off Stride Extent Width Loads)))).
Qed.
