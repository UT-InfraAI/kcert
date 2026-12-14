(** Retain the volumetric TF32 contraction budget at each statically relocated
    output. The physical log still indexes its original dense phase. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction WgmmaConvVolume ByteMemory FiniteMemory Memref MemoryEquivalence KernelArguments.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.tf32conv Require Import WgmmaVolumePhaseSlice.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics WgmmaConvVolumeNumerics WgmmaConvRange.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourcePass SourceApi SourceSubgroupAdmission.
From Kcert.Emit Require Import ContractBoundsPrinter WgmmaVolumePhaseSlicePrinter.
From Kcert.Numerics.output Require Import WgmmaPhaseStoreSource.
Import ListNotations.
Local Open Scope Z_scope.

Theorem vps_source_refinement target (session:source_session target) bits sites source function plan slice values entries :
  let origin:=source_api_native_origin target session in
  vps_native_plan_of (Some origin) bits
    (native_noalias_mask (map snd (subgroup_origin_parameters origin)) (session_schema _ session)) sites function=Some (plan,slice) ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters origin) (session_schema _ session) source=Some sites ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in let memory:=listed_memory entries in
  exists rows output_view xview wview allocation final,
  nth_error values (vps_active slice)=Some (ScalarBinding (Bits Index (Z.of_nat rows))) /\
  argument_view values (vps_input slice)=Some xview /\
  argument_view values (vps_weight slice)=Some wview /\
  argument_view values (vps_output slice)=Some output_view /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (tg_scatter_reference (vps_shape slice) (vps_address_at slice) cfg context memory values
    (vps_epilogue_plan function slice) output_view xview wview allocation rows) /\
  tg_shape_validb (vps_shape slice)=true /\ 0<=Z.of_nat rows<=vps_rows.
Proof.
  intros origin Plan Bound Input cfg context memory.
  destruct (vps_native_plan_sound _ _ _ _ _ _ _ Plan) as [Checked [Origin [Output [_ [grid [ie [we [upper
    [_ [_ [Upper Rows]]]]]]]]]]].
  destruct (vps_check_recipe_sound _ _ Checked) as [_ [Body [_ [_ [_ [_ [_ [_ [_ Dense]]]]]]]]].
  eapply (tg_scatter_session_refinement target session sites source (vps_epilogue_plan function slice)
    ie we vps_words upper (vps_address_at slice)
    (fun syntax => vps_column syntax (vps_shift slice) (vps_address slice)) (fun rows=>0<=rows<=vps_rows));try eassumption.
  - intros rows Active;lia.
  - now apply (vps_source_store function slice cfg context).
Qed.

Lemma vps_native_indices native shape rows plan grid weights inputs actions start state :
  (0<tg_out_plane shape)%nat ->
  (forall index word, In (index,word) (wc_log start) -> (index<rows*tg_out_plane shape)%nat) ->
  wcv_run native shape rows plan grid weights inputs actions start state ->
  forall index word, In (index,word) (wc_log state) -> (index<rows*tg_out_plane shape)%nat.
Proof.
  intros Plane Input Run.
  induction Run as [state|action actions state middle final Step Run IH];[exact Input|apply IH].
  destruct Step as [unit state image_a image_b value Unit tile half Tile Staged Values].
  intros index word Member;cbn [wc_log] in Member.
  apply in_app_or in Member as [Fresh|Previous];[|exact (Input index word Previous)].
  apply in_rev in Fresh. unfold wcv_unit_outputs in Fresh.
  apply in_flat_map in Fresh as [lane [_ Fresh]];apply in_flat_map in Fresh as [channel [_ Fresh]].
  set (pixel:=wc_slot_pixel tile (64*half+lane)) in Fresh.
  set (row:=(wcv_batch shape pixel*tg_out_channels shape+channel)%nat) in Fresh.
  destruct (Nat.ltb row rows) eqn:Active;[|contradiction].
  apply Nat.ltb_lt in Active. destruct Fresh as [Equal|[]].
  pose proof (f_equal fst Equal) as Index. cbn [fst] in Index. subst index.
  change (row*tg_out_plane shape + pixel mod tg_out_plane shape < rows*tg_out_plane shape)%nat.
  pose proof (Nat.mod_upper_bound pixel (tg_out_plane shape) ltac:(lia)).
  assert (Limit:((row+1)*tg_out_plane shape<=rows*tg_out_plane shape)%nat)
    by (apply Nat.mul_le_mono_r;lia).
  rewrite Nat.mul_add_distr_r in Limit. lia.
Qed.

Theorem vps_native_publication_documented function recipe native rows plan grid weights inputs actions state :
  vps_check_recipe function=Some recipe ->
  (rows<=Z.to_nat vps_rows)%nat ->
  let shape:=vps_shape recipe in
  h100_wgmma_tf32_documented_conformance native ->
  tg_shape_validb shape=true -> tc_words_valid weights -> tc_words_valid inputs ->
  wcf_words_below (wcf_weight_words shape) weights -> wcf_words_below (wcf_input_words shape rows) inputs ->
  wcv_run native shape rows plan grid weights inputs actions wc_initial state ->
  forall index word, In (index,word) (wc_log state) ->
    wc_published_related wgmma_tf32_documented_parameters shape weights inputs rows index word /\
    let address:=vps_phase recipe * vps_slice_words + Z.of_nat index in
    vps_phase recipe * vps_slice_words <= address < (vps_phase recipe+1) * vps_slice_words /\ 0<=address<vps_words.
Proof.
  intros Source Rows shape Conforming Valid Wv Xv W X Run index word Stored.
  pose proof (wcv_initial_run_outputs_related_documented native shape rows plan grid weights inputs actions state
    Conforming Valid Wv Xv W X Run index word Stored) as Related. split;[exact Related|].
  destruct Related as [Index _].
  destruct (vps_check_recipe_sound _ _ Source) as [_ [_ [Phase [_ [_ [Geometry _]]]]]].
  unfold shape in Index.
  apply Nat2Z.inj_lt in Index. rewrite Nat2Z.inj_mul,(vps_checked_plane _ Geometry) in Index.
  apply Nat2Z.inj_le in Rows. rewrite Z2Nat.id in Rows by (unfold vps_rows;lia).
  pose proof (Nat2Z.is_nonneg index).
  cbv zeta. unfold vps_words,vps_slice_words,vps_plane,vps_rows in *;lia.
Qed.
