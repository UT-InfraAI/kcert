(** * The tap-reuse form of the direct TF32 [wgmma] convolution on the device's descriptor reads
    (study/compiler_requests/h100-wgmma-conv, "Window 6")

    The machine of spec/machine/WgmmaConvContraction.v lets each instruction read its operands at
    [wg_k_address] of its descriptors. For the descriptors that [wg_descriptor_validb] accepts that is the
    documented address map. The tap-reuse plan (analyses/wgmma/WgmmaConvPlan.v, [wc_tapreuseb]) points its [A]
    descriptors [kw] rows past a 1024-byte pattern boundary (base offset [0]), outside that set. This file
    states the device's reads explicitly: [wc_run_read read] is the machine with the device's address map [read]
    in place of [wg_k_address]. A run of it is a run of the machine whenever [read] agrees with [wg_k_address] on
    the plan's descriptors ([wc_run_read_model]); for the tap-reuse plan that agreement is exactly the h100@v0
    shifted-descriptor premise ([h100_wgmma_sw128_shift_conformance], spec/target/WgmmaSwizzleShift.v; restated
    2026-11-24 with base offset 0, #1117), a hypothesis of [wc_tapreuse_plan_reads] and of the theorems after it.

    So, under the premise, every word a device run of the tap-reuse kernel publishes is related to the declared
    source chain by the stage's budget ([wc_tapreuse_outputs_related_at], [_documented]): the stage relation
    [tf32-wgmma-conv-output-budget/v1] of [wc_mixed_stage_sound] is unchanged. The [A] descriptor of tap [kw] reads
    row [kw + m] of its half's region ([wc_tapreuse_a_reads]), which is where the input box of the filter row
    places the pixel of slot [m] at tap [kw] (the staging, a printer detail as for the one-ring form). With the
    switch [wc_tap_reuse_adopted] off no plan is a tap-reuse plan and no theorem here is used. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics WgmmaSwizzleShift.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaTf32Output WgmmaConvPlan.
From Kcert.Analyses.numerics Require Import Tf32ConvNumerics WgmmaConvNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** The machine on the device's address map [read] *)
Definition wg_staged_read (read:wg_descriptor->nat->nat->Z) s plan (a b:nat->Z) tile (image_a image_b:nat->Z->Z) : Prop :=
  forall st,st<wg_steps s ->
    (forall m k,m<64 -> k<8 -> image_a st (read (wg_plan_a plan tile st) m k)=wg_a_word s a tile m (8*st+k)) /\
    (forall n k,n<wg_tile_n s -> k<8 -> image_b st (read (wg_plan_b plan tile st) n k)=wg_b_word s b tile n (8*st+k)).
Definition wg_step_input_read (read:wg_descriptor->nat->nat->Z) plan tile (image_a image_b:nat->Z->Z) st seed m n
  : mma_tf32_dot :=
  {|mma_tf32_left:=map (fun k=>image_a st (read (wg_plan_a plan tile st) m k)) (seq 0 8);
    mma_tf32_right:=map (fun k=>image_b st (read (wg_plan_b plan tile st) n k)) (seq 0 8);
    mma_tf32_accumulator:=seed|}.
Inductive wg_native_chain_read (read:wg_descriptor->nat->nat->Z) (native:mma_tf32_dot->Z->Prop) plan tile image_a image_b
  m n : list nat -> Z -> Z -> Prop :=
| WgReadChainDone : forall seed,wg_native_chain_read read native plan tile image_a image_b m n [] seed seed
| WgReadChainStep : forall st rest seed middle final,
    native (wg_step_input_read read plan tile image_a image_b st seed m n) middle ->
    wg_native_chain_read read native plan tile image_a image_b m n rest middle final ->
    wg_native_chain_read read native plan tile image_a image_b m n (st::rest) seed final.
Definition wc_staged_read read s g rows plan w x t half image_a image_b : Prop :=
  wg_staged_read read (wc_unit_shape s) (wc_unit_plan plan (wc_unit_tile t half)) (wc_unit_a s g rows x t half) (wc_unit_b s w)
    0 image_a image_b.
Definition wc_unit_values_read read native s g rows plan w x t half image_a image_b (value:nat->nat->Z) : Prop :=
  forall m oc,let b:=wc_slot_batch s g t (64*half+m) in
    m<64 -> oc<tg_out_channels s -> wc_slot_activeb s g t (64*half+m)=true -> b*tg_out_channels s+oc<rows ->
    if wc_guardb s g rows w x t half then
      wg_native_chain_read read native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc
        (seq 0 (tg_steps s)) 0%Z (value m oc)
    else value m oc=tg_source_chain s w x b oc (wc_slot_position s g t (64*half+m)).
Inductive wc_step_read read native s g rows plan grid w x : nat -> wc_state -> wc_state -> Prop :=
| WcReadStep : forall unit state image_a image_b value,
    unit<2*grid ->
    let t:=unit/2+wc_progress state unit*grid in
    let half:=unit mod 2 in
    t<wc_tiles s g rows ->
    wc_staged_read read s g rows plan w x t half image_a image_b ->
    wc_unit_values_read read native s g rows plan w x t half image_a image_b value ->
    wc_step_read read native s g rows plan grid w x unit state
      {|wc_progress:=wc_set_progress (wc_progress state) unit (S (wc_progress state unit));
        wc_log:=rev (wc_unit_outputs s g rows t half value)++wc_log state|}.
Inductive wc_run_read read native s g rows plan grid w x : list nat -> wc_state -> wc_state -> Prop :=
| WcReadRunDone : forall state,wc_run_read read native s g rows plan grid w x [] state state
| WcReadRunStep : forall action actions state middle final,
    wc_step_read read native s g rows plan grid w x action state middle ->
    wc_run_read read native s g rows plan grid w x actions middle final ->
    wc_run_read read native s g rows plan grid w x (action::actions) state final.

(** ** A device run is a machine run when the device reads the plan's descriptors at the model's addresses *)
Definition wc_plan_reads_model (read:wg_descriptor->nat->nat->Z) s plan : Prop :=
  forall ut st,st<tg_steps s ->
    (forall m k,m<64 -> k<8 -> read (wg_plan_a plan ut st) m k=wg_k_address (wg_plan_a plan ut st) m k) /\
    (forall n k,n<tg_out_channels s -> k<8 -> read (wg_plan_b plan ut st) n k=wg_k_address (wg_plan_b plan ut st) n k).

Lemma wc_unit_steps : forall s,wg_steps (wc_unit_shape s)=tg_steps s.
Proof. intros s;unfold wg_steps,wc_unit_shape,wc_depth;cbn [wg_depth];rewrite Nat.mul_comm;apply Nat.div_mul;lia. Qed.

Lemma wc_staged_read_model : forall read s g rows plan w x t half image_a image_b,
  wc_plan_reads_model read s plan ->
  wc_staged_read read s g rows plan w x t half image_a image_b -> wc_staged s g rows plan w x t half image_a image_b.
Proof.
  intros read s g rows plan w x t half image_a image_b Reads Staged st St.
  pose proof St as St';rewrite wc_unit_steps in St'.
  destruct (Staged st St) as [A B];destruct (Reads (wc_unit_tile t half) st St') as [RA RB].
  cbn [wc_unit_plan wg_plan_a wg_plan_b] in A,B|-*.
  split.
  - intros m k M K;rewrite <-(RA m k M K);exact (A m k M K).
  - intros n k N K;cbn [wc_unit_shape wg_tile_n] in N,B|-*;rewrite <-(RB n k N K);exact (B n k N K).
Qed.

Lemma wc_chain_read_model : forall read native s plan ut image_a image_b m oc,m<64 -> oc<tg_out_channels s ->
  wc_plan_reads_model read s plan ->
  forall steps seed value,(forall st,In st steps -> st<tg_steps s) ->
  wg_native_chain_read read native (wc_unit_plan plan ut) 0 image_a image_b m oc steps seed value ->
  wg_native_chain native (wc_unit_plan plan ut) 0 image_a image_b m oc steps seed value.
Proof.
  intros read native s plan ut image_a image_b m oc M Oc Reads steps seed value Steps Chain.
  induction Chain as [seed|st rest seed middle final Step Rest IH];[constructor|].
  apply WgChainStep with middle;[|apply IH;intros st' In';apply Steps;right;exact In'].
  destruct (Reads ut st (Steps st (or_introl eq_refl))) as [RA RB].
  assert (E:wg_step_input_read read (wc_unit_plan plan ut) 0 image_a image_b st seed m oc=
    wg_step_input (wc_unit_plan plan ut) 0 image_a image_b st seed m oc).
  { unfold wg_step_input_read,wg_step_input;cbn [wc_unit_plan wg_plan_a wg_plan_b].
    f_equal;apply map_ext_in;intros k Kin;apply in_seq in Kin.
    - rewrite (RA m k M ltac:(lia));reflexivity.
    - rewrite (RB oc k Oc ltac:(lia));reflexivity. }
  rewrite E in Step;exact Step.
Qed.

Lemma wc_unit_values_read_model : forall read native s g rows plan w x t half image_a image_b value,
  wc_plan_reads_model read s plan ->
  wc_unit_values_read read native s g rows plan w x t half image_a image_b value ->
  wc_unit_values native s g rows plan w x t half image_a image_b value.
Proof.
  intros read native s g rows plan w x t half image_a image_b value Reads Values m oc b M Oc Active Rows.
  specialize (Values m oc M Oc Active Rows);cbv zeta in Values|-*.
  destruct (wc_guardb s g rows w x t half);[|exact Values].
  apply (wc_chain_read_model read native s plan (wc_unit_tile t half) image_a image_b m oc M Oc Reads);[|exact Values].
  intros st In';apply in_seq in In';lia.
Qed.

Theorem wc_run_read_model : forall read native s g rows plan grid w x actions state final,
  wc_plan_reads_model read s plan ->
  wc_run_read read native s g rows plan grid w x actions state final -> wc_run native s g rows plan grid w x actions state final.
Proof.
  intros read native s g rows plan grid w x actions state final Reads Run.
  induction Run as [state|action actions state middle final Step Run IH];[constructor|].
  apply WcRunStep with middle;[|exact IH].
  destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  exact (WcStep native s g rows plan grid w x unit state image_a image_b value Unit Tile
    (wc_staged_read_model read s g rows plan w x t half image_a image_b Reads Staged)
    (wc_unit_values_read_model read native s g rows plan w x t half image_a image_b value Reads Values)).
Qed.

(** ** The tap-reuse plan under the shifted-descriptor premise *)
(** The premise gives the agreement for every descriptor of the tap-reuse plan: its [A] descriptors of 64 rows and
    its [B] descriptors of [OC] rows are in the premise's class ([wc_tr_a_descriptor_shifted],
    [wc_tr_b_descriptor_shifted]). *)
Theorem wc_tapreuse_plan_reads : forall read s grid base,h100_wgmma_sw128_shift_conformance read ->
  wc_tapreuseb s=true -> wc_base_validb s base=true -> wc_plan_reads_model read s (wc_plan s grid base).
Proof.
  intros read s grid base Conforming T V ut st _;unfold wc_plan;rewrite T;cbn [wg_plan_a wg_plan_b].
  split.
  - intros m k M K;exact (Conforming _ 64 m k (wc_tr_a_descriptor_shifted s grid base ut st T V) M K).
  - intros n k N K;exact (Conforming _ (tg_out_channels s) n k (wc_tr_b_descriptor_shifted s grid base ut st T V) N K).
Qed.

(** What the [A] descriptor of unit tile [ut] and step [st] reads under the premise: row [kw + m] past the first row
    of its half ([wc_tr_row0]), word [8*slice + k], of the region of its channel chunk in its [A] stage, as the
    128-byte swizzle places it ([wg_sw128_placed]). *)
Theorem wc_tapreuse_a_reads : forall read s grid base ut st m k,h100_wgmma_sw128_shift_conformance read ->
  wc_tapreuseb s=true -> wc_base_validb s base=true -> m<64 -> k<8 ->
  read (wg_plan_a (wc_plan s grid base) ut st) m k=
  wg_sw128_placed (wc_tr_a_boundary s grid base ut st) (Z.of_nat (wc_tr_kw s st)+Z.of_nat m)
    (8*Z.of_nat (wc_tr_slice st)+Z.of_nat k).
Proof.
  intros read s grid base ut st m k Conforming T V M K.
  unfold wc_plan;rewrite T;cbn [wg_plan_a].
  rewrite (Conforming _ 64 m k (wc_tr_a_descriptor_shifted s grid base ut st T V) M K).
  unfold wc_tr_a_descriptor,wc_tr_a_address.
  apply wg_sw128_descriptor_reads;[exact (wc_tr_a_boundary_aligned s grid base ut st T V)|lia|].
  destruct (wc_tr_slot_facts s grid ut st T) as [_ [_ [_ [SliceLt _]]]];lia.
Qed.

(** Under the premise every device run of the tap-reuse plan is a run of the machine with that plan: the run that
    the stage result of [wc_mixed_stage] (numerics/output/Tf32PipelineStage.v, [wc_stage_result]) quantifies over. *)
Theorem wc_tapreuse_device_run_model : forall read native s g rows grid base w x actions state final,
  h100_wgmma_sw128_shift_conformance read -> wc_tapreuseb s=true -> wc_base_validb s base=true ->
  wc_run_read read native s g rows (wc_plan s grid base) grid w x actions state final ->
  wc_run native s g rows (wc_plan s grid base) grid w x actions state final.
Proof.
  intros read native s g rows grid base w x actions state final Conforming T V Run.
  exact (wc_run_read_model read native s g rows (wc_plan s grid base) grid w x actions state final
    (wc_tapreuse_plan_reads read s grid base Conforming T V) Run).
Qed.

(** ** The stage relation is unchanged
    Every word that a device run of the tap-reuse kernel publishes is at an active output and related to that
    output's declared source chain by the stage's budget, under the [wgmma] envelope premise and the
    shifted-descriptor premise. *)
Theorem wc_tapreuse_outputs_related_at : forall params,tc_profile_admissible params ->
  forall read native s g rows grid base w x actions final,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  wgmma_tf32_numerical_conformance params native -> h100_wgmma_sw128_shift_conformance read ->
  wc_tapreuseb s=true -> wc_base_validb s base=true ->
  wc_run_read read native s g rows (wc_plan s grid base) grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible read native s g rows grid base w x actions final ShapeValid Wv Xv Conforming Shift T V Run.
  exact (wc_initial_run_outputs_related_at params Admissible native s g rows (wc_plan s grid base) grid w x actions final
    ShapeValid Wv Xv Conforming (wc_tapreuse_device_run_model read native s g rows grid base w x actions wc_initial final
      Shift T V Run)).
Qed.
(** The h100@v0 instance: the documented [wgmma] envelope and the adopted shifted-descriptor premise. *)
Theorem wc_tapreuse_outputs_related_documented : forall read native s g rows grid base w x actions final,
  h100_wgmma_tf32_documented_conformance native -> h100_wgmma_sw128_shift_conformance read ->
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  wc_tapreuseb s=true -> wc_base_validb s base=true ->
  wc_run_read read native s g rows (wc_plan s grid base) grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) ->
    wc_published_related wgmma_tf32_documented_parameters s w x rows idx word.
Proof.
  intros read native s g rows grid base w x actions final Conforming Shift ShapeValid Wv Xv T V Run.
  exact (wc_tapreuse_outputs_related_at _ wgmma_documented_admissible read native s g rows grid base w x actions final
    ShapeValid Wv Xv Conforming Shift T V Run).
Qed.
