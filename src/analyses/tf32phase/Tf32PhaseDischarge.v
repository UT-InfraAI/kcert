(** * Static discharge of the TF32 operand guard of the phase-decomposed convolution (tf32-input-precondition).
    When every weight word and every input word passes [tc_smallb] (as a value premise with [B <= 56]
    gives, [ValuePremise.value_premise_small]), the block-uniform guard [tq_guardb] of the phase machine
    holds on every tile, and the guarded machine ([Tf32PhaseConvContraction]) and the guard-free machine
    ([Tf32PhaseConvUnguarded]) have the same tile values, the same steps and the same runs.

    The premises of the caller contract discharge the guard statically when the recipe's input and
    weight arguments each carry a premise with [B <= 56] ([tq_premises_dischargeb]; for the epilogue
    recipe [tqe_premises_dischargeb]). This follows analyses/tf32conv/Tf32ConvDischarge.v (#462). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseConvUnguarded.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseRecipe Tf32PhaseEpilogueTemplate.
Import ListNotations.
Open Scope nat_scope.

Theorem tq_guard_discharged : forall s g w x t,tc_words_small w -> tc_words_small x ->
  tc_words_normal w -> tc_words_normal x -> tq_guardb s g w x t=true.
Proof.
  intros s g w x t W X Wn Xn;unfold tq_guardb,tq_staged_smallb;apply Bool.andb_true_iff;split;
    apply forallb_forall;intros;[unfold tc_okb;rewrite W,Wn;reflexivity|].
  destruct (tq_slot_activeb _ _ _ _);[|reflexivity].
  apply forallb_forall;intros;destruct (tq_insideb _ _ _);[unfold tc_okb;rewrite X,Xn;reflexivity|reflexivity].
Qed.

Section Discharged.
Variables (native:mma_tf32_dot->Z->Prop) (s:tq_shape) (g:tg_geometry) (rows grid:nat) (w x:nat->Z).
Hypotheses (W:tc_words_small w) (X:tc_words_small x) (Wn:tc_words_normal w) (Xn:tc_words_normal x).

Theorem tq_tile_values_discharged : forall t value,
  tq_tile_values native s g rows w x t value <-> tq_tile_values_native native s g rows w x t value.
Proof.
  intros t value;unfold tq_tile_values,tq_tile_values_native;rewrite (tq_guard_discharged s g w x t W X Wn Xn);tauto.
Qed.

Theorem tq_step_discharged : forall action state next,
  tq_step native s g rows grid w x action state next <-> tq_step_native native s g rows grid w x action state next.
Proof.
  intros action state next;split;intros Step;destruct Step as [bid state value Bid t Tile Values].
  - apply TqNativeStep;[exact Bid|exact Tile|apply tq_tile_values_discharged;exact Values].
  - apply TqStep;[exact Bid|exact Tile|apply tq_tile_values_discharged;exact Values].
Qed.

Theorem tq_run_discharged : forall actions state final,
  tq_run native s g rows grid w x actions state final <-> tq_run_native native s g rows grid w x actions state final.
Proof.
  intros actions;induction actions as [|action rest IH];intros state final;split;intros Run;inversion Run;subst.
  - apply TqNativeRunDone.
  - apply TqRunDone.
  - eapply TqNativeRunStep;[apply tq_step_discharged;eassumption|apply IH;eassumption].
  - eapply TqRunStep;[apply tq_step_discharged;eassumption|apply IH;eassumption].
Qed.
End Discharged.

(** ** Value premises of the caller contract
    The guard is discharged statically when the recipe's input and weight arguments each carry a
    premise with [B <= 56] ([tg_premise_coversb]). Output and [rows] are not guarded and need no
    premise. *)
Definition tq_premises_dischargeb premises function :=
  match tq_check_recipe function with
  | Some recipe=>tg_premise_coversb premises (tqr_input_position recipe) && tg_premise_coversb premises (tqr_weight_position recipe)
  | None=>false end.
(** The same for the epilogue recipe ([contraction.tf32_phase_epilogue]): its phase recipe's input and weight. *)
Definition tqe_premises_dischargeb premises function :=
  match tqe_check_recipe function with
  | Some erecipe=>tg_premise_coversb premises (tqr_input_position (tqer_phase erecipe)) &&
    tg_premise_coversb premises (tqr_weight_position (tqer_phase erecipe))
  | None=>false end.

(** No premises discharge nothing. *)
Theorem tq_premises_dischargeb_nil : forall function,tq_premises_dischargeb [] function=false.
Proof. intros;unfold tq_premises_dischargeb;destruct (tq_check_recipe function);reflexivity. Qed.
Theorem tqe_premises_dischargeb_nil : forall function,tqe_premises_dischargeb [] function=false.
Proof. intros;unfold tqe_premises_dischargeb;destruct (tqe_check_recipe function);reflexivity. Qed.

(** A discharging premise list covers the recipe's input and weight positions. *)
Theorem tq_premises_discharge_covers : forall premises function recipe,
  tq_premises_dischargeb premises function=true -> tq_check_recipe function=Some recipe ->
  tg_premise_coversb premises (tqr_input_position recipe)=true /\ tg_premise_coversb premises (tqr_weight_position recipe)=true.
Proof.
  intros premises function recipe Discharge Recipe;unfold tq_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff;exact Discharge.
Qed.
Theorem tqe_premises_discharge_covers : forall premises function erecipe,
  tqe_premises_dischargeb premises function=true -> tqe_check_recipe function=Some erecipe ->
  tg_premise_coversb premises (tqr_input_position (tqer_phase erecipe))=true /\
  tg_premise_coversb premises (tqr_weight_position (tqer_phase erecipe))=true.
Proof.
  intros premises function erecipe Discharge Recipe;unfold tqe_premises_dischargeb in Discharge;rewrite Recipe in Discharge.
  apply Bool.andb_true_iff;exact Discharge.
Qed.
