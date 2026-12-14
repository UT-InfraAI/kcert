(** * Static discharge of the TF32 operand guards (#462).
    When every weight word and every input word passes [tc_smallb] (as a value
    premise with [B <= 56] gives, [ValuePremise.value_premise_small]), the
    block-uniform guard of the generalized convolution holds on every tile, and
    the guarded machine and the guard-free machine ([Tf32ConvUnguarded]) have the
    same tile values, the same steps and the same runs. The Conv1d guard
    [tc_guardb] is discharged the same way. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits FloatingValue RuntimeBinding RuntimeMemory.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import LaunchContext Tf32MmaContraction Tf32ConvContraction Tf32ConvUnguarded.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceValues Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe.
Import ListNotations.
Open Scope nat_scope.

Definition tc_words_small (words:nat->Z) := forall i,tc_smallb (words i)=true.

Theorem tc_guard_discharged : forall s w x b n0,tc_words_small w -> tc_words_small x ->
  tc_words_normal w -> tc_words_normal x -> tc_guardb s w x b n0=true.
Proof.
  intros s w x b n0 W X Wn Xn;unfold tc_guardb,tc_okb;apply Bool.andb_true_iff;split;apply forallb_forall;intros.
  { rewrite W,Wn;reflexivity. }
  apply forallb_forall;intros p _;destruct (Nat.ltb _ _);[rewrite X,Xn;reflexivity|reflexivity].
Qed.

Theorem tg_guard_discharged : forall s g w x t,tc_words_small w -> tc_words_small x ->
  tc_words_normal w -> tc_words_normal x -> tg_guardb s g w x t=true.
Proof.
  intros s g w x t W X Wn Xn;unfold tg_guardb,tg_block_weights_smallb,tg_staged_smallb;apply Bool.andb_true_iff;split;
    apply forallb_forall;intros.
  { destruct (Nat.ltb _ _);[apply forallb_forall;intros;unfold tc_okb;rewrite W,Wn;reflexivity|reflexivity]. }
  do 3 (apply forallb_forall;intros).
  destruct (Nat.ltb _ _);[|reflexivity].
  apply forallb_forall;intros;destruct (_ && _ && _);[unfold tc_okb;rewrite X,Xn;reflexivity|reflexivity].
Qed.

Section Discharged.
Variables (native:mma_tf32_dot->Z->Prop) (s:tg_shape) (g:tg_geometry) (rows grid:nat) (w x e:nat->Z).
Hypotheses (W:tc_words_small w) (X:tc_words_small x) (Wn:tc_words_normal w) (Xn:tc_words_normal x).

Theorem tg_tile_values_discharged : forall t value,
  tg_tile_values native s g rows w x e t value <-> tg_tile_values_native native s g rows w x e t value.
Proof.
  intros t value;unfold tg_tile_values,tg_tile_values_native;rewrite (tg_guard_discharged s g w x t W X Wn Xn);tauto.
Qed.

Theorem tg_step_discharged : forall action state next,
  tg_step native s g rows grid w x e action state next <-> tg_step_native native s g rows grid w x e action state next.
Proof.
  intros action state next;split;intros Step;destruct Step as [bid state value Bid t Tile Values].
  - apply TgNativeStep;[exact Bid|exact Tile|apply tg_tile_values_discharged;exact Values].
  - apply TgStep;[exact Bid|exact Tile|apply tg_tile_values_discharged;exact Values].
Qed.

Theorem tg_run_discharged : forall actions state final,
  tg_run native s g rows grid w x e actions state final <-> tg_run_native native s g rows grid w x e actions state final.
Proof.
  intros actions;induction actions as [|action rest IH];intros state final;split;intros Run;inversion Run;subst.
  - apply TgNativeRunDone.
  - apply TgRunDone.
  - eapply TgNativeRunStep;[apply tg_step_discharged;eassumption|apply IH;eassumption].
  - eapply TgRunStep;[apply tg_step_discharged;eassumption|apply IH;eassumption].
Qed.
End Discharged.

(** ** Value premises of the caller contract
    A premise with [B <= 56] on an argument makes every machine word of its view small:
    a word that loads is covered by the premise, and an element that does not load
    reads as [+0]. *)
Lemma tc_load_word_premise : forall cfg context memory view index,
  tc_load_word cfg context memory view index=
  match premise_word Index64 cfg (execution_access_context context) memory view index with Some raw=>raw | None=>0%Z end.
Proof.
  intros;unfold tc_load_word,premise_word.
  destruct (eval_runtime_memref_load _ _ _ _ _ _) as [[value|view'|[format raw|format]|format view']| | | |];
    try reflexivity;destruct format;reflexivity.
Qed.

Definition tg_premise_coversb (premises:list value_premise) position :=
  existsb (fun premise=>Nat.eqb (premise_argument premise) position && (premise_magnitude_power premise<=?56)%Z) premises.
(** The guard is discharged statically when the recipe's input and weight arguments each carry
    a premise with [B <= 56]. Bias, output and [rows] are not guarded and need no premise. *)
Definition tg_premises_dischargeb premises function :=
  match tg_check_recipe function with
  | Some recipe=>tg_premise_coversb premises (tgr_input_position recipe) && tg_premise_coversb premises (tgr_weight_position recipe)
  | None=>false end.

Theorem tg_premise_words_small : forall cfg context memory values premises position view,
  value_premises_valid Index64 cfg (execution_access_context context) memory values premises ->
  tg_premise_coversb premises position=true -> argument_view values position=Some view ->
  tc_words_small (tc_view_words cfg context memory view).
Proof.
  intros cfg context memory values premises position view Valid Covers View i.
  unfold tg_premise_coversb in Covers;apply existsb_exists in Covers as [premise [Member Matches]].
  apply Bool.andb_true_iff in Matches as [Same Power];apply Nat.eqb_eq in Same;apply Z.leb_le in Power.
  unfold value_premises_valid in Valid;rewrite Forall_forall in Valid.
  destruct (Valid premise Member) as [other [Other Words]].
  rewrite Same,View in Other;injection Other as <-.
  unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|reflexivity].
  exact (value_premise_small _ _ Power (Words _ _ Word)).
Qed.

(** ** Operand-class premises of the caller contract (#1026)
    The guard-free [mma.sync] kernels also need their operands zero or normal: a no-subnormal premise
    ([ValuePremise.normal_premise]) on each premised argument, or, for the split-TF32 convolution, a split-normal
    one ([ValuePremise.split_normal_premise]). [premises_normal premises] names a no-subnormal premise on every
    argument of [premises]. *)
Definition premises_normal (premises:list value_premise) : list normal_premise :=
  map (fun premise=>{|normal_premise_argument:=premise_argument premise|}) premises.
Definition premises_split_normal (premises:list value_premise) : list split_normal_premise :=
  map (fun premise=>{|split_normal_premise_argument:=premise_argument premise|}) premises.

Theorem tg_premise_words_normal : forall cfg context memory values premises position view,
  normal_premises_valid Index64 cfg (execution_access_context context) memory values (premises_normal premises) ->
  tg_premise_coversb premises position=true -> argument_view values position=Some view ->
  tc_words_normal (tc_view_words cfg context memory view).
Proof.
  intros cfg context memory values premises position view Valid Covers View i.
  unfold tg_premise_coversb in Covers;apply existsb_exists in Covers as [premise [Member Matches]].
  apply Bool.andb_true_iff in Matches as [Same _];apply Nat.eqb_eq in Same.
  unfold normal_premises_valid in Valid;rewrite Forall_forall in Valid.
  destruct (Valid {|normal_premise_argument:=premise_argument premise|}
    ltac:(apply in_map_iff;exists premise;split;[reflexivity|exact Member])) as [other [Other Words]].
  cbn [normal_premise_argument] in Other;rewrite Same,View in Other;injection Other as <-.
  unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|reflexivity].
  exact (Words _ _ Word).
Qed.
Theorem tg_premise_words_split : forall cfg context memory values premises position view,
  split_normal_premises_valid Index64 cfg (execution_access_context context) memory values (premises_split_normal premises) ->
  tg_premise_coversb premises position=true -> argument_view values position=Some view ->
  sw_words_split_normal (tc_view_words cfg context memory view).
Proof.
  intros cfg context memory values premises position view Valid Covers View i.
  unfold tg_premise_coversb in Covers;apply existsb_exists in Covers as [premise [Member Matches]].
  apply Bool.andb_true_iff in Matches as [Same _];apply Nat.eqb_eq in Same.
  unfold split_normal_premises_valid in Valid;rewrite Forall_forall in Valid.
  destruct (Valid {|split_normal_premise_argument:=premise_argument premise|}
    ltac:(apply in_map_iff;exists premise;split;[reflexivity|exact Member])) as [other [Other Words]].
  cbn [split_normal_premise_argument] in Other;rewrite Same,View in Other;injection Other as <-.
  unfold tc_view_words;rewrite tc_load_word_premise.
  destruct (premise_word _ _ _ _ _ _) as [raw|] eqn:Word;[|reflexivity].
  exact (Words _ _ Word).
Qed.
