(** A successful serial crop finishes with precisely its checked store, or
    preserves memory when any of the three coordinates is outside the crop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveCrop Tf32ConvInterleaveEvent WgmmaPhaseStoreRecipe CompactVolumeSource.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource PhaseGatherExecution.
Import ListNotations.
Local Open Scope Z_scope.

Lemma wcvs_initial_models syntax bound i env :
  0<=i<=bound -> env (wf_index syntax)=Some (ScalarBinding (Bits Index i)) ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    env id=Some (ScalarBinding (Bits Index v))) ->
  pg_models bound i (pg_initial (wf_root syntax) (wf_index syntax)) env.
Proof.
  intros Range Id Constants id expression. unfold pg_initial,pg_set.
  destruct (Nat.eqb_spec id (wf_index syntax)) as [->|N].
  - intros [= <-]; cbn [pg_eval pg_bound]; auto.
  - destruct (tc_root_constant _ _ _) as [v|] eqn:E; [|discriminate].
    destruct ((_ <=? _) && (_ <? _)) eqn:B; [|discriminate]. intros [= <-].
    apply andb_true_iff in B as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U.
    cbn [pg_eval pg_bound]. split; [apply Constants; [unfold tc_constant_is; rewrite E; apply Z.eqb_refl|exact (conj L U)]|lia].
Qed.

Theorem wcvs_finish_run syntax sink shape cfg ctx fuel env mem after i :
  wcvs_check syntax shape sink=true ->
  check_execution_context Index64 ctx=Returned tt ->
  0<=i<=wcvs_limit shape ->
  env (wf_index syntax)=Some (ScalarBinding (Bits Index i)) ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    env id=Some (ScalarBinding (Bits Index v))) ->
  eval_region_in_context fuel Index64 cfg ctx YieldExit [] (wcvs_finish syntax sink) env mem=Returned ([],after) ->
  if wcvs_ready shape i then
    exists f local, tc_keeps env local /\
      local (wcvs_destination sink)=Some (ScalarBinding (Bits Index (pg_eval i (wcvs_word shape)))) /\
      eval_region_in_context f Index64 cfg ctx YieldExit []
        (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wcvs_destination sink])
          (RegionEnd YieldExit [])) local mem=Returned ([],after)
  else after=mem.
Proof.
  intros Check Context Range Id Constants Run.
  unfold wcvs_check in Check.
  destruct (pg_indices _ _ _) as [table|] eqn:Indices; [|discriminate].
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[[[[D Sixteen] H] ThirtyTwo] W] ThirtyTwo'] Word] Guards].
  apply wci_exprb_sound in D,Sixteen,H,ThirtyTwo,W,ThirtyTwo',Word.
  apply tc_instructions_equalb_spec in Guards.
  unfold wcvs_finish in Run.
  destruct (pg_indices_run cfg ctx Context _ _ _ _ _ _ _ _ _ _ _ Indices
    (wcvs_initial_models syntax (wcvs_limit shape) i env Range Id Constants) Run)
    as [f [local [Keep [Eval G]]]].
  pose proof (proj1 (Eval _ _ D)) as D0. pose proof (proj1 (Eval _ _ Sixteen)) as D1.
  pose proof (proj1 (Eval _ _ H)) as H0. pose proof (proj1 (Eval _ _ ThirtyTwo)) as H1.
  pose proof (proj1 (Eval _ _ W)) as W0. pose proof (proj1 (Eval _ _ ThirtyTwo')) as W1.
  pose proof (proj1 (Eval _ _ Word)) as Address.
  cbn [pg_eval] in D1,H1,W1.
  destruct (wcvs_guards sink) as [|g0 [|g1 [|g2 [|g3 [|g4 [|extra rest]]]]]]; try discriminate.
  cbn [wcvs_guard_pattern map crop_op crop_id crop_arg nth] in Guards,D0,D1,H0,H1,W0,W1,G.
  injection Guards as E0 E1 E2 E3 E4. cbn [fold_right] in G. clear Run; rename G into Run.
  crop_bool E0 crop_lt_value; crop_bool E1 crop_lt_value; crop_bool E2 crop_lt_value;
    crop_bool E3 crop_and_value; crop_bool E4 crop_and_value.
  unfold wcvs_ready.
  match type of Run with eval_region_in_context ?f _ _ _ _ _ (RegionDo (IfInstruction ?cond _ _ ?yes _) _) ?e _=_ =>
    pose proof (crop_branch_run cfg ctx f e mem after cond yes
      ((pg_eval i (wcvs_depth shape) <? 16) && (pg_eval i (wcvs_height shape) <? 32) &&
       (pg_eval i (wcvs_width shape) <? 32)) Context ltac:(tgi_lookup) Run) as Branch end.
  destruct ((pg_eval i (wcvs_depth shape) <? 16) && (pg_eval i (wcvs_height shape) <? 32) &&
    (pg_eval i (wcvs_width shape) <? 32)); [|exact Branch].
  destruct Branch as [f' Body].
  match type of Body with eval_region_in_context _ _ _ _ _ _ _ ?last _ = _ => exists f',last end.
  split; [intros id value Known; tgi_lookup|split; [tgi_lookup|exact Body]].
Qed.
