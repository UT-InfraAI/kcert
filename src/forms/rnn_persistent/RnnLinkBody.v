(** * The kernel's body evaluator is M10's (milestone 9, link lemmas)

    [RnnBody] restates M10's straight-line evaluator ([analyses/grid/RnnStep.v], [RnnSourceRun.v]) clause for
    clause, because M10's files were not on the M7 branch. These are the links [RnnBody] asks for, each an
    induction or a definitional unfolding, no semantics: [bd_update = rs_update], [bd_bind = rs_bind],
    [bd_word = rs_word], [bd_eval = rs_eval], [bd_body_word = rs_body_word], [bd_closed = rs_closed],
    [bd_results = map rs_result]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun.
From Kcert.Forms.rnn_persistent Require Import RnnRun RnnBody.
Import ListNotations.

Lemma bd_update_link : forall env id value, bd_update env id value = rs_update env id value.
Proof. reflexivity. Qed.

Lemma bd_bind_link : forall inputs, bd_bind inputs = rs_bind inputs.
Proof. reflexivity. Qed.

Lemma bd_word_link : forall env id, bd_word env id = rs_word env id.
Proof. reflexivity. Qed.

Lemma bd_eval_link : forall hw env body, bd_eval hw env body = rs_eval hw env body.
Proof. reflexivity. Qed.

Lemma bd_body_word_link : forall hw body inputs out, bd_body_word hw body inputs out = rs_body_word hw body inputs out.
Proof. intros; unfold bd_body_word, rs_body_word; rewrite bd_eval_link; reflexivity. Qed.

Lemma bd_closed_link : forall scope body, bd_closed scope body = rs_closed scope body.
Proof. reflexivity. Qed.

Lemma bd_result_link : forall i, bd_result i = rs_result i.
Proof. intros []; reflexivity. Qed.

Lemma bd_results_link : forall body, bd_results body = map rs_result body.
Proof. intros body; unfold bd_results; apply map_ext; exact bd_result_link. Qed.
