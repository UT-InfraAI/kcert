(** Actual scratch reads and arithmetic supply both leader fold traces. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory Memref.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Analyses.numerics Require Import LeaderPartialArithmetic.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
Import ListNotations.
Open Scope Z_scope.
Lemma leader_flag_binding_injective : forall first second,
 leader_flag_binding first=leader_flag_binding second ->first=second.
Proof. intros [] [];unfold leader_flag_binding,leader_flag_word;congruence. Qed.
Inductive published_leader_fold_trace iw cfg owner memory partial_view flag_view extent :
 Z->runtime_binding->bool->list(runtime_binding*bool)->runtime_binding->bool->Prop :=
| PublishedLeaderEnd : forall index initial valid,
 published_leader_fold_trace iw cfg owner memory partial_view flag_view extent index initial valid[]initial valid
| PublishedLeaderStep : forall index initial valid partial flag next next_valid rest result final_flag,
 0<=index<extent ->leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 published_leader_step iw cfg owner memory partial_view flag_view index initial valid=Returned([next;leader_flag_binding next_valid],memory) ->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view extent(index+1)next next_valid rest result final_flag ->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view extent index initial valid((partial,flag)::rest)result final_flag.
Theorem actual_published_leader_folds : forall iw cfg owner memory partial_view flag_view extent index initial valid published result final_flag,
 dense_owned_word_access iw cfg owner memory partial_view extent ->dense_owned_word_access iw cfg owner memory flag_view extent ->
 published_leader_fold_trace iw cfg owner memory partial_view flag_view extent index initial valid published result final_flag ->
 leader_partial_fold iw initial(map fst published)result /\leader_flag_fold iw valid(map snd published)final_flag.
Proof.
 intros iw cfg owner memory partial_view flag_view extent index initial valid published result final_flag PA FA Trace;induction Trace;cbn[map fst snd].
 - split;constructor.
 - destruct(actual_published_leader_step_invert _ _ _ _ _ _ _ _ _ _ _ _ _ _ PA FA H H0 H1)as(actual&Add&Values&Memory).
   inversion Values;subst actual.
   assert(Next:next_valid=valid&&flag)by(apply leader_flag_binding_injective;congruence);subst next_valid.
   destruct IHTrace as[Partial Flags];split;[econstructor;eassumption|].
   econstructor;[apply leader_flag_and_exact|exact Flags].
Qed.
