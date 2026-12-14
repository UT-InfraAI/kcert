(** Source bodies share the same initialized caller, scratch, and participant bindings. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ThreadStep Interleaving Barrier AttributedInvocation KernelArguments LaunchCoverage.
From Kcert.Analyses Require Import rewrite.PureRewriteInitialization collective.CollectivePostReplay.
Import ListNotations.
Definition initial_control_pair first_body second_body(first second:barrier_thread):Prop:=exists context env,
 first=nonwaiting_thread context 0%N(ThreadRunning ReturnExit[]first_body env FinishThread) /\
 second=nonwaiting_thread context 0%N(ThreadRunning ReturnExit[]second_body env FinishThread).
Record initialized_control_pair first_body second_body(first second:barrier_state):Prop:={
 control_pair_settings:collective_settings first=collective_settings second;
 control_pair_capabilities:collective_capabilities first=collective_capabilities second;
 control_pair_memory:collective_memory first=collective_memory second;
 control_pair_publications:collective_publications first=collective_publications second;
 control_pair_threads:Forall2(initial_control_pair first_body second_body)(collective_threads first)(collective_threads second)
}.
Theorem attributed_initial_control_pair:forall settings capabilities body changed contexts parameters values caller declarations instances first second,
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned first->
 initialize_attributed_invocation settings capabilities changed contexts parameters values caller declarations instances=Returned second->
 initialized_control_pair body changed first second.
Proof.
 intros settings capabilities body changed contexts parameters values caller declarations instances first second First Second.
 unfold initialize_attributed_invocation in First,Second.
 destruct(_&&_&&_&&_);[|discriminate];destruct(attach_arguments _ _)as[arguments|r| |r|r];cbn[bind_execution]in First,Second;try discriminate.
 destruct(check_arguments _ _ _ _);[|discriminate];destruct(attributed_participants _ _ _ _)as[participants|r| |r|r];cbn[bind_execution]in First,Second;try discriminate.
 apply initialize_full_launch_origin in First as[First _];apply initialize_full_launch_origin in Second as[Second _].
 apply pure_initial_barrier_record in First,Second;rewrite First,Second;constructor;cbn;try reflexivity.
 clear First Second.
 induction participants as[|participant participants IH];[constructor|].
 cbn;constructor;[exists(participant_context participant),(participant_environment participant);split;reflexivity|exact IH].
Qed.
Theorem initialized_control_pair_nth_left : forall body changed first second index original,
 initialized_control_pair body changed first second->nth_error(collective_threads first)index=Some original->
 exists candidate,nth_error(collective_threads second)index=Some candidate /\initial_control_pair body changed original candidate.
Proof.
 intros body changed first second index original Pair At.
 pose proof(control_pair_threads _ _ _ _ Pair)as Threads;revert index original At.
 induction Threads;intros[|index]original At;cbn in At;try discriminate.
 - inversion At;subst original;exists y;split;[reflexivity|exact H].
 - destruct(IHThreads _ _ At)as[candidate[Member Related]];exists candidate;split;[exact Member|exact Related].
Qed.
