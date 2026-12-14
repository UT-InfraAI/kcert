(** Actual successful preparations initialize corresponding scheduled controls. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ThreadStep Interleaving Barrier AttributedInvocation KernelArguments LaunchCoverage.
From Kcert.Analyses Require Import base.EnvironmentAgreement rewrite.PureRewriteInitialization scheduling.ScheduledControl scheduling.ScheduledThread scheduling.ScheduledPool.
Import ListNotations.
Theorem scheduled_attributed_initial:forall settings capabilities body changed contexts parameters values caller declarations instances first second,
 scheduled_regions body changed->
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned first->
 initialize_attributed_invocation settings capabilities changed contexts parameters values caller declarations instances=Returned second->scheduled_state first second.
Proof.
 intros settings capabilities body changed contexts parameters values caller declarations instances first second Bodies First Second.
 unfold initialize_attributed_invocation in First,Second.
 destruct(_&&_&&_&&_);[|discriminate];destruct(attach_arguments _ _)as[arguments|r| |r|r];cbn[bind_execution]in First,Second;try discriminate.
 destruct(check_arguments _ _ _ _);[|discriminate];destruct(attributed_participants _ _ _ _)as[participants|r| |r|r];cbn[bind_execution]in First,Second;try discriminate.
 apply initialize_full_launch_origin in First as[First _];apply initialize_full_launch_origin in Second as[Second _].
 apply pure_initial_barrier_record in First,Second;rewrite First,Second;constructor;cbn;try reflexivity.
 clear First Second.
 induction participants as[|participant participants IH].
 - cbn. apply Forall2_nil.
 - cbn. apply Forall2_cons;[|exact IH].
 constructor;cbn;try reflexivity;constructor;constructor;[exact Bodies|apply environments_agree_refl|constructor].
Qed.
