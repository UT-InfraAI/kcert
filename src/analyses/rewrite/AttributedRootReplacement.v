(** Replacing only a kernel body keeps every initial thread context and binding. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Invocation AttributedInvocation LaunchCoverage.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
Import ListNotations.
Definition same_initial_root_threads first second left right:=exists context env,
 left=nonwaiting_thread context 0(initial_thread_control first env)/\
 right=nonwaiting_thread context 0(initial_thread_control second env).
Theorem attributed_invocation_replace_root:forall settings capabilities first second contexts parameters values caller declarations instances initial candidate,
 initialize_attributed_invocation settings capabilities first contexts parameters values caller declarations instances=Returned initial->
 initialize_attributed_invocation settings capabilities second contexts parameters values caller declarations instances=Returned candidate->
 Forall2(same_initial_root_threads first second)(collective_threads initial)(collective_threads candidate).
Proof.
 intros settings capabilities first second contexts parameters values caller declarations instances initial candidate Original Candidate.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Original)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Candidate)
 as[_[_[_[_[other_arguments[other_participants[OtherAttached[OtherChecked[OtherParticipants OtherFull]]]]]]]]].
 rewrite Attached in OtherAttached;injection OtherAttached as <-.
 rewrite Participants in OtherParticipants;injection OtherParticipants as <-.
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ OtherFull)as[OtherBarriers OtherRest].
 rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers),(initialize_barriers_pool _ _ _ _ _ _ OtherBarriers).
 clear Original Candidate Participants Full OtherFull Barriers OtherBarriers Rest OtherRest Attached Checked OtherChecked.
 induction participants as[|participant participants IH];[constructor|].
 constructor;[exists(participant_context participant),(participant_environment participant);split;reflexivity|exact IH].
Qed.
