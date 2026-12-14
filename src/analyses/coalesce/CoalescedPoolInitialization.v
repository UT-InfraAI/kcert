(** Actual attributed initializers supply canonical ordering and scoped entry values. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants ThreadStep Interleaving Barrier Invocation
 KernelArguments StaticAttributions AttributedInvocation LaunchCoverage.
From Kcert.Analyses Require Import coalesce.CoalescedPoolCorrespondence.
Import ListNotations.
Definition coalesced_entry_environment thread:=match thread_state(collective_thread thread)with
 |ThreadRunning _ _ _ env _=>env|ThreadFinished=>fun _=>None end.
Definition coalesced_entry_at threads index:=match nth_error threads index with
 |Some thread=>coalesced_entry_environment thread|None=>fun _=>None end.
Lemma coalesced_entry_at_lookup:forall threads index thread,
 nth_error threads index=Some thread->coalesced_entry_at threads index=coalesced_entry_environment thread.
Proof. intros;unfold coalesced_entry_at;now rewrite H. Qed.
Theorem coalesced_attributed_pool_order:forall settings capabilities body parameters values caller declarations instances initial,
 initialize_attributed_invocation settings capabilities body(materialize_participants(settings_shape settings)CompleteLaunchParticipants)
 parameters values caller declarations instances=Returned initial->
 coalesced_pool_order(settings_shape settings)(collective_threads initial).
Proof.
 intros settings capabilities body parameters values caller declarations instances initial Initialized.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 unfold coalesced_pool_order;rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers),map_map.
 change(map participant_context participants=materialize_participants(settings_shape settings)CompleteLaunchParticipants).
 eapply attributed_participants_contexts;exact Participants.
Qed.
Theorem coalesced_attributed_thread_entry:forall settings capabilities body contexts parameters values caller declarations instances initial thread,
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned initial->
 In thread(collective_threads initial)->exists arguments,
 attach_arguments parameters values=Returned arguments /\
 bind_attributions(argument_environment arguments)declarations instances(physical_access_context(thread_context(collective_thread thread)))=
 Returned(coalesced_entry_environment thread) /\
 thread_state(collective_thread thread)=initial_thread_control body(coalesced_entry_environment thread) /\
 collective_wait thread=None /\collective_generation thread=0%N.
Proof.
 intros settings capabilities body contexts parameters values caller declarations instances initial thread Initialized Member.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[_[arguments[participants[Attached[Checked[Participants Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers Rest].
 rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers)in Member.
 apply in_map_iff in Member as[participant[Shape Present]];subst thread.
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 apply Forall_forall with(x:=participant)in Bindings;[|exact Present].
 exists arguments;split;[exact Attached|].
 cbn[coalesced_entry_environment start_collective start_thread initial_thread_control collective_thread thread_state thread_context collective_wait collective_generation seed_body seed_environment seed_context].
 split;[exact Bindings|];repeat split;reflexivity.
Qed.
