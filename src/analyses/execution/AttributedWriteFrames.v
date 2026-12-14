(** Attributed initialization gives caller parameters and owned write views. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep KernelArguments StaticAttributions
 Interleaving Barrier Invocation AttributedInvocation LaunchCoverage.
From Kcert.Analyses Require Import execution.IterationControl base.ContractArguments memory.InferredWriteOrigins execution.StructuredControlFrame collective.CollectiveStructuredFrame.
Import ListNotations.
Lemma attribution_binding_runtime_layout:forall attribution reservation,
 runtime_view_layout(attribution_binding attribution reservation)=Some(attribution_descriptor attribution reservation).
Proof. intros;unfold attribution_binding;destruct(attribution_format attribution);reflexivity. Qed.
Lemma attribution_binding_nonglobal:forall attribution reservation,
 view_space(attribution_descriptor attribution reservation)<>GlobalSpace.
Proof. intros;unfold attribution_descriptor;cbn[view_space];unfold attribution_space;destruct(attribution_kind_id attribution);discriminate. Qed.
Theorem attributed_participant_write_environment:forall settings capabilities root contexts parameters values caller declarations instances initial
 arguments participants participant,
 initialize_attributed_invocation settings capabilities root contexts parameters values caller declarations instances=Returned initial->
 NoDup(map fst parameters)->attach_arguments parameters values=Returned arguments->
 attributed_participants contexts arguments declarations instances=Returned participants->In participant participants->
 inferred_write_environment parameters values(map attribution_identity declarations)(participant_environment participant).
Proof.
 intros settings capabilities root contexts parameters values caller declarations instances initial arguments participants participant
 Initialized Unique Attached Participants Member.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)as[_[_[_[Coverage Rest]]]].
 pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
 apply Forall_forall with(x:=participant)in Bindings;[|exact Member].
 split.
 - eapply parameter_environment_preserved;
   [intros id value Known;eapply bind_attributions_keeps_existing;eassumption|eapply attached_parameter_environment;eassumption].
 - intros id Inside;apply in_map_iff in Inside as[attribution[<- Present]].
   destruct(attributed_participant_layouts _ _ _ _ _ _ _ _ _ _ Coverage Participants Member eq_refl Present)
   as[instance[Lookup[Known[Valid Domain]]]].
   exists(attribution_binding attribution(instance_reservation instance)),(attribution_descriptor attribution(instance_reservation instance));
   split;[exact Known|split;[apply attribution_binding_runtime_layout|apply attribution_binding_nonglobal]].
Qed.
Theorem attributed_invocation_initial_write_frame:forall settings capabilities root contexts parameters values caller declarations instances initial,
 initialize_attributed_invocation settings capabilities root contexts parameters values caller declarations instances=Returned initial->
 NoDup(map fst parameters)->collective_structured_frame root(inferred_write_environment parameters values(map attribution_identity declarations))initial.
Proof.
 intros settings capabilities root contexts parameters values caller declarations instances initial Initialized Unique.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)
 as[_[_[_[_[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as[Barriers Rest].
 unfold collective_structured_frame;rewrite(initialize_barriers_pool _ _ _ _ _ _ Barriers).
 apply Forall_forall;intros thread Member;apply in_map_iff in Member as[participant[<- Member]].
 split;[|exact I];split;[constructor|split;[|exact I]].
 eapply attributed_participant_write_environment;eassumption.
Qed.
