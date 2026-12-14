(** * One unconditional root barrier is uniform after ordinary initialization,
    and actual initializer bridges for the unconditional block phase.
    The original caller contract derives caller descriptor facts. Static owned
    layouts derive scratch facts. No caller-supplied phase certificate is used. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref RankedLayout KernelArguments LaunchContext ThreadStep Interleaving Barrier FixedViews Trace
  Progress CollectiveRank PhaseAdmission LaunchCoverage Invocation StaticScratch StaticAttributions AttributedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import collective.BarrierViews collective.CollectiveBarrierViews collective.SingleBarrierControl collective.SingleBarrierCollective base.ContractInitialization.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Definition single_barrier_body prefix operation following :=
  fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)prefix.
Theorem single_barrier_body_checked_prefix : forall prefix operation following,
  forallb fixed_views_instruction prefix=true ->single_barrier_prefix operation following(single_barrier_body prefix operation following).
Proof.
  intros prefix operation following All;induction prefix as [|instruction rest IH];[constructor|].
  cbn [forallb]in All;apply Bool.andb_true_iff in All as [One All];apply SingleBarrierBefore;[exact One|apply IH;exact All].
Qed.
Theorem initialize_barriers_empty_publications : forall settings capabilities body participants memory initial,
  initialize_barriers settings capabilities body participants memory=Returned initial ->collective_publications initial=[].
Proof.
  intros settings capabilities body participants memory initial Initialized;unfold initialize_barriers in Initialized.
  destruct(_&&_&&_);[|discriminate].
  destruct(initialize_interleaving _ _ _)as [state|reason| |reason|reason];cbn [bind_execution]in Initialized;try discriminate.
  destruct(full_blocksb _ _);[|discriminate]. inversion Initialized;reflexivity.
Qed.
Theorem initialized_single_barrier_pool:forall settings capabilities body participants memory initial operation following,
 initialize_barriers settings capabilities body participants memory=Returned initial->
 single_barrier_prefix operation following body->single_barrier_pool operation following initial.
Proof.
 intros settings capabilities body participants memory initial operation following Initialized Spine.
 unfold initialize_barriers in Initialized;destruct(_&&_&&_);[|discriminate].
 unfold initialize_interleaving in Initialized.
 destruct(check_launch _ _)as[[]|reason| |reason|reason];cbn -[full_blocksb pool_owners]in Initialized;try discriminate.
 destruct(check_pool _ _)as[[]|reason| |reason|reason];cbn -[full_blocksb pool_owners]in Initialized;try discriminate.
 destruct(owners_distinctb _);cbn -[full_blocksb pool_owners]in Initialized;try discriminate.
 destruct(full_blocksb _ _);[|discriminate].
 inversion Initialized;subst initial;unfold single_barrier_pool;cbn[collective_threads collective_publications].
 repeat rewrite Forall_map;apply Forall_forall;intros participant Member.
 cbn[single_barrier_released existsb start_collective collective_generation collective_wait collective_thread start_thread thread_state].
 unfold single_barrier_pre_thread;cbn;split;[reflexivity|];left;split;[reflexivity|].
 apply SingleBarrierTop;exact Spine.
Qed.
Theorem initialized_single_barrier_uniform:forall settings capabilities body participants memory initial operation following,
 initialize_barriers settings capabilities body participants memory=Returned initial->
 single_barrier_prefix operation following body->fixed_views_region following=true->
 forall state,reachable_collective initial state->collective_uniform state.
Proof.
 intros settings capabilities body participants memory initial operation following Initialized Spine Fixed state Reachable.
 eapply single_barrier_reachable_uniform;[exact Fixed|eapply initialized_single_barrier_pool;[exact Initialized|exact Spine]|exact Reachable].
Qed.
Theorem initialized_collective_barrier_views : forall P settings capabilities body participants memory initial,
  barrier_views_region body=true ->Forall(fun participant=>environment_views P(participant_environment participant))participants ->
  initialize_barriers settings capabilities body participants memory=Returned initial ->collective_barrier_views P initial.
Proof.
  intros P settings capabilities body participants memory initial Body Environments Initialized.
  unfold collective_barrier_views;rewrite(initialize_barriers_pool _ _ _ _ _ _ Initialized).
  apply Forall_map;apply Forall_forall;intros participant In.
  split;[|exact I];split;[exact Body|];split;[|exact I].
  apply(proj1(Forall_forall _ _)Environments);exact In.
Qed.
Definition single_barrier_attributions_identity declarations :=
  Forall(fun declaration=>row_major_layout(attribution_offset declaration)(attribution_extents declaration)(attribution_strides declaration))declarations.
Lemma identity_attribution_binding_views : forall declaration reservation,
  row_major_layout(attribution_offset declaration)(attribution_extents declaration)(attribution_strides declaration) ->
  binding_views descriptor_injective(attribution_binding declaration reservation).
Proof.
  intros declaration reservation Layout;unfold attribution_binding;destruct(attribution_format declaration);
    cbn [binding_views];apply identity_descriptor_injective;exact Layout.
Qed.
Theorem bind_identity_attributions_views : forall declarations env instances owner next,
  single_barrier_attributions_identity declarations ->environment_views descriptor_injective env ->
  bind_attributions env declarations instances owner=Returned next ->environment_views descriptor_injective next.
Proof.
  intros declarations;induction declarations as [|declaration rest IH];intros env instances owner next Identity Views Bound.
  - cbn [bind_attributions]in Bound;inversion Bound;subst;exact Views.
  - inversion Identity as [|head tail Layout Layouts];subst;cbn [bind_attributions]in Bound.
    destruct(lookup_instance _ _)as [instance|];[|discriminate].
    destruct(bind_fresh _ _ _)as [local|reason| |reason|reason]eqn:Bind;cbn [bind_execution]in Bound;try discriminate.
    eapply IH;[exact Layouts| |exact Bound].
    eapply bind_fresh_views;[exact Views|apply identity_attribution_binding_views;exact Layout|exact Bind].
Qed.
Theorem owned_single_barrier_initial_invariants : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schema initial operation following,
  input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller ->
  forallb(fun parameter=>identity_argument_type(snd parameter))parameters=true ->single_barrier_attributions_identity declarations ->
  single_barrier_prefix operation following body ->barrier_views_region body=true ->
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  single_barrier_pool operation following initial /\collective_barrier_views descriptor_injective initial.
Proof.
  intros settings declarations caller realization capabilities body parameters values schema initial operation following
    Caller Identity Attributions Prefix Body Initialized.
  unfold initialize_owned_invocation in Initialized.
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)
    as [Global[Finite[Scratch[Coverage[arguments[participants[Attached[Checked[Participants Full]]]]]]]]].
  destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as [InitializedBarriers _].
  split;[eapply initialized_single_barrier_pool;eassumption|].
  eapply initialized_collective_barrier_views;[exact Body| |exact InitializedBarriers].
  pose proof(attributed_participants_bindings _ _ _ _ _ Participants)as Bindings.
  apply Forall_forall;intros participant In.
  eapply bind_identity_attributions_views;[exact Attributions| |apply(proj1(Forall_forall _ _)Bindings);exact In].
  eapply contract_argument_environment_injective;eassumption.
Qed.
Theorem owned_single_barrier_reachable_uniform_layouts : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values schema initial operation following,
  input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values caller ->
  forallb(fun parameter=>identity_argument_type(snd parameter))parameters=true ->single_barrier_attributions_identity declarations ->
  single_barrier_prefix operation following body ->barrier_views_region body=true ->fixed_views_region following=true ->
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  forall state,reachable_collective initial state ->collective_uniform state /\state_layouts_valid state.
Proof.
  intros settings declarations caller realization capabilities body parameters values schema initial operation following
    Caller Identity Attributions Prefix Body Following Initialized state Reach.
  destruct(owned_single_barrier_initial_invariants _ _ _ realization _ _ _ _ _ _ _ _ Caller Identity Attributions Prefix Body Initialized)
    as [Pool Views].
  split;[eapply single_barrier_reachable_uniform;eassumption|eapply reachable_collective_barrier_layouts;eassumption].
Qed.

Theorem owned_collective_initial_positive : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->collective_positive initial.
Proof.
  intros settings declarations caller realization capabilities body parameters values initial Initialized.
  unfold initialize_owned_invocation in Initialized.
  destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Initialized)
    as [_[_[_[_[arguments[participants[_[_[_ Full]]]]]]]]].
  destruct(initialize_full_launch_origin _ _ _ _ _ _ Full)as [InitializedBarriers _].
  eapply initialize_barriers_positive;exact InitializedBarriers.
Qed.
Theorem owned_collective_every_actual_prefix_has_rank_bound : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial schedule final events,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  run_trace schedule initial=Returned(final,events) ->
  (length schedule+collective_variant final<=collective_variant initial)%nat.
Proof. intros;eapply run_trace_structural_bound;[eapply owned_collective_initial_positive;eassumption|eassumption]. Qed.
Theorem owned_collective_has_no_infinite_actual_execution : forall settings declarations caller
  (realization:owned_scratch_realization settings declarations caller)capabilities body parameters values initial states actions events,
  initialize_owned_invocation _ _ _ realization capabilities body parameters values=Returned initial ->
  ~infinite_execution initial states actions events.
Proof. intros;eapply collective_positive_no_infinite_execution;eapply owned_collective_initial_positive;eassumption. Qed.
