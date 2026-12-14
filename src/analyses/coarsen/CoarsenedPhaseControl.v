(** Generated members keep their local control inside one collective phase.
    Finite syntax checks establish uniform waiting and descriptor preservation
    for every actual interleaving, including interrupted branches and loops. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier FixedViews Trace
 PhaseAdmission Progress CollectiveRank.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence rewrite.BodyCorrespondence execution.RegionExitTransport coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall coarsen.CoarsenedThreadSetup coarsen.CoarsenedPhaseProgram collective.SingleBarrierControl collective.SingleBarrierCollective collective.BarrierViews collective.CollectiveBarrierViews collective.CollectivePostReplay.
Import ListNotations.

Theorem bounded_phase_region_fixed_views : forall bound region,
 bounded_structured_regionb bound region=true ->fixed_views_region region=true.
Proof.
 fix IH 2;intros bound [kind ids|instruction next] Checked;[reflexivity|].
 destruct(bounded_structured_region_head _ _ _ Checked)as[Head Tail].
 cbn[fixed_views_region];apply Bool.andb_true_iff;split;[|exact(IH _ _ Tail)].
 destruct instruction;cbn[bounded_structured_instructionb bounded_elementwise_instructionb elementwise_instruction_ids]in Head;
 cbn[fixed_views_instruction];try reflexivity;try discriminate.
 - repeat rewrite Bool.andb_true_iff in Head;destruct Head as[[Ids Yes]No].
   rewrite(IH _ _ Yes),(IH _ _ No);reflexivity.
 - apply Bool.andb_true_iff in Head as[Ids Body];exact(IH _ _ Body).
Qed.

Theorem fixed_region_barrier_views : forall region,
 fixed_views_region region=true ->barrier_views_region region=true.
Proof.
 fix IH 1;intros [kind ids|instruction next] Fixed;[reflexivity|].
 cbn[fixed_views_region]in Fixed;apply Bool.andb_true_iff in Fixed as[Head Tail].
 cbn[barrier_views_region];apply Bool.andb_true_iff;split;[|exact(IH _ Tail)].
 destruct instruction;cbn[fixed_views_instruction]in Head;cbn[barrier_views_instruction];try reflexivity;try discriminate.
 - apply Bool.andb_true_iff in Head as[Yes No];rewrite(IH _ Yes),(IH _ No);reflexivity.
 - exact(IH _ Head).
Qed.

Lemma fixed_phase_prefix : forall prefix following,
 forallb fixed_views_instruction prefix=true ->fixed_views_region following=true ->
 fixed_views_region(fold_right RegionDo following prefix)=true.
Proof.
 induction prefix as[|instruction prefix IH];intros following Checked Following;[exact Following|].
 cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 cbn[fold_right fixed_views_region];rewrite Head,(IH _ Tail Following);reflexivity.
Qed.

Lemma fixed_phase_before : forall prefix operation following,
 forallb fixed_views_instruction prefix=true ->
 single_barrier_prefix operation following(fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)prefix).
Proof.
 induction prefix as[|instruction prefix IH];intros operation following Checked;[constructor|].
 cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 cbn[fold_right];constructor;[exact Head|exact(IH _ _ Tail)].
Qed.

Theorem coarsened_rewritten_setup_fixed : forall prefix bound original virtual zero,
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true ->
 forallb fixed_views_instruction(coarsened_rewrite_prefix original virtual zero prefix)=true.
Proof.
 induction prefix as[|instruction prefix IH];intros bound original virtual zero Checked;[reflexivity|].
 cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 cbn[coarsened_rewrite_prefix map forallb];apply Bool.andb_true_iff;split;[|exact(IH _ _ _ _ Tail)].
 destruct instruction;cbn[coarsened_prefix_instruction_checkb]in Head;try discriminate;
 try(cbv[bounded_scalar_prefix_instructionb bounded_elementwise_instructionb elementwise_instruction_ids]in Head;discriminate);
 try reflexivity.
 destruct operands;[|discriminate].
 unfold coarsened_prefix_instruction,CoarsenedQueryTransport.coarsened_identity_instruction;
 destruct(identity_axis operation), (identity_kind operation);reflexivity.
Qed.

Theorem coarsened_phase_member_fixed : forall factor original bound member setup body,
 forallb(coarsened_prefix_instruction_checkb bound)setup=true ->fixed_views_region body=true ->
 fixed_views_instruction(coarsened_phase_member factor original bound member setup body)=true.
Proof.
 intros factor original bound member setup body Setup Body.
 unfold coarsened_phase_member;cbn[fixed_views_instruction];rewrite Bool.andb_true_r.
 apply fixed_phase_prefix;[reflexivity|].
 cbn[fixed_views_region];rewrite Bool.andb_true_r.
 unfold coarsened_member_call;cbn[fixed_views_instruction];rewrite Bool.andb_true_r.
 eapply fixed_phase_prefix;[eapply coarsened_rewritten_setup_fixed;exact Setup|exact Body].
Qed.

Theorem coarsened_phase_calls_fixed : forall factor original bound source body,
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true ->fixed_views_region body=true ->
 forallb fixed_views_instruction(coarsened_phase_member_calls factor original bound source body)=true.
Proof.
 intros factor original bound source body Setup Body;unfold coarsened_phase_member_calls.
 apply forallb_forall;intros instruction In;apply in_map_iff in In as[member[<- In]].
 apply coarsened_phase_member_fixed;assumption.
Qed.

Definition coarsened_phase_following factor original bound source:=
 fold_right RegionDo(RegionEnd ReturnExit[])
 (coarsened_phase_member_calls factor original bound source(region_with_exit YieldExit(coarsened_phase_after source))).

Theorem coarsened_phase_plan_control : forall limits factor original bound parameters source,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 fixed_views_region(coarsened_phase_following factor original bound source)=true /\
 single_barrier_prefix(coarsened_phase_barrier source)(coarsened_phase_following factor original bound source)
 (coarsened_phase_program factor original bound source) /\
 barrier_views_region(coarsened_phase_program factor original bound source)=true.
Proof.
 intros limits factor original bound parameters source Checked.
 destruct(coarsened_phase_plan_facts _ _ _ _ _ _ Checked)as[Launch[Parameters[Setup[Before[After Rest]]]]].
 assert(BeforeFixed:forallb fixed_views_instruction
 (coarsened_phase_member_calls factor original bound source
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))=true).
 { apply coarsened_phase_calls_fixed;[exact Setup|eapply bounded_phase_region_fixed_views;exact Before]. }
 assert(AfterFixed:fixed_views_region(coarsened_phase_following factor original bound source)=true).
 { unfold coarsened_phase_following;apply fixed_phase_prefix;[|reflexivity].
   apply coarsened_phase_calls_fixed;[exact Setup|].
   eapply bounded_phase_region_fixed_views;rewrite region_exit_transport_bounded;exact After. }
 split;[exact AfterFixed|];split.
 - unfold coarsened_phase_program;apply SingleBarrierBefore;[reflexivity|].
   apply fixed_phase_before;exact BeforeFixed.
 - unfold coarsened_phase_program;cbn[barrier_views_region barrier_views_instruction].
   assert(Bridge:forall prefix following,forallb fixed_views_instruction prefix=true ->
    barrier_views_region following=true ->barrier_views_region(fold_right RegionDo following prefix)=true).
   { intros prefix;induction prefix as[|instruction prefix IH];intros following All Tail;[exact Tail|].
     cbn[forallb]in All;apply Bool.andb_true_iff in All as[Head RestFixed].
     cbn[fold_right barrier_views_region];rewrite(IH _ RestFixed Tail).
     change(barrier_views_region(RegionDo instruction(RegionEnd YieldExit[]))=true).
     apply fixed_region_barrier_views;cbn[fixed_views_region];rewrite Head;reflexivity. }
   apply Bridge;[exact BeforeFixed|].
   change(barrier_views_region(coarsened_phase_following factor original bound source)=true).
   apply fixed_region_barrier_views;exact AfterFixed.
Qed.

(** Initial environments can differ across physical participants. All syntax
    conditions follow from the finite plan. The pool needs no completed run. *)
Theorem coarsened_phase_initial_invariants : forall limits factor original bound parameters source initial,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 collective_publications initial=[] ->
 Forall(fun thread=>exists context env,
 thread=nonwaiting_thread context 0
 (ThreadRunning ReturnExit[](coarsened_phase_program factor original bound source)env FinishThread) /\
 environment_views descriptor_injective env)(collective_threads initial) ->
 single_barrier_pool(coarsened_phase_barrier source)(coarsened_phase_following factor original bound source)initial /\
 collective_barrier_views descriptor_injective initial.
Proof.
 intros limits factor original bound parameters source initial Checked Publications Entries.
 destruct(coarsened_phase_plan_control _ _ _ _ _ _ Checked)as[Fixed[Prefix Views]].
 split;apply Forall_forall;intros thread Member;
 destruct(proj1(Forall_forall _ _)Entries thread Member)as[context[env[-> Env]]].
 - unfold single_barrier_released;rewrite Publications;cbn[existsb].
   split;[reflexivity|];left;split;[reflexivity|];apply SingleBarrierTop;exact Prefix.
 - split;[|exact I];split;[exact Views|];split;[exact Env|exact I].
Qed.

Theorem coarsened_phase_reachable_uniform_and_layouts : forall limits factor original bound parameters source initial,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 collective_publications initial=[] ->
 Forall(fun thread=>exists context env,
 thread=nonwaiting_thread context 0
 (ThreadRunning ReturnExit[](coarsened_phase_program factor original bound source)env FinishThread) /\
 environment_views descriptor_injective env)(collective_threads initial) ->
 forall state,reachable_collective initial state ->collective_uniform state /\state_layouts_valid state.
Proof.
 intros limits factor original bound parameters source initial Checked Publications Entries state Reach.
 destruct(coarsened_phase_initial_invariants _ _ _ _ _ _ _ Checked Publications Entries)as[Uniform Layouts].
 destruct(coarsened_phase_plan_control _ _ _ _ _ _ Checked)as[Fixed Rest];split.
 - eapply single_barrier_reachable_uniform;[exact Fixed|exact Uniform|exact Reach].
 - eapply reachable_collective_barrier_layouts;[exact Layouts|exact Reach].
Qed.

From Kcert.Spec.machine Require Import Invocation.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
Theorem coarsened_phase_initialized_uniform_and_layouts : forall limits factor original bound parameters source settings capabilities participants memory initial,
 checked_coarsened_phase_plan limits factor original bound parameters source ->
 Forall(fun participant=>environment_views descriptor_injective(participant_environment participant))participants ->
 initialize_barriers settings capabilities(coarsened_phase_program factor original bound source)participants memory=Returned initial ->
 forall state,reachable_collective initial state ->collective_uniform state /\state_layouts_valid state.
Proof.
 intros limits factor original bound parameters source settings capabilities participants memory initial Checked Entries Initialized state Reach.
 destruct(coarsened_phase_plan_control _ _ _ _ _ _ Checked)as[Fixed[Prefix Views]];split.
 - eapply initialized_single_barrier_uniform;[exact Initialized|exact Prefix|exact Fixed|exact Reach].
 - eapply reachable_collective_barrier_layouts;[|exact Reach].
   unfold collective_barrier_views;rewrite(initialize_barriers_pool _ _ _ _ _ _ Initialized),Forall_map.
   apply Forall_forall;intros participant Member;split;[|exact I].
   split;[exact Views|];split;[|exact I].
   exact(proj1(Forall_forall _ _)Entries participant Member).
Qed.
