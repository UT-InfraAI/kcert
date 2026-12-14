(** * Universal structural properties of the actual owned N=16/W=32 phase.
    These statements quantify over every reachable collective interleaving. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref StaticAttributions RankedLayout ThreadStep Interleaving Barrier FixedViews Trace Progress
  CollectiveRank PhaseAdmission.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Analyses Require Import collective.BarrierViews collective.CollectiveBarrierViews collective.SingleBarrierControl collective.SingleBarrierCollective base.ContractInitialization collective.BlockPhaseExecution.
From Kcert.Analyses Require Import collective.SingleBarrierInitialization.
From Kcert.Test.ir Require Import OwnedBlockPhaseRegression.
Import ListNotations.
Module Fixture:=OwnedBlockPhaseRegression.
Definition prefix :=[Fixture.constant 20 0;Fixture.constant 21 16;Fixture.constant 22 32;Fixture.constant 23 1;
  Fixture.fpzero 24;Fixture.flagtrue 25;Fixture.thread_id;
  ForInstruction 26 21 22 30[31;32]%nat[24;25]%nat[40;41]%nat[FloatingType Binary32;ScalarType(Integer W32)]Fixture.local_body;
  StoreInstruction 1000 40[26]%nat;StoreInstruction 1001 41[26]%nat].
Example actual_generated_program_shape :Fixture.program=single_barrier_body prefix Fixture.barrier_op Fixture.following.
Proof. reflexivity. Qed.
Example actual_generated_prefix_has_no_local_barriers :forallb fixed_views_instruction prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_generated_barrier_prefix :single_barrier_prefix Fixture.barrier_op Fixture.following Fixture.program.
Proof. rewrite actual_generated_program_shape;apply single_barrier_body_checked_prefix;exact actual_generated_prefix_has_no_local_barriers. Qed.
Example actual_generated_program_has_preserved_views :barrier_views_region Fixture.program=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_leader_suffix_has_no_more_barriers :fixed_views_region Fixture.following=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_caller_signature_keeps_identity_layouts :forallb(fun parameter=>identity_argument_type(snd parameter))Fixture.parameters=true.
Proof. reflexivity. Qed.
Example actual_owned_scratch_keeps_identity_layouts :single_barrier_attributions_identity Fixture.declarations.
Proof. repeat constructor;reflexivity. Qed.
Definition schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}.
Example actual_original_caller_contract :input_contract_valid Index64 a100_byte_memory_config(map snd Fixture.parameters)schema Fixture.values Fixture.caller.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.

Theorem every_actual_interleaving_has_uniform_waits_and_injective_views :forall initial state,
  Fixture.initialized=Returned initial ->reachable_collective initial state ->collective_uniform state /\state_layouts_valid state.
Proof.
  intros initial state Initialized Reach.
  eapply owned_single_barrier_reachable_uniform_layouts with(realization:=Fixture.realization)(schema:=schema)(operation:=Fixture.barrier_op)
    (following:=Fixture.following);try exact Initialized;try exact Reach.
  - exact actual_original_caller_contract.
  - exact actual_caller_signature_keeps_identity_layouts.
  - exact actual_owned_scratch_keeps_identity_layouts.
  - exact actual_generated_barrier_prefix.
  - exact actual_generated_program_has_preserved_views.
  - exact actual_leader_suffix_has_no_more_barriers.
Qed.
Example branch_local_barrier_is_refused :fixed_views_instruction(IfInstruction 0[][]
  (RegionDo(BarrierInstruction Fixture.barrier_op[])(RegionEnd YieldExit[]))(RegionEnd YieldExit[]))=false.
Proof. reflexivity. Qed.
Example loop_local_barrier_is_refused :fixed_views_instruction(ForInstruction 0 1 2 3[][][][]
  (RegionDo(BarrierInstruction Fixture.barrier_op[])(RegionEnd YieldExit[])))=false.
Proof. reflexivity. Qed.
Example original_fixed_views_rule_still_refuses_barrier :fixed_views_region(RegionDo(BarrierInstruction Fixture.barrier_op[])(RegionEnd ReturnExit[]))=false.
Proof. reflexivity. Qed.
Example collective_barrier_views_rule_accepts_actual_barrier :barrier_views_region(RegionDo(BarrierInstruction Fixture.barrier_op[])(RegionEnd ReturnExit[]))=true.
Proof. reflexivity. Qed.
Example collective_barrier_views_rule_refuses_view_creation :barrier_views_region(RegionDo(CastInstruction 3 0(Fixture.ty 16))(RegionEnd ReturnExit[]))=false.
Proof. reflexivity. Qed.
Example every_residual_before_publication_is_unfinished :forall control,
  single_barrier_before Fixture.barrier_op Fixture.following control ->control<>ThreadFinished.
Proof. intros;eapply single_barrier_before_unfinished;eassumption. Qed.
Example actual_pending_token_has_no_active_loop :occurrence_loops(single_barrier_token Fixture.barrier_op)=[] /\
  occurrence_generation(single_barrier_token Fixture.barrier_op)=0%N.
Proof. split;reflexivity. Qed.
Definition other_operation:barrier_operation:={|barrier_site:=8;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Example waiting_peer_after_a_different_site_is_refused :forall context env,
  waiting_matches(single_barrier_token Fixture.barrier_op)(phase_arrived other_operation Fixture.following context env 0)=false.
Proof. reflexivity. Qed.
Example actual_initialized_phase_has_positive_rank :forall initial,
  Fixture.initialized=Returned initial ->collective_positive initial.
Proof. intros;eapply owned_collective_initial_positive;eassumption. Qed.
Example every_actual_schedule_prefix_is_bounded :forall initial schedule final events,
  Fixture.initialized=Returned initial ->run_trace schedule initial=Returned(final,events) ->
  (length schedule+collective_variant final<=collective_variant initial)%nat.
Proof. intros;eapply owned_collective_every_actual_prefix_has_rank_bound;eassumption. Qed.
Example actual_phase_has_no_infinite_execution :forall initial states actions events,
  Fixture.initialized=Returned initial ->~infinite_execution initial states actions events.
Proof. intros;eapply owned_collective_has_no_infinite_actual_execution;eassumption. Qed.
