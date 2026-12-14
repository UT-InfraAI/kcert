(** Source admission derives a whole launch cut through nested reductions. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress OperationalConfluence.
From Kcert.Analyses Require Import collective.SingleBarrierControl collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedFusionPublicationRegression InferredReadWriteFramesRegression CoarsenedPhaseProgramRegression.
From Kcert.Test.ir Require Import InferredPrefixCursorRegression PendingReleaseFrameRegression.
From Kcert.Analyses Require Import admission.BarrierCutAdmission.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module U:=ScopedFusionPublicationRegression.
Module P:=CoarsenedPhaseProgramRegression.
Definition cut_program:=RegionDo U.fused_phase(RegionDo(BarrierInstruction P.planned_barrier[])R.release_following).
Definition cut_environment(block:bool):runtime_environment:=fun id=>
 if block&&Nat.eqb id 1 then Some(MemrefBinding(F.fusion_view 3 WorkgroupSpace))else C.cursor_origin id.
Definition cut_memory:byte_memory:=fun id=>if Nat.eqb id 3 then Some(F.fusion_allocation(WorkgroupDomain 1)1)else I.io_owned_memory id.
Definition cut_control block:=ThreadRunning ReturnExit[]cut_program(cut_environment block)FinishThread.
Definition cut_initial:barrier_state:={|collective_settings:=R.release_settings;collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(R.release_context 0)0(cut_control false);nonwaiting_thread(R.release_context 1)0(cut_control true)];
 collective_memory:=cut_memory;collective_publications:=[]|}.
Lemma nested_phase_has_one_unconditional_next_barrier:forall block,
 single_barrier_before P.planned_barrier R.release_following(cut_control block).
Proof.
 intro block;constructor;constructor;[vm_compute;reflexivity|constructor].
Qed.
Example source_admission_supplies_the_complete_two_block_cut:
 forall(certificate:operational_source_certificate cut_initial),exists staged memory schedule events,
 Forall2(admitted_barrier_cut_pair cut_initial R.release_settings P.planned_barrier R.release_following)(collective_threads cut_initial)staged/\
 run_trace schedule cut_initial=Returned(with_collective cut_initial staged memory[],events)/\
 reachable_collective cut_initial(with_collective cut_initial staged memory[]).
Proof.
 intro certificate;eapply(admitted_complete_pool_barrier_cut cut_initial certificate cut_initial P.planned_barrier R.release_following);[constructor|].
 constructor.
 - exists(R.release_context 0),0%N,(cut_control false);split;[reflexivity|];split;[exact(proj1 R.both_block_contexts_are_valid)|apply nested_phase_has_one_unconditional_next_barrier].
 - constructor;[|constructor].
   exists(R.release_context 1),0%N,(cut_control true);split;[reflexivity|];split;[exact(proj2 R.both_block_contexts_are_valid)|apply nested_phase_has_one_unconditional_next_barrier].
Qed.
Definition actual_cut_schedule:=repeat(AdvanceThread 0)67++repeat(AdvanceThread 1)67.
Definition actual_cut_run:=run_trace actual_cut_schedule cut_initial.
Definition actual_cut_final:=match actual_cut_run with Returned(state,_)=>state|_=>cut_initial end.
Definition actual_cut_events:=match actual_cut_run with Returned(_,events)=>events|_=>[]end.
Definition at_publication_cutb thread:=match collective_wait thread,thread_state(collective_thread thread)with
 |None,ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)environment FinishThread=>true
 |_,_=>false end.
Example actual_nested_two_block_execution_reaches_both_cuts:
 actual_cut_run=Returned(actual_cut_final,actual_cut_events)/\
 forallb at_publication_cutb(collective_threads actual_cut_final)=true/\
 length(collective_threads actual_cut_final)=2%nat/\collective_publications actual_cut_final=[].
Proof.
 assert(Completed:match actual_cut_run with Returned _=>true|_=>false end=true)by(vm_compute;reflexivity).
 split.
 - unfold actual_cut_final,actual_cut_events;destruct actual_cut_run as[[state events]|reason| |reason|reason];try discriminate;reflexivity.
 - split;[vm_compute;reflexivity|];split;vm_compute;reflexivity.
Qed.
Example actual_cut_retains_both_pairs_of_publication_values:
 eval_memref_load Index64 F.fusion_config{|context_block:=0;context_thread:=0|}(collective_memory actual_cut_final)(F.fusion_view 1 WorkgroupSpace)[Bits Index 0]=Returned(Bits(Integer W32)28)/\
 eval_memref_load Index64 F.fusion_config{|context_block:=0;context_thread:=0|}(collective_memory actual_cut_final)(F.fusion_view 1 WorkgroupSpace)[Bits Index 1]=Returned(Bits(Integer W32)31)/\
 eval_memref_load Index64 F.fusion_config{|context_block:=1;context_thread:=0|}(collective_memory actual_cut_final)(F.fusion_view 3 WorkgroupSpace)[Bits Index 0]=Returned(Bits(Integer W32)28)/\
 eval_memref_load Index64 F.fusion_config{|context_block:=1;context_thread:=0|}(collective_memory actual_cut_final)(F.fusion_view 3 WorkgroupSpace)[Bits Index 1]=Returned(Bits(Integer W32)31).
Proof. vm_compute;auto. Qed.
Example a_nested_collective_barrier_is_outside_the_prefix_rule:
 FixedViews.fixed_views_instruction(ForInstruction 2 3 4 10[][][][](RegionDo(BarrierInstruction P.planned_barrier[])(RegionEnd YieldExit[])))=false.
Proof. vm_compute;reflexivity. Qed.
