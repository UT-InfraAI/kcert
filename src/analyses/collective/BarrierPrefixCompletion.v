(** An actual prefix to a collective barrier supplies a closed structured evaluation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence FixedViews.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext collective.FragmentInternalProgress execution.StructuredControlFrame.
From Kcert.Analyses Require Import execution.RootControlProperty execution.StructuredExecutionCompletion.
Import ListNotations.

Definition void_root_property expected(types:list runtime_type)body:Prop:=
 expected=ReturnExit /\ types=[] /\ fragment_void_rootb ReturnExit body=true.
Lemma void_root_property_closed:root_property_tail_closed void_root_property.
Proof. intros expected types instruction following[Exit[Types Void]];split;[exact Exit|];split;[exact Types|exact Void]. Qed.
Lemma void_root_boundary:forall control,
 root_control_property void_root_property control->control<>ThreadFinished->fragment_internalb control=false->
 exists env,control=ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread.
Proof.
 intros[expected types body env rest|]Root Unfinished Boundary;[|contradiction].
 destruct rest;destruct body as[kind ids|instruction following];cbn[fragment_internalb]in Boundary;try discriminate.
 destruct Root as[Exit[Types Void]];subst expected types.
 destruct ids;[|discriminate];destruct kind;[discriminate|exists env;reflexivity].
Qed.
Lemma fixed_views_region_part:forall child root,
 structured_region_part child root->fixed_views_region root=true->fixed_views_region child=true.
Proof.
 intros child root Part;induction Part;intros Fixed;[exact Fixed|..];apply Bool.andb_true_iff in Fixed as[Head Tail].
 - auto.
 - apply IHPart;exact Head.
 - apply IHPart;apply Bool.andb_true_iff in Head as[Yes No];exact Yes.
 - apply IHPart;apply Bool.andb_true_iff in Head as[Yes No];exact No.
Qed.
Definition barrier_prefix_frame operation following:thread_fragment_context:={|
 fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=RegionDo(BarrierInstruction operation[])following;fragment_outer_continuation:=FinishThread|}.
Lemma fixed_fragment_at_barrier_boundary:forall root operation following control env,
 fixed_views_region root=true->structured_control_frame root(fun _=>True)control->
 fragment_control(barrier_prefix_frame operation following)control=
  ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread->
 fragment_internalb control=false.
Proof.
 intros root operation following[expected types body local rest|]env Fixed Frame Equal;[|discriminate].
 destruct Frame as[Part _];pose proof(fixed_views_region_part _ _ Part Fixed)as Local.
 destruct rest;destruct body as[kind ids|instruction tail];cbn[fragment_control fragment_replace_end]in Equal;try discriminate;try reflexivity.
 all:destruct instruction;try discriminate;cbn[fixed_views_region fixed_views_instruction]in Local;discriminate.
Qed.
Lemma barrier_cut_no_ordinary_step:forall iw cfg context operation following env memory active final,
 step_thread iw cfg context(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread)memory<>
 Returned(active,final).
Proof.
 intros;unfold step_thread,eval_instruction_in_context.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];discriminate.
Qed.
Theorem run_barrier_prefix_reflect:forall count iw cfg context root operation following control memory env final,
 check_execution_context iw context=Returned tt->fixed_views_region root=true->
 structured_control_frame root(fun _=>True)control->root_control_property void_root_property control->control<>ThreadFinished->
 run_thread_steps count iw cfg context(fragment_control(barrier_prefix_frame operation following)control)memory=
  Returned(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread,final)->
 run_thread_steps count iw cfg context control memory=
  Returned(ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread,final).
Proof.
 induction count as[|count IH];intros iw cfg context root operation following control memory env final Context Fixed Frame Root Unfinished Run.
 - cbn[run_thread_steps]in Run|-*;injection Run as Shape Memory;subst final.
   pose proof(fixed_fragment_at_barrier_boundary _ _ _ _ _ Fixed Frame Shape)as Boundary.
   destruct(void_root_boundary _ Root Unfinished Boundary)as[local Equal];subst control.
   cbn[fragment_control barrier_prefix_frame]in Shape;injection Shape as Env;subst local;reflexivity.
 - destruct(fragment_internalb control)eqn:Internal.
   + cbn[run_thread_steps]in Run|-*;rewrite(fragment_step _ _ _ _ _ _ Internal)in Run.
     destruct(step_thread iw cfg context control memory)as[[active written]|reason| |reason|reason]eqn:Step;
      cbn[bind_execution]in Run|-*;try discriminate.
     eapply IH with(root:=root)(operation:=operation)(following:=following);[exact Context|exact Fixed| | | |exact Run].
     * eapply structured_control_step_frame;[intros before after Existing _;exact I|exact Context|exact Frame|exact Step].
     * eapply root_control_property_step;[exact void_root_property_closed|exact Root|exact Step].
     * eapply fragment_internal_step_unfinished;[exact Internal|exact Step].
   + destruct(void_root_boundary _ Root Unfinished Internal)as[local Equal];subst control.
     change(run_thread_steps(S count)iw cfg context
      (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)memory=
      Returned(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)env FinishThread,final))in Run.
     cbn[run_thread_steps]in Run.
     destruct(step_thread iw cfg context(ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)memory)
      as[[active written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
     exfalso;eapply barrier_cut_no_ordinary_step;exact Step.
Qed.

Theorem actual_barrier_prefix_hierarchical:forall iw cfg context instructions operation following env memory local final,
 check_execution_context iw context=Returned tt->
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])instructions)=true->
 thread_execution iw cfg context
  (ThreadRunning ReturnExit[](fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread)memory
  (ThreadRunning ReturnExit[](RegionDo(BarrierInstruction operation[])following)local FinishThread)final->
 exists fuel,eval_region_in_context fuel iw cfg context ReturnExit[]
  (fold_right RegionDo(RegionEnd ReturnExit[])instructions)env memory=Returned([],final).
Proof.
 intros iw cfg context instructions operation following env memory local final Context Fixed Run.
 apply thread_execution_finite_steps in Run as[count Steps].
 assert(Embedded:fragment_control(barrier_prefix_frame operation following)
  (initial_thread_control(fold_right RegionDo(RegionEnd ReturnExit[])instructions)env)=
  ThreadRunning ReturnExit[](fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions)env FinishThread).
 { unfold initial_thread_control;cbn[fragment_control barrier_prefix_frame];rewrite fragment_replace_end_prefix;reflexivity. }
 rewrite<-Embedded in Steps.
 pose proof(run_barrier_prefix_reflect count iw cfg context(fold_right RegionDo(RegionEnd ReturnExit[])instructions)
  operation following(initial_thread_control(fold_right RegionDo(RegionEnd ReturnExit[])instructions)env)memory local final Context Fixed
  ltac:(split;[constructor|split;exact I])
  ltac:(split;[reflexivity|split;[reflexivity|apply fragment_void_root_prefix]])ltac:(discriminate)Steps)as Reflected.
 eapply completed_thread_hierarchical_region.
 eapply thread_execution_trans;[eapply run_thread_steps_execution;exact Reflected|].
 apply thread_execution_once;unfold step_thread;rewrite Context;reflexivity.
Qed.
