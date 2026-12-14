(** Scheduling leaves barrier arrivals and releases in the same dynamic scope. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace OperationalCommutation.
From Kcert.Analyses Require Import base.EnvironmentAgreement prefix.PurePrefix readonly.ReadonlyScheduling scheduling.ScheduledControl scheduling.ScheduledThread scheduling.ScheduledPool scheduling.ScheduledSourceProgress collective.OrdinaryCollectiveReplay.
Import ListNotations.
Lemma scheduled_ready_ordinary:forall first second,scheduled_ready first second->ordinary_control_headb first=ordinary_control_headb second.
Proof.
 intros first second Ready;inversion Ready as[|e ts body changed env other rest later Regions Agree Rest];subst;[reflexivity|].
 inversion Regions as[|a b tail next Instructions Following|a b tail next Crossing Following];subst;try reflexivity.
 - inversion Instructions;subst;reflexivity.
 - apply andb_true_iff in Crossing as[Pure Independent].
   rewrite(scheduled_pure_ordinary _ _ _ _ _ _ Pure).
   symmetry;apply scheduled_readonly_ordinary;unfold readonly_independence_check in Independent.
   destruct(readonly_signature a)as[[id operands]|];[|discriminate].
   destruct(readonly_signature b)as[[other_id args]|]eqn:Signature;[exists other_id,args;reflexivity|discriminate].
Qed.
Lemma scheduled_ready_barrier:forall expected types operation operands following env rest target,
 scheduled_ready(ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env rest)target->
 exists next other later,target=ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)next)other later/\
 scheduled_regions following next/\environments_agree env other/\scheduled_continuations rest later.
Proof.
 intros expected types operation operands following env rest target Ready.
 inversion Ready as[|e ts body changed base other k later Regions Agree Rest];subst.
 inversion Regions as[|a b tail next Instructions Following|a b tail next Crossing Following];subst.
 - inversion Instructions;subst;exists next,other,later;repeat split;assumption||reflexivity.
 - apply andb_true_iff in Crossing as[Pure _];discriminate.
Qed.
Theorem scheduled_barrier_thread_advance:forall settings capabilities first second memory after final,
 scheduled_thread settings first second->scheduled_ready(thread_state(collective_thread first))(thread_state(collective_thread second))->collective_wait first=None->ordinary_control_headb(thread_state(collective_thread first))=false->
 step_collective_thread settings capabilities first memory=Returned(after,final)->
 exists changed,step_collective_thread settings capabilities second memory=Returned(changed,final)/\scheduled_thread settings after changed.
Proof.
 intros settings capabilities[[context control]generation wait]second memory after final Related Ready Wait Head Step.
 cbn[collective_wait]in Wait;subst wait.
 pose proof(scheduled_context _ _ _ Related)as Context;pose proof(scheduled_generation _ _ _ Related)as Generation.
 pose proof(scheduled_active _ _ _ Related)as Active.
 pose proof(proj1(scheduled_thread_nonwaiting _ _ _ Related)eq_refl)as SecondWait.
 pose proof(scheduled_collective_bound _ _ _ _ _ _ Step)as Bound;cbn[collective_thread thread_context]in Context,Bound.
 destruct control as[expected types[kind ids|instruction following]env rest|];try discriminate;destruct instruction;try discriminate.
 destruct(scheduled_ready_barrier _ _ _ _ _ _ _ _ Ready)as[next[other[later[Target[Following[Agree Rest]]]]]].
 unfold step_collective_thread in Step|-*;cbn[collective_thread thread_context collective_wait thread_state]in Step.
 rewrite <-Context,Bound,SecondWait,Target;cbn[bind_execution];rewrite Bound in Step;cbn[bind_execution]in Step.
 destruct(_&&_)eqn:Check;[|discriminate];destruct operands;[|discriminate];inversion Step;subst after final.
 eexists;split;[reflexivity|constructor;cbn].
 - exact Context.
 - exact Generation.
 - exact Active.
 - split.
   + rewrite <-(scheduled_continuations_indices _ _ Rest),<-Generation;reflexivity.
   + constructor;constructor;assumption.
Qed.
Lemma scheduled_forallb:forall settings first second(f g:barrier_thread->bool),scheduled_pool settings first second->
 (forall a b,scheduled_thread settings a b->f a=g b)->forallb f first=forallb g second.
Proof. intros settings first second f g Pool Equal;induction Pool;cbn;[reflexivity|rewrite(Equal _ _ H),IHPool;reflexivity]. Qed.
Lemma scheduled_release_pool:forall settings block first second,scheduled_pool settings first second->
 scheduled_pool settings(map(release_thread block)first)(map(release_thread block)second).
Proof. intros settings block first second Pool;induction Pool;cbn;constructor;[apply scheduled_release_thread;exact H|exact IHPool]. Qed.
