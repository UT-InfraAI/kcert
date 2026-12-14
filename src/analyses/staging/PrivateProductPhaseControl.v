(** Actual prefix, readonly common loop and finite guarded publications.
    Completion is independently supplied by contextual admission. This
    invariant follows successful source steps and their access phases. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixControlHistory
 execution.IterationFootprints execution.StructuredControlFrame readonly.ReadonlyRegion
 readonly.ReadonlySuffixEffects readonly.ReadonlySuffixSafety mapping.OutputFoldAccess.
From Kcert.Analyses.staging Require Import FinitePublicationControl ReadonlyCommonEntry.
Import ListNotations.

Lemma existing_binding_frame_stable : forall root,
 environment_frame_property(existing_bindings_preserved root).
Proof. intros root before after Frame Known id value Lookup;apply Frame;apply Known;exact Lookup. Qed.
Lemma existing_binding_frame_refl : forall root,existing_bindings_preserved root root.
Proof. intros root id value Lookup;exact Lookup. Qed.
Lemma readonly_suffix_running_not_ready : forall ids following root expected types region environment rest,
 readonly_suffix_continuation ids following root rest->forall local,
 ThreadRunning expected types region environment rest<>ThreadRunning ReturnExit[]following local FinishThread.
Proof. intros ids following root expected types region environment rest Rest;destruct Rest;discriminate. Qed.

Section Phase.
Context(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context).
Context(prefix:list structured_instruction)(initial:runtime_environment).
Context(lower upper stride induction:nat)(arguments input results:list nat)(types:list runtime_type)(body:structured_region).
Context(condition:nat)(slots:list finite_publication_slot).
Let publication:=finite_publication_tail condition slots.
Let common_instruction:=ForInstruction lower upper stride induction arguments input results types body.
Let common_region:=RegionDo common_instruction publication.
Variable member_invariant:runtime_environment->runtime_environment->finite_publication_slot->list finite_publication_slot->thread_control->Prop.
Inductive private_product_phase_control:thread_control->Prop:=
 | PrivateProductPrefix:forall current,
   actual_pure_prefix_history iw context prefix common_region initial current->private_product_phase_control current
 | PrivateProductCommon:forall environment current,
   eval_pure_prefix iw context prefix initial=Returned environment->
   readonly_suffix_control results publication environment current->
   structured_control_frame common_region(existing_bindings_preserved environment)current->
   private_product_phase_control current
 | PrivateProductPublication:forall environment common current,
   eval_pure_prefix iw context prefix initial=Returned environment->existing_bindings_preserved environment common->
   finite_publication_control condition common(member_invariant environment common)slots current->
   private_product_phase_control current.

Hypothesis ContextValid:check_execution_context iw context=Returned tt.
Hypothesis PrefixPure:forallb pure_prefix_instruction prefix=true.
Hypothesis BodyReadonly:readonly_regionb body=true.
Hypothesis Flag:forall environment common,
 eval_pure_prefix iw context prefix initial=Returned environment->existing_bindings_preserved environment common->
 lookup_scalar common condition=Returned(Bits(Integer W1)1%Z).
Hypothesis MemberEntry:forall environment common slot remaining values captured,
 eval_pure_prefix iw context prefix initial=Returned environment->existing_bindings_preserved environment common->
 publication_slots_suffix(slot::remaining)slots->
 lookup_bindings common(publication_operands slot)=Returned values->
 runtime_arguments_check iw(publication_types slot)values=true->
 bind_runtime_values common(publication_arguments slot)values=Returned captured->
 member_invariant environment common slot remaining(finite_publication_body_control condition common slot remaining captured).
Hypothesis MemberStep:forall environment common slot remaining current memory next final,
 eval_pure_prefix iw context prefix initial=Returned environment->existing_bindings_preserved environment common->
 publication_slots_suffix(slot::remaining)slots->
 member_invariant environment common slot remaining current->step_thread iw cfg context current memory=Returned(next,final)->
 member_invariant environment common slot remaining next\/(next=finite_publication_ready condition common remaining/\final=memory).

Lemma private_product_publication_step : forall environment common current memory next final,
 eval_pure_prefix iw context prefix initial=Returned environment->existing_bindings_preserved environment common->
 finite_publication_control condition common(member_invariant environment common)slots current->
 step_thread iw cfg context current memory=Returned(next,final)->
 finite_publication_control condition common(member_invariant environment common)slots next.
Proof.
 intros environment common current memory next final Prefix Frame Control Step.
 eapply finite_publication_control_step;[exact ContextValid|eapply Flag;eassumption| | |exact Control|exact Step].
 - intros;eapply MemberEntry;eassumption.
 - intros;eapply MemberStep;eassumption.
Qed.

Theorem private_product_phase_step : forall current memory next final,
 private_product_phase_control current->step_thread iw cfg context current memory=Returned(next,final)->
 private_product_phase_control next.
Proof.
 intros current memory next final Phase Step.
 destruct Phase as[current History|environment current Prefix Readonly Frame|environment common current Prefix Frame Publication].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _ History)as[[environment Equal]|NotReady].
   + subst current.
     pose proof(actual_pure_prefix_history_boundary _ _ _ _ _ _ History)as Prefix.
     destruct(actual_readonly_common_entry iw cfg context lower upper stride induction arguments input results types body
      publication environment memory next final BodyReadonly Step)as[Same Readonly].
     eapply PrivateProductCommon;[exact Prefix|exact Readonly|].
     eapply structured_control_step_frame;[apply existing_binding_frame_stable|exact ContextValid| |exact Step].
     split;[constructor|];split;[apply existing_binding_frame_refl|exact I].
   + destruct(actual_pure_prefix_history_step _ _ _ _ _ _ _ _ _ _ ContextValid History NotReady Step)as[Same Next].
     apply PrivateProductPrefix;exact Next.
 - pose proof Readonly as Shape;destruct Shape as[common|expected result_types region local rest Read Rest].
   + assert(Known:existing_bindings_preserved environment common)by exact(proj1(proj2 Frame)).
     eapply PrivateProductPublication;[exact Prefix|exact Known|].
     eapply private_product_publication_step;[exact Prefix|exact Known| |exact Step].
     apply FinitePublicationReady;exists[];reflexivity.
   + assert(NotReady:forall common,ThreadRunning expected result_types region local rest<>
      ThreadRunning ReturnExit[]publication common FinishThread)by(eapply readonly_suffix_running_not_ready;exact Rest).
     destruct(readonly_suffix_step_effects results publication environment iw cfg context _ memory next final Readonly NotReady Step)
      as[Next Same].
     eapply PrivateProductCommon;[exact Prefix|exact Next|].
     eapply structured_control_step_frame;[apply existing_binding_frame_stable|exact ContextValid|exact Frame|exact Step].
 - eapply PrivateProductPublication;[exact Prefix|exact Frame|].
   eapply private_product_publication_step;eassumption.
Qed.
Theorem private_product_phase_initial :
 private_product_phase_control(initial_thread_control(fold_right RegionDo common_region prefix)initial).
Proof. apply PrivateProductPrefix;exists[],prefix,initial;cbn;repeat split;auto. Qed.
Theorem private_product_phase_execution : forall current memory next final,
 private_product_phase_control current->thread_execution iw cfg context current memory next final->
 private_product_phase_control next.
Proof. intros current memory next final Phase Execute;revert Phase;induction Execute;intros Phase;[exact Phase|].
 apply IHExecute;eapply private_product_phase_step;eassumption. Qed.

Inductive private_product_access_origin current event:Prop:=
 | PrivateProductRead:event_mode event=ReadAccess->private_product_access_origin current event
 | PrivateProductStorePhase:forall environment common slot remaining,
   eval_pure_prefix iw context prefix initial=Returned environment->existing_bindings_preserved environment common->
   In slot slots->member_invariant environment common slot remaining current->private_product_access_origin current event.
Theorem private_product_phase_access : forall current memory event,
 private_product_phase_control current->thread_access iw cfg context current memory=Returned(Some event)->
 private_product_access_origin current event.
Proof.
 intros current memory event Phase Access.
 destruct Phase as[current History|environment current Prefix Readonly Frame|environment common current Prefix Frame Publication].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _ History)as[[environment Equal]|NotReady].
   + subst current;unfold common_region,common_instruction in Access;discriminate.
   + rewrite(actual_pure_prefix_history_nonboundary_is_silent _ _ _ _ _ _ _ _ History NotReady)in Access;discriminate.
 - destruct Readonly as[common|expected result_types region local rest Read Rest].
   + assert(Known:existing_bindings_preserved environment common)by exact(proj1(proj2 Frame)).
     assert(Ready:finite_publication_control condition common(member_invariant environment common)slots
      (ThreadRunning ReturnExit[]publication common FinishThread)).
     { apply FinitePublicationReady;exists[];reflexivity. }
     destruct(finite_publication_access_origin iw cfg context condition common(member_invariant environment common)slots _ _ _ Ready Access)
      as[slot[remaining[Member Inv]]].
     eapply PrivateProductStorePhase;eassumption.
   + apply PrivateProductRead.
     eapply readonly_control_access_mode with(root:=region)
      (control:=ThreadRunning expected result_types region local FinishThread);[exact Read| |exact Access].
     split;[constructor|];split;exact I.
 - destruct(finite_publication_access_origin iw cfg context condition common(member_invariant environment common)slots _ _ _ Publication Access)
    as[slot[remaining[Member Inv]]].
   eapply PrivateProductStorePhase;eassumption.
Qed.
End Phase.
