(** * Physical lane provenance through checked primitive setup.
    Only the actual thread-id query can introduce the tracked lane binding.
    Every other checked setup instruction preserves it, including absence. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.Arith NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR StaticStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredBindingFrame execution.StructuredControlFrame execution.RuntimeResultReadFrames correspondence.OwnedOriginalEntryAgreement admission.PrimitivePrefixAdmissionControl readonly.ReadonlyRegion mapping.RectangularPrefixBindings.
Import ListNotations.
Definition exact_thread_id_queryb tracked instruction :=
 match instruction with
 | GpuIdentityInstruction result {|identity_kind:=GpuThreadId;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|} [] => Nat.eqb result tracked
 | _ => false end.
Definition physical_tid_writerb tracked instruction :=
 if existsb (Nat.eqb tracked) (instruction_result_ids instruction)
 then exact_thread_id_queryb tracked instruction else true.
Definition physical_tid_prefixb tracked instructions := forallb (physical_tid_writerb tracked) instructions.
Lemma physical_tid_writerb_sound :forall tracked instruction,
 physical_tid_writerb tracked instruction=true ->
 instruction=generated_identity_instruction GpuThreadId tracked \/ ~In tracked(instruction_result_ids instruction).
Proof.
 intros tracked instruction Checked;unfold physical_tid_writerb in Checked.
 destruct(existsb(Nat.eqb tracked)(instruction_result_ids instruction))eqn:Found.
 - left;destruct instruction;cbn[exact_thread_id_queryb]in Checked;try discriminate.
   destruct operation as[kind axis result_type declared properties];destruct kind;try discriminate;destruct axis;try discriminate;destruct result_type;try discriminate;destruct declared;try discriminate;destruct properties;try discriminate;destruct operands;try discriminate.
   apply Nat.eqb_eq in Checked;subst;reflexivity.
 - right;intro Member;assert(existsb(Nat.eqb tracked)(instruction_result_ids instruction)=true).
   { apply existsb_exists;exists tracked;split;[exact Member|apply Nat.eqb_refl]. }congruence.
Qed.
Definition physical_tid_pending (tracked:nat) physical (env:runtime_environment) :=
 env tracked=None \/ env tracked=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical))))).
Theorem actual_setup_instruction_preserves_physical_tid :forall iw cfg limits physical tracked instruction env memory fuel run local final,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 physical_tid_writerb tracked instruction=true ->physical_tid_pending tracked physical env ->
 eval_instruction_in_context iw cfg(PhysicalContext limits physical)fuel run instruction env memory=Returned(local,final) ->
 physical_tid_pending tracked physical local.
Proof.
 intros iw cfg limits physical tracked instruction env memory fuel run local final Context Y Z Checked Pending Execute.
 destruct(physical_tid_writerb_sound _ _ Checked)as[Same|Excluded].
 - subst instruction;right;exact(proj1(actual_generated_thread_identity_binding _ _ _ _ _ _ _ _ _ _ _ Context Y Z Execute)).
 - unfold physical_tid_pending in *;rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Execute _ Excluded);exact Pending.
Qed.
Inductive readonly_primitive_identity_control iw scope cfg (limits:launch_limits) physical base final_facts following tracked (P:runtime_environment->Prop):thread_control->Prop :=
| ReadonlyPrimitiveIdentityControl:forall facts instructions env,
 contextual_readonly_primitive_prefix iw scope facts instructions final_facts ->
 physical_tid_prefixb tracked instructions=true ->
 admission_environment_models iw cfg(physical_access_context physical)base facts env ->
 P env ->physical_tid_pending tracked physical env ->
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P
 (ThreadRunning ReturnExit[](fold_right RegionDo following instructions)env FinishThread).
Theorem checked_primitive_identity_initial :forall iw scope cfg limits physical base facts instructions
 (checked:checked_readonly_primitive_prefix iw scope facts instructions)env following tracked P,
 physical_tid_prefixb tracked instructions=true ->
 admission_environment_models iw cfg(physical_access_context physical)base facts env ->P env ->physical_tid_pending tracked physical env ->
 readonly_primitive_identity_control iw scope cfg limits physical base(readonly_primitive_final_facts _ _ _ _ checked)following tracked P
 (ThreadRunning ReturnExit[](fold_right RegionDo following instructions)env FinishThread).
Proof. intros;econstructor;[exact(readonly_primitive_prefix_tree _ _ _ _ checked)|exact H|exact H0|exact H1|exact H2]. Qed.
Theorem readonly_primitive_identity_progress :forall iw scope cfg limits physical base final_facts following tracked P control memory,
 scope(PhysicalContext limits physical) ->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 environment_frame_property P ->memory_initialized_extension base memory ->
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread) ->
 exists active,step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,memory) /\
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P active.
Proof.
 intros iw scope cfg limits physical base final_facts following tracked P control memory Scope Context Y Z Frame Initialized Cap NotReady.
 destruct Cap as[facts instructions env Tree Checked Models Property Pending];destruct Tree.
 - exfalso;apply(NotReady env);reflexivity.
 - cbn[physical_tid_prefixb forallb]in Checked;apply Bool.andb_true_iff in Checked as[Writer Rest].
   destruct(contextual_instruction_total _ _ _ _ checked cfg(PhysicalContext limits physical)base env memory
   (N.to_nat(contextual_instruction_budget _ _ _ _ checked))Scope Context Models Initialized(Nat.le_refl _))
   as[local[written[Execute[NextMemory Memory]]]].
   assert(Equal:written=memory)by(eapply readonly_primitive_memory;[exact e0|exact Execute]);subst written.
   exists(ThreadRunning ReturnExit[](fold_right RegionDo following instructions)local FinishThread);split.
   + cbn[fold_right];rewrite(step_thread_primitive_correspondence iw cfg(PhysicalContext limits physical)ReturnExit[] instruction
    (fold_right RegionDo following instructions)env FinishThread memory
    (N.to_nat(contextual_instruction_budget _ _ _ _ checked))
    (eval_region_in_context(N.to_nat(contextual_instruction_budget _ _ _ _ checked))iw cfg(PhysicalContext limits physical))e Context),Execute;reflexivity.
   + econstructor;[exact Tree|exact Rest|exact NextMemory| |].
     * eapply Frame;[eapply structured_instruction_preserves_existing;exact Execute|exact Property].
     * eapply actual_setup_instruction_preserves_physical_tid;eassumption.
Qed.
Theorem readonly_primitive_identity_progress_preserves :forall iw scope cfg limits physical base final_facts following tracked P control memory active final,
 scope(PhysicalContext limits physical) ->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 environment_frame_property P ->memory_initialized_extension base memory ->
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread) ->
 step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) ->final=memory /\
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P active.
Proof.
 intros iw scope cfg limits physical base final_facts following tracked P control memory active final Scope Context Y Z Frame Initialized Cap NotReady Step.
 destruct(readonly_primitive_identity_progress _ _ _ _ _ _ _ _ _ _ _ _ Scope Context Y Z Frame Initialized Cap NotReady)as[next[Actual Next]].
 rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem readonly_primitive_identity_boundary :forall iw scope cfg limits physical base final_facts following tracked P env fact,
 admission_lookup final_facts tracked=Some fact ->
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P
 (ThreadRunning ReturnExit[]following env FinishThread) ->
 admission_environment_models iw cfg(physical_access_context physical)base final_facts env /\P env /\
 env tracked=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical))))).
Proof.
 intros iw scope cfg limits physical base final_facts following tracked P env fact Known Cap;inversion Cap;subst.
 destruct instructions as[|instruction instructions].
 - inversion H1;subst;split;[exact H3|];split;[exact H4|].
   destruct H5 as[Absent|Actual];[|exact Actual].
   pose proof(H3 tracked)as Bound;rewrite Known in Bound;destruct Bound as[binding[Present Modeled]];congruence.
 - exfalso;apply(nonempty_region_prefix_not_self following instruction instructions);congruence.
Qed.
Theorem readonly_primitive_identity_base_control :forall iw scope cfg limits physical base final_facts following tracked P control,
 readonly_primitive_identity_control iw scope cfg limits physical base final_facts following tracked P control ->
 readonly_primitive_prefix_control iw scope cfg(PhysicalContext limits physical)base final_facts following control.
Proof. intros;destruct H;econstructor;eassumption. Qed.
