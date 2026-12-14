(** Actual checked flag conversion retains the facts required at release. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR SequenceAdmission ExecutionOutcome RuntimeStructured.
From Kcert.Spec.machine Require Import LaunchContext MemoryTotality.
From Kcert.Analyses Require Import contextual.ContextualAdmission.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry.
Import ListNotations.
Definition awq_publication_extui := ScalarInstruction 75
 {|scalar_instruction:=Cast ExtendU;scalar_operands:=[Integer W1];
   scalar_result:=Integer W32;scalar_properties:=[]|}[74%nat].
Definition awq_publication_extui_checked := certify_contextual_value_instruction
 Index64 awq_parallel_shape awq_after_local_facts awq_publication_extui.
Example actual_awq_publication_extui_checks :
 match awq_publication_extui_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_publication_extui_certificate :contextual_instruction_admission
 Index64(launch_context_scope awq_parallel_shape)awq_after_local_facts awq_publication_extui.
Proof.
 destruct awq_publication_extui_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_publication_extui_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Theorem actual_awq_publication_extui_next_is_prebarrier :
 contextual_instruction_next _ _ _ _ actual_awq_publication_extui_certificate=awq_prebarrier_facts.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_publication_extui_result_is_fresh :admission_lookup awq_after_local_facts 75=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_publication_stores_retain_prebarrier_facts :
 (match certify_contextual_value_instruction Index64 awq_parallel_shape awq_prebarrier_facts
   (StoreInstruction 60 73[62%nat])with
 |Some checked=>contextual_instruction_next _ _ _ _ checked|None=>[]end)=awq_prebarrier_facts /\
 (match certify_contextual_value_instruction Index64 awq_parallel_shape awq_prebarrier_facts
   (StoreInstruction 61 75[62%nat])with
 |Some checked=>contextual_instruction_next _ _ _ _ checked|None=>[]end)=awq_prebarrier_facts.
Proof. vm_compute;split;reflexivity. Qed.
Theorem actual_awq_publication_extui_establishes_prebarrier_models :forall cfg context base env memory fuel,
 launch_context_scope awq_parallel_shape context ->check_execution_context Index64 context=Returned tt ->
 admission_environment_models Index64 cfg(execution_access_context context)base awq_after_local_facts env ->
 memory_initialized_extension base memory ->
 (N.to_nat(contextual_instruction_budget _ _ _ _ actual_awq_publication_extui_certificate)<=fuel)%nat ->
 exists local final,eval_instruction_in_context Index64 cfg context fuel(eval_region_in_context fuel Index64 cfg context)
 awq_publication_extui env memory=Returned(local,final) /\
 admission_environment_models Index64 cfg(execution_access_context context)base awq_prebarrier_facts local /\
 memory_initialized_extension base final.
Proof.
 intros cfg context base env memory fuel Scope Context Models Memory Budget.
 destruct(contextual_instruction_total _ _ _ _ actual_awq_publication_extui_certificate
 cfg context base env memory fuel Scope Context Models Memory Budget)as(local&final&Execute&Next&Initialized).
 exists local,final;rewrite actual_awq_publication_extui_next_is_prebarrier in Next;auto.
Qed.
