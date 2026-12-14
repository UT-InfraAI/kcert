(** The actual generated local For retains a checked Boolean publication sink. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeStructured ExecutionOutcome StructuredIR SequenceAdmission StaticOperations StaticStructured.
From Kcert.Spec.machine Require Import LaunchContext MemoryTotality ThreadStep.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmissionTree readonly.ReadonlyTerminalLoopSafety readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety admission.ValueSuffixControlAdmission execution.RuntimeResultReadFrames execution.StructuredControlFrame.
From Kcert.Analyses Require Import readonly.ReadonlyRegion.
From Kcert.Analyses Require Import contextual.ContextualValuePrefix.
From Kcert.Test.ir Require Import AWQPostEntry.
Import ListNotations.
Open Scope Z_scope.
Fixpoint split_actual_first_loop region :option(list structured_instruction*structured_instruction*structured_region) :=
 match region with
 |RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following=>
  Some([],ForInstruction lower upper stride induction arguments initial results types body,following)
 |RegionDo instruction following=>match split_actual_first_loop following with
  |Some(prefix,loop,post)=>Some(instruction::prefix,loop,post)|None=>None end
 |_=>None end.
Definition awq_local_parts:=split_actual_first_loop awq_parallel_body.
Definition awq_local_setup_prefix:=match awq_local_parts with Some(prefix,_,_)=>prefix|None=>[]end.
Definition awq_local_instruction:=match awq_local_parts with Some(_,loop,_)=>loop|None=>StoreInstruction 60 73[62%nat]end.
Definition awq_local_sink_region:=match awq_local_parts with Some(_,_,post)=>post|None=>RegionEnd ReturnExit[]end.
Definition awq_local_body:=match awq_local_instruction with ForInstruction _ _ _ _ _ _ _ _ body=>body|_=>RegionEnd YieldExit[]end.
Definition awq_local_types:=[FloatingType Binary32;ScalarType(Integer W1)].
Definition awq_local_setup_checked:=certify_contextual_value_prefix Index64 awq_parallel_shape awq_parallel_initial_facts awq_local_setup_prefix.
Definition awq_before_local_facts:=match awq_local_setup_checked with Some checked=>contextual_prefix_facts _ _ _ _ checked|None=>[]end.
Definition awq_local_terminal_checked:=certify_terminal_value_loop Index64(launch_context_scope awq_parallel_shape)
 (certify_contextual_value_instruction Index64 awq_parallel_shape)awq_before_local_facts 62 5 63 32[33%nat;66%nat][19%nat;64%nat][73%nat;74%nat]awq_local_types awq_local_body.
Example actual_awq_local_setup_checks :match awq_local_setup_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_local_setup_is_readonly_primitive :forallb readonly_primitiveb awq_local_setup_prefix=true /\forallb primitive_instruction awq_local_setup_prefix=true.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_awq_boolean_local_loop_checks :match awq_local_terminal_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_local_setup_certificate :checked_contextual_value_prefix Index64 awq_parallel_shape awq_parallel_initial_facts awq_local_setup_prefix.
Proof.
 destruct awq_local_setup_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_local_setup_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Theorem actual_awq_local_setup_certificate_facts :contextual_prefix_facts _ _ _ _ actual_awq_local_setup_certificate=awq_before_local_facts.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_boolean_local_loop_certificate :checked_terminal_value_loop Index64(launch_context_scope awq_parallel_shape)
 awq_before_local_facts 62 5 63 32[33%nat;66%nat][19%nat;64%nat][73%nat;74%nat]awq_local_types awq_local_body.
Proof.
 destruct awq_local_terminal_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof actual_awq_boolean_local_loop_checks as Passed;rewrite Checked in Passed;discriminate.
Defined.
Definition awq_after_local_facts:=terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ actual_awq_boolean_local_loop_certificate.
Theorem actual_awq_boolean_loop_syntax :awq_local_instruction=
 ForInstruction 62 5 63 32[33%nat;66%nat][19%nat;64%nat][73%nat;74%nat]awq_local_types awq_local_body.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_awq_local_and_sink_decomposition :awq_parallel_body=fold_right RegionDo(RegionDo awq_local_instruction awq_local_sink_region)awq_local_setup_prefix.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_awq_publication_sink_syntax :awq_local_sink_region=
 RegionDo(ScalarInstruction 75{|scalar_instruction:=Cast ExtendU;scalar_operands:=[Integer W1];scalar_result:=Integer W32;scalar_properties:=[]|}[74%nat])
 (RegionDo(StoreInstruction 60 73[62%nat])(RegionDo(StoreInstruction 61 75[62%nat])
 (RegionDo(BarrierInstruction {|barrier_site:=60%N;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|} [])awq_postbarrier_suffix))).
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_boolean_publication_sink cfg context base env
 (Models:admission_environment_models Index64 cfg(execution_access_context context)base awq_before_local_facts env) :=
 readonly_value_suffix Index64 cfg context base awq_local_types[73%nat;74%nat]awq_local_sink_region awq_before_local_facts awq_after_local_facts env
 (terminal_loop_results_binding _ _ _ _ _ _ _ _ _ _ _ _ actual_awq_boolean_local_loop_certificate)Models.
Theorem actual_awq_boolean_loop_enters_publication_sink :forall cfg context base env memory
 (Models:admission_environment_models Index64 cfg(execution_access_context context)base awq_before_local_facts env),
 check_execution_context Index64 context=Returned tt ->exists active,
 step_thread Index64 cfg context(ThreadRunning ReturnExit[](RegionDo awq_local_instruction awq_local_sink_region)env FinishThread)memory=Returned(active,memory) /\
 admitted_readonly_suffix_control Index64(launch_context_scope awq_parallel_shape)cfg context base(actual_awq_boolean_publication_sink cfg context base env Models)active.
Proof.
 intros;rewrite actual_awq_boolean_loop_syntax;unfold actual_awq_boolean_publication_sink,awq_after_local_facts.
 eapply checked_terminal_value_loop_step;exact H.
Qed.
Definition awq_local_retained_ids:=[0%nat;1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;60%nat;61%nat;62%nat].
Example actual_awq_local_sink_retains_source_scratch_and_tid_facts :
 map(admission_lookup awq_after_local_facts)awq_local_retained_ids=map(admission_lookup awq_before_local_facts)awq_local_retained_ids /\
 admission_lookup awq_after_local_facts 73=Some(AdmissionFloating Binary32) /\
 admission_lookup awq_after_local_facts 74=Some(AdmissionScalar(Integer W1)) /\admission_lookup awq_after_local_facts 75=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example actual_awq_local_result_ids_exclude_source_scratch_tid :result_ids_disjointb awq_local_retained_ids(instruction_result_ids awq_local_instruction)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_awq_local_loop_preserves_source_scratch_tid :forall cfg context fuel run env memory local final,
 eval_instruction_in_context Index64 cfg context fuel run awq_local_instruction env memory=Returned(local,final)->
 forall id,In id awq_local_retained_ids ->local id=env id.
Proof.
 intros cfg context fuel run env memory local final Execute id Member;eapply actual_instruction_outside_results;[exact Execute|].
 eapply result_ids_disjointb_sound;[exact actual_awq_local_result_ids_exclude_source_scratch_tid|exact Member].
Qed.
