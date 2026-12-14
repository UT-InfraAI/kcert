(** Static factory, exact generated syntax, boundary guards and refusal cases. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import admission.ConditionalAdmission contextual.ContextualValueAdmissionTree prefix.PrefixExecution.
From Kcert.Analyses Require Import publication.PublishedAdmissionUpgrade.
From Kcert.Analyses Require Import correspondence.OwnedPostDispatch.
From Kcert.Analyses Require Import boolean.BooleanGuardProvenance.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry.
From Kcert.Test.ir Require Import AWQGuardProvenance.
Import ListNotations.
Open Scope Z_scope.
Definition awq_generic_owned_postrelease_checked:=certify_owned_void_postrelease Index64 awq_parallel_shape awq_prebarrier_facts 60 61 32 awq_postbarrier_suffix.
Example generic_factory_checks_actual_awq :match awq_generic_owned_postrelease_checked with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_generic_owned_postrelease_certificate :checked_void_postrelease Index64 awq_parallel_shape awq_postbarrier_facts awq_postbarrier_suffix.
Proof.
 destruct awq_generic_owned_postrelease_checked as[checked|]eqn:Checked;[exact checked|].
 pose proof generic_factory_checks_actual_awq as Passed;rewrite Checked in Passed;discriminate.
Defined.
Example generic_factory_binds_actual_post_parts :
 postrelease_prefix _ _ _ _ actual_awq_generic_owned_postrelease_certificate=awq_postguard_prefix /\
 postrelease_condition _ _ _ _ actual_awq_generic_owned_postrelease_certificate=awq_outer_condition /\
 postrelease_yes _ _ _ _ actual_awq_generic_owned_postrelease_certificate=awq_leader_branch /\
 postrelease_no _ _ _ _ actual_awq_generic_owned_postrelease_certificate=awq_nonleader_branch /\
 postrelease_following _ _ _ _ actual_awq_generic_owned_postrelease_certificate=awq_outer_following.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example generic_factory_refuses_unpublished_awq_scratch :
 match certify_void_postrelease Index64 awq_parallel_shape awq_prebarrier_facts awq_postbarrier_suffix with None=>true|Some _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example generic_factory_refuses_absent_owned_attribution :
 match certify_owned_void_postrelease Index64 awq_parallel_shape awq_prebarrier_facts 96 97 32 awq_postbarrier_suffix with None=>true|Some _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example shared_readonly_if_law_is_unchanged :readonly_typed_ifb[]awq_leader_branch awq_nonleader_branch=false.
Proof. vm_compute;reflexivity. Qed.
Example full_original_bounds_are_retained :admission_lookup awq_before_local_facts 5=Some(AdmissionIndex 0 257) /\
 admission_lookup awq_before_local_facts 6=Some(AdmissionIndex 0 2).
Proof. vm_compute;split;reflexivity. Qed.
Example generated_local_carries_are_f32_and_i1 :awq_local_types=[FloatingType Binary32;ScalarType(Integer W1)].
Proof. reflexivity. Qed.
Example publication_unsigned_extension_is_fresh :admission_lookup awq_after_local_facts 75=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_postguard_prefix_length :length awq_postguard_prefix=5%nat.
Proof. vm_compute;reflexivity. Qed.
Definition post_guard_cfg:byte_memory_config:=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition post_guard_owner:access_context:={|context_block:=0%N;context_thread:=0%N|}.
Definition post_guard_empty_memory:byte_memory:=fun _=>None.
Definition post_guard_environment lane vectors column:runtime_environment:=fun id=>
 if Nat.eqb id 62 then Some(ScalarBinding(Bits Index lane))else
 if Nat.eqb id 7 then Some(ScalarBinding(Bits Index 0))else
 if Nat.eqb id 20 then Some(ScalarBinding(Bits Index 0))else
 if Nat.eqb id 6 then Some(ScalarBinding(Bits Index vectors))else
 if Nat.eqb id 23 then Some(ScalarBinding(Bits Index column))else
 if Nat.eqb id 13 then Some(ScalarBinding(Bits Index 16))else None.
Definition actual_post_guard_execute fuel lane vectors column:=
 bind_execution(eval_instruction_prefix fuel Index64 post_guard_cfg(LogicalContext post_guard_owner)awq_postguard_prefix(post_guard_environment lane vectors column)post_guard_empty_memory)
 (fun '(_, (env,_))=>lookup_scalar env awq_outer_condition).
Example actual_active_leader_guard :actual_post_guard_execute 5 0 1 0=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example actual_last_output_column_guard :actual_post_guard_execute 5 0 1 15=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example actual_column_outside_output_guard :actual_post_guard_execute 5 0 1 16=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_empty_vector_domain_guard :actual_post_guard_execute 5 0 0 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_first_idle_lane_guard :actual_post_guard_execute 5 1 1 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_last_idle_lane_guard :actual_post_guard_execute 5 31 1 0=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example actual_guard_exhaustion_refused :actual_post_guard_execute 4 0 1 0=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example actual_poison_guard_cannot_be_true :eval_scalar Index64 boolean_guard_and_operation[Poison(Integer W1);Bits(Integer W1)1]=Returned(Poison(Integer W1)).
Proof. vm_compute;reflexivity. Qed.
Example actual_noncanonical_boolean_refused :match eval_scalar Index64 boolean_guard_and_operation[Bits(Integer W1)2;Bits(Integer W1)1]with Unsupported _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example no_void_dispatch_is_refused :match certify_void_postrelease Index64 awq_parallel_shape[](RegionEnd ReturnExit[])with None=>true|Some _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_branch_condition_is_refused :match certify_void_postrelease Index64 awq_parallel_shape[]
 (RegionDo(IfInstruction 90[][](RegionEnd YieldExit[])(RegionEnd YieldExit[]))(RegionEnd ReturnExit[]))with None=>true|Some _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
