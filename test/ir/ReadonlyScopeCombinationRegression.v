(** Checked scope combination, source-derived freshness, and exact typed outputs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import vector.VectorScalarRenaming memory.RenamedReadonlyChains memory.RenamedReadonlyScopeBody readonly.ReadonlyScopeChecks readonly.ReadonlyScopeSource readonly.ReadonlyScopeSourceCombination execution.ScopedPairedRegion readonly.ReadonlyScopeLoop rewrite.BodyCorrespondence readonly.ReadonlyScopePlan readonly.ReadonlyScopePlanExecution.
Import ListNotations.
Definition scope_config:byte_memory_config:=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1%Z;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition scope_memory:byte_memory:=fun _=>None.
Definition scope_context:=LogicalContext{|context_block:=0%N;context_thread:=0%N|}.
Definition scope_add:scalar_operation:=
 {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition scope_parent:runtime_environment:=fun id=>
 if Nat.eqb id 10 then Some(ScalarBinding(Bits(Integer W1)1%Z))else
 if Nat.eqb id 11 then Some(ScalarBinding(Bits(Integer W32)4%Z))else
 if Nat.eqb id 13 then Some(ScalarBinding(Bits(Integer W32)9%Z))else None.
Definition scope_body:=[ScalarInstruction 2 scope_add[1;1]%nat].
Definition scope_left:=vector_lane_rename 10 40 0[1;2]%nat.
Definition scope_right:=vector_lane_rename 10 40 1[1;2]%nat.
Definition scope_accepted source:=match certify_renamed_readonly_chain 10 scope_left scope_right source with
 |Some _=>true|None=>false end.
Example independent_readonly_chain_accepted:scope_accepted scope_body=true.
Proof. vm_compute;reflexivity. Qed.
Example store_chain_refused:scope_accepted[StoreInstruction 3 1[4]%nat]=false.
Proof. vm_compute;reflexivity. Qed.
Example out_of_bound_result_refused:scope_accepted[ScalarInstruction 10 scope_add[1;1]%nat]=false.
Proof. vm_compute;reflexivity. Qed.
Example colliding_lane_names_refused:
 match certify_renamed_readonly_chain 10 scope_left scope_left scope_body with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_control_requires_separate_rule:
 scope_accepted[IfInstruction 0[][](RegionEnd YieldExit[])(RegionEnd YieldExit[])]=false.
Proof. vm_compute;reflexivity. Qed.
Definition scope_source operand:=captured_readonly_chain 10[1]%nat[ScalarType(Integer W32)][operand]scope_body[2]%nat.
Example source_capture_and_arithmetic_complete:
 eval_region_in_context 8 Index64 scope_config scope_context YieldExit[ScalarType(Integer W32)]
 (scope_source 11)scope_parent scope_memory=Returned([ScalarBinding(Bits(Integer W32)8%Z)],scope_memory).
Proof. vm_compute;reflexivity. Qed.
Example actual_freshness_collision_refused:
 match eval_region_in_context 8 Index64 scope_config scope_context YieldExit[ScalarType(Integer W32)]
 (scope_source 11)(fun id=>if Nat.eqb id 2 then Some(ScalarBinding(Bits(Integer W32)3%Z))else scope_parent id)scope_memory with
 |Returned _=>true|_=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example shared_source_law_constructs_common_scope:exists first_mapped second_mapped,
 eval_region_in_context(2+length(interleave_primitive_chains first_mapped second_mapped))Index64 scope_config scope_context
 YieldExit[ScalarType(Integer W32);ScalarType(Integer W32)]
 (renamed_common_scope 10 scope_left scope_right[1]%nat[1]%nat[ScalarType(Integer W32)][ScalarType(Integer W32)]
 [11]%nat[13]%nat first_mapped second_mapped[2]%nat[2]%nat)scope_parent scope_memory=
 Returned([ScalarBinding(Bits(Integer W32)8%Z);ScalarBinding(Bits(Integer W32)18%Z)],scope_memory).
Proof.
 destruct(certify_renamed_readonly_chain 10 scope_left scope_right scope_body)as[[left Left]|]eqn:First;
 [|vm_compute in First;discriminate].
 destruct(certify_renamed_readonly_chain 10 scope_right scope_left scope_body)as[[right Right]|]eqn:Second;
 [|vm_compute in Second;discriminate].
 exists left,right.
 eapply(proj2(proj2(renamed_common_scope_from_completed_sources 10 40 10[1]%nat[1]%nat
 [ScalarType(Integer W32)][ScalarType(Integer W32)][11]%nat[13]%nat scope_body scope_body left right 8 8 Index64
 scope_config scope_context scope_parent scope_memory[2]%nat[2]%nat[ScalarType(Integer W32)][ScalarType(Integer W32)]
 [ScalarBinding(Bits(Integer W32)8%Z)][ScalarBinding(Bits(Integer W32)18%Z)]scope_memory scope_memory
 _ _ _ _ _ _ _ _ Left Right _ _))).
 Unshelve.
 - reflexivity.
 - reflexivity.
 - lia.
 - intros id Bound;unfold scope_parent;repeat match goal with|-context[Nat.eqb ?x ?y]=>let Equal:=fresh "Equal" in destruct(Nat.eqb x y)eqn:Equal;
 [apply Nat.eqb_eq in Equal;lia|]end;reflexivity.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
Definition scope_nan_parent:runtime_environment:=fun id=>if Nat.eqb id 11 then Some(FloatingBinding(FloatBits Binary16 32341))
 else if Nat.eqb id 13 then Some(FloatingBinding(FloatBits Binary16 32768))else scope_parent id.
Example shared_capture_keeps_nan_payload_and_negative_zero:
 eval_region_in_context 2 Index64 scope_config scope_context YieldExit[FloatingType Binary16;FloatingType Binary16]
 (renamed_common_scope 10 scope_left scope_right[1]%nat[1]%nat[FloatingType Binary16][FloatingType Binary16]
 [11]%nat[13]%nat[][][1]%nat[1]%nat)scope_nan_parent scope_memory=
 Returned([FloatingBinding(FloatBits Binary16 32341);FloatingBinding(FloatBits Binary16 32768)],scope_memory).
Proof. vm_compute;reflexivity. Qed.

Definition sequential_scope_body:=scoped_paired_region 10
 [1]%nat[ScalarType(Integer W32)][31]%nat[20]%nat[ScalarType(Integer W32)]
 (fold_right RegionDo(RegionEnd YieldExit[2]%nat)scope_body)[31]%nat
 [1]%nat[ScalarType(Integer W32)][32]%nat[21]%nat[ScalarType(Integer W32)]
 (fold_right RegionDo(RegionEnd YieldExit[2]%nat)scope_body)[32]%nat.
Definition loop_scope_parent:runtime_environment:=fun id=>
 if Nat.eqb id 14 then Some(ScalarBinding(Bits Index 0%Z))else
 if Nat.eqb id 15 then Some(ScalarBinding(Bits Index 3%Z))else
 if Nat.eqb id 16 then Some(ScalarBinding(Bits Index 1%Z))else scope_parent id.
Definition combined_scope_body:=renamed_common_scope 10 scope_left scope_right[1]%nat[1]%nat
 [ScalarType(Integer W32)][ScalarType(Integer W32)][31]%nat[32]%nat
 [ScalarInstruction 42 scope_add[41;41]%nat][ScalarInstruction 52 scope_add[51;51]%nat][2]%nat[2]%nat.
Definition observe_scope_loop upper body parent:=bind_execution
 (eval_instruction_in_context Index64 scope_config scope_context 32
 (eval_region_in_context 32 Index64 scope_config scope_context)
 (ForInstruction 14 upper 16 30[31;32]%nat[11;13]%nat[60;61]%nat
 [ScalarType(Integer W32);ScalarType(Integer W32)]body)parent scope_memory)
 (fun '(after,state)=>bind_execution(lookup_bindings after[60;61]%nat)(fun values=>Returned(values,state))).
Example sequential_source_loop_returns_both_carried_values:
 observe_scope_loop 15 sequential_scope_body loop_scope_parent=
 Returned([ScalarBinding(Bits(Integer W32)32%Z);ScalarBinding(Bits(Integer W32)72%Z)],scope_memory).
Proof. vm_compute;reflexivity. Qed.
Example combined_scope_loop_has_the_exact_source_result:
 observe_scope_loop 15 combined_scope_body loop_scope_parent=observe_scope_loop 15 sequential_scope_body loop_scope_parent.
Proof. vm_compute;reflexivity. Qed.
Example zero_iteration_combined_loop_retains_initial_values:
 observe_scope_loop 14 combined_scope_body loop_scope_parent=
 Returned([ScalarBinding(Bits(Integer W32)4%Z);ScalarBinding(Bits(Integer W32)9%Z)],scope_memory).
Proof. vm_compute;reflexivity. Qed.

Lemma known_scope_left_checked:
 Forall2(checked_renamed_readonly_instruction 10 scope_left scope_right)scope_body[ScalarInstruction 42 scope_add[41;41]%nat].
Proof.
 constructor;[|constructor];constructor.
 - apply bounded_elementwise_instructionb_sound;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - apply renamed_lane_frameb_sound;vm_compute;reflexivity.
Qed.
Lemma known_scope_right_checked:
 Forall2(checked_renamed_readonly_instruction 10 scope_right scope_left)scope_body[ScalarInstruction 52 scope_add[51;51]%nat].
Proof.
 constructor;[|constructor];constructor.
 - apply bounded_elementwise_instructionb_sound;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - apply renamed_lane_frameb_sound;vm_compute;reflexivity.
Qed.
Example shared_loop_law_uses_actual_source_execution:forall local final,
 eval_instruction_in_context Index64 scope_config scope_context 32(eval_region_in_context 32 Index64 scope_config scope_context)
 (ForInstruction 14 15 16 30[31;32]%nat[11;13]%nat[60;61]%nat
 [ScalarType(Integer W32);ScalarType(Integer W32)]sequential_scope_body)loop_scope_parent scope_memory=Returned(local,final)->
 eval_instruction_in_context Index64 scope_config scope_context 32(eval_region_in_context 32 Index64 scope_config scope_context)
 (ForInstruction 14 15 16 30[31;32]%nat[11;13]%nat[60;61]%nat
 [ScalarType(Integer W32);ScalarType(Integer W32)]combined_scope_body)loop_scope_parent scope_memory=Returned(local,final).
Proof.
 intros local final Source.
 eapply combined_scope_actual_for_instruction with(source_fuel:=32%nat)(bound:=10%nat)(fresh:=40%nat)(condition:=10%nat)
 (left_arguments:=[1]%nat)(right_arguments:=[1]%nat)(left_operands:=[31]%nat)(right_operands:=[32]%nat)
 (left_results:=[20]%nat)(right_results:=[21]%nat)(left_outputs:=[2]%nat)(right_outputs:=[2]%nat)
 (left_fallback:=[31]%nat)(right_fallback:=[32]%nat)(left_input_types:=[ScalarType(Integer W32)])
 (right_input_types:=[ScalarType(Integer W32)])(left_types:=[ScalarType(Integer W32)])(right_types:=[ScalarType(Integer W32)])
 (first:=scope_body)(second:=scope_body)(first_mapped:=[ScalarInstruction 42 scope_add[41;41]%nat])
 (second_mapped:=[ScalarInstruction 52 scope_add[51;51]%nat]);try exact Source.
 - reflexivity.
 - lia.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - repeat constructor;lia.
 - intros id Member Equal;cbn in Member,Equal;intuition congruence.
 - vm_compute;reflexivity.
 - exact known_scope_left_checked.
 - exact known_scope_right_checked.
 - lia.
 - cbn[interleave_primitive_chains length];lia.
 - intros id Above;unfold loop_scope_parent,scope_parent;repeat match goal with|-context[Nat.eqb ?x ?y]=>
   let Equal:=fresh "Equal"in destruct(Nat.eqb x y)eqn:Equal;[apply Nat.eqb_eq in Equal;lia|]end;reflexivity.
 - reflexivity.
 - repeat constructor;lia.
Qed.

Definition finite_scope_plan_accepted fresh source:=match certify_readonly_scope_pair fresh source with Some _=>true|None=>false end.
Example actual_sequential_source_plan_is_accepted:finite_scope_plan_accepted 40 sequential_scope_body=true.
Proof. vm_compute;reflexivity. Qed.
Example plan_refuses_small_fresh_namespace:finite_scope_plan_accepted 2 sequential_scope_body=false.
Proof. vm_compute;reflexivity. Qed.
Definition changed_scope_plan first_result right_capture first_body:=scoped_paired_region 10
 [1]%nat[ScalarType(Integer W32)][31]%nat[first_result][ScalarType(Integer W32)]first_body[31]%nat
 [1]%nat[ScalarType(Integer W32)][right_capture][21]%nat[ScalarType(Integer W32)]
 (fold_right RegionDo(RegionEnd YieldExit[2]%nat)scope_body)[32]%nat.
Example plan_refuses_second_scope_capture_of_first_result:
 finite_scope_plan_accepted 40(changed_scope_plan 20 20(fold_right RegionDo(RegionEnd YieldExit[2]%nat)scope_body))=false.
Proof. vm_compute;reflexivity. Qed.
Example plan_refuses_outer_results_inside_local_namespace:
 finite_scope_plan_accepted 40(changed_scope_plan 2 32(fold_right RegionDo(RegionEnd YieldExit[2]%nat)scope_body))=false.
Proof. vm_compute;reflexivity. Qed.
Example plan_refuses_source_writes:
 finite_scope_plan_accepted 40(changed_scope_plan 20 32(RegionDo(StoreInstruction 3 1[4]%nat)(RegionEnd YieldExit[1]%nat)))=false.
Proof. vm_compute;reflexivity. Qed.
Example plan_refuses_changed_final_outputs:
 match sequential_scope_body with RegionDo first(RegionDo second _)=>
 finite_scope_plan_accepted 40(RegionDo first(RegionDo second(RegionEnd YieldExit[21;20]%nat)))|_=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example plan_refuses_return_terminator:
 match sequential_scope_body with RegionDo first(RegionDo second _)=>
 finite_scope_plan_accepted 40(RegionDo first(RegionDo second(RegionEnd ReturnExit[20;21]%nat)))|_=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example checked_plan_constructs_the_actual_loop_candidate:
 match certify_readonly_scope_pair 40 sequential_scope_body with
 |Some plan=>readonly_scope_plan_cost _ _ plan=4%nat/\
 observe_scope_loop 15(readonly_scope_plan_candidate _ _ plan)loop_scope_parent=
 Returned([ScalarBinding(Bits(Integer W32)32%Z);ScalarBinding(Bits(Integer W32)72%Z)],scope_memory)
 |None=>False end.
Proof. vm_compute;split;reflexivity. Qed.
