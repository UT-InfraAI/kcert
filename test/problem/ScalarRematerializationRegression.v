(** Complete execution and refusal cases for generated SSA definitions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR MixedOperands.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured execution.BoundedExecution prefix.PurePrefix rewrite.ScalarRematerialization memory.IndexProvenance affine.AffineIndexEquality.
Import ListNotations.
Open Scope nat_scope.
Definition frame_cfg : byte_memory_config :=
  {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
    config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition frame_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition frame_empty : byte_memory := fun _=>None.
Definition frame_parent format raw : runtime_environment := fun id=>match id with
  | 0=>Some (FloatingBinding (FloatBits format raw))
  | 1=>Some (ScalarBinding (Bits Index 0))
  | 2=>Some (ScalarBinding (Bits Index 3))
  | 3=>Some (ScalarBinding (Bits Index 1))
  | 4=>Some (ScalarBinding (Bits (Integer W1) 1))
  | _=>None end.
Definition frame_generated format raw : runtime_environment := fun id=>
  if Nat.eqb id 100 then Some (ScalarBinding (Bits Index 7)) else frame_parent format raw id.
Definition frame_loop format := ForInstruction 1 2 3 10 [11] [0] [12] [FloatingType format]
  (RegionDo (ForInstruction 1 2 3 14 [] [] [] [] (RegionEnd YieldExit [])) (RegionEnd YieldExit [11])).
Definition frame_branch format := IfInstruction 4 [13] [FloatingType format]
  (RegionEnd YieldExit [12]) (RegionEnd YieldExit [12]).
Definition frame_body format := RegionDo (frame_loop format) (RegionDo (frame_branch format) (RegionEnd ReturnExit [13])).
Definition frame_constant := ScalarInstruction 100
  {|scalar_instruction:=Constant 7%Z;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition frame_run fuel format (raw:Z) env := eval_region_in_context fuel Index64 frame_cfg frame_context ReturnExit
  [FloatingType format] (frame_body format) env frame_empty.
Example frame_nested_bound : forall format,structured_identity_bound_check 15 (frame_body format)=true.
Proof. intros;vm_compute;reflexivity. Qed.
Example frame_all_source_bindings : forall format raw,
  environments_agree_below 15 (frame_parent format raw) (frame_generated format raw).
Proof. intros format raw id H;unfold frame_generated;destruct (Nat.eqb id 100) eqn:E;[apply Nat.eqb_eq in E;lia|reflexivity]. Qed.
Example frame_shared_complete_application : forall fuel format raw values final,
  frame_run fuel format raw (frame_parent format raw)=Returned (values,final) ->
  frame_run fuel format raw (frame_generated format raw)=Returned (values,final).
Proof.
  intros fuel format raw values final E.
  exact (bounded_region_complete fuel 15 Index64 frame_cfg frame_context ReturnExit [FloatingType format]
    (frame_body format) (frame_parent format raw) (frame_generated format raw) frame_empty values final
    (proj1 (structured_identity_bound_check_spec 15 (frame_body format)) (frame_nested_bound format))
    (frame_all_source_bindings format raw) E).
Qed.
Example frame_f16_signaling_nan_source : frame_run 24 Binary16 31745%Z (frame_parent Binary16 31745%Z)=
  Returned ([FloatingBinding (FloatBits Binary16 31745%Z)],frame_empty).
Proof. vm_compute;reflexivity. Qed.
Example frame_f16_signaling_nan_generated : frame_run 24 Binary16 31745%Z (frame_generated Binary16 31745%Z)=
  Returned ([FloatingBinding (FloatBits Binary16 31745%Z)],frame_empty).
Proof. apply frame_shared_complete_application;apply frame_f16_signaling_nan_source. Qed.
Example frame_f32_negative_zero : frame_run 24 Binary32 2147483648%Z (frame_generated Binary32 2147483648%Z)=
  Returned ([FloatingBinding (FloatBits Binary32 2147483648%Z)],frame_empty).
Proof. vm_compute;reflexivity. Qed.
Example frame_fresh_prefix_complete : forall fuel format raw values final,
  frame_run fuel format raw (frame_parent format raw)=Returned (values,final) ->
  eval_region_in_context (S fuel) Index64 frame_cfg frame_context ReturnExit [FloatingType format]
    (RegionDo frame_constant (frame_body format)) (frame_parent format raw) frame_empty=Returned (values,final).
Proof.
  intros fuel format raw values final E.
  exact (fresh_pure_prefix_continuation_complete [frame_constant] fuel 15 Index64 frame_cfg frame_context ReturnExit
    [FloatingType format] (frame_body format) (frame_parent format raw) (frame_generated format raw) frame_empty values final
    eq_refl eq_refl eq_refl
    (proj1 (structured_identity_bound_check_spec 15 (frame_body format)) (frame_nested_bound format)) eq_refl E).
Qed.
Example frame_live_high_result_refused : structured_identity_bound_check 100 (RegionDo frame_constant (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_return_refused : structured_identity_bound_check 100 (RegionEnd ReturnExit [100])=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_induction_refused : structured_identity_bound_check 15
  (RegionDo (ForInstruction 1 2 3 100 [] [] [] [] (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_carried_argument_refused : structured_identity_bound_check 15
  (RegionDo (ForInstruction 1 2 3 10 [100] [0] [12] [FloatingType Binary16] (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_carried_initial_refused : structured_identity_bound_check 15
  (RegionDo (ForInstruction 1 2 3 10 [11] [100] [12] [FloatingType Binary16] (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_loop_result_refused : structured_identity_bound_check 15
  (RegionDo (ForInstruction 1 2 3 10 [11] [0] [100] [FloatingType Binary16] (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_branch_condition_refused : structured_identity_bound_check 15
  (RegionDo (IfInstruction 100 [] [] (RegionEnd YieldExit []) (RegionEnd YieldExit [])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_high_untaken_branch_refused : structured_identity_bound_check 15
  (RegionDo (IfInstruction 4 [] [] (RegionEnd YieldExit []) (RegionEnd YieldExit [100])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_dynamic_dimension_refused : structured_identity_bound_check 15
  (RegionDo (DimInstruction 5 0 100) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Definition frame_view_type : memref_constraints := {|constraint_element:=Store16;constraint_space:=GlobalSpace;
  constraint_offset:=Some 0%Z;constraint_extents:=[Some 8%Z];constraint_strides:=[Some 1%Z];constraint_identity:=true|}.
Example frame_static_view_operands : structured_identity_bound_check 15
  (RegionDo (SubViewInstruction 5 0 [StaticIndex 100%Z] [StaticIndex 8%Z] [StaticIndex 1%Z] frame_view_type) (RegionEnd ReturnExit []))=true.
Proof. vm_compute;reflexivity. Qed.
Example frame_dynamic_view_offset_refused : structured_identity_bound_check 15
  (RegionDo (SubViewInstruction 5 0 [DynamicIndex 100] [StaticIndex 8%Z] [StaticIndex 1%Z] frame_view_type) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_dynamic_view_size_refused : structured_identity_bound_check 15
  (RegionDo (SubViewInstruction 5 0 [StaticIndex 0%Z] [DynamicIndex 100] [StaticIndex 1%Z] frame_view_type) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_dynamic_view_step_refused : structured_identity_bound_check 15
  (RegionDo (SubViewInstruction 5 0 [StaticIndex 0%Z] [StaticIndex 8%Z] [DynamicIndex 100] frame_view_type) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example frame_cast_source_refused : structured_identity_bound_check 15
  (RegionDo (CastInstruction 5 100 frame_view_type) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Definition equality_facts : affine_facts := [(1,affine_row_index);(2,affine_add affine_row_index (affine_literal 0));
  (3,affine_add affine_row_index (affine_literal 7));(4,affine_add (affine_literal 7) affine_row_index);(5,affine_literal 9)].
Example affine_zero_offset : affine_identity_equal_check equality_facts 1 2=true.
Proof. vm_compute;reflexivity. Qed.
Example affine_rematerialized_offset : affine_identity_equal_check equality_facts 3 4=true.
Proof. vm_compute;reflexivity. Qed.
Example affine_different_offset : affine_identity_equal_check equality_facts 1 3=false.
Proof. vm_compute;reflexivity. Qed.
Example affine_missing_fact : affine_identity_equal_check equality_facts 1 100=false.
Proof. vm_compute;reflexivity. Qed.
Example affine_identical_unknown : affine_identity_equal_check [] 100 100=true.
Proof. vm_compute;reflexivity. Qed.
Example affine_rank_two_load : affine_memory_instruction_check equality_facts (LoadInstruction 8 0 [1;3]) (LoadInstruction 8 0 [2;4])=true.
Proof. vm_compute;reflexivity. Qed.
Example affine_changed_load_result : affine_memory_instruction_check equality_facts (LoadInstruction 8 0 [1]) (LoadInstruction 9 0 [2])=false.
Proof. vm_compute;reflexivity. Qed.
Example affine_changed_view : affine_memory_instruction_check equality_facts (LoadInstruction 8 0 [1]) (LoadInstruction 8 9 [2])=false.
Proof. vm_compute;reflexivity. Qed.
Example affine_changed_store_value : affine_memory_instruction_check equality_facts (StoreInstruction 0 8 [1]) (StoreInstruction 0 9 [2])=false.
Proof. vm_compute;reflexivity. Qed.
Example affine_changed_rank : affine_memory_instruction_check equality_facts (LoadInstruction 8 0 [1]) (LoadInstruction 8 0 [2;4])=false.
Proof. vm_compute;reflexivity. Qed.
Example affine_wrapped_bits : forall iw row column env,
  affine_environment_models iw row column equality_facts env -> env 1=env 2 /\ env 3=env 4.
Proof. intros;split;eapply affine_identity_equal_check_sound with (facts:=equality_facts);[reflexivity|exact H|reflexivity|exact H]. Qed.

(** An aliased FP16 copy keeps the complete byte effect and an external cell. *)
Definition frame_copy_memory : byte_memory := fun id=>if Nat.eqb id 0 then Some
  {|allocation_domain:=GlobalDomain;allocation_base:=4096%Z;allocation_size:=16%Z;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
    allocation_cells:=fun address=>match address with 0%Z=>Some 1%Z | 1%Z=>Some 124%Z | 15%Z=>Some 85%Z | _=>Some 0%Z end|} else None.
Definition frame_copy_view : memref_descriptor := {|view_allocation:=0;view_element:=Store16;view_space:=GlobalSpace;
  view_offset:=0%Z;view_extents:=[8%Z];view_strides:=[1%Z]|}.
Definition frame_copy_env : runtime_environment := fun id=>match id with
  | 0=>Some (FloatingMemrefBinding Binary16 frame_copy_view)
  | 1=>Some (ScalarBinding (Bits Index 0))
  | 2=>Some (ScalarBinding (Bits Index 1))
  | _=>None end.
Definition frame_copy_body := RegionDo (LoadInstruction 5 0 [1])
  (RegionDo (StoreInstruction 0 5 [2]) (RegionEnd ReturnExit [5])).
Definition frame_copy_observe (outcome:execution_outcome (list runtime_binding*byte_memory)) := match outcome with
  | Returned (values,memory)=>match memory 0 with
      | Some allocation=>Some (values,map (allocation_cells allocation) [0%Z;1%Z;2%Z;3%Z;15%Z])
      | None=>None end
  | _=>None end.
Example frame_copy_source_bytes : frame_copy_observe
  (eval_region_in_context 8 Index64 frame_cfg frame_context ReturnExit [FloatingType Binary16] frame_copy_body frame_copy_env frame_copy_memory)=
    Some ([FloatingBinding (FloatBits Binary16 31745%Z)],[Some 1%Z;Some 124%Z;Some 1%Z;Some 124%Z;Some 85%Z]).
Proof. vm_compute;reflexivity. Qed.
Example frame_copy_prefixed_bytes : frame_copy_observe
  (eval_region_in_context 9 Index64 frame_cfg frame_context ReturnExit [FloatingType Binary16]
    (RegionDo frame_constant frame_copy_body) frame_copy_env frame_copy_memory)=
    Some ([FloatingBinding (FloatBits Binary16 31745%Z)],[Some 1%Z;Some 124%Z;Some 1%Z;Some 124%Z;Some 85%Z]).
Proof. vm_compute;reflexivity. Qed.
Example frame_copy_universal_complete_memory : forall fuel memory values final,
  eval_region_in_context fuel Index64 frame_cfg frame_context ReturnExit [FloatingType Binary16] frame_copy_body frame_copy_env memory=Returned (values,final) ->
  eval_region_in_context (S fuel) Index64 frame_cfg frame_context ReturnExit [FloatingType Binary16]
    (RegionDo frame_constant frame_copy_body) frame_copy_env memory=Returned (values,final).
Proof.
  intros fuel memory values final E.
  exact (fresh_pure_prefix_continuation_complete [frame_constant] fuel 6 Index64 frame_cfg frame_context ReturnExit
    [FloatingType Binary16] frame_copy_body frame_copy_env
    (fun id=>if Nat.eqb id 100 then Some (ScalarBinding (Bits Index 7)) else frame_copy_env id) memory values final
    eq_refl eq_refl eq_refl
    (proj1 (structured_identity_bound_check_spec 6 frame_copy_body) eq_refl) eq_refl E).
Qed.
