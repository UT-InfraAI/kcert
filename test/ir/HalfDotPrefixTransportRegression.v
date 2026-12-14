(** Carry changes preserve a checked mixed scalar, load, and floating prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute
  StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm prefix.PrefixExecution halfdot.HalfDotPrefixTransport.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition prefix_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;
  config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition prefix_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition prefix_view : memref_descriptor := {|view_allocation:=0;view_element:=Store16;
  view_space:=GlobalSpace;view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition prefix_memory : byte_memory := fun id=>if Nat.eqb id 0 then
  Some {|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=8;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=false;
    allocation_cells:=fun _=>Some 0|} else None.
Definition prefix_env carry : runtime_environment := fun id=>match id with
  | 0%nat=>Some carry | 1%nat=>Some (FloatingMemrefBinding Binary16 prefix_view)
  | _=>None end.
Definition prefix_constant ty bits : scalar_operation := {|scalar_instruction:=Constant bits;
  scalar_operands:=[];scalar_result:=ty;scalar_properties:=[]|}.
Definition prefix_add := {|scalar_instruction:=Binary Add;
  scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition transport_prefix := [ScalarInstruction 2 (prefix_constant Index 0) [];
  LoadInstruction 3 1 [2%nat];
  FloatingInstruction 4 (FloatConstant Binary16 16384) [];
  FloatingInstruction 5 (FloatBinary Binary16 NearestEven ComputeMultiply) [3%nat;4%nat];
  ScalarInstruction 6 (prefix_constant (Integer W32) 7) [];
  ScalarInstruction 7 prefix_add [6%nat;6%nat]].
Definition source_carry := FloatingBinding (FloatBits Binary32 2147483648).
Definition changed_carry := FloatingBinding (FloatBits Binary16 15360).
Definition prefix_observations env := bind_execution
  (eval_instruction_prefix 7 Index64 prefix_cfg prefix_context transport_prefix env prefix_memory)
  (fun '(remaining,(local,_))=>Returned (remaining,[local 3%nat;local 5%nat;local 7%nat;local 0%nat])).

Example mixed_prefix_checked : forallb (half_dot_prefix_instructionb 0) transport_prefix=true.
Proof. vm_compute;reflexivity. Qed.

Example source_prefix_observations : prefix_observations (prefix_env source_carry)=
  Returned (1%nat,[Some (FloatingBinding (FloatBits Binary16 0));
    Some (FloatingBinding (FloatBits Binary16 0));Some (ScalarBinding (Bits (Integer W32) 14));Some source_carry]).
Proof. vm_compute;reflexivity. Qed.

Example changed_type_and_bits_prefix_observations : prefix_observations (prefix_env changed_carry)=
  Returned (1%nat,[Some (FloatingBinding (FloatBits Binary16 0));
    Some (FloatingBinding (FloatBits Binary16 0));Some (ScalarBinding (Bits (Integer W32) 14));Some changed_carry]).
Proof. vm_compute;reflexivity. Qed.

Example absent_carry_prefix_observations : prefix_observations
  (fun id=>if Nat.eqb id 1 then Some (FloatingMemrefBinding Binary16 prefix_view) else None)=
  Returned (1%nat,[Some (FloatingBinding (FloatBits Binary16 0));
    Some (FloatingBinding (FloatBits Binary16 0));Some (ScalarBinding (Bits (Integer W32) 14));None]).
Proof. vm_compute;reflexivity. Qed.

Example mixed_prefix_environments_agree : environments_agree_except 0
  (prefix_env source_carry) (prefix_env changed_carry).
Proof. intros id Different;destruct id;[contradiction|reflexivity]. Qed.

Example mixed_prefix_transport_consumer : forall remaining local final,
  eval_instruction_prefix 7 Index64 prefix_cfg prefix_context transport_prefix
    (prefix_env source_carry) prefix_memory=Returned (remaining,(local,final)) ->
  exists after,eval_instruction_prefix 7 Index64 prefix_cfg prefix_context transport_prefix
    (prefix_env changed_carry) prefix_memory=Returned (remaining,(after,final)) /\
    environments_agree_except 0 local after /\
    local 0%nat=Some source_carry /\ after 0%nat=Some changed_carry.
Proof.
  intros remaining local final Execute.
  eapply (half_dot_prefix_transport transport_prefix 0 7 Index64 prefix_cfg prefix_context
    (prefix_env source_carry) (prefix_env changed_carry));
    [exact mixed_prefix_checked|exact mixed_prefix_environments_agree|exact Execute].
Qed.

Example floating_carry_dependency_refused : half_dot_prefix_instructionb 0
  (FloatingInstruction 3 (FloatTruncate NearestEven) [0%nat])=false.
Proof. vm_compute;reflexivity. Qed.

Example scalar_carry_dependency_refused : half_dot_prefix_instructionb 0
  (ScalarInstruction 3 prefix_add [0%nat;6%nat])=false.
Proof. vm_compute;reflexivity. Qed.

Example load_carry_view_refused : half_dot_prefix_instructionb 0 (LoadInstruction 3 0 [2%nat])=false.
Proof. vm_compute;reflexivity. Qed.

Example load_carry_index_refused : half_dot_prefix_instructionb 0 (LoadInstruction 3 1 [0%nat])=false.
Proof. vm_compute;reflexivity. Qed.

Example carry_redefinition_refused : half_dot_prefix_instructionb 0
  (FloatingInstruction 0 (FloatConstant Binary16 0) [])=false.
Proof. vm_compute;reflexivity. Qed.

Definition occupied_prefix_env carry : runtime_environment := fun id=>
  if Nat.eqb id 2 then Some (ScalarBinding (Bits Index 9)) else prefix_env carry id.

Example occupied_source_result_fails : prefix_observations (occupied_prefix_env source_carry)=
  Unsupported "SSA identifier already bound".
Proof. vm_compute;reflexivity. Qed.

Example occupied_candidate_result_fails : prefix_observations (occupied_prefix_env changed_carry)=
  Unsupported "SSA identifier already bound".
Proof. vm_compute;reflexivity. Qed.

Definition transport_tail := {|half_dot_carry:=0;half_dot_left:=5;half_dot_right:=4;
  half_dot_left_extended:=8;half_dot_right_extended:=9;half_dot_product:=10;half_dot_next:=11;
  half_dot_multiply_operands:=[8%nat;9%nat];half_dot_add_operands:=[0%nat;10%nat]|}.
Definition transport_form := {|half_dot_prefix:=transport_prefix;half_dot_suffix:=transport_tail|}.
Definition transport_body := half_dot_form_region transport_form.

Example mixed_body_recognized : describe_half_dot_body 0 transport_body=Some transport_form.
Proof. vm_compute;reflexivity. Qed.

Example mixed_body_operand_transport_consumer : forall remaining local lhs rhs,
  eval_instruction_prefix 7 Index64 prefix_cfg prefix_context transport_prefix
    (prefix_env source_carry) prefix_memory=Returned (remaining,(local,prefix_memory)) ->
  local 5%nat=Some lhs -> local 4%nat=Some rhs ->
  exists after,eval_instruction_prefix 7 Index64 prefix_cfg prefix_context transport_prefix
    (prefix_env changed_carry) prefix_memory=Returned (remaining,(after,prefix_memory)) /\
    after 5%nat=Some lhs /\ after 4%nat=Some rhs /\
    local 0%nat=Some source_carry /\ after 0%nat=Some changed_carry.
Proof.
  intros remaining local lhs rhs Execute Lhs Rhs.
  eapply (described_half_dot_operand_transport transport_body 0 transport_form
    7 Index64 prefix_cfg prefix_context (prefix_env source_carry) (prefix_env changed_carry));
    [exact mixed_body_recognized|discriminate|discriminate|exact mixed_prefix_environments_agree|exact Execute|exact Lhs|exact Rhs].
Qed.
