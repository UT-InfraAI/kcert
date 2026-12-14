(** * Fixed-shape ReLU on the shared byte and collective machine.
    The input contains arbitrary valid FP32 bit patterns. The output is a fresh
    allocation. No execution result occurs in the caller contract. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding
  FloatingValue FloatingCompute FloatingConversions FloatingOps StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext TypedStorage
  KernelArguments FiniteMemory ThreadStep ThreadCorrespondence Interleaving Barrier SingleThread.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout.
From Kcert.Policies.kernelbench_relu Require Import Program Specification Plans.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.

Definition relu_context program (block thread:nat) : launch_context :=
  {|context_launch:=relu_shape program;
    context_block_coordinates:={|dim_x:=Z.of_nat block;dim_y:=0;dim_z:=0|};
    context_thread_coordinates:={|dim_x:=Z.of_nat thread;dim_y:=0;dim_z:=0|}|}.
Definition relu_contexts program := List.concat (map (fun block=>
  map (relu_context program block) (seq 0 (Z.to_nat (relu_threads program))))
  (seq 0 (Z.to_nat (relu_grid program)))).
Definition relu_settings program : interleaving_settings :=
  {|settings_limits:=a100_launch_limits;settings_shape:=relu_shape program;
    settings_memory:=a100_byte_memory_config|}.
Definition relu_view allocation : memref_descriptor :=
  {|view_allocation:=allocation;view_element:=Store32;view_space:=GlobalSpace;
    view_offset:=0;view_extents:=[relu_count];view_strides:=[1]|}.
Definition relu_constraints : memref_constraints :=
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_extents:=[Some relu_count];
    constraint_offset:=Some 0;constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition relu_input_cells (raw:Z->Z) address :=
  if (0<=?address)&&(address<?4*relu_count) then
    nth_error (encode_integer LittleEndian Store32 (raw (address/4))) (Z.to_nat (address mod 4))
  else None.
Record relu_storage := {
  relu_input_base : Z;
  relu_output_base : Z;
  relu_output_size : Z;
  relu_output_initial_cells : Z->option Z;
}.
Definition relu_storage_header_valid storage : Prop :=
  0<=relu_input_base storage /\ 0<=relu_output_base storage /\
  relu_input_base storage+4*relu_count<=18446744073709551616 /\
  4*relu_count<=relu_output_size storage /\
  relu_output_base storage+relu_output_size storage<=18446744073709551616 /\
  relu_input_base storage mod 4=0 /\ relu_output_base storage mod 4=0 /\
  (relu_input_base storage+4*relu_count<=relu_output_base storage \/
    relu_output_base storage+relu_output_size storage<=relu_input_base storage).
Definition relu_storage_valid storage : Prop := relu_storage_header_valid storage /\
  (forall address byte,relu_output_initial_cells storage address=Some byte->byte_valid byte).
Definition relu_storage_header_check input_base output_base output_size :=
  (0<=?input_base) && (0<=?output_base) &&
  (input_base+4*relu_count<=?18446744073709551616) &&
  (4*relu_count<=?output_size) && (output_base+output_size<=?18446744073709551616) &&
  (input_base mod 4=?0) && (output_base mod 4=?0) &&
  ((input_base+4*relu_count<=?output_base)||(output_base+output_size<=?input_base)).
Lemma relu_storage_header_check_spec : forall storage,
  relu_storage_header_check (relu_input_base storage) (relu_output_base storage) (relu_output_size storage)=true <->
  relu_storage_header_valid storage.
Proof.
  intros;unfold relu_storage_header_check,relu_storage_header_valid;
    rewrite !Bool.andb_true_iff,Bool.orb_true_iff,!Z.leb_le,!Z.eqb_eq;tauto.
Qed.
Definition relu_default_storage : relu_storage :=
  {|relu_input_base:=4096;relu_output_base:=4*relu_count+8192;
    relu_output_size:=4*relu_count+1;relu_output_initial_cells:=fun _=>None|}.
Lemma relu_default_storage_valid : relu_storage_valid relu_default_storage.
Proof. unfold relu_storage_valid,relu_storage_header_valid,relu_default_storage,relu_count;cbn;repeat split;try lia;intros;discriminate. Qed.
Definition relu_input_allocation storage raw : byte_allocation :=
  {|allocation_domain:=GlobalDomain;allocation_base:=relu_input_base storage;allocation_size:=4*relu_count;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=false;
    allocation_cells:=relu_input_cells raw|}.
Definition relu_output_allocation storage : byte_allocation :=
  {|allocation_domain:=GlobalDomain;allocation_base:=relu_output_base storage;allocation_size:=relu_output_size storage;
    allocation_live:=true;allocation_readable:=true;allocation_writable:=true;
    allocation_cells:=relu_output_initial_cells storage|}.
Definition relu_entries storage raw :=
  [{|entry_identity:=0;entry_allocation:=relu_input_allocation storage raw;entry_virtual_base:=relu_input_base storage|};
   {|entry_identity:=1;entry_allocation:=relu_output_allocation storage;entry_virtual_base:=relu_output_base storage|}].
Definition relu_memory storage raw := listed_memory (relu_entries storage raw).
Definition relu_raw_input_valid (raw:Z->Z) :=
  forall index,0<=index<relu_count->floating_raw_valid Binary32 (raw index).
Definition relu_parameters :=
  [(0%nat,FloatingMemrefType Binary32 relu_constraints);(1%nat,FloatingMemrefType Binary32 relu_constraints)].
Definition relu_values :=
  [FloatingMemrefBinding Binary32 (relu_view 0);FloatingMemrefBinding Binary32 (relu_view 1)].
Definition relu_arguments :=
  [{|argument_identity:=0;argument_type:=FloatingMemrefType Binary32 relu_constraints;
      argument_binding:=FloatingMemrefBinding Binary32 (relu_view 0)|};
   {|argument_identity:=1;argument_type:=FloatingMemrefType Binary32 relu_constraints;
      argument_binding:=FloatingMemrefBinding Binary32 (relu_view 1)|}].
Definition relu_environment := argument_environment relu_arguments.
Definition relu_constant value : scalar_operation :=
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition relu_binary opcode : scalar_operation :=
  {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition relu_identity kind : gpu_identity_operation :=
  {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];identity_properties:=[]|}.
Definition relu_item_id (item offset:nat) := (8+5*item+offset)%nat.
Definition relu_item_instructions program (item:nat) :=
  [ScalarInstruction (relu_item_id item 0) (relu_constant (Z.of_nat item*relu_threads program)) [];
   ScalarInstruction (relu_item_id item 1) (relu_binary Add) [6%nat;relu_item_id item 0];
   LoadInstruction (relu_item_id item 2) 0 [relu_item_id item 1];
   FloatingInstruction (relu_item_id item 3) (FloatCompare Binary32 FloatOrderedLessEqual) [relu_item_id item 2;7%nat];
   FloatingInstruction (relu_item_id item 4) (FloatSelect Binary32) [relu_item_id item 3;7%nat;relu_item_id item 2];
   StoreInstruction 1 (relu_item_id item 4) [relu_item_id item 1]].
Definition relu_instructions program :=
  [GpuIdentityInstruction 2 (relu_identity GpuBlockId) [];
   GpuIdentityInstruction 3 (relu_identity GpuThreadId) [];
   ScalarInstruction 4 (relu_constant (relu_threads program*relu_items_count program)) [];
   ScalarInstruction 5 (relu_binary Mul) [2%nat;4%nat];
   ScalarInstruction 6 (relu_binary Add) [5%nat;3%nat];
   FloatingInstruction 7 (FloatConstant Binary32 0) []] ++
  flat_map (relu_item_instructions program) (seq 0 (relu_items_nat program)).
Definition relu_region instructions := fold_right RegionDo (RegionEnd ReturnExit []) instructions.
Definition relu_body program := relu_region (relu_instructions program).
Definition relu_initial program storage raw : barrier_state :=
  {|collective_settings:=relu_settings program;collective_capabilities:=a100_barrier_capabilities;
    collective_threads:=map (fun context=>single_thread context
      (initial_thread_control (relu_body program) relu_environment)) (relu_contexts program);
    collective_memory:=relu_memory storage raw;collective_publications:=[]|}.

Lemma relu_environment_lookup : forall id,relu_environment id=match id with
  |0%nat=>Some (FloatingMemrefBinding Binary32 (relu_view 0))
  |1%nat=>Some (FloatingMemrefBinding Binary32 (relu_view 1))|_=>None end.
Proof. intros [|[|id]];reflexivity. Qed.
Lemma relu_body_barriers : forall program,
  region_barriers_check (relu_body program)=true /\ unique_barrier_sitesb (relu_body program)=true.
Proof. intros [block items];destruct block,items;split;reflexivity. Qed.
Lemma relu_instructions_length : forall program,
  List.length (relu_instructions program)=(6+6*relu_items_nat program)%nat.
Proof. intros [block items];destruct block,items;reflexivity. Qed.
