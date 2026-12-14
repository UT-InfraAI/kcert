(** Output identification and real typed stores keep undefined input/guard bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Forms.distribute_carries Require Import IndependentCarryCandidateCoordinates IndependentCarryOutputParameter.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition input_frame_parameters:=[(4%nat,ScalarType Index);(9%nat,FloatingMemrefType Binary16(rank_one_constraints Store16 7))].
Example output_parameter_position_follows_the_source_signature:
 independent_output_parameter input_frame_parameters 9 7 0=Some 1%nat.
Proof. vm_compute;reflexivity. Qed.
Example changed_output_extent_is_refused:
 independent_output_parameter input_frame_parameters 9 8 0=None.
Proof. vm_compute;reflexivity. Qed.
Example floating_output_cannot_be_an_integer_view:
 independent_output_parameter[(9%nat,MemrefType(rank_one_constraints Store16 7))]9 7 0=None.
Proof. vm_compute;reflexivity. Qed.

Definition input_frame_allocation base:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=64;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None|}.
Definition input_frame_memory:byte_memory:=fun id=>
 if Nat.eqb id 7 then Some(input_frame_allocation 4096)else
 if Nat.eqb id 8 then Some(input_frame_allocation 8192)else None.
Definition input_frame_view:memref_descriptor:={|view_allocation:=7;view_element:=Store16;view_space:=GlobalSpace;view_offset:=0;
 view_extents:=[32];view_strides:=[1]|}.
Definition input_frame_store_observation:=
 bind_execution(eval_runtime_memref_store Index64 a100_byte_memory_config{|context_block:=0;context_thread:=0|}input_frame_memory
   (FloatingMemrefBinding Binary16 input_frame_view)[Bits Index 0]
   (FloatingBinding(FloatBits Binary16 32768)))
 (fun final=>match final 7%nat,final 8%nat with
 |Some output,Some input=>Returned(map(allocation_cells output)[0;1;2;3],allocation_cells input 0)
 |_,_=>Unsupported "missing test allocation" end).
Example negative_zero_store_keeps_input_and_output_guard_bytes_undefined:
 input_frame_store_observation=Returned([Some 0;Some 128;None;None],None).
Proof. vm_compute;reflexivity. Qed.
