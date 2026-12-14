(** Exact integer and floating memory events across virtual thread ownership. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents Ordering.
From Kcert.Analyses Require Import scheduling.WorkgroupEventTransport.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition event_test_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition event_test_first:access_context:={|context_block:=0;context_thread:=15|}.
Definition event_test_second:access_context:={|context_block:=0;context_thread:=7|}.
Definition event_test_allocation domain:byte_allocation:={|allocation_domain:=domain;allocation_base:=0;allocation_size:=16;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun offset=>Some(if offset=?0 then 42 else 0)|}.
Definition event_test_memory domain:byte_memory:=fun id=>if Nat.eqb id 0 then Some(event_test_allocation domain)else None.
Definition event_test_view width:memref_descriptor:={|view_allocation:=0;view_element:=width;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition event_test_reown{A}(outcome:execution_outcome(A*byte_access_event)):=bind_execution outcome(fun '(value,event)=>Returned(value,event_with_owner event_test_second event)).
Example integer_shared_load_has_the_same_recorded_bytes_after_reassignment:
 traced_runtime_memref_load Index64 event_test_config event_test_second(event_test_memory(WorkgroupDomain 0))
 (MemrefBinding(event_test_view Store32))[Bits Index 0]=
 event_test_reown(traced_runtime_memref_load Index64 event_test_config event_test_first(event_test_memory(WorkgroupDomain 0))
 (MemrefBinding(event_test_view Store32))[Bits Index 0]).
Proof. vm_compute;reflexivity. Qed.
Definition event_test_half_store owner:=traced_runtime_memref_store Index64 event_test_config owner(event_test_memory(WorkgroupDomain 0))
 (FloatingMemrefBinding Binary16(event_test_view Store16))[Bits Index 0](FloatingBinding(FloatBits Binary16 32341)).
Example floating_shared_store_has_the_same_recorded_event_after_reassignment:
 bind_execution(event_test_half_store event_test_second)(fun '(_,event)=>Returned event)=
 bind_execution(event_test_half_store event_test_first)(fun '(_,event)=>Returned(event_with_owner event_test_second event)).
Proof. vm_compute;reflexivity. Qed.
Example floating_event_and_memory_retain_the_exact_nan_payload:
 bind_execution(event_test_half_store event_test_second)(fun '(memory,event)=>
 bind_execution(eval_runtime_memref_load Index64 event_test_config event_test_first memory
 (FloatingMemrefBinding Binary16(event_test_view Store16))[Bits Index 0])
 (fun value=>Returned(value,event_value event,event_bytes event,event_owner event)))=
 Returned(FloatingBinding(FloatBits Binary16 32341),Bits(Integer W16)32341,[85;126],event_test_second).
Proof. vm_compute;reflexivity. Qed.
Example private_load_cannot_use_the_nonprivate_event_rule:
 eval_byte_load Index64 event_test_config event_test_first(event_test_memory(PrivateDomain 0 15))0 0 Store32=Returned(Bits(Integer W32)42)/\
 eval_byte_load Index64 event_test_config event_test_second(event_test_memory(PrivateDomain 0 15))0 0 Store32=Undefined "invalid byte read".
Proof. vm_compute;split;reflexivity. Qed.
