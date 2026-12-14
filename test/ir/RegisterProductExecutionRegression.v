(** Execute the actual decoded internal proposal. All declared allocation
    bytes and headers are observed, including inputs, tail outputs and guards.
    A registered collective source step is a separate remaining obligation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedStructured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Forms.loop_register_product Require Import Rewrite.
From Kcert.Test.ir Require Import RegisterProductRewriteRegression.
Import ListNotations.
Open Scope Z_scope.
Definition rp_config:byte_memory_config:=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun w=>Z.of_nat(storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition rp_context:access_context:={|context_block:=0%N;context_thread:=0%N|}.
Definition rp_layout allocation extent:memref_descriptor:=
 {|view_allocation:=allocation;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;
 view_extents:=[extent];view_strides:=[1]|}.
Definition rp_a_raw:=[1266679808;1065353216;3414163456;1056964608;3204448256;
 2147483648;1;1065353216;3212836864;1056964608].
Definition rp_allocation id extent writable:byte_allocation:=
 {|allocation_domain:=GlobalDomain;allocation_base:=4096+4096*Z.of_nat id;allocation_size:=4*extent+8;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=writable;
 allocation_cells:=fun offset=>if(0<=?offset)&&(offset<?4*extent+8)then Some
  (if offset<?4*extent then
   if Nat.eqb id 0 then nth(Z.to_nat(offset mod 4))(encode_integer LittleEndian Store32(nth(Z.to_nat(offset/4))rp_a_raw 0))0
   else if Nat.eqb id 1 then nth(Z.to_nat(offset mod 4))(encode_integer LittleEndian Store32 1073741824)0
   else 205
  else 171)else None|}.
Definition rp_memory:byte_memory:=fun id=>match id with
 |0%nat=>Some(rp_allocation 0 10 false)|1%nat=>Some(rp_allocation 1 15 false)
 |2%nat=>Some(rp_allocation 2 6 true)|99%nat=>Some(rp_allocation 99 1 true)|_=>None end.
Definition rp_environment rows inner:runtime_environment:=fun id=>match id with
 |20%nat=>Some(FloatingMemrefBinding Binary32(rp_layout 0 10))
 |22%nat=>Some(FloatingMemrefBinding Binary32(rp_layout 1 15))
 |33%nat=>Some(FloatingMemrefBinding Binary32(rp_layout 2 6))
 |49%nat=>Some(ScalarBinding(Bits Index rows))|48%nat=>Some(ScalarBinding(Bits Index inner))|_=>None end.
Definition rp_observe(memory:byte_memory):=map(fun id=>match memory id with
 |None=>None|Some allocation=>Some(allocation_domain allocation,allocation_base allocation,allocation_size allocation,
  allocation_live allocation,allocation_readable allocation,allocation_writable allocation,
  map(fun offset=>allocation_cells allocation(Z.of_nat offset))(seq 0(Z.to_nat(allocation_size allocation))))end)[0;1;2;3;99]%nat.
Definition rp_execute(proposed fused:bool)rows inner:=
 let original:=rp_source fused false 27 in
 let source:=if proposed then match describe_normalized_product_grid original with
  |Some grid=>normalized_register_product_body 100(rp_geometry 3 4)grid|None=>original end else original in
 match decode_normalized_body Index64 rp_types KernelTerminator[]source with
 |None=>Exhausted|Some body=>bind_execution(eval_function 256 Index64 rp_config rp_context[]body(rp_environment rows inner)rp_memory)
  (fun '(values,final)=>Returned(values,rp_observe final))end.
Definition rp_cases:=[(0,0);(0,3);(0,5);(1,0);(1,3);(1,5);(2,0);(2,3);(2,5)].
Example fma_actual_proposal_retains_all_declared_memory:
 map(fun '(rows,inner)=>rp_execute true true rows inner)rp_cases=
 map(fun '(rows,inner)=>rp_execute false true rows inner)rp_cases.
Proof. vm_compute;reflexivity. Qed.
Example separate_mul_add_actual_proposal_retains_all_declared_memory:
 map(fun '(rows,inner)=>rp_execute true false rows inner)rp_cases=
 map(fun '(rows,inner)=>rp_execute false false rows inner)rp_cases.
Proof. vm_compute;reflexivity. Qed.
Example checked_source_and_candidate_execute_successfully:
 match rp_execute false true 2 3,rp_execute true true 2 3 with Returned _,Returned _=>true|_,_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition rp_returned{A}(outcome:execution_outcome A):=match outcome with Returned _=>true|_=>false end.
Example every_empty_partial_and_rounding_case_completes:
 forallb(fun arithmetic=>forallb(fun '(rows,inner)=>
  rp_returned(rp_execute false arithmetic rows inner)&&rp_returned(rp_execute true arithmetic rows inner))rp_cases)[true;false]=true.
Proof. vm_compute;reflexivity. Qed.
