(** Tuple scalar results use the same typed structured decoder. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
Definition tuple_op name operands results attrs regions:normalized_primitive:={|
 primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
 primitive_attributes:=attrs;primitive_region_count:=regions;primitive_static_site:=0%N|}.
Definition tuple_results:=[(3%nat,NormalizedInteger 32 Signless);(4%nat,NormalizedFloating Binary32)].
Definition tuple_header:=tuple_op "scf.if" [(0%nat,NormalizedInteger 1 Signless)]tuple_results[]2.
Definition tuple_branch values:=NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}
 (NormalizedEnd(tuple_op "scf.yield" values[][]0)).
Definition tuple_values:=[(1%nat,NormalizedInteger 32 Signless);(2%nat,NormalizedFloating Binary32)].
Definition tuple_body:=tuple_branch tuple_values.
Definition tuple_env:type_environment:=fun id=>match id with 0%nat=>Some(ScalarType(Integer W1))|1%nat=>Some(ScalarType(Integer W32))|2%nat=>Some(FloatingType Binary32)|_=>None end.
Example tuple_scalar_shape:normalized_tuple_if_shapeb tuple_header=true.
Proof. reflexivity. Qed.
Example tuple_scalar_decode:match decode_normalized_instruction Index64 tuple_env
 (NormalizedIfInstruction tuple_header tuple_body tuple_body)with
 |Some(IfInstruction 0 [3;4][ScalarType(Integer W32);FloatingType Binary32]_ _,_)=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example tuple_scalar_print:match normalized_print_instruction(NormalizedIfInstruction tuple_header tuple_body tuple_body)with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example tuple_bad_return_type:decode_normalized_instruction Index64 tuple_env
 (NormalizedIfInstruction tuple_header tuple_body(tuple_branch[(1%nat,NormalizedInteger 32 Signless);(1%nat,NormalizedInteger 32 Signless)]))=None.
Proof. vm_compute;reflexivity. Qed.
Example tuple_bad_condition:normalized_tuple_if_shapeb(tuple_op "scf.if"[(0%nat,NormalizedInteger 32 Signless)]tuple_results[]2)=false.
Proof. reflexivity. Qed.
Example tuple_extra_attributes:normalized_tuple_if_shapeb(tuple_op "scf.if"[(0%nat,NormalizedInteger 1 Signless)]tuple_results[("unchecked",UnsupportedAttribute "unchecked")]2)=false.
Proof. reflexivity. Qed.
Example tuple_memref_result:normalized_tuple_if_shapeb(tuple_op "scf.if"[(0%nat,NormalizedInteger 1 Signless)]
 [(3%nat,NormalizedMemref 32 GlobalSpace[Some 1%Z]NormalizedIdentity);(4%nat,NormalizedFloating Binary32)][]2)=false.
Proof. reflexivity. Qed.
Example tuple_store_branch_refused:normalized_readonly_regionb(NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}
 (NormalizedDo(NormalizedPrimitiveInstruction(tuple_op "memref.store"[][][]0))
 (NormalizedEnd(tuple_op "scf.yield" tuple_values[][]0))))=false.
Proof. reflexivity. Qed.

Example tuple_readonly_identity_queries:forallb normalized_readonly_primitiveb
 (map(fun name=>tuple_op name[][][]0)["gpu.thread_id";"gpu.block_id";"gpu.block_dim";"gpu.grid_dim"])=true.
Proof. reflexivity. Qed.
