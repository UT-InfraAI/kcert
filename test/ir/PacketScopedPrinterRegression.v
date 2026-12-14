(** Actual decoded sibling packet regions may reuse local names. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.profiles.a100_v0 Require Import Vector.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
Definition scoped_packet_op name operands results attrs regions:normalized_primitive:={|
 primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
 primitive_attributes:=attrs;primitive_region_count:=regions;primitive_static_site:=0%N|}.
Definition scoped_packet_view:=NormalizedFloatingMemref Binary16 GlobalSpace[Some 64%Z]NormalizedIdentity.
Definition scoped_packet(mode:normalized_vector_memory_mode):normalized_fp16_packet:={|
 fp16_packet_mode:=mode;fp16_packet_view:=0;fp16_packet_view_type:=scoped_packet_view;
 fp16_packet_index:=1;fp16_packet_lanes:=[10;11;12;13;14;15;16;17];fp16_packet_fresh_base:=100|}.
Definition scoped_packet_end:=NormalizedEnd(scoped_packet_op "scf.yield"[][][]0).
Definition scoped_packet_region arguments body:=NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|}body.
Definition scoped_packet_loop body:=NormalizedForInstruction
 (scoped_packet_op "scf.for"[(1,NormalizedIndex);(2,NormalizedIndex);(2,NormalizedIndex)][][]1)
 (scoped_packet_region[(3,NormalizedIndex)]body).
Definition scoped_packet_word:=NormalizedPacketDo(scoped_packet NormalizedVectorLoad)scoped_packet_end.
Definition scoped_packet_siblings:=NormalizedDo(scoped_packet_loop scoped_packet_word)
 (NormalizedDo(scoped_packet_loop scoped_packet_word)(NormalizedEnd(scoped_packet_op "gpu.return"[][][]0))).
Definition scoped_packet_root body:=scoped_packet_region[(0,scoped_packet_view)]
 (NormalizedDo(NormalizedPrimitiveInstruction(scoped_packet_op "arith.constant"[][(1,NormalizedIndex)]
 [("value",IntegerLiteral 0%Z NormalizedIndex)]0))
 (NormalizedDo(NormalizedPrimitiveInstruction(scoped_packet_op "arith.constant"[][(2,NormalizedIndex)]
 [("value",IntegerLiteral 1%Z NormalizedIndex)]0))body)).
Definition scoped_packet_envelope name:normalized_envelope_header:={|
 envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
 envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition scoped_packet_module body:normalized_module:={|
 module_header:=scoped_packet_envelope "builtin.module";module_symbol:=None;
 module_attributes:=[("gpu.container_module",UnitDeclaration)];module_items:=[GpuModuleItem
 {|gpu_module_header:=scoped_packet_envelope "gpu.module";gpu_module_symbol:="device";gpu_module_attributes:=[];
 gpu_module_functions:=[{|function_operation:="gpu.func";function_symbol:="scoped_packet";
 function_parameters:=[(0,scoped_packet_view)];function_returns:=[];function_workgroup:=[];function_private:=[];
 function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;function_extra_fields:=[];
 function_operands:=[];function_results:=[];function_body:=scoped_packet_root body|}]|}]|}.
Definition scoped_packet_candidate:=scoped_packet_module scoped_packet_siblings.
Example packet_siblings_decode:match decode_normalized_module Index64 scoped_packet_candidate with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_sibling_scopes_are_unique:
 normalized_packet_scopes_check(normalized_packet_module_scopes scoped_packet_candidate)=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_legacy_flat_guard_remains_strict:
 print_normalized_module_checked_with_transport 64(Some a100_checked_vector_transport_capabilities)scoped_packet_candidate=None.
Proof. vm_compute;reflexivity. Qed.
Example packet_macro_renderer_accepts_sibling_scopes:
 match print_normalized_module_checked_with_macros 64(Some a100_checked_vector_transport_capabilities)false[false]""scoped_packet_candidate with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_duplicate_current_scope_refused:
 normalized_packet_scopes_check(normalized_packet_region_scopes[]
 (scoped_packet_region[](NormalizedPacketDo(scoped_packet NormalizedVectorLoad)
 (NormalizedPacketDo(scoped_packet NormalizedVectorLoad)scoped_packet_end))))=false.
Proof. vm_compute;reflexivity. Qed.
Example packet_parent_child_shadowing_refused:
 normalized_packet_scopes_check(normalized_packet_region_scopes[]
 (scoped_packet_region[](NormalizedPacketDo(scoped_packet NormalizedVectorLoad)
 (NormalizedDo(scoped_packet_loop scoped_packet_word)scoped_packet_end))))=false.
Proof. vm_compute;reflexivity. Qed.
Example packet_load_branch_readonly:normalized_readonly_bodyb scoped_packet_word=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_store_branch_refused:normalized_readonly_bodyb
 (NormalizedPacketDo(scoped_packet NormalizedVectorStore)scoped_packet_end)=false.
Proof. vm_compute;reflexivity. Qed.
