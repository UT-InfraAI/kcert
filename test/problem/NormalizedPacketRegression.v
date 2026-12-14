(** Typed expansion and guarded prototype emission cases. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StaticTypes NormalizedTypes
  NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedStructured NormalizedDeclarations NormalizedPacketExpansion.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage PacketTransport.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.profiles.a100_v0 Require Import Vector.
From Kcert.Emit Require Import NormalizedPrinter NormalizedPacketPrinter.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition packet_test_view:=NormalizedFloatingMemref Binary16 GlobalSpace [Some 32] NormalizedIdentity.
Definition packet_test_group mode view lanes base : normalized_fp16_packet :=
  {|fp16_packet_mode:=mode;fp16_packet_view:=0;fp16_packet_view_type:=view;
    fp16_packet_index:=2;fp16_packet_lanes:=lanes;fp16_packet_fresh_base:=base|}.
Definition packet_test_load:=packet_test_group NormalizedVectorLoad packet_test_view (seq 10 8) 20.
Definition packet_test_store : normalized_fp16_packet :=
  {|fp16_packet_mode:=NormalizedVectorStore;fp16_packet_view:=1;fp16_packet_view_type:=packet_test_view;
    fp16_packet_index:=2;fp16_packet_lanes:=seq 10 8;fp16_packet_fresh_base:=40|}.
Definition packet_test_env:=match decode_normalized_type Index64 packet_test_view with
  | Some ty=>extend_type (extend_type (extend_type empty_type_environment 0 ty) 1 ty) 2 (ScalarType Index)
  | None=>empty_type_environment end.
Definition packet_test_decode packet:=match decode_normalized_fp16_packet Index64 packet_test_env packet with
  | Some _=>true | None=>false end.
Example typed_half_load_expands : packet_test_decode packet_test_load=true.
Proof. vm_compute;reflexivity. Qed.
Example typed_half_copy_expands : match decode_normalized_primitive_sequence Index64 packet_test_env
  (fp16_packet_expansion packet_test_load++fp16_packet_expansion packet_test_store)%list with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example scalar_packet_shape_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view [10%nat] 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example short_packet_shape_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view (seq 10 7) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example long_packet_shape_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view (seq 10 9) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_half_results_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view (repeat 10%nat 8) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_index_collision_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view (seq 10 8) 2)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_view_collision_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view (seq 10 8) 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_lane_collision_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad packet_test_view (seq 10 8) 10)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_strided_view_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref Binary16 GlobalSpace [Some 32] (NormalizedStrided (Some 0) [Some 1])) (seq 10 8) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_shared_view_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref Binary16 WorkgroupSpace [Some 32] NormalizedIdentity) (seq 10 8) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_dynamic_extent_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref Binary16 GlobalSpace [None] NormalizedIdentity) (seq 10 8) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_rank_two_view_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref Binary16 GlobalSpace [Some 4;Some 8] NormalizedIdentity) (seq 10 8) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example half_kind_mismatch_rejected : packet_test_decode (packet_test_group NormalizedVectorLoad
  (NormalizedMemref 16 GlobalSpace [Some 32] NormalizedIdentity) (seq 10 8) 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example single_half_source_store_needs_bound_values : packet_test_decode packet_test_store=false.
Proof. vm_compute;reflexivity. Qed.
Example half_load_is_serialized : match print_normalized_fp16_packet 64 a100_checked_vector_transport_capabilities packet_test_load with
  | Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example half_native_pointer_width_rejected : print_normalized_fp16_packet 32 a100_checked_vector_transport_capabilities packet_test_load=None.
Proof. vm_compute;reflexivity. Qed.
Definition packet_test_legacy_capabilities : vector_transport_capabilities :=
  {|vector_supported_shapes:=[a100_vector_four_integer_shape;a100_vector_four_floating_shape];vector_required_alignment:=16;
    vector_storage_layout:=ContiguousLaneStorage;vector_element_order:=UnspecifiedElementOrder;
    vector_atomicity_guarantee:=ScalarElementGuarantees|}.
Example half_missing_capability_rejected : match check_vector_transport_capabilities packet_test_legacy_capabilities with
  | Some checked=>print_normalized_fp16_packet 64 checked packet_test_load | None=>None end=None.
Proof. vm_compute;reflexivity. Qed.
Example half_actual_shape_admitted : vector_transport_supportedb a100_vector_transport_capabilities fp16_packet_shape=true.
Proof. reflexivity. Qed.
Example four_half_shape_rejected : vector_transport_supportedb a100_vector_transport_capabilities
  {|transport_width:=4;transport_kind:=FloatingStorage Binary16;transport_space:=GlobalSpace|}=false.
Proof. reflexivity. Qed.
Example eight_fp32_shape_rejected : vector_transport_supportedb a100_vector_transport_capabilities
  {|transport_width:=8;transport_kind:=FloatingStorage Binary32;transport_space:=GlobalSpace|}=false.
Proof. reflexivity. Qed.
Example half_workgroup_shape_rejected : vector_transport_supportedb a100_vector_transport_capabilities
  {|transport_width:=8;transport_kind:=FloatingStorage Binary16;transport_space:=WorkgroupSpace|}=false.
Proof. reflexivity. Qed.
Example half_packet_has_fourteen_fresh_arithmetic_ids : fp16_packet_arithmetic_ids packet_test_load=seq 20 14.
Proof. reflexivity. Qed.
Example half_packet_scalar_expansion_has_twenty_two_ops : List.length (fp16_packet_expansion packet_test_load)=22%nat.
Proof. reflexivity. Qed.
Example half_native_names_separate : fp16_packet_ssa packet_test_load "lane0"<>normalized_ssa 20.
Proof. apply fp16_packet_namespace_separate. Qed.
Definition packet_test_emission : option string :=
  match print_normalized_fp16_packet 64 a100_checked_vector_transport_capabilities packet_test_load,
    print_normalized_fp16_packet 64 a100_checked_vector_transport_capabilities packet_test_store with
  | Some load,Some store=>Some (
    """builtin.module""() ({"++normalized_newline++
    "  ""gpu.module""() ({"++normalized_newline++
    "    ""gpu.func""() <{function_type = (memref<32xf16>, memref<32xf16>, index) -> ()}> ({"++normalized_newline++
    "      ^bb0(%v0: memref<32xf16>, %v1: memref<32xf16>, %v2: index):"++normalized_newline++
    load++store++"      ""gpu.return""() : () -> ()"++normalized_newline++
    "    }) {gpu.kernel, workgroup_attributions = 0 : i64, sym_name = ""fp16_packet_copy""} : () -> ()"++normalized_newline++
    "  }) {sym_name = ""device""} : () -> ()"++normalized_newline++
    "}) {gpu.container_module} : () -> ()"++normalized_newline)
  | _,_=>None end.
Example half_copy_fixture_is_serialized : match packet_test_emission with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

(** Public AST nodes retain the same decoded scalar program. *)
Definition packet_public_return : normalized_primitive :=
  {|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];
    primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition packet_public_body := NormalizedPacketDo packet_test_load
  (NormalizedPacketDo packet_test_store (NormalizedEnd packet_public_return)).
Definition packet_public_region := NormalizedRegion
  {|normalized_block_count:=1;normalized_block_arguments:=[(0%nat,packet_test_view);(1%nat,packet_test_view);(2%nat,NormalizedIndex)];
    normalized_region_attributes:=[]|} packet_public_body.
Definition packet_public_function : normalized_function :=
  {|function_operation:="gpu.func";function_symbol:="packet_copy";
    function_parameters:=[(0%nat,packet_test_view);(1%nat,packet_test_view);(2%nat,NormalizedIndex)];
    function_returns:=[];function_workgroup:=[];function_private:=[];
    function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;
    function_extra_fields:=[];function_operands:=[];function_results:=[];function_body:=packet_public_region|}.
Definition packet_public_envelope name : normalized_envelope_header :=
  {|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
    envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition packet_public_module : normalized_module :=
  {|module_header:=packet_public_envelope "builtin.module";module_symbol:=None;
    module_attributes:=[("gpu.container_module",UnitDeclaration)];
    module_items:=[GpuModuleItem {|gpu_module_header:=packet_public_envelope "gpu.module";
      gpu_module_symbol:="device";gpu_module_attributes:=[];gpu_module_functions:=[packet_public_function]|}]|}.
Example packet_ast_copy_is_typed :
  match decode_normalized_module Index64 packet_public_module with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_ast_body_erasure_is_exact :
  decode_normalized_body Index64 packet_test_env KernelTerminator [] packet_public_body=
  decode_normalized_body Index64 packet_test_env KernelTerminator [] (normalized_transport_scalar_body packet_public_body).
Proof. vm_compute;reflexivity. Qed.
Example packet_ast_copy_prints_with_checked_capability :
  match print_normalized_module_checked_with_transport 64 (Some a100_checked_vector_transport_capabilities)
    packet_public_module with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_ast_copy_requires_capability : print_normalized_module_checked packet_public_module=None.
Proof. vm_compute;reflexivity. Qed.
Example packet_ast_native_names_are_distinct : distinct_symbolsb (normalized_packet_module_names packet_public_module)=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_native_name_reuse_is_rejected :
  distinct_symbolsb (map (fp16_packet_name 20) normalized_packet_native_roles ++
    map (fp16_packet_name 20) normalized_packet_native_roles)=false.
Proof. vm_compute;reflexivity. Qed.
Example packet_and_vector_native_names_are_separate : forall packet_role transport vector_role,
  fp16_packet_ssa packet_test_load packet_role<>normalized_vector_ssa transport vector_role.
Proof. apply fp16_packet_vector_namespace_separate. Qed.

(** Mapping retains packet AST nodes; independent decoding checks their scalar form. *)
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.loop_parallelize Require Import Rewrite.
Definition packet_loop_yield : normalized_primitive :=
  {|primitive_name:="scf.yield";primitive_operands:=[];primitive_results:=[];
    primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition packet_loop_body := NormalizedPacketDo packet_test_load
  (NormalizedPacketDo packet_test_store (NormalizedEnd packet_loop_yield)).
Definition packet_loop_region := NormalizedRegion
  {|normalized_block_count:=1;normalized_block_arguments:=[(3%nat,NormalizedIndex)];
    normalized_region_attributes:=[]|} packet_loop_body.
Definition packet_loop_header : normalized_primitive :=
  {|primitive_name:="scf.for";primitive_operands:=[(4%nat,NormalizedIndex);(6%nat,NormalizedIndex);(5%nat,NormalizedIndex)];
    primitive_results:=[];primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=0|}.
Example packet_loop_is_straight : normalized_rewrite_straight_body packet_loop_body=true.
Proof. vm_compute;reflexivity. Qed.
Example packet_loop_shape_is_supported : parallel_loop_supported [(4%nat,0);(5%nat,1)]
  packet_loop_header packet_loop_region (NormalizedEnd packet_public_return)=true.
Proof. vm_compute;reflexivity. Qed.
Example mapped_loop_retains_both_packet_nodes :
  option_map (parallel_body_instruction_at 7)
    (parallel_mapped_loop 54 packet_loop_header packet_loop_region (NormalizedEnd packet_public_return))=
  Some (Some (NormalizedForInstruction
    {|primitive_name:="scf.for";primitive_operands:=[(59%nat,NormalizedIndex);(6%nat,NormalizedIndex);(60%nat,NormalizedIndex)];
      primitive_results:=[];primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=0|} packet_loop_region)).
Proof. vm_compute;reflexivity. Qed.
Example packet_scan_includes_last_store_prefix_id :
  fold_right Nat.max 0%nat (normalized_rewrite_body_ids packet_loop_body)=53%nat.
Proof. vm_compute;reflexivity. Qed.
Example short_packet_cannot_pass_mapping_filter : normalized_rewrite_straight_body
  (NormalizedPacketDo (packet_test_group NormalizedVectorLoad packet_test_view (seq 10 7) 20)
    (NormalizedEnd packet_loop_yield))=false.
Proof. vm_compute;reflexivity. Qed.
Example shared_packet_cannot_pass_mapping_filter : normalized_rewrite_straight_body
  (NormalizedPacketDo (packet_test_group NormalizedVectorLoad
    (NormalizedFloatingMemref Binary16 WorkgroupSpace [Some 32] NormalizedIdentity) (seq 10 8) 20)
    (NormalizedEnd packet_loop_yield))=false.
Proof. vm_compute;reflexivity. Qed.
Example packet_loop_return_cannot_replace_yield : normalized_rewrite_straight_body packet_public_body=false.
Proof. vm_compute;reflexivity. Qed.
Example packet_loop_nested_control_stays_outside_filter : normalized_rewrite_straight_body
  (NormalizedDo (NormalizedForInstruction packet_loop_header packet_loop_region)
    (NormalizedEnd packet_loop_yield))=false.
Proof. vm_compute;reflexivity. Qed.

Definition packet_test_bfloat_load := packet_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref BFloat16 GlobalSpace [Some 32] NormalizedIdentity) (seq 10 8) 20.
Example bfloat_load_transport_supported :
  fp16_packet_shapeb packet_test_bfloat_load=true /\
  vector_transport_supportedb a100_vector_transport_capabilities (fp16_packet_shape_for BFloat16)=true.
Proof. split; reflexivity. Qed.
Example bfloat_load_is_serialized :
  match print_normalized_fp16_packet 64 a100_checked_vector_transport_capabilities packet_test_bfloat_load with
  | Some _=>true | None=>false end=true.
Proof. vm_compute; reflexivity. Qed.
