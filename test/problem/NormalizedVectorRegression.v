(** Typed group and guarded printer cases. Grouped-loop admission is separate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StaticTypes NormalizedTypes
  NormalizedPrimitive NormalizedVector NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage VectorTransport.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.profiles.a100_v0 Require Import Vector.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.

Definition vector_test_view:=NormalizedFloatingMemref Binary32 GlobalSpace [Some 8] NormalizedIdentity.
Definition vector_test_lanes:lane_four nat:=
  {|lane_zero:=10%nat;lane_one:=11%nat;lane_two:=12%nat;lane_three:=13%nat|}.
Definition vector_test_group mode view kind lanes base : normalized_vector_transport:=
  {|normalized_vector_mode:=mode;normalized_vector_kind:=kind;normalized_vector_view:=0;
    normalized_vector_view_type:=view;normalized_vector_index:=2;normalized_vector_lanes:=lanes;
    normalized_vector_fresh_base:=base|}.
Definition vector_test_load:=vector_test_group NormalizedVectorLoad vector_test_view
  (FloatingStorage Binary32) vector_test_lanes 20.
Definition vector_test_env view:=match decode_normalized_type Index64 view with
  | Some ty=>extend_type (extend_type empty_type_environment 0 ty) 2 (ScalarType Index)
  | None=>empty_type_environment end.
Definition vector_test_decode transport:=match decode_normalized_vector_transport Index64
  (vector_test_env (normalized_vector_view_type transport)) transport with Some _=>true | None=>false end.
Example typed_load_expands : vector_test_decode vector_test_load=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_load_results_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  vector_test_view (FloatingStorage Binary32)
  {|lane_zero:=10%nat;lane_one:=10%nat;lane_two:=12%nat;lane_three:=13%nat|} 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example existing_index_collision_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  vector_test_view (FloatingStorage Binary32) vector_test_lanes 2)=false.
Proof. vm_compute;reflexivity. Qed.
Example existing_view_collision_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  vector_test_view (FloatingStorage Binary32) vector_test_lanes 0)=false.
Proof. vm_compute;reflexivity. Qed.
Example lane_result_collision_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  vector_test_view (FloatingStorage Binary32) vector_test_lanes 10)=false.
Proof. vm_compute;reflexivity. Qed.
Example strided_group_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref Binary32 GlobalSpace [Some 8] (NormalizedStrided (Some 0) [Some 1]))
  (FloatingStorage Binary32) vector_test_lanes 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_space_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  (NormalizedFloatingMemref Binary32 WorkgroupSpace [Some 8] NormalizedIdentity)
  (FloatingStorage Binary32) vector_test_lanes 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example narrow_element_rejected : vector_test_decode (vector_test_group NormalizedVectorLoad
  (NormalizedMemref 16 GlobalSpace [Some 8] NormalizedIdentity)
  (IntegerStorage Store16) vector_test_lanes 20)=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_and_short_span_rejected :
  map (normalized_vector_native_guard a100_vector_transport_capabilities 4096 0) [0;1;2;3]=[false;false;false;false].
Proof. vm_compute;reflexivity. Qed.
Example complete_and_incomplete_last_span :
  map (fun index=>normalized_vector_native_guard a100_vector_transport_capabilities 4096 index 8)
    [0;4;5;8]=[true;true;false;false].
Proof. vm_compute;reflexivity. Qed.
Example distinct_actual_view_residues :
  normalized_vector_native_guard a100_vector_transport_capabilities 4100 0 8=false /\
  normalized_vector_native_guard a100_vector_transport_capabilities 4104 0 8=false.
Proof. split;reflexivity. Qed.
Example wrapped_32_bit_addresses :
  normalized_vector_wrapped_native_guard 32 a100_vector_transport_capabilities (2^32+4096) 4 8=true /\
  normalized_vector_wrapped_native_guard 32 a100_vector_transport_capabilities (2^32+4100) 4 8=false.
Proof. vm_compute;split;reflexivity. Qed.
Example wrapped_64_bit_addresses :
  normalized_vector_wrapped_native_guard 64 a100_vector_transport_capabilities (2^64+4096) 4 8=true /\
  normalized_vector_wrapped_native_guard 64 a100_vector_transport_capabilities (2^64+4104) 4 8=false.
Proof. vm_compute;split;reflexivity. Qed.
Example negative_index_rejected : normalized_vector_native_guard a100_vector_transport_capabilities 4100 (-1) 8=false.
Proof. reflexivity. Qed.
Example missing_emission_capability_rejected :
  normalized_print_body_with_transport 64 None (NormalizedVectorDo vector_test_load
    (NormalizedEnd (normalized_vector_constant 100 0)))=None.
Proof. reflexivity. Qed.
Example guarded_load_is_serialized :
  match normalized_print_vector_transport 64 a100_checked_vector_transport_capabilities vector_test_load with
  | Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example guarded_store_is_serialized :
  match normalized_print_vector_transport 64 a100_checked_vector_transport_capabilities
    (vector_test_group NormalizedVectorStore vector_test_view (FloatingStorage Binary32) vector_test_lanes 30) with
  | Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example unsupported_native_pointer_width_rejected :
  normalized_print_vector_transport 32 a100_checked_vector_transport_capabilities vector_test_load=None.
Proof. reflexivity. Qed.
Definition vector_test_large_alignment :=
  {|vector_supported_shapes:=vector_supported_shapes a100_vector_transport_capabilities;
    vector_required_alignment:=2^65;vector_storage_layout:=ContiguousLaneStorage;
    vector_element_order:=UnspecifiedElementOrder;vector_atomicity_guarantee:=ScalarElementGuarantees|}.
Example oversized_alignment_rejected :
  match check_vector_transport_capabilities vector_test_large_alignment with
  | Some checked=>normalized_print_vector_transport 64 checked vector_test_load
  | None=>None end=None.
Proof. vm_compute;reflexivity. Qed.
Example macro_names_unique : normalized_distinct_naturalsb [20%nat;30%nat;40%nat]=true.
Proof. reflexivity. Qed.
Example duplicate_macro_names_rejected : normalized_distinct_naturalsb [20%nat;30%nat;20%nat]=false.
Proof. reflexivity. Qed.
Example native_and_normalized_names_disjoint : normalized_vector_ssa vector_test_load "lane0"<>normalized_ssa 20.
Proof. apply normalized_vector_namespace_separate. Qed.

Definition vector_test_integer_view:=NormalizedMemref 32 GlobalSpace [Some 8] NormalizedIdentity.
Example integer_load_expands : vector_test_decode (vector_test_group NormalizedVectorLoad
  vector_test_integer_view (IntegerStorage Store32) vector_test_lanes 20)=true.
Proof. vm_compute;reflexivity. Qed.
Definition vector_test_return : normalized_primitive :=
  {|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];
    primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition vector_test_store view kind : normalized_vector_transport:=
  {|normalized_vector_mode:=NormalizedVectorStore;normalized_vector_kind:=kind;
    normalized_vector_view:=1;normalized_vector_view_type:=view;normalized_vector_index:=2;
    normalized_vector_lanes:=vector_test_lanes;normalized_vector_fresh_base:=30|}.
Definition vector_test_copy_body view kind := NormalizedVectorDo
  (vector_test_group NormalizedVectorLoad view kind vector_test_lanes 20)
  (NormalizedVectorDo (vector_test_store view kind) (NormalizedEnd vector_test_return)).
Definition vector_test_copy_region view kind:=NormalizedRegion
  {|normalized_block_count:=1;normalized_block_arguments:=[(0%nat,view);(1%nat,view);(2%nat,NormalizedIndex)];
    normalized_region_attributes:=[]|} (vector_test_copy_body view kind).
Definition vector_test_copy_function view kind : normalized_function:=
  {|function_operation:="gpu.func";function_symbol:="vector_transport_copy";
    function_parameters:=[(0%nat,view);(1%nat,view);(2%nat,NormalizedIndex)];function_returns:=[];
    function_workgroup:=[];function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];
    function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
    function_body:=vector_test_copy_region view kind|}.
Definition vector_test_envelope name : normalized_envelope_header:=
  {|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
    envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition vector_test_copy_module view kind : normalized_module:=
  {|module_header:=vector_test_envelope "builtin.module";module_symbol:=None;
    module_attributes:=[("gpu.container_module",UnitDeclaration)];
    module_items:=[GpuModuleItem {|gpu_module_header:=vector_test_envelope "gpu.module";
      gpu_module_symbol:="device";gpu_module_attributes:=[];
      gpu_module_functions:=[vector_test_copy_function view kind]|}]|}.
Definition vector_test_floating_copy:=vector_test_copy_module vector_test_view (FloatingStorage Binary32).
Definition vector_test_integer_copy:=vector_test_copy_module vector_test_integer_view (IntegerStorage Store32).
Example floating_load_then_store_is_typed :
  match decode_normalized_module Index64 vector_test_floating_copy with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example integer_load_then_store_is_typed :
  match decode_normalized_module Index64 vector_test_integer_copy with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition vector_test_floating_emission := print_normalized_module_checked_with_transport
  64 (Some a100_checked_vector_transport_capabilities) vector_test_floating_copy.
Definition vector_test_integer_emission := print_normalized_module_checked_with_transport
  64 (Some a100_checked_vector_transport_capabilities) vector_test_integer_copy.
Example complete_floating_copy_is_serialized :
  match vector_test_floating_emission with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example complete_integer_copy_is_serialized :
  match vector_test_integer_emission with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_printed_names_are_distinct :
  distinct_symbolsb (normalized_vector_module_names vector_test_floating_copy)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_printed_name_collision_rejected :
  distinct_symbolsb (map (normalized_vector_name 20) normalized_vector_native_roles ++
    map (normalized_vector_name 20) normalized_vector_native_roles)=false.
Proof. vm_compute;reflexivity. Qed.
