(** * Actual owned preparation and native resource binding. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Resources.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory StaticScratch StaticAttributions
  Interleaving Barrier CompactParticipants NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Framework Require Import SourceInputContract SourceFamily.
From Kcert.Analyses Require Import correspondence.OwnedEntryBindings.
From Kcert.Framework Require Import OwnedSourcePreparation.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition dims x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition shape:launch_shape:={|launch_grid:=dims 2 1 1;launch_block:=dims 2 1 1|}.
Definition target:=a100_floating_default_target "owned-stage-test-device".
Definition envelope name:normalized_envelope_header:={|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
  envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition partial_type:=NormalizedFloatingMemref Binary32 WorkgroupSpace[Some 32]NormalizedIdentity.
Definition flag_type:=NormalizedMemref 32 WorkgroupSpace[Some 32]NormalizedIdentity.
Definition returns:normalized_primitive:={|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];
  primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition body:=NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=[(5%nat,NormalizedIndex);
  (1000%nat,partial_type);(1001%nat,flag_type)];normalized_region_attributes:=[]|}(NormalizedEnd returns).
Definition kernel:normalized_function:={|function_operation:="gpu.func";function_symbol:="reduce";
  function_parameters:=[(5%nat,NormalizedIndex)];function_returns:=[];function_workgroup:=[(1000%nat,partial_type);(1001%nat,flag_type)];
  function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;function_extra_fields:=[];
  function_operands:=[];function_results:=[];function_body:=body|}.
Definition module:normalized_module:={|module_header:=envelope "builtin.module";module_symbol:=None;module_attributes:=[("gpu.container_module",UnitDeclaration)];
  module_items:=[GpuModuleItem{|gpu_module_header:=envelope "gpu.module";gpu_module_symbol:="device";gpu_module_attributes:=[];
    gpu_module_functions:=[kernel]|}]|}.
Definition selector:kernel_selector:={|selector_module:="device";selector_function:="reduce"|}.
Definition accepted target shape selector:=match certify_owned_source_preparation target module selector shape with Some _=>true|None=>false end.
Example actual_owned_preparation_is_statically_accepted:accepted target shape selector=true.
Proof. vm_compute;reflexivity. Qed.
Definition prepared:owned_source_preparation target module selector shape.
Proof.
  destruct(certify_owned_source_preparation target module selector shape)as[prepared|]eqn:E;[exact prepared|].
  pose proof actual_owned_preparation_is_statically_accepted as H;unfold accepted in H;rewrite E in H;discriminate.
Defined.
Example stale_selector_is_refused:accepted target shape {|selector_module:="device";selector_function:="old"|}=false.
Proof. vm_compute;reflexivity. Qed.
Example integer_target_refuses_fp32_scratch:accepted(a100_default_target "owned-stage-test-device")shape selector=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_grid_is_refused:accepted target {|launch_grid:=dims 0 1 1;launch_block:=dims 2 1 1|}selector=false.
Proof. vm_compute;reflexivity. Qed.
Definition object base value:byte_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=16;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some value|}.
Definition entry id base value:allocation_entry:={|entry_identity:=id;entry_allocation:=object base value;entry_virtual_base:=base|}.
Definition caller:=[entry 7 0 35;entry 99 64 36].
Definition values:=[ScalarBinding(Bits Index 7)].
Definition input:=serial_input values caller.
Definition returned {A}(outcome:execution_outcome A):=match outcome with Returned _=>true|_=>false end.
Definition empty_schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}.
Definition actual:=owned_source_input _ _ _ _ prepared input.
Definition initialize:=owned_source_prepare _ _ _ _ prepared input.
Example caller_values_are_exact:input_values actual=values.
Proof. reflexivity. Qed.
Example caller_table_is_exact:input_caller actual=caller.
Proof. reflexivity. Qed.
Example launch_shape_is_exact:input_shape actual=shape.
Proof. reflexivity. Qed.
Example all_four_threads_are_present:List.length(input_contexts actual)=4%nat.
Proof. vm_compute;reflexivity. Qed.
Example owned_instances_are_fresh:
  map(fun instance=>scratch_identity(instance_reservation instance))(input_instances actual)=[100%nat;101%nat;102%nat;103%nat].
Proof. vm_compute;reflexivity. Qed.
Example source_caller_has_no_scratch:input_instances input=[].
Proof. reflexivity. Qed.
Example actual_prepare_succeeds:returned initialize=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_pool_entry_signatures_are_checked:
  bind_execution initialize(fun invocation=>Returned(initial_bindings_check Index64(prepared_kernel invocation)(prepared_initial invocation)))=Returned true.
Proof. vm_compute;reflexivity. Qed.
Example caller_memory_has_actual_original_cells:
  bind_execution initialize(fun invocation=>Returned(option_map(fun allocation=>allocation_cells allocation 0)
    (collective_memory(prepared_initial invocation)7%nat)))=Returned(Some(Some 35)).
Proof. vm_compute;reflexivity. Qed.
Example owned_partial_cells_are_uninitialized:
  bind_execution initialize(fun invocation=>Returned(option_map(fun allocation=>allocation_cells allocation 0)
    (collective_memory(prepared_initial invocation)100%nat)))=Returned(Some None).
Proof. vm_compute;reflexivity. Qed.
Example owned_flags_are_uninitialized:
  bind_execution initialize(fun invocation=>Returned(option_map(fun allocation=>allocation_cells allocation 0)
    (collective_memory(prepared_initial invocation)101%nat)))=Returned(Some None).
Proof. vm_compute;reflexivity. Qed.
Example actual_output_domain_projection_excludes_scratch:
  bind_execution initialize(fun invocation=>Returned(caller_result input(collective_memory(prepared_initial invocation))100%nat))=Returned None.
Proof. vm_compute;reflexivity. Qed.
Example unchanged_caller_contract_accepts:
  check_input_contract Index64(source_contract_memory target)
    (map snd(decoded_function_parameters(owned_preparation_kernel _ _ _ _ prepared)))empty_schema values caller=true.
Proof. vm_compute;reflexivity. Qed.
Example all_accepted_callers_derive_preparation:forall original,
  owned_source_callers _ _ _ _ empty_schema prepared original ->exists invocation,
  owned_source_prepare _ _ _ _ prepared original=Returned invocation.
Proof. intros;apply owned_source_preparation_complete with(schema:=empty_schema);exact H. Qed.
Example every_prepared_caller_projection_is_preserved:forall invocation id,
  initialize=Returned invocation ->caller_result input(collective_memory(prepared_initial invocation))id=
    caller_result input(listed_memory caller)id.
Proof. intros;exact(owned_source_prepared_caller_projection target module selector shape prepared input invocation id H). Qed.
Definition usage:binary_resources:={|binary_registers_thread:=4;binary_allocated_registers_block:=8;
  binary_static_workgroup_bytes:=256;binary_local_bytes_thread:=0;binary_stack_bytes_thread:=0;binary_maximum_block_threads:=2|}.
Definition receipt digest function:resource_receipt:={|receipt_selection:=selected_identity target;receipt_function:=function;
  receipt_binary_digest:=digest;receipt_usage:=usage|}.
Example actual_native_resources_are_bound:
  owned_source_resource_check _ _ _ _ prepared "binary"(receipt "binary" "reduce")=true.
Proof. vm_compute;reflexivity. Qed.
Example stale_binary_digest_is_refused:
  owned_source_resource_check _ _ _ _ prepared "binary"(receipt "other" "reduce")=false.
Proof. vm_compute;reflexivity. Qed.
Example stale_native_function_is_refused:
  owned_source_resource_check _ _ _ _ prepared "binary"(receipt "binary" "old")=false.
Proof. vm_compute;reflexivity. Qed.
Example bound_actual_preparation_succeeds:
  returned(owned_source_bound_prepare _ _ _ _ prepared "binary"(receipt "binary" "reduce")input)=true.
Proof. vm_compute;reflexivity. Qed.
Example binding_preserves_the_exact_prepared_state:forall invocation,
  (owned_source_bound_prepare _ _ _ _ prepared "binary"(receipt "binary" "reduce")input=Returned invocation <->
    initialize=Returned invocation).
Proof. intros;apply owned_source_bind_prepare;exact actual_native_resources_are_bound. Qed.
