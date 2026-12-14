From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Resources Visibility.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref RankedLayout LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering AddressBinding
  FiniteMemory StaticAttributions AttributedInvocation LaunchCoverage Progress CollectiveRank MemoryEquivalence BlockCommutation OperationalConfluence OwnershipFrontier PhaseSchedule.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.machine Require Import PhaseAdmission NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.acceptance Require Import BaselineContracts.
From Kcert.Spec.profiles.a100_v0 Require Import Minimum.
From Kcert.Test.ir Require Import BarrierRegression InvocationRegression AttributedInvocationRegression ResourceRegression BaselineRegression NormalizedPrimitiveRegression NormalizedStructuredRegression NormalizedDeclarationsRegression EventCommutationRegression OrderingRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition target:=a100_default_target "minimum-test-device".
Definition selector:= {|selector_module:="device";selector_function:="kernel"|}.
Definition global_type:=NormalizedMemref 32 GlobalSpace [Some 4%Z] NormalizedIdentity.
Definition workgroup_type:=NormalizedMemref 32 WorkgroupSpace [Some 4%Z] NormalizedIdentity.
Definition private_type:=NormalizedMemref 32 PrivateSpace [Some 4%Z] NormalizedIdentity.
Definition parameters:=[(0%nat,NormalizedIndex);(1%nat,ni32);(2%nat,global_type)].
Definition block_args:=parameters++[(6%nat,workgroup_type);(7%nat,private_type)].
Definition primitive name operands results attrs next:=NormalizedDo (NormalizedPrimitiveInstruction (source name operands results attrs)) next.
Definition thread_id next:=primitive "gpu.thread_id" [] [(3%nat,NormalizedIndex)] [("dimension",DimensionAttribute AxisX)] next.
Definition store view ty value index next:=primitive "memref.store" [(value,ni32);(view,ty);(index,NormalizedIndex)] [] [] next.
Definition load view ty index next:=primitive "memref.load" [(view,ty);(index,NormalizedIndex)] [(8%nat,ni32)] [] next.
Definition private_body:=region block_args (store 7 private_type 1 0 (load 7 private_type 0 (thread_id (store 2 global_type 8 3 (ending "gpu.return" []))))).
Definition shared_body:=region block_args (thread_id (store 6 workgroup_type 1 3
  (NormalizedDo (NormalizedPrimitiveInstruction {|primitive_name:="gpu.barrier";primitive_operands:=[];primitive_results:=[];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=7%N|})
    (load 6 workgroup_type 0 (store 2 global_type 8 3 (ending "gpu.return" [])))))).
Definition module_for body attrs:=root None [("gpu.container_module",UnitDeclaration)] [GpuModuleItem
  (gpu_module "device" [] [simple_function "gpu.func" "kernel" parameters [] [(6%nat,workgroup_type)] [(7%nat,private_type)] attrs body])].
Definition input : normalized_invocation_input := {|input_shape:=BarrierRegression.shape;input_contexts:=AttributedInvocationRegression.contexts;
 input_values:=InvocationRegression.values;input_caller:=InvocationRegression.caller;input_instances:=AttributedInvocationRegression.instances|}.
Definition receipt function digest:=BaselineRegression.receipt (a100_selection "minimum-test-device") function digest ResourceRegression.two_thread.
Definition prepare body attrs who actual:=prepare_normalized_invocation target (module_for body attrs) who actual 0 "minimum-binary" (receipt "kernel" "minimum-binary").
Definition accepted_prepare body attrs who actual:=match prepare body attrs who actual with Returned _=>true | _=>false end.
Definition run fuel body attrs who actual:=execute_normalized_invocation fuel target (module_for body attrs) who actual 0 "minimum-binary" (receipt "kernel" "minimum-binary").
Definition observe (result:execution_outcome (list barrier_action*(barrier_state*list machine_event))):=bind_execution result (fun '(_,payload)=>AttributedInvocationRegression.observe (Returned payload)).
Example exact_typed_invocation_initializes : accepted_prepare private_body kernel_attrs selector input=true.
Proof. vm_compute;reflexivity. Qed.
Example decoded_signature_body_and_scratch_execute_private_dataflow : observe (run 12 private_body kernel_attrs selector input)=
 Returned (Some (true,Some 42%Z,Some 42%Z),[Some false;Some false;Some false],6%nat).
Proof. vm_compute;reflexivity. Qed.
Example decoded_barrier_executes_shared_dataflow_and_retirement : observe (run 20 shared_body kernel_attrs selector input)=
 Returned (Some (true,Some 42%Z,Some 42%Z),[Some false;Some false;Some false],7%nat).
Proof. vm_compute;reflexivity. Qed.
Example known_launch_assertions_match_the_bound_plan : accepted_prepare shared_body
 (kernel_attrs++[("known_block_size",dims 2 1 1);("known_grid_size",dims 1 1 1)]) selector input=true.
Proof. vm_compute;reflexivity. Qed.
Example known_block_assertion_mismatch : accepted_prepare shared_body (kernel_attrs++[("known_block_size",dims 32 1 1)]) selector input=false.
Proof. vm_compute;reflexivity. Qed.
Example known_grid_assertion_mismatch : accepted_prepare shared_body (kernel_attrs++[("known_grid_size",dims 2 1 1)]) selector input=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_module_scope_rejected : accepted_prepare private_body kernel_attrs {|selector_module:="other";selector_function:="kernel"|} input=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_function_scope_rejected : accepted_prepare private_body kernel_attrs {|selector_module:="device";selector_function:="other"|} input=false.
Proof. vm_compute;reflexivity. Qed.
Definition changed_input contexts values caller instances : normalized_invocation_input :=
 {|input_shape:=BarrierRegression.shape;input_contexts:=contexts;input_values:=values;input_caller:=caller;input_instances:=instances|}.
Example incomplete_grid_rejected : accepted_prepare private_body kernel_attrs selector
 (changed_input (firstn 1 AttributedInvocationRegression.contexts) InvocationRegression.values InvocationRegression.caller AttributedInvocationRegression.instances)=false.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_scratch_rejected : accepted_prepare private_body kernel_attrs selector
 (changed_input AttributedInvocationRegression.contexts InvocationRegression.values InvocationRegression.caller (firstn 2 AttributedInvocationRegression.instances))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_actual_argument_types_rejected : accepted_prepare private_body kernel_attrs selector
 (changed_input AttributedInvocationRegression.contexts [ScalarBinding (Bits Index 0);ScalarBinding (Bits (Integer W8) 42);MemrefBinding (BarrierRegression.view 9 GlobalDomain)] InvocationRegression.caller AttributedInvocationRegression.instances)=false.
Proof. vm_compute;reflexivity. Qed.
Example caller_poison_rejected : accepted_prepare private_body kernel_attrs selector
 (changed_input AttributedInvocationRegression.contexts [ScalarBinding (Poison Index);ScalarBinding (Bits (Integer W32) 42);MemrefBinding (BarrierRegression.view 9 GlobalDomain)] InvocationRegression.caller AttributedInvocationRegression.instances)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_binary_receipt_rejected : prepare_normalized_invocation target (module_for private_body kernel_attrs) selector input 0 "minimum-binary" (receipt "kernel" "other")=
 Unsupported "normalized target, launch assertions, or resource request".
Proof. vm_compute;reflexivity. Qed.
Example wrong_entry_receipt_rejected : prepare_normalized_invocation target (module_for private_body kernel_attrs) selector input 0 "minimum-binary" (receipt "other" "minimum-binary")=
 Unsupported "normalized target, launch assertions, or resource request".
Proof. vm_compute;reflexivity. Qed.
Example dynamic_shared_memory_rejected : prepare_normalized_invocation target (module_for private_body kernel_attrs) selector input 1 "minimum-binary" (receipt "kernel" "minimum-binary")=
 Unsupported "normalized target, launch assertions, or resource request".
Proof. vm_compute;reflexivity. Qed.
Example phase_fuel_exhaustion_remains_distinct : run 1 private_body kernel_attrs selector input=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Definition uninitialized_body:=region block_args (load 7 private_type 0 (ending "gpu.return" [])).
Example static_typing_does_not_admit_an_uninitialized_execution :
 run 4 uninitialized_body kernel_attrs selector input=Undefined "uninitialized byte read".
Proof. vm_compute;reflexivity. Qed.
Definition conflicting_body:=region block_args (store 6 workgroup_type 1 0 (ending "gpu.return" [])).
Example conflicting_phase_writes_rejected_by_the_trace_checker : run 6 conflicting_body kernel_attrs selector input=
 Unsupported "source phase completion or byte trace".
Proof. vm_compute;reflexivity. Qed.
Example check_entry_scalar_types : check_entry_environment Index64 [0]%nat [ScalarType (Integer W32)]
 (fun id=>if Nat.eqb id 0 then Some (ScalarBinding (Bits (Integer W32) 42)) else None)=true.
Proof. vm_compute;reflexivity. Qed.
Example check_entry_missing_binding : check_entry_environment Index64 [0]%nat [ScalarType (Integer W32)] (fun _=>None)=false.
Proof. vm_compute;reflexivity. Qed.
Example check_entry_wrong_scalar_type : check_entry_environment Index64 [0]%nat [ScalarType (Integer W32)] (fun _=>Some (ScalarBinding (Bits (Integer W8) 42)))=false.
Proof. vm_compute;reflexivity. Qed.
Example typed_initialization_uses_the_a100_index_width : forall prepared,prepare private_body kernel_attrs selector input=Returned prepared ->
 region_typed Index64 (decoded_local_environment (decoded_function_region (prepared_kernel prepared))) ReturnExit [] (decoded_body (decoded_function_region (prepared_kernel prepared))).
Proof. intros;eapply a100_minimum_prepared_typed;exact H. Qed.
Example successful_a100_preparation_excludes_dynamic_scratch : forall dynamic prepared,
 prepare_normalized_invocation target (module_for private_body kernel_attrs) selector input dynamic "minimum-binary" (receipt "kernel" "minimum-binary")=Returned prepared -> dynamic=0%Z.
Proof. intros;eapply a100_minimum_no_dynamic_scratch;exact H. Qed.
Definition call entry shape dynamic mappings : native_call := {|native_entry:=entry;native_shape:=shape;native_dynamic:=dynamic;native_argument_bytes:=[];native_mappings:=mappings|}.
Definition native:=call "kernel" BarrierRegression.shape 0 (listed_bindings InvocationRegression.caller).
Example native_call_header_binds_exact_mappings : native_call_binding_check selector input 0 native=true.
Proof. vm_compute;reflexivity. Qed.
Example wrong_native_entry : native_call_binding_check selector input 0 (call "other" BarrierRegression.shape 0 (native_mappings native))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_native_geometry : native_call_binding_check selector input 0 (call "kernel" InvocationRegression.single 0 (native_mappings native))=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_native_dynamic_storage : native_call_binding_check selector input 0 (call "kernel" BarrierRegression.shape 1 (native_mappings native))=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_native_mapping : native_call_binding_check selector input 0 (call "kernel" BarrierRegression.shape 0 [])=false.
Proof. vm_compute;reflexivity. Qed.
Example different_virtual_mapping_rejected : native_call_binding_check selector input 0
 (call "kernel" BarrierRegression.shape 0 [{|mapping_allocation:=9%nat;mapping_virtual_base:=8192%Z|}])=false.
Proof. vm_compute;reflexivity. Qed.
Example caller_projection_keeps_caller_allocation : caller_result input BarrierRegression.memory 9%nat=BarrierRegression.memory 9%nat.
Proof. vm_compute;reflexivity. Qed.
Example caller_projection_removes_scratch_allocation : caller_result input BarrierRegression.memory 8%nat=None.
Proof. vm_compute;reflexivity. Qed.
Example empty_source_contract_cannot_supply_admission : forall source selector dynamic digest receipt,
 admitted_source_family target source selector dynamic digest receipt (fun _=>False) -> False.
Proof. intros source who dynamic digest proof_receipt family;destruct (family_nonempty _ _ _ _ _ _ _ family) as [actual H];exact H. Qed.

Definition overlapping_layout : memref_descriptor := {|view_allocation:=9%nat;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0%Z;view_extents:=[2;2]%Z;view_strides:=[1;1]%Z|}.
Example positive_strides_alone_do_not_prove_mlir_layout_injectivity :
 descriptor_shape_check Index64 overlapping_layout=true /\ ~descriptor_injective overlapping_layout.
Proof.
 split;[vm_compute;reflexivity|]. intros H.
 specialize (H [1;0]%Z [0;1]%Z eq_refl eq_refl eq_refl);discriminate.
Qed.
Example identity_layout_has_injective_in_bounds_indices : descriptor_injective (BarrierRegression.view 9 GlobalDomain).
Proof. apply identity_descriptor_injective;split;[vm_compute;reflexivity|vm_compute;reflexivity]. Qed.
Example completed_publication_supplies_the_source_phase_condition :
 phase_ordered_trace [MemoryEvent OrderingRegression.write0;PublicationEvent OrderingRegression.publication;MemoryEvent OrderingRegression.read1].
Proof. apply check_phase_ordered_trace_spec;reflexivity. Qed.
Example an_unpublished_cross_thread_conflict_fails_the_source_phase_condition :
 ~phase_ordered_trace [MemoryEvent OrderingRegression.write0;MemoryEvent OrderingRegression.read1].
Proof. intros H;apply check_phase_ordered_trace_spec in H;discriminate. Qed.

Definition trace_memory_check entries:=bind_execution (run 20 shared_body kernel_attrs selector input)
 (fun '(_,(_,events))=>Returned (check_finite_trace Index64 (settings_memory (baseline_settings target (input_shape input))) entries events)).
Example shared_visibility_uses_the_initial_extended_memory : trace_memory_check (prepared_entries input)=Returned true.
Proof. vm_compute;reflexivity. Qed.
Example caller_memory_alone_cannot_validate_owned_scratch_accesses : trace_memory_check (input_caller input)=Returned false.
Proof. vm_compute;reflexivity. Qed.
