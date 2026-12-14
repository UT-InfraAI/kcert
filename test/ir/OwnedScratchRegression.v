(** * Deterministic workgroup construction and actual attributed invocation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding FiniteMemory KernelArguments
  StaticScratch StaticAttributions LaunchContext Interleaving Barrier Trace Invocation AttributedInvocation CompactParticipants NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout Launch Barrier.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition dims x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition shape:launch_shape:={|launch_grid:=dims 2 1 1;launch_block:=dims 2 1 1|}.
Definition settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=a100_byte_memory_config|}.
Definition decl id kind width format offset extents strides:static_attribution:=
  {|attribution_identity:=id;attribution_kind_id:=kind;attribution_element:=width;attribution_format:=format;
    attribution_offset:=offset;attribution_extents:=extents;attribution_strides:=strides|}.
Definition partials:=decl 1000 WorkgroupAttribution Store32(Some Binary32)0 [32] [1].
Definition flags:=decl 1001 WorkgroupAttribution Store8 None 0 [4] [1].
Definition declarations:=[partials;flags].
Definition plan:owned_workgroup_plan settings declarations.
Proof. constructor;vm_compute;reflexivity. Defined.
Definition object base value:byte_allocation:=
  {|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=16;allocation_live:=true;
    allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>Some value|}.
Definition entry id base value:allocation_entry:={|entry_identity:=id;entry_allocation:=object base value;entry_virtual_base:=base|}.
Definition caller:=[entry 7 0 35;entry 99 64 36].
Lemma caller_finite:check_finite_memory a100_byte_memory_config caller=true.
Proof. vm_compute;reflexivity. Qed.
Lemma caller_global:caller_globalsb caller=true.
Proof. reflexivity. Qed.
Definition realization:=realize_owned_workgroup settings declarations plan caller caller_finite caller_global.
Definition instances:=realized_owned_instances _ _ _ realization.
Definition entered:=listed_memory(invocation_entries caller instances).
Definition accepted_plan decls:=match certify_owned_workgroup_plan settings decls with Some _=>true|None=>false end.
Definition returned {A}(outcome:execution_outcome A):=match outcome with Returned _=>true|_=>false end.
Example the_actual_static_plan_is_certified:accepted_plan declarations=true.
Proof. vm_compute;reflexivity. Qed.
Example complete_physical_owners:List.length(owned_workgroup_owners shape)=4%nat.
Proof. vm_compute;reflexivity. Qed.
Example block_declarations_create_exactly_four_instances:List.length instances=4%nat.
Proof. vm_compute;reflexivity. Qed.
Example fresh_ids_follow_actual_caller_maximum:map(fun instance=>scratch_identity(instance_reservation instance))instances=[100;101;102;103]%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_decl_order_and_block_keys_are_retained:
  map(fun instance=>(instance_declaration instance,scratch_owner_id(instance_reservation instance)))instances=
    [(1000%nat,BlockScratch 0);(1001%nat,BlockScratch 0);(1000%nat,BlockScratch 1);(1001%nat,BlockScratch 1)].
Proof. vm_compute;reflexivity. Qed.
Example aligned_slots_keep_exact_declared_sizes:
  map(fun instance=>(scratch_abstract_base(instance_reservation instance),scratch_virtual_base(instance_reservation instance),
    scratch_byte_size(instance_reservation instance)))instances=[(0,0,128);(128,128,4);(0,0,128);(128,128,4)].
Proof. vm_compute;reflexivity. Qed.
Example exact_complete_typed_coverage:
  check_attribution_coverage Index64 a100_byte_memory_config declarations instances(owned_workgroup_owners shape)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_extended_memory_is_checked:
  check_scratch_extension a100_byte_memory_config caller(invocation_reservations instances)=true.
Proof. vm_compute;reflexivity. Qed.
Example caller_header_and_cells_are_preserved:entered 99%nat=Some(object 64 36).
Proof. vm_compute;reflexivity. Qed.
Example scratch_cells_are_uninitialized:
  map(fun id=>option_map(fun allocation=>allocation_cells allocation 0)(entered id))[100;101;102;103]%nat=
    [Some None;Some None;Some None;Some None].
Proof. vm_compute;reflexivity. Qed.
Example private_declarations_are_conservatively_refused:
  accepted_plan[decl 1000 PrivateAttribution Store32 None 0 [32] [1]]=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_decl_ids_are_refused:accepted_plan[partials;partials]=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_floating_storage_width_is_refused:
  accepted_plan[decl 1000 WorkgroupAttribution Store8(Some Binary32)0 [32] [1]]=false.
Proof. vm_compute;reflexivity. Qed.
Example nonzero_offset_does_not_hide_capacity_failure:
  accepted_plan[decl 1000 WorkgroupAttribution Store32 None 1 [32] [1]]=false.
Proof. vm_compute;reflexivity. Qed.
Example stride_holes_do_not_increase_actual_capacity:
  accepted_plan[decl 1000 WorkgroupAttribution Store32 None 0 [32] [2]]=false.
Proof. vm_compute;reflexivity. Qed.
Example negative_extents_are_refused:
  accepted_plan[decl 1000 WorkgroupAttribution Store32 None 0 [-1] [1]]=false.
Proof. vm_compute;reflexivity. Qed.
Example unrepresentable_static_byte_capacity_is_refused:
  accepted_plan[decl 1000 WorkgroupAttribution Store32 None 0 [2^62+1] [1]]=false.
Proof. vm_compute;reflexivity. Qed.
Example nonmonotone_caller_ids_still_determine_freshness:
  map(fun instance=>scratch_identity(instance_reservation instance))
    (owned_workgroup_instances a100_byte_memory_config shape declarations [entry 999 128 38;entry 1 0 35])=[1000;1001;1002;1003]%nat.
Proof. vm_compute;reflexivity. Qed.
Example unused_high_caller_id_is_not_shadowed:
  map(fun instance=>scratch_identity(instance_reservation instance))
    (owned_workgroup_instances a100_byte_memory_config shape declarations(caller++[entry 999 128 38]))=[1000;1001;1002;1003]%nat.
Proof. vm_compute;reflexivity. Qed.
Example empty_caller_uses_one_as_its_first_fresh_id:
  map(fun instance=>scratch_identity(instance_reservation instance))
    (owned_workgroup_instances a100_byte_memory_config shape declarations [])=[1;2;3;4]%nat.
Proof. vm_compute;reflexivity. Qed.
Definition returns:=RegionEnd ReturnExit [].
Definition parameters:list parameter:=[(5%nat,ScalarType Index)].
Definition values:=[ScalarBinding(Bits Index 7)].
Definition initial:=initialize_owned_invocation _ _ _ realization a100_barrier_capabilities returns parameters values.
Definition run schedule:=execute_owned_invocation _ _ _ realization a100_barrier_capabilities returns parameters values schedule.
Example actual_attributed_initialization_completes:returned initial=true.
Proof. vm_compute;reflexivity. Qed.
Example complete_initialized_pool_has_four_threads:
  bind_execution initial(fun state=>Returned(List.length(collective_threads state)))=Returned 4%nat.
Proof. vm_compute;reflexivity. Qed.
Example actual_initialization_keeps_global_values:
  bind_execution initial(fun state=>Returned(option_map(fun allocation=>allocation_cells allocation 0)(collective_memory state 7%nat)))=
    Returned(Some(Some 35)).
Proof. vm_compute;reflexivity. Qed.
Example actual_complete_return_execution_retires_scratch:
  bind_execution(run[AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3])
    (fun '(state,_)=>Returned(map(fun id=>option_map allocation_live(collective_memory state id))[100;101;102;103]%nat))=
      Returned[Some false;Some false;Some false;Some false].
Proof. vm_compute;reflexivity. Qed.
Example actual_complete_return_execution_frames_caller:
  bind_execution(run[AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3])
    (fun '(state,_)=>Returned(option_map(fun allocation=>allocation_cells allocation 0)(collective_memory state 99%nat)))=
      Returned(Some(Some 36)).
Proof. vm_compute;reflexivity. Qed.
Example incomplete_schedule_does_not_retire_and_return:run[AdvanceThread 0]=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example argument_arity_failure_is_preserved:
  initialize_owned_invocation _ _ _ realization a100_barrier_capabilities returns parameters []=Unsupported "kernel argument arity".
Proof. vm_compute;reflexivity. Qed.
Example fresh_ids_do_not_allow_shadowing_caller_ssa:
  initialize_owned_invocation _ _ _ realization a100_barrier_capabilities returns [(1000%nat,ScalarType Index)] values=
    Unsupported "SSA identifier already bound".
Proof. vm_compute;reflexivity. Qed.
Example empty_attributions_generate_no_instances:
  owned_workgroup_instances a100_byte_memory_config shape [] caller=[].
Proof. apply owned_workgroup_empty. Qed.
Example all_actual_generated_ids_are_fresh:forall instance,In instance instances ->
  ~In(scratch_identity(instance_reservation instance))(map entry_identity caller).
Proof. intros;eapply realized_owned_fresh;exact H. Qed.
Example every_actual_generated_id_is_unique:
  NoDup(map(fun instance=>scratch_identity(instance_reservation instance))instances).
Proof. apply realized_owned_unique. Qed.
Example arbitrary_caller_cells_are_framed_by_retirement:forall memory id,
  owned_caller_projection caller(retire_owned_memory _ _ _ realization memory)id=owned_caller_projection caller memory id.
Proof. intros;apply realized_owned_projection_retirement. Qed.
Definition envelope name:normalized_envelope_header:={|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
  envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition shared32:=NormalizedFloatingMemref Binary32 WorkgroupSpace[Some 32]NormalizedIdentity.
Definition shared4:=NormalizedMemref 8 WorkgroupSpace[Some 4]NormalizedIdentity.
Definition normalized_returns:normalized_primitive:={|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];
  primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition normalized_body:=NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=[(5%nat,NormalizedIndex);
  (1000%nat,shared32);(1001%nat,shared4)];normalized_region_attributes:=[]|}(NormalizedEnd normalized_returns).
Definition normalized_kernel:normalized_function:={|function_operation:="gpu.func";function_symbol:="reduce";
  function_parameters:=[(5%nat,NormalizedIndex)];function_returns:=[];function_workgroup:=[(1000%nat,shared32);(1001%nat,shared4)];
  function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;function_extra_fields:=[];
  function_operands:=[];function_results:=[];function_body:=normalized_body|}.
Definition module:normalized_module:={|module_header:=envelope "builtin.module";module_symbol:=None;module_attributes:=[("gpu.container_module",UnitDeclaration)];
  module_items:=[GpuModuleItem{|gpu_module_header:=envelope "gpu.module";gpu_module_symbol:="device";gpu_module_attributes:=[];
    gpu_module_functions:=[normalized_kernel]|}]|}.
Definition selector:kernel_selector:={|selector_module:="device";selector_function:="reduce"|}.
Definition accepted_candidate sel:=match certify_owned_candidate_plan settings module sel with Some _=>true|None=>false end.
Example actual_decoded_candidate_plan_is_accepted:accepted_candidate selector=true.
Proof. vm_compute;reflexivity. Qed.
Example stale_candidate_selector_is_refused:
  accepted_candidate {|selector_module:="device";selector_function:="old"|}=false.
Proof. vm_compute;reflexivity. Qed.
Example attribution_parameter_collision_is_statically_refused:
  owned_parameter_freshb[(1000%nat,ScalarType Index)]declarations=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_candidate_attributions_are_retained:
  match certify_owned_candidate_plan settings module selector with Some plan=>
    decoded_function_attributions(owned_candidate_kernel _ _ _ plan)|None=>[]end=declarations.
Proof. vm_compute;reflexivity. Qed.
Example actual_candidate_initializer_completes:
  match certify_owned_candidate_plan settings module selector with Some plan=>
    returned(initialize_owned_candidate _ _ _ plan caller caller_finite caller_global a100_barrier_capabilities values)|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition bad_shape:launch_shape:={|launch_grid:=dims 0 1 1;launch_block:=dims 2 1 1|}.
Definition bad_launch_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=bad_shape;settings_memory:=a100_byte_memory_config|}.
Example zero_grid_does_not_create_a_plan:
  match certify_owned_workgroup_plan bad_launch_settings declarations with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition zero_alignment_memory:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>0;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition zero_alignment_settings:interleaving_settings:={|settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=zero_alignment_memory|}.
Example nonpositive_alignment_does_not_create_a_plan:
  match certify_owned_workgroup_plan zero_alignment_settings declarations with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition empty_plan:owned_workgroup_plan settings [].
Proof. constructor;vm_compute;reflexivity. Defined.
Definition empty_realization:=realize_owned_workgroup settings []empty_plan caller caller_finite caller_global.
Example empty_owned_initializer_has_exact_legacy_result:
  initialize_owned_invocation _ _ _ empty_realization a100_barrier_capabilities returns parameters values=
    initialize_attributed_invocation settings a100_barrier_capabilities returns(materialize_participants shape CompleteLaunchParticipants)
      parameters values caller [] [].
Proof. apply initialize_owned_empty_specialization. Qed.
Example empty_owned_execution_has_exact_legacy_result:
  execute_owned_invocation _ _ _ empty_realization a100_barrier_capabilities returns parameters values
    [AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3]=
  execute_attributed_invocation settings a100_barrier_capabilities returns(materialize_participants shape CompleteLaunchParticipants)
    parameters values caller [] [] [AdvanceThread 0;AdvanceThread 1;AdvanceThread 2;AdvanceThread 3].
Proof. apply execute_owned_empty_specialization. Qed.
Definition bound_participants:=bind_execution(attach_arguments parameters values)(fun arguments=>
  attributed_participants(materialize_participants shape CompleteLaunchParticipants)arguments declarations instances).
Definition binding_allocation binding:=match binding with Some(MemrefBinding view)|Some(FloatingMemrefBinding _ view)=>Some(view_allocation view)|_=>None end.
Example actual_workgroup_bindings_share_only_within_their_block:
  bind_execution bound_participants(fun participants=>Returned(map(fun participant=>
    binding_allocation(participant_environment participant 1000%nat))participants))=
      Returned[Some 100%nat;Some 100%nat;Some 102%nat;Some 102%nat].
Proof. vm_compute;reflexivity. Qed.
Example every_actual_participant_keeps_caller_scalar:
  bind_execution bound_participants(fun participants=>Returned(map(fun participant=>participant_environment participant 5%nat)participants))=
    Returned[Some(ScalarBinding(Bits Index 7));Some(ScalarBinding(Bits Index 7));Some(ScalarBinding(Bits Index 7));Some(ScalarBinding(Bits Index 7))].
Proof. vm_compute;reflexivity. Qed.
Example checked_exact_capacity_is_the_typed_array_size:forall owner instance,
  lookup_instance instances(attribution_key partials owner)=Some instance ->scratch_byte_size(instance_reservation instance)=128.
Proof. intros;exact(owned_workgroup_exact_capacity settings declarations plan caller owner partials instance(or_introl eq_refl)H). Qed.

Example actual_fp32_buffer_binding_retains_its_format:
  bind_execution bound_participants(fun participants=>Returned(map(fun participant=>
    match participant_environment participant 1000%nat with Some(FloatingMemrefBinding format _)=>Some format|_=>None end)participants))=
      Returned[Some Binary32;Some Binary32;Some Binary32;Some Binary32].
Proof. vm_compute;reflexivity. Qed.
Example every_initialized_caller_projection_equals_the_original_input:forall state id,
  initial=Returned state ->owned_caller_projection caller(collective_memory state)id=owned_caller_projection caller(listed_memory caller)id.
Proof. intros;eapply initialize_owned_invocation_caller_projection;exact H. Qed.
