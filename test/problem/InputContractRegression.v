(** Caller facts are checked independently of source execution and result formulas. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory AccessEvents Ordering NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline MemoryLayout.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts.
From Kcert.Framework Require Import SourceInputContract.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition cfg:=a100_byte_memory_config.
Definition view id : memref_descriptor := {|view_allocation:=id;view_element:=Store32;view_space:=GlobalSpace;
  view_offset:=0;view_extents:=[4];view_strides:=[1]|}.
Definition constraints : memref_constraints := {|constraint_element:=Store32;constraint_space:=GlobalSpace;
  constraint_offset:=Some 0;constraint_extents:=[Some 4];constraint_strides:=[Some 1];constraint_identity:=true|}.
Definition signature:=[MemrefType constraints;MemrefType constraints;MemrefType constraints;ScalarType (Integer W32);ScalarType Index].
Definition values n:=[MemrefBinding (view 0);MemrefBinding (view 0);MemrefBinding (view 1);
  ScalarBinding (make_bits Index64 (Integer W32) (-7));ScalarBinding (Bits Index n)].
Definition allocation base initialized writable : byte_allocation := {|allocation_domain:=GlobalDomain;
  allocation_base:=base;allocation_size:=16;allocation_live:=true;allocation_readable:=true;
  allocation_writable:=writable;allocation_cells:=fun offset=>if (0<=?offset) && (offset<?initialized) then Some 0 else None|}.
Definition entry id object virtual : allocation_entry := {|entry_identity:=id;entry_allocation:=object;entry_virtual_base:=virtual|}.
Definition entries initialized:=[entry 0 (allocation 256 initialized false) 4096;entry 1 (allocation 512 0 true) 8192].
Definition prefix argument : initialized_region := {|initialized_start:=ContractViewOffset argument;
  initialized_length:=ContractScale 4 (ContractArgument 4)|}.
Definition buffer argument read write regions : buffer_requirement := {|buffer_argument:=argument;buffer_alignment:=4;
  buffer_readable:=read;buffer_writable:=write;buffer_initialized:=regions|}.
Definition schema : input_contract_schema := {|contract_scalars:=[{|scalar_argument:=4;scalar_lower:=0;scalar_upper:=4|}];
  contract_buffers:=[buffer 0 true false [prefix 0];buffer 1 true false [prefix 1];buffer 2 false true []];
  contract_separations:=[(0%nat,2%nat);(1%nat,2%nat)]|}.
Definition accepts n initialized:=check_input_contract Index64 cfg signature schema (values n) (entries initialized).
Example reader_arguments_can_alias : accepts 2 8=true.
Proof. vm_compute;reflexivity. Qed.
Example output_needs_no_initialized_bytes : accepts 4 16=true.
Proof. vm_compute;reflexivity. Qed.
Example only_the_declared_input_prefix_needs_initialization : accepts 1 4=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_read_byte_is_rejected : accepts 2 7=false.
Proof. vm_compute;reflexivity. Qed.
Example uninitialized_tail_is_not_a_read_guarantee : accepts 3 8=false.
Proof. vm_compute;reflexivity. Qed.
Example empty_input_regions_are_allowed : accepts 0 0=true.
Proof. vm_compute;reflexivity. Qed.
Example length_above_contract_limit_is_rejected : accepts 5 16=false.
Proof. vm_compute;reflexivity. Qed.
Example a_large_invalid_length_is_rejected_before_scanning : accepts (2^60) 16=false.
Proof. vm_compute;reflexivity. Qed.
Example a_negative_signed_index_is_rejected : accepts (2^64-1) 16=false.
Proof. vm_compute;reflexivity. Qed.
Example signed_integer_parameters_have_an_explicit_interpretation : argument_integer Index64 (values 2) 3=Some (-7).
Proof. vm_compute;reflexivity. Qed.
Example scalar_poison_is_rejected_even_without_a_range_clause :
  check_input_contract Index64 cfg [ScalarType (Integer W32)]
    {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|} [ScalarBinding (Poison (Integer W32))] []=false.
Proof. vm_compute;reflexivity. Qed.
Example distinct_argument_positions_do_not_establish_separation : check_argument_separation (values 2) (0%nat,1%nat)=false.
Proof. vm_compute;reflexivity. Qed.
Example allocation_separation_is_explicit : check_argument_separation (values 2) (0%nat,2%nat)=true.
Proof. vm_compute;reflexivity. Qed.
Example overlapping_physical_allocations_are_rejected :
  check_input_contract Index64 cfg signature schema (values 2)
    [entry 0 (allocation 256 16 false) 4096;entry 1 (allocation 260 0 true) 8192]=false.
Proof. vm_compute;reflexivity. Qed.
Example overlapping_virtual_mappings_are_rejected :
  check_input_contract Index64 cfg signature schema (values 2)
    [entry 0 (allocation 256 16 false) 4096;entry 1 (allocation 512 0 true) 4100]=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_write_permission_is_rejected :
  check_input_contract Index64 cfg signature schema (values 2)
    [entry 0 (allocation 256 16 false) 4096;entry 1 (allocation 512 0 false) 8192]=false.
Proof. vm_compute;reflexivity. Qed.
Example an_unknown_clause_argument_is_rejected : check_scalar_requirement Index64 (values 2)
  {|scalar_argument:=99;scalar_lower:=0;scalar_upper:=4|}=false.
Proof. vm_compute;reflexivity. Qed.
Example invalid_alignment_is_rejected : check_buffer_requirement Index64 (values 2) (listed_memory (entries 16)) (listed_bindings (entries 16))
  {|buffer_argument:=0;buffer_alignment:=0;buffer_readable:=true;buffer_writable:=false;buffer_initialized:=[]|}=false.
Proof. vm_compute;reflexivity. Qed.
Example strengthened_alignment_is_checked : check_buffer_requirement Index64 (values 2) (listed_memory (entries 16)) (listed_bindings (entries 16))
  {|buffer_argument:=0;buffer_alignment:=512;buffer_readable:=true;buffer_writable:=false;buffer_initialized:=[]|}=false.
Proof. vm_compute;reflexivity. Qed.
Definition sixteen_aligned_schema : input_contract_schema := {|contract_scalars:=contract_scalars schema;
  contract_buffers:=[{|buffer_argument:=0;buffer_alignment:=16;buffer_readable:=true;buffer_writable:=false;buffer_initialized:=[prefix 0]|}];
  contract_separations:=contract_separations schema|}.
Example stronger_alignment_includes_the_virtual_mapping : check_input_contract Index64 cfg signature sixteen_aligned_schema (values 2)
  [entry 0 (allocation 256 16 false) 4104;entry 1 (allocation 512 0 true) 8192]=false.
Proof. vm_compute;reflexivity. Qed.
Example a_natural_mapping_check_does_not_establish_stronger_alignment :
  check_finite_memory cfg [entry 0 (allocation 256 16 false) 4104;entry 1 (allocation 512 0 true) 8192]=true.
Proof. vm_compute;reflexivity. Qed.
Example a_negative_initialized_length_is_rejected : check_initialized_region Index64 (values 2) (allocation 256 16 false)
  {|initialized_start:=ContractConstant 0;initialized_length:=ContractConstant (-1)|}=false.
Proof. vm_compute;reflexivity. Qed.
Example an_out_of_allocation_region_is_rejected : check_initialized_region Index64 (values 2) (allocation 256 16 false)
  {|initialized_start:=ContractConstant 16;initialized_length:=ContractConstant 1|}=false.
Proof. vm_compute;reflexivity. Qed.
Example a_large_invalid_region_is_rejected_before_scanning : check_initialized_region Index64 (values 2) (allocation 256 16 false)
  {|initialized_start:=ContractConstant 0;initialized_length:=ContractConstant (2^60)|}=false.
Proof. vm_compute;reflexivity. Qed.
Example an_empty_contract_cannot_supply_a_witness : validate_input_contract Index64 cfg [ScalarType Index]
  {|contract_scalars:=[{|scalar_argument:=0;scalar_lower:=3;scalar_upper:=2|}];contract_buffers:=[];contract_separations:=[]|}
  [ScalarBinding (Bits Index 2)] []=None.
Proof. vm_compute;reflexivity. Qed.
Example source_shape_assertions_are_checked : check_input_contract Index64 cfg signature schema
  [MemrefBinding {|view_allocation:=0;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;view_extents:=[3];view_strides:=[1]|};
    MemrefBinding (view 0);MemrefBinding (view 1);ScalarBinding (Bits (Integer W32) 0);ScalarBinding (Bits Index 2)] (entries 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example source_signature_arity_is_checked : check_input_contract Index64 cfg signature schema [] (entries 16)=false.
Proof. vm_compute;reflexivity. Qed.
Example a_dead_argument_allocation_is_rejected : check_input_contract Index64 cfg signature schema (values 0)
  [entry 0 {|allocation_domain:=GlobalDomain;allocation_base:=256;allocation_size:=16;allocation_live:=false;
    allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _=>None|} 4096;
    entry 1 (allocation 512 0 true) 8192]=false.
Proof. vm_compute;reflexivity. Qed.
Example a_missing_argument_allocation_is_rejected :
  check_input_contract Index64 cfg signature schema (values 0) [entry 1 (allocation 512 0 true) 8192]=false.
Proof. vm_compute;reflexivity. Qed.
Example initialized_bytes_must_be_canonical : check_input_contract Index64 cfg signature schema (values 1)
  [entry 0 {|allocation_domain:=GlobalDomain;allocation_base:=256;allocation_size:=16;allocation_live:=true;
    allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _=>Some 256|} 4096;
    entry 1 (allocation 512 0 true) 8192]=false.
Proof. vm_compute;reflexivity. Qed.

Definition ni32:=NormalizedInteger 32 Signless.
Definition nview:=NormalizedMemref 32 GlobalSpace [Some 4] NormalizedIdentity.
Definition parameters:=[(0%nat,nview);(1%nat,nview);(2%nat,nview);(3%nat,ni32);(4%nat,NormalizedIndex)].
Definition operation name inputs outputs attrs regions : normalized_primitive := {|primitive_name:=name;
  primitive_operands:=inputs;primitive_results:=outputs;primitive_attributes:=attrs;primitive_region_count:=regions;primitive_static_site:=0|}.
Definition region arguments body:=NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=arguments;
  normalized_region_attributes:=[]|} body.
Definition primitive name inputs outputs next:=NormalizedDo (NormalizedPrimitiveInstruction (operation name inputs outputs [] 0)) next.
Definition loop_body (scaled:bool):=region [(7%nat,NormalizedIndex)]
  (primitive "memref.load" [(0%nat,nview);(7%nat,NormalizedIndex)] [(8%nat,ni32)]
  (if scaled then
    primitive "arith.muli" [(8%nat,ni32);(3%nat,ni32)] [(9%nat,ni32)]
    (primitive "memref.load" [(1%nat,nview);(7%nat,NormalizedIndex)] [(10%nat,ni32)]
    (primitive "arith.addi" [(9%nat,ni32);(10%nat,ni32)] [(11%nat,ni32)]
    (primitive "memref.store" [(11%nat,ni32);(2%nat,nview);(7%nat,NormalizedIndex)] []
      (NormalizedEnd (operation "scf.yield" [] [] [] 0)))))
  else primitive "arith.addi" [(8%nat,ni32);(3%nat,ni32)] [(9%nat,ni32)]
    (primitive "memref.store" [(9%nat,ni32);(2%nat,nview);(7%nat,NormalizedIndex)] []
      (NormalizedEnd (operation "scf.yield" [] [] [] 0))))).
Definition function_source scaled : normalized_function := {|function_operation:="gpu.func";function_symbol:="pointwise";
  function_parameters:=parameters;function_returns:=[];function_workgroup:=[];function_private:=[];
  function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;function_extra_fields:=[];
  function_operands:=[];function_results:=[];function_body:=region parameters
    (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(5%nat,NormalizedIndex)] [("value",IntegerLiteral 0 NormalizedIndex)] 0))
    (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(6%nat,NormalizedIndex)] [("value",IntegerLiteral 1 NormalizedIndex)] 0))
    (NormalizedDo (NormalizedForInstruction (operation "scf.for" [(5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1) (loop_body scaled))
      (NormalizedEnd (operation "gpu.return" [] [] [] 0)))))|}.
Definition envelope name : normalized_envelope_header := {|envelope_operation:=name;envelope_region_count:=1;
  envelope_block_count:=1;envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition source scaled : normalized_module := {|module_header:=envelope "builtin.module";module_symbol:=None;
  module_attributes:=[("gpu.container_module",UnitDeclaration)];module_items:=[GpuModuleItem
    {|gpu_module_header:=envelope "gpu.module";gpu_module_symbol:="device";gpu_module_attributes:=[];
      gpu_module_functions:=[function_source scaled]|}]|}.
Definition target:=a100_default_target "contract-test-device".
Definition selector : kernel_selector := {|selector_module:="device";selector_function:="pointwise"|}.
Definition intake scaled n:=intake_source_input_contract target (source scaled) selector schema (values n) (entries 16).
Definition intake_accepted scaled n:=match intake scaled n with Some _=>true | None=>false end.
Example increment_source_uses_the_shared_contract_intake : intake_accepted false 2=true.
Proof. vm_compute;reflexivity. Qed.
Example scaled_add_source_uses_the_same_contract_intake : intake_accepted true 2=true.
Proof. vm_compute;reflexivity. Qed.
Example changed_contract_input_is_checked_again : intake_accepted true 5=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_entry_symbol_is_rejected : intake_source_input_contract target (source true)
  {|selector_module:="device";selector_function:="absent"|} schema (values 2) (entries 16)=None.
Proof. vm_compute;reflexivity. Qed.
Example source_signatures_are_derived : match intake true 2 with Some checked=>
  map snd (decoded_function_parameters (contract_decoded_kernel _ _ _ _ checked)) | None=>[] end=signature.
Proof. vm_compute;reflexivity. Qed.
Example every_permitted_input_has_checked_bounds : forall args memory,
  input_contract_valid Index64 cfg signature schema args memory -> exists n,argument_integer Index64 args 4=Some n /\ 0<=n<=4.
Proof. intros args memory H;apply (input_contract_scalar_fact _ _ _ _ _ _ (hd {|scalar_argument:=0;scalar_lower:=0;scalar_upper:=0|} (contract_scalars schema)) H);left;reflexivity. Qed.
Example initialized_regions_supply_actual_byte_reads : forall object,
  initialized_bytes object 0 8 -> exists bytes,read_bytes (allocation_cells object) 4 4=Returned bytes.
Proof. intros;eapply initialized_bytes_readable;[exact H|lia|lia]. Qed.
Example contracted_distinct_allocations_supply_conflict_facts : forall args memory first second,
  input_contract_valid Index64 cfg signature schema args memory ->
  (exists descriptor,argument_view args 0=Some descriptor /\ event_allocation first=view_allocation descriptor) ->
  (exists descriptor,argument_view args 2=Some descriptor /\ event_allocation second=view_allocation descriptor) ->
  event_within_memory (listed_memory memory) first -> event_within_memory (listed_memory memory) second -> ~byte_conflict first second.
Proof. intros;eapply input_contract_events_do_not_conflict;[exact H|left;reflexivity|exact H0|exact H1|exact H2|exact H3]. Qed.
