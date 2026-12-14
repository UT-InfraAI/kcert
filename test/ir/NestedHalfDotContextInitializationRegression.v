From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingConversions FloatingOps FloatingCompute RuntimeBinding RuntimeTypes SequenceAdmission NormalizedFloating NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory KernelArguments NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract NumericalProfiles FloatingObservation.
From Kcert.Analyses Require Import correspondence.OriginalSourceControls prefix.ConstantPrefixBindings mapping.SerialRectangularForm mapping.SerialOutputFoldForm base.ContractArguments.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourcePass SourceApi SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext SourceNumericalHandle.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotCompiledContext.
From Kcert.Domains.halfdot Require Import NestedHalfDotSiteCertification.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition pd_primitive id name operands results attributes regions :=
 {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
 primitive_attributes:=attributes;primitive_region_count:=regions;primitive_static_site:=N.of_nat id|}.
Definition pd_do operation := NormalizedPrimitiveInstruction operation.
Definition pd_region arguments body := NormalizedRegion
 {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|} body.
Definition awq_input_function : normalized_function :=
 {|function_operation:="gpu.func";function_symbol:="awq_gemv";
 function_parameters:=[(0%nat,(NormalizedMemref 32 GlobalSpace [Some 512%Z] NormalizedIdentity));(1%nat,(NormalizedMemref 32 GlobalSpace [Some 4%Z] NormalizedIdentity));(2%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 32%Z] NormalizedIdentity));(3%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 256%Z] NormalizedIdentity));(4%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 16%Z] NormalizedIdentity));(5%nat,NormalizedIndex);(6%nat,NormalizedIndex)];function_returns:=[];
 function_workgroup:=[];function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];
 function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
 function_body:=(pd_region [(0%nat,(NormalizedMemref 32 GlobalSpace [Some 512%Z] NormalizedIdentity));(1%nat,(NormalizedMemref 32 GlobalSpace [Some 4%Z] NormalizedIdentity));(2%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 32%Z] NormalizedIdentity));(3%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 256%Z] NormalizedIdentity));(4%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 16%Z] NormalizedIdentity));(5%nat,NormalizedIndex);(6%nat,NormalizedIndex)] (NormalizedDo (pd_do (pd_primitive 1%nat "arith.constant" [] [(7%nat,NormalizedIndex)] [("value",IntegerLiteral 0%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 2%nat "arith.constant" [] [(8%nat,NormalizedIndex)] [("value",IntegerLiteral 1%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 3%nat "arith.constant" [] [(9%nat,NormalizedIndex)] [("value",IntegerLiteral 2%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 4%nat "arith.constant" [] [(10%nat,NormalizedIndex)] [("value",IntegerLiteral 4%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 5%nat "arith.constant" [] [(11%nat,NormalizedIndex)] [("value",IntegerLiteral 8%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 6%nat "arith.constant" [] [(12%nat,NormalizedIndex)] [("value",IntegerLiteral 16%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 7%nat "arith.constant" [] [(13%nat,NormalizedIndex)] [("value",IntegerLiteral 16%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 8%nat "arith.constant" [] [(14%nat,NormalizedIndex)] [("value",IntegerLiteral 16%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 9%nat "arith.constant" [] [(15%nat,NormalizedIndex)] [("value",IntegerLiteral 2%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 10%nat "arith.constant" [] [(16%nat,NormalizedIndex)] [("value",IntegerLiteral 128%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 11%nat "arith.constant" [] [(17%nat,NormalizedIndex)] [("value",IntegerLiteral 256%Z NormalizedIndex)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 12%nat "arith.constant" [] [(18%nat,(NormalizedInteger 32 Signless))] [("value",IntegerLiteral 15%Z (NormalizedInteger 32 Signless))] 0%nat)) (NormalizedDo (pd_do (pd_primitive 13%nat "arith.constant" [] [(19%nat,(NormalizedFloating Binary32))] [("value",FloatingAttribute(FloatingLiteral 0%Z (NormalizedFloating Binary32)))] 0%nat)) (NormalizedDo (NormalizedForInstruction (pd_primitive 55%nat "scf.for" [(7%nat,NormalizedIndex);(6%nat,NormalizedIndex);(8%nat,NormalizedIndex)] [] [] 1%nat) (pd_region [(20%nat,NormalizedIndex)] (NormalizedDo (pd_do (pd_primitive 14%nat "arith.muli" [(20%nat,NormalizedIndex);(17%nat,NormalizedIndex)] [(21%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 15%nat "arith.muli" [(20%nat,NormalizedIndex);(13%nat,NormalizedIndex)] [(22%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (NormalizedForInstruction (pd_primitive 53%nat "scf.for" [(7%nat,NormalizedIndex);(13%nat,NormalizedIndex);(8%nat,NormalizedIndex)] [] [] 1%nat) (pd_region [(23%nat,NormalizedIndex)] (NormalizedDo (pd_do (pd_primitive 16%nat "arith.divui" [(23%nat,NormalizedIndex);(11%nat,NormalizedIndex)] [(24%nat,NormalizedIndex)] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 17%nat "arith.remui" [(23%nat,NormalizedIndex);(11%nat,NormalizedIndex)] [(25%nat,NormalizedIndex)] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 18%nat "arith.remui" [(25%nat,NormalizedIndex);(9%nat,NormalizedIndex)] [(26%nat,NormalizedIndex)] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 19%nat "arith.divui" [(25%nat,NormalizedIndex);(9%nat,NormalizedIndex)] [(27%nat,NormalizedIndex)] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 20%nat "arith.muli" [(26%nat,NormalizedIndex);(12%nat,NormalizedIndex)] [(28%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 21%nat "arith.muli" [(27%nat,NormalizedIndex);(10%nat,NormalizedIndex)] [(29%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 22%nat "arith.addi" [(28%nat,NormalizedIndex);(29%nat,NormalizedIndex)] [(30%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 23%nat "arith.index_castui" [(30%nat,NormalizedIndex)] [(31%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (NormalizedForInstruction (pd_primitive 48%nat "scf.for" [(7%nat,NormalizedIndex);(5%nat,NormalizedIndex);(8%nat,NormalizedIndex);(19%nat,(NormalizedFloating Binary32))] [(57%nat,(NormalizedFloating Binary32))] [] 1%nat) (pd_region [(32%nat,NormalizedIndex);(33%nat,(NormalizedFloating Binary32))] (NormalizedDo (pd_do (pd_primitive 24%nat "arith.divui" [(32%nat,NormalizedIndex);(16%nat,NormalizedIndex)] [(34%nat,NormalizedIndex)] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 25%nat "arith.muli" [(32%nat,NormalizedIndex);(15%nat,NormalizedIndex)] [(35%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 26%nat "arith.addi" [(35%nat,NormalizedIndex);(24%nat,NormalizedIndex)] [(36%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 27%nat "arith.muli" [(34%nat,NormalizedIndex);(15%nat,NormalizedIndex)] [(37%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 28%nat "arith.addi" [(37%nat,NormalizedIndex);(24%nat,NormalizedIndex)] [(38%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 29%nat "arith.muli" [(34%nat,NormalizedIndex);(14%nat,NormalizedIndex)] [(39%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 30%nat "arith.addi" [(39%nat,NormalizedIndex);(23%nat,NormalizedIndex)] [(40%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 31%nat "arith.addi" [(21%nat,NormalizedIndex);(32%nat,NormalizedIndex)] [(41%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 32%nat "memref.load" [(0%nat,(NormalizedMemref 32 GlobalSpace [Some 512%Z] NormalizedIdentity));(36%nat,NormalizedIndex)] [(42%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 33%nat "memref.load" [(1%nat,(NormalizedMemref 32 GlobalSpace [Some 4%Z] NormalizedIdentity));(38%nat,NormalizedIndex)] [(43%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 34%nat "arith.shrui" [(42%nat,(NormalizedInteger 32 Signless));(31%nat,(NormalizedInteger 32 Signless))] [(44%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 35%nat "arith.shrui" [(43%nat,(NormalizedInteger 32 Signless));(31%nat,(NormalizedInteger 32 Signless))] [(45%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 36%nat "arith.andi" [(44%nat,(NormalizedInteger 32 Signless));(18%nat,(NormalizedInteger 32 Signless))] [(46%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 37%nat "arith.andi" [(45%nat,(NormalizedInteger 32 Signless));(18%nat,(NormalizedInteger 32 Signless))] [(47%nat,(NormalizedInteger 32 Signless))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 38%nat "arith.subi" [(46%nat,(NormalizedInteger 32 Signless));(47%nat,(NormalizedInteger 32 Signless))] [(48%nat,(NormalizedInteger 32 Signless))] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 39%nat "arith.sitofp" [(48%nat,(NormalizedInteger 32 Signless))] [(49%nat,(NormalizedFloating Binary16))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 40%nat "memref.load" [(2%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 32%Z] NormalizedIdentity));(40%nat,NormalizedIndex)] [(50%nat,(NormalizedFloating Binary16))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 41%nat "arith.mulf" [(49%nat,(NormalizedFloating Binary16));(50%nat,(NormalizedFloating Binary16))] [(51%nat,(NormalizedFloating Binary16))] [("fastmath",FloatingAttribute(FloatingFastMath []))] 0%nat)) (NormalizedDo (pd_do (pd_primitive 42%nat "memref.load" [(3%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 256%Z] NormalizedIdentity));(41%nat,NormalizedIndex)] [(52%nat,(NormalizedFloating Binary16))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 43%nat "arith.extf" [(51%nat,(NormalizedFloating Binary16))] [(53%nat,(NormalizedFloating Binary32))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 44%nat "arith.extf" [(52%nat,(NormalizedFloating Binary16))] [(54%nat,(NormalizedFloating Binary32))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 45%nat "arith.mulf" [(54%nat,(NormalizedFloating Binary32));(53%nat,(NormalizedFloating Binary32))] [(55%nat,(NormalizedFloating Binary32))] [("fastmath",FloatingAttribute(FloatingFastMath []))] 0%nat)) (NormalizedDo (pd_do (pd_primitive 46%nat "arith.addf" [(33%nat,(NormalizedFloating Binary32));(55%nat,(NormalizedFloating Binary32))] [(56%nat,(NormalizedFloating Binary32))] [("fastmath",FloatingAttribute(FloatingFastMath []))] 0%nat)) (NormalizedEnd (pd_primitive 47%nat "scf.yield" [(56%nat,(NormalizedFloating Binary32))] [] [] 0%nat))))))))))))))))))))))))))) (NormalizedDo (pd_do (pd_primitive 49%nat "arith.truncf" [(57%nat,(NormalizedFloating Binary32))] [(58%nat,(NormalizedFloating Binary16))] [] 0%nat)) (NormalizedDo (pd_do (pd_primitive 50%nat "arith.addi" [(22%nat,NormalizedIndex);(23%nat,NormalizedIndex)] [(59%nat,NormalizedIndex)] [("overflowFlags",IntegerOverflowFlags false false)] 0%nat)) (NormalizedDo (pd_do (pd_primitive 51%nat "memref.store" [(58%nat,(NormalizedFloating Binary16));(4%nat,(NormalizedFloatingMemref Binary16 GlobalSpace [Some 16%Z] NormalizedIdentity));(59%nat,NormalizedIndex)] [] [] 0%nat)) (NormalizedEnd (pd_primitive 52%nat "scf.yield" [] [] [] 0%nat)))))))))))))))) (NormalizedEnd (pd_primitive 54%nat "scf.yield" [] [] [] 0%nat))))))) (NormalizedEnd (pd_primitive 56%nat "gpu.return" [] [] [] 0%nat)))))))))))))))))|}.
Definition awq_input_module : normalized_module :=
 {|module_header:={|envelope_operation:="builtin.module";envelope_region_count:=1;envelope_block_count:=1;
 envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|};
 module_symbol:=None;module_attributes:=[("gpu.container_module",UnitDeclaration)];
 module_items:=[GpuModuleItem {|gpu_module_header:={|envelope_operation:="gpu.module";
 envelope_region_count:=1;envelope_block_count:=1;envelope_block_arguments:=[];
 envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|};
 gpu_module_symbol:="device";gpu_module_attributes:=[];gpu_module_functions:=[awq_input_function]|}]|}.

Definition awq_target:=a100_floating_default_target "awq-source-context-regression".
Definition awq_selector:kernel_selector:={|selector_module:="device";selector_function:="awq_gemv"|}.
Definition awq_site:=certify_nested_original_half_dot_site awq_input_module Index64 awq_selector 64.
Example actual_awq_site_certifies:
 match awq_site with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_site_path:
 match awq_site with Some site=>nested_original_half_dot_path site|None=>[]end=[13%nat;2%nat;8%nat].
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_shape_and_origin_ids:
 match awq_site with Some site=>
 [nested_dot_carry _ _ _ _ site;nested_dot_seed _ _ _ _ site;nested_dot_upper _ _ _ _ site;
 nested_dot_truncated _ _ _ _ site;nested_dot_output_view _ _ _ _ site]|None=>[]end=[33%nat;19%nat;5%nat;58%nat;4%nat].
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_wrong_selector_rejected:
 certify_nested_original_half_dot_site awq_input_module Index64{|selector_module:="wrong";selector_function:="awq_gemv"|}64=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_too_small_identity_bound_rejected:
 certify_nested_original_half_dot_site awq_input_module Index64 awq_selector 32=None.
Proof. vm_compute;reflexivity. Qed.
Definition awq_buffer position alignment length:buffer_requirement:=
 {|buffer_argument:=position;buffer_alignment:=alignment;buffer_readable:=true;buffer_writable:=false;
 buffer_initialized:=[{|initialized_start:=ContractViewOffset position;initialized_length:=ContractConstant length|}]|}.
Definition awq_schema:input_contract_schema:={|contract_scalars:=[{|scalar_argument:=5;scalar_lower:=0;scalar_upper:=256|};
 {|scalar_argument:=6;scalar_lower:=0;scalar_upper:=1|}];
 contract_buffers:=[awq_buffer 0 4 2048;awq_buffer 1 4 16;awq_buffer 2 2 64;awq_buffer 3 2 512;
 {|buffer_argument:=4;buffer_alignment:=2;buffer_readable:=false;buffer_writable:=true;buffer_initialized:=[]|}];
 contract_separations:=[(0%nat,4%nat);(1%nat,4%nat);(2%nat,4%nat);(3%nat,4%nat)]|}.
Definition awq_view id width extent:memref_descriptor:=
 {|view_allocation:=id;view_element:=width;view_space:=GlobalSpace;view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition awq_allocation base size input:byte_allocation:=
 {|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=size;allocation_live:=true;
 allocation_readable:=input;allocation_writable:=negb input;allocation_cells:=if input then(fun _=>Some 0)else(fun _=>None)|}.
Definition awq_entry id base size input:allocation_entry:=
 {|entry_identity:=id;entry_allocation:=awq_allocation base size input;entry_virtual_base:=base|}.
Definition awq_entries:=[awq_entry 0 4096 2048 true;awq_entry 1 8192 16 true;awq_entry 2 12288 64 true;
 awq_entry 3 16384 512 true;awq_entry 4 20480 32 false].
Definition awq_values:=[MemrefBinding(awq_view 0 Store32 512);MemrefBinding(awq_view 1 Store32 4);
 FloatingMemrefBinding Binary16(awq_view 2 Store16 32);FloatingMemrefBinding Binary16(awq_view 3 Store16 256);
 FloatingMemrefBinding Binary16(awq_view 4 Store16 16);ScalarBinding(Bits Index 0);ScalarBinding(Bits Index 0)].
Definition awq_intake:=source_api_intake awq_target awq_input_module awq_selector awq_schema awq_values awq_entries.
Example actual_awq_original_intake:
 match awq_intake with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_outputs_start_uninitialized:
 floating_slot_value LittleEndian(listed_memory awq_entries){|output_format:=Binary16;output_allocation:=4;output_offset:=0|}=None.
Proof. vm_compute;reflexivity. Qed.
Definition awq_initialization_name name:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 name with
  |Some initialized=>Some(bound_numerical_policy _ _ _ _ _(initialized_halfdot_policy _ _ _ initialized))|None=>None end
 |None=>None end.
Example actual_awq_fp16_initialization:
 awq_initialization_name "fp16-rounded-dot/v1"=Some(SourceDotPolicy DotFP16).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_fp32_initialization:
 awq_initialization_name "fp32-rounded-dot/v1"=Some(SourceDotPolicy DotFP32).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_exact_initialization:
 awq_initialization_name "exact"=Some SourceExactPolicy.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_mma_is_not_relabelled:
 awq_initialization_name "a100-mma-fp16/v1"=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_unknown_policy_is_rejected:
 awq_initialization_name "unknown"=None.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_controls_derived_from_original_source_and_admission:
 match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
  |Some initialized=>let controls:=initialized_nested_controls _ _ _ initialized in
    Some(admitted_source_rows _ _ _ _ _ _ _ controls,admitted_source_columns _ _ _ _ _ _ _ controls,
    admitted_source_count _ _ _ _ _ _ _ controls,admitted_source_output_position _ _ _ _ _ _ _ controls,
    admitted_source_output_extent _ _ _ _ _ _ _ controls)
  |None=>None end
 |None=>None end=
 Some(OriginalAdmittedIndex 0 2,OriginalLiteralIndex 16,OriginalAdmittedIndex 0 257,4%nat,16).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_initial_handle_preserved_exactly:
 match awq_intake with
 |Some(existT _ session current)=>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>let context:=initialized_halfdot_context awq_target session 64 initialized in
 let handle:=initialize_retained_exact_numerical_handle awq_target session 64 initialized current in
 Some(numerical_handle_generation context handle,numerical_handle_recipe context handle,numerical_handle_source context handle)
 |None=>None end
 |None=>None end=Some(0%nat,RecipeZero,awq_input_module).
Proof. vm_compute;reflexivity. Qed.

Definition actual_awq_context_slots k vectors:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization_at awq_target session 64 [13%nat;2%nat;8%nat] "fp16-rounded-dot/v1" with
 |Some initialized=>Some(source_context_slots(initialized_halfdot_context awq_target session 64 initialized)
   (serial_input(firstn 5 awq_values++[ScalarBinding(Bits Index k);ScalarBinding(Bits Index vectors)])awq_entries))
 |None=>None end |None=>None end.
Example actual_awq_empty_active_output_set:
 actual_awq_context_slots 256 0=Some[].
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_zero_terms_still_cover_all_original_outputs:
 option_map(fun slots=>map output_offset slots)(actual_awq_context_slots 0 1)=Some(map(fun slot=>2*Z.of_nat slot)(seq 0 16)).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_exact_requested_path_accepted:
 match awq_intake with Some(existT _ session _) =>
 match certify_halfdot_context_initialization_at awq_target session 64 [13%nat;2%nat;8%nat] "fp16-rounded-dot/v1" with
 Some _=>true|None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_inexact_requested_path_rejected:
 match awq_intake with Some(existT _ session _) =>
 match certify_halfdot_context_initialization_at awq_target session 64 [13%nat;2%nat;9%nat] "fp16-rounded-dot/v1" with
 Some _=>true|None=>false end|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition awq_nan_entries:= [awq_entry 0 4096 2048 true;awq_entry 1 8192 16 true;
 {|entry_identity:=2;entry_virtual_base:=12288;entry_allocation:=
 {|allocation_domain:=GlobalDomain;allocation_base:=12288;allocation_size:=64;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=false;allocation_cells:=fun _=>Some 255|}|};
 awq_entry 3 16384 512 true;awq_entry 4 20480 32 false].
Example actual_awq_all_initialized_half_patterns_remain_in_original_domain:
 match source_api_intake awq_target awq_input_module awq_selector awq_schema awq_values awq_nan_entries with
 Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition actual_awq_context k vectors entries:=match awq_intake with
 |Some(existT _ session _) =>match certify_halfdot_context_initialization awq_target session 64 "fp16-rounded-dot/v1" with
 |Some initialized=>Some(source_context_of(initialized_halfdot_context awq_target session 64 initialized)
   (serial_input(firstn 5 awq_values++[ScalarBinding(Bits Index k);ScalarBinding(Bits Index vectors)])entries)
   {|output_format:=Binary16;output_allocation:=4;output_offset:=0|})
 |None=>None end |None=>None end.
Example actual_awq_zero_term_original_context:
 option_map(fun context=>(recipe_context_dots context,recipe_context_guards context))(actual_awq_context 0 1 awq_entries)=
 Some([([13%nat;2%nat;8%nat],(0%nat,0))],[([13%nat;2%nat;8%nat;0%nat],true)]).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_source_nonfinite_operand_guard:
 option_map(fun context=>(recipe_context_dots context,recipe_context_guards context))(actual_awq_context 1 1 awq_nan_entries)=
 Some([],[([13%nat;2%nat;8%nat;0%nat],false)]).
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_source_nonfinite_selected_limit_is_zero:
 option_map(fun context=>evaluate_numerical_recipe
 (RecipeGuarded [13%nat;2%nat;8%nat;0%nat](RecipeRoundedDot DotFP16[13%nat;2%nat;8%nat])RecipeZero)context)
 (actual_awq_context 1 1 awq_nan_entries)=Some(Some 0).
Proof. vm_compute;reflexivity. Qed.
