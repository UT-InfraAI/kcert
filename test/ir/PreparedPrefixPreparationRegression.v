(** Preparation checks bind the actual decoded source and candidate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref NormalizedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import PreparedPrefixPreparation.
Import ListNotations.
Open Scope string_scope.
Definition prefix_test_target:=a100_floating_default_target "prefix-test-device".
Definition prefix_test_shape:launch_shape:={|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=1;dim_y:=1;dim_z:=1|}|}.
Definition prefix_test_selector:kernel_selector:={|selector_module:="device";selector_function:="prefix"|}.
Definition prefix_test_schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}.
Definition prefix_test_envelope name:normalized_envelope_header:={|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;
 envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition prefix_test_return:normalized_primitive:={|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0|}.
Definition prefix_test_barrier site:normalized_instruction:=NormalizedPrimitiveInstruction{|primitive_name:="gpu.barrier";
 primitive_operands:=[];primitive_results:=[];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=site|}.
Definition prefix_test_module parameters owned before site after:normalized_module:=
 {|module_header:=prefix_test_envelope "builtin.module";module_symbol:=None;module_attributes:=[("gpu.container_module",UnitDeclaration)];
 module_items:=[GpuModuleItem{|gpu_module_header:=prefix_test_envelope "gpu.module";gpu_module_symbol:="device";gpu_module_attributes:=[];
 gpu_module_functions:=[{|function_operation:="gpu.func";function_symbol:="prefix";function_parameters:=parameters;function_returns:=[];
 function_workgroup:=owned;function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;
 function_extra_fields:=[];function_operands:=[];function_results:=[];
 function_body:=NormalizedRegion{|normalized_block_count:=1;normalized_block_arguments:=parameters++owned;normalized_region_attributes:=[]|}
 (fold_right NormalizedDo(NormalizedDo(prefix_test_barrier site)after)before)|}]|}]|}.
Definition prefix_test_source:=prefix_test_module[][][]0(NormalizedEnd prefix_test_return).
Definition preparation_accepts source candidate bound:=match certify_owned_source_preparation prefix_test_target source prefix_test_selector prefix_test_shape with
 |Some before=>match certify_prepared_prefix prefix_test_target source prefix_test_selector prefix_test_shape before prefix_test_schema candidate bound with
 |Some _=>true|None=>false end|None=>false end.
Example actual_preparation_accepts_unchanged_code:preparation_accepts prefix_test_source prefix_test_source 1=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_preparation_rejects_a_changed_barrier:
 preparation_accepts prefix_test_source(prefix_test_module[][][]1(NormalizedEnd prefix_test_return))1=false.
Proof. vm_compute;reflexivity. Qed.
Definition prefix_test_constant:normalized_instruction:=NormalizedPrimitiveInstruction{|primitive_name:="arith.constant";
 primitive_operands:=[];primitive_results:=[(7%nat,NormalizedIndex)];primitive_attributes:=[("value",IntegerLiteral 1 NormalizedIndex)];primitive_region_count:=0;primitive_static_site:=7|}.
Example actual_preparation_rejects_a_changed_suffix:
 preparation_accepts prefix_test_source(prefix_test_module[][][]0(NormalizedDo prefix_test_constant(NormalizedEnd prefix_test_return)))1=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_preparation_checks_a_new_prefix:
 preparation_accepts prefix_test_source(prefix_test_module[][][prefix_test_constant]0(NormalizedEnd prefix_test_return))1=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_preparation_rejects_changed_parameters:
 preparation_accepts prefix_test_source(prefix_test_module[(5%nat,NormalizedIndex)][][]0(NormalizedEnd prefix_test_return))8=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_preparation_rejects_changed_scratch:
 preparation_accepts prefix_test_source(prefix_test_module[][(5%nat,NormalizedMemref 32 WorkgroupSpace[Some 4]NormalizedIdentity)][]0(NormalizedEnd prefix_test_return))8=false.
Proof. vm_compute;reflexivity. Qed.
Definition prefix_test_parameter_source:=prefix_test_module[(5%nat,NormalizedIndex)][][]0(NormalizedEnd prefix_test_return).
Example actual_preparation_rejects_an_insufficient_entry_bound:
 preparation_accepts prefix_test_parameter_source prefix_test_parameter_source 5=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_preparation_accepts_a_checked_entry_bound:
 preparation_accepts prefix_test_parameter_source prefix_test_parameter_source 6=true.
Proof. vm_compute;reflexivity. Qed.
