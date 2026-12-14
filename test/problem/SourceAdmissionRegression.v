(** Generic normalized intake tests. New bodies require source data and tests. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation LaunchContext
  ThreadStep ThreadCorrespondence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments admission.ArgumentAdmission admission.ProgramAdmission admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily.
From Kcert.Tests Require Import InputContractRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition full_region argument : initialized_region := {|initialized_start:=ContractViewOffset argument;
  initialized_length:=ContractConstant 16|}.
Definition full_schema : input_contract_schema := {|contract_scalars:=contract_scalars schema;
  contract_buffers:=[buffer 0 true false [full_region 0];buffer 1 true false [full_region 1];buffer 2 false true []];
  contract_separations:=contract_separations schema|}.
Definition plan_accepts source := match intake_source_plan target source selector full_schema (values 2) (entries 16) with
  | Some _=>true | None=>false end.
Example increment_source_uses_the_generic_intake : plan_accepts (source false)=true.
Proof. vm_compute;reflexivity. Qed.
Example scaled_add_source_uses_the_same_intake : plan_accepts (source true)=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_prefix_is_explicitly_outside_this_admission_fragment :
  intake_source_plan target (source false) selector schema (values 2) (entries 16)=None.
Proof. vm_compute;reflexivity. Qed.
Example missing_initialized_byte_cannot_supply_the_admission_witness :
  intake_source_plan target (source false) selector full_schema (values 2) (entries 15)=None.
Proof. vm_compute;reflexivity. Qed.
Example empty_input_still_has_a_source_certificate :
  match intake_source_plan target (source false) selector full_schema (values 0) (entries 16) with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example one_iteration_has_a_source_certificate :
  match intake_source_plan target (source false) selector full_schema (values 1) (entries 16) with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example contract_boundary_has_a_source_certificate :
  match intake_source_plan target (source true) selector full_schema (values 4) (entries 16) with Some _=>true | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example out_of_contract_input_cannot_supply_a_witness :
  intake_source_plan target (source true) selector full_schema (values 5) (entries 16)=None.
Proof. vm_compute;reflexivity. Qed.

Definition replace_function_body function body : normalized_function :=
  {|function_operation:=function_operation function;function_symbol:=function_symbol function;
    function_parameters:=function_parameters function;function_returns:=function_returns function;
    function_workgroup:=function_workgroup function;function_private:=function_private function;
    function_attributes:=function_attributes function;function_region_count:=function_region_count function;
    function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
    function_results:=function_results function;function_body:=body|}.
Definition module_for_function function : normalized_module := {|module_header:=envelope "builtin.module";module_symbol:=None;
  module_attributes:=[("gpu.container_module",UnitDeclaration)];module_items:=[GpuModuleItem
    {|gpu_module_header:=envelope "gpu.module";gpu_module_symbol:="device";gpu_module_attributes:=[];
      gpu_module_functions:=[function]|}]|}.
Definition bitwise_body:=region [(7%nat,NormalizedIndex)]
  (primitive "memref.load" [(0%nat,nview);(7%nat,NormalizedIndex)] [(8%nat,ni32)]
  (primitive "arith.xori" [(8%nat,ni32);(3%nat,ni32)] [(9%nat,ni32)]
  (primitive "memref.store" [(9%nat,ni32);(2%nat,nview);(7%nat,NormalizedIndex)] []
    (NormalizedEnd (operation "scf.yield" [] [] [] 0))))).
Definition entry_body body:=region parameters
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(5%nat,NormalizedIndex)] [("value",IntegerLiteral 0 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(6%nat,NormalizedIndex)] [("value",IntegerLiteral 1 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedForInstruction (operation "scf.for" [(5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1) body)
    (NormalizedEnd (operation "gpu.return" [] [] [] 0))))).
Definition bitwise_source:=module_for_function (replace_function_body (function_source false) (entry_body bitwise_body)).
Example third_source_needs_no_production_name_case : plan_accepts bitwise_source=true.
Proof. vm_compute;reflexivity. Qed.
Definition unknown_body:=region [(7%nat,NormalizedIndex)]
  (primitive "arith.divsi" [(3%nat,ni32);(3%nat,ni32)] [(8%nat,ni32)]
    (NormalizedEnd (operation "scf.yield" [] [] [] 0))).
Example unsupported_division_is_rejected_by_admission :
  plan_accepts (module_for_function (replace_function_body (function_source false) (entry_body unknown_body)))=false.
Proof. vm_compute;reflexivity. Qed.

Definition too_large_schema : input_contract_schema := {|contract_scalars:=[{|scalar_argument:=4;scalar_lower:=0;scalar_upper:=5|}];
  contract_buffers:=contract_buffers full_schema;contract_separations:=contract_separations full_schema|}.
Example a_valid_witness_cannot_hide_an_unsafe_contract_bound :
  intake_source_plan target (source false) selector too_large_schema (values 2) (entries 16)=None.
Proof. vm_compute;reflexivity. Qed.
Definition overflowing_schema : input_contract_schema := {|contract_scalars:=[{|scalar_argument:=4;scalar_lower:=0;scalar_upper:=2^63|}];
  contract_buffers:=contract_buffers full_schema;contract_separations:=contract_separations full_schema|}.
Example out_of_fragment_signed_index_bound_is_rejected :
  intake_source_plan target (source false) selector overflowing_schema (values 2) (entries 16)=None.
Proof. vm_compute;reflexivity. Qed.

Theorem accepted_source_executes_for_every_contract_input : forall source
  (plan:checked_source_plan target source selector full_schema) context input arguments,
  decoded_input_contract target (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan)) full_schema input ->
  attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan)))
    (input_values input)=Returned arguments -> check_execution_context Index64 context=Returned tt ->
  exists final,thread_execution Index64 cfg context
    (initial_thread_control (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (plan_contract _ _ _ _ plan))))
      (argument_environment arguments)) (listed_memory (input_caller input)) ThreadFinished final.
Proof.
  intros source plan context input arguments Hi Earguments Hcontext.
  destruct (source_plan_complete_execution _ _ _ _ plan _ _ _ Hi Earguments Hcontext) as [final [E _]].
  exists final;exact E.
Qed.

Definition family_accepts source := match intake_serial_source target source selector full_schema (values 2) (entries 16) with
  | Some _=>true | None=>false end.
Example increment_constructs_a_generic_source_family : family_accepts (source false)=true.
Proof. vm_compute;reflexivity. Qed.
Example scaled_add_constructs_the_same_family_interface : family_accepts (source true)=true.
Proof. vm_compute;reflexivity. Qed.
Example third_source_uses_the_same_family_checker : family_accepts bitwise_source=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checked_sources_have_nonempty_family_contracts : forall source
  (checked:checked_serial_source target source selector full_schema),exists input,serial_source_contract _ _ _ _ checked input.
Proof. intros;apply serial_source_contract_nonempty. Qed.

Definition zero_step_entry:=region parameters
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(5%nat,NormalizedIndex)] [("value",IntegerLiteral 0 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(6%nat,NormalizedIndex)] [("value",IntegerLiteral 0 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedForInstruction (operation "scf.for" [(5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1) bitwise_body)
    (NormalizedEnd (operation "gpu.return" [] [] [] 0))))).
Example zero_step_source_is_rejected :
  plan_accepts (module_for_function (replace_function_body (function_source false) zero_step_entry))=false.
Proof. vm_compute;reflexivity. Qed.
Definition inner_body:=region [(12%nat,NormalizedIndex)]
  (primitive "memref.load" [(0%nat,nview);(12%nat,NormalizedIndex)] [(13%nat,ni32)]
    (NormalizedEnd (operation "scf.yield" [] [] [] 0))).
Definition nested_body:=region [(7%nat,NormalizedIndex)]
  (NormalizedDo (NormalizedForInstruction (operation "scf.for" [(5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1) inner_body)
    (NormalizedEnd (operation "scf.yield" [] [] [] 0))).
Example nested_loop_source_uses_recursive_admission :
  plan_accepts (module_for_function (replace_function_body (function_source false) (entry_body nested_body)))=true.
Proof. vm_compute;reflexivity. Qed.
