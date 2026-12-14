(** Caller evidence transport still requires candidate admission. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Framework Require Import SourceContractTransport SourceFamily SerialSourceReintake.
From Kcert.Tests Require Import InputContractRegression SourceAdmissionRegression SourcePassRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition reintake_accepts next :=
  match intake_serial_source target (source false) selector full_schema (values 2) (entries 16) with
  | Some checked=>match reintake_serial_source _ _ next _ _ checked with Some _=>true | None=>false end
  | None=>false end.
Example same_source_reuses_checked_evidence : reintake_accepts (source false)=true.
Proof. vm_compute;reflexivity. Qed.
Example changed_admitted_body_reuses_checked_evidence : reintake_accepts (source true)=true.
Proof. vm_compute;reflexivity. Qed.
Example bitwise_body_uses_generic_reintake : reintake_accepts bitwise_source=true.
Proof. vm_compute;reflexivity. Qed.
Example candidate_zero_step_is_rejected :
  reintake_accepts (module_for_function (replace_function_body (function_source false) zero_step_entry))=false.
Proof. vm_compute;reflexivity. Qed.
Example candidate_unsupported_division_is_rejected :
  reintake_accepts (module_for_function (replace_function_body (function_source false) (entry_body unknown_body)))=false.
Proof. vm_compute;reflexivity. Qed.
Definition signature_function next_parameters symbol : normalized_function :=
  {|function_operation:="gpu.func";function_symbol:=symbol;function_parameters:=next_parameters;
    function_returns:=[];function_workgroup:=[];function_private:=[];
    function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;
    function_extra_fields:=[];function_operands:=[];function_results:=[];
    function_body:=region next_parameters (NormalizedEnd (operation "gpu.return" [] [] [] 0))|}.
Definition transport_accepts next :=
  match intake_serial_source target (source false) selector full_schema (values 2) (entries 16) with
  | Some checked=>match transport_source_input_contract _ _ next _ _
      (Kcert.Framework.SourceAdmission.plan_contract _ _ _ _ (serial_source_plan _ _ _ _ checked)) with
      | Some _=>true | None=>false end
  | None=>false end.
Example unchanged_signature_transports_to_empty_body :
  transport_accepts (module_for_function (signature_function parameters (function_symbol (function_source false))))=true.
Proof. vm_compute;reflexivity. Qed.
Example changed_parameter_identity_is_rejected :
  transport_accepts (module_for_function (signature_function ((99%nat,nview)::tl parameters)
    (function_symbol (function_source false))))=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_parameter_type_is_rejected :
  transport_accepts (module_for_function (signature_function ((0%nat,NormalizedIndex)::tl parameters)
    (function_symbol (function_source false))))=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_parameter_order_is_rejected :
  transport_accepts (module_for_function (signature_function (rev parameters)
    (function_symbol (function_source false))))=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_selected_kernel_is_rejected :
  transport_accepts (module_for_function (signature_function parameters "other"))=false.
Proof. vm_compute;reflexivity. Qed.
Example admitted_changed_body_still_needs_refinement :
  match intake_serial_source target (source false) selector full_schema (values 2) (entries 16) with
  | Some checked=>match Kcert.Framework.SourceStepCheck.certify_source_step _ _ _ _
      (Kcert.Framework.SourceLaunch.SerialSourceStage checked) (source true) with Some _=>true | None=>false end
  | None=>true end=false.
Proof. vm_compute;reflexivity. Qed.

Definition unsafe_access_body:=region [(7%nat,NormalizedIndex)]
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(12%nat,NormalizedIndex)]
    [("value",IntegerLiteral 4 NormalizedIndex)] 0))
  (primitive "memref.load" [(0%nat,nview);(12%nat,NormalizedIndex)] [(13%nat,ni32)]
    (NormalizedEnd (operation "scf.yield" [] [] [] 0)))).
Example same_signature_cannot_hide_an_out_of_bounds_candidate :
  reintake_accepts (module_for_function (replace_function_body (function_source false) (entry_body unsafe_access_body)))=false.
Proof. vm_compute;reflexivity. Qed.
Definition incompatible_serial_launch : normalized_function :=
  {|function_operation:="gpu.func";function_symbol:=function_symbol (function_source false);
    function_parameters:=parameters;function_returns:=[];function_workgroup:=[];function_private:=[];
    function_attributes:=[("gpu.kernel",UnitDeclaration);("known_block_size",I32DimensionsDeclaration [2;1;1])];
    function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
    function_body:=region parameters (NormalizedEnd (operation "gpu.return" [] [] [] 0))|}.
Example matching_signature_still_transports_to_a_different_launch_requirement :
  transport_accepts (module_for_function incompatible_serial_launch)=true.
Proof. vm_compute;reflexivity. Qed.
Example serial_launch_requirement_is_checked_after_transport :
  reintake_accepts (module_for_function incompatible_serial_launch)=false.
Proof. vm_compute;reflexivity. Qed.
