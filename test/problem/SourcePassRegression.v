(** Registered AST changes use one source admission and pass engine. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import base.AnalysisInterface base.OperationQueries execution.RegionComparison.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Core Require Import StrictPassCatalog.
From Kcert.Framework Require Import SourceStepCheck.
From Kcert.Forms.integer_operands Require Import Rewrite.
From Kcert.Tests Require Import InputContractRegression SourceAdmissionRegression.
Import ListNotations.
Open Scope string_scope.
Definition proposal name version stage generation path :=
  {|source_proposal_generation:=generation;source_proposal_request:={|requested_pass:=name;requested_version:=version;
    requested_stage:=stage;requested_parameters:={|parameter_sites:=path;parameter_integers:=[];parameter_strings:=[]|}|}|}.
Definition apply_result source proposal := match intake_serial_source target source selector full_schema (values 2) (entries 16) with
  | Some checked=>match source_stage_apply _ _ _ _ _ (initial_source_stage _ _ _ _ checked) proposal with
      | ExtensionAccepted next=>Some (stage_source _ _ _ _ _ next,stage_generation _ _ _ _ _ next)
      | ExtensionRejected _=>None end
  | None=>None end.
Definition add_proposal path:=proposal "integer.add.swap" 1 NormalizedGpuStage 0 path.
Definition multiply_proposal path:=proposal "integer.multiply.swap" 1 NormalizedGpuStage 0 path.
Example add_rewrite_changes_the_actual_source :
  apply_result (source false) (add_proposal [2%nat;1%nat])=
  option_map (fun next=>(next,1%nat)) (rewrite_operand_source "arith.addi" (requested_parameters (source_proposal_request (add_proposal [2%nat;1%nat]))) (source false)).
Proof. vm_compute;reflexivity. Qed.
Example the_changed_source_is_distinct :
  apply_result (source false) (add_proposal [2%nat;1%nat])<>Some (source false,1%nat).
Proof. vm_compute;discriminate. Qed.
Example the_same_add_extension_changes_scaled_add :
  apply_result (source true) (add_proposal [2%nat;3%nat])=
  option_map (fun next=>(next,1%nat)) (rewrite_operand_source "arith.addi" (requested_parameters (source_proposal_request (add_proposal [2%nat;3%nat]))) (source true)).
Proof. vm_compute;reflexivity. Qed.
Example second_extension_uses_the_same_engine :
  apply_result (source true) (multiply_proposal [2%nat;1%nat])=
  option_map (fun next=>(next,1%nat)) (rewrite_operand_source "arith.muli" (requested_parameters (source_proposal_request (multiply_proposal [2%nat;1%nat]))) (source true)).
Proof. vm_compute;reflexivity. Qed.
Example an_add_pass_cannot_change_a_multiply_site : apply_result (source true) (add_proposal [2%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example stale_generation_is_rejected : apply_result (source false) (proposal "integer.add.swap" 1 NormalizedGpuStage 1 [2%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example unknown_extension_is_rejected : apply_result (source false) (proposal "unknown" 1 NormalizedGpuStage 0 [2%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_version_is_rejected : apply_result (source false) (proposal "integer.add.swap" 2 NormalizedGpuStage 0 [2%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_stage_is_rejected : apply_result (source false) (proposal "integer.add.swap" 1 LoweredGpuStage 0 [2%nat;1%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example stale_site_is_rejected : apply_result (source false) (add_proposal [2%nat;9%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Definition replay_result source schedule := match intake_serial_source target source selector full_schema (values 2) (entries 16) with
  | Some checked=>match replay_source_passes _ _ _ _ _ (initial_source_stage _ _ _ _ checked) schedule with
      | ExtensionAccepted next=>Some (stage_source _ _ _ _ _ next,stage_generation _ _ _ _ _ next)
      | ExtensionRejected _=>None end
  | None=>None end.
Example deterministic_replay_reconstructs_both_ast_changes : replay_result (source false)
  [add_proposal [2%nat;1%nat];proposal "integer.add.swap" 1 NormalizedGpuStage 1 [2%nat;1%nat]]=Some (source false,2%nat).
Proof. vm_compute;reflexivity. Qed.
Example stale_schedule_cannot_construct_a_candidate : replay_result (source false) [add_proposal [2%nat;1%nat];add_proposal [2%nat;1%nat]]=None.
Proof. vm_compute;reflexivity. Qed.
Definition changed_constant:=region parameters
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(5%nat,NormalizedIndex)] [("value",IntegerLiteral 1 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedPrimitiveInstruction (operation "arith.constant" [] [(6%nat,NormalizedIndex)] [("value",IntegerLiteral 1 NormalizedIndex)] 0))
  (NormalizedDo (NormalizedForInstruction (operation "scf.for" [(5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1) (loop_body false))
    (NormalizedEnd (operation "gpu.return" [] [] [] 0))))).
Example admission_does_not_replace_refinement :
  match intake_serial_source target (source false) selector full_schema (values 2) (entries 16) with
  | Some checked=>match certify_source_step _ _ _ _ (SerialSourceStage checked)
      (module_for_function (replace_function_body (function_source false) changed_constant)) with
      | Some _=>true | None=>false end
  | None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Definition dependency_subject:=StoreInstruction 4 8 [7%nat].
Example dependencies_are_checked_against_actual_operands :
  analysis_check _ dependencies_analysis dependency_subject {|dependency_position:=0;dependency_operand:=4|} tt=WitnessProved.
Proof. reflexivity. Qed.
Example altered_dependency_witness_is_false :
  analysis_check _ dependencies_analysis dependency_subject {|dependency_position:=0;dependency_operand:=8|} tt=WitnessViolated.
Proof. reflexivity. Qed.
Example unsupported_dependency_query_is_unproved :
  analysis_check _ dependencies_analysis (UnsupportedInstruction "unknown") {|dependency_position:=0;dependency_operand:=8|} tt=WitnessUnproved.
Proof. reflexivity. Qed.
