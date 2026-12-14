(** Generic admission regressions. Kernel examples occur only in this test file. *)
From Stdlib Require Import Lists.List ZArith.ZArith Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarTotality ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.LoopAdmission base.AnalysisInterface admission.AdmissionQueries.
From Kcert.Spec.problem Require Import SourceRefinement PassInterface.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition i32:=Integer W32.
Definition binary opcode : scalar_operation :=
  {|scalar_instruction:=Binary opcode;scalar_operands:=[i32;i32];scalar_result:=i32;scalar_properties:=[]|}.
Definition index_constant bits : scalar_operation :=
  {|scalar_instruction:=Constant bits;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition integer_constant bits : scalar_operation :=
  {|scalar_instruction:=Constant bits;scalar_operands:=[];scalar_result:=i32;scalar_properties:=[]|}.
Definition facts:admission_facts:=[(0%nat,AdmissionView Store32 4 true false);
  (1%nat,AdmissionView Store32 4 true false);(2%nat,AdmissionView Store32 4 false true);
  (3%nat,AdmissionScalar i32);(4%nat,AdmissionIndex 0 5);
  (5%nat,AdmissionIndex 0 1);(6%nat,AdmissionIndex 1 2)].
Definition local_facts:=(7%nat,AdmissionIndex 0 4)::facts.
Definition increment:=RegionDo (LoadInstruction 8 0 [7%nat])
  (RegionDo (ScalarInstruction 9 (integer_constant 1) [])
  (RegionDo (ScalarInstruction 10 (binary Add) [8%nat;9%nat])
  (RegionDo (StoreInstruction 2 10 [7%nat]) (RegionEnd YieldExit [])))).
Definition scaled_add:=RegionDo (LoadInstruction 8 0 [7%nat])
  (RegionDo (ScalarInstruction 9 (binary Mul) [8%nat;3%nat])
  (RegionDo (LoadInstruction 10 1 [7%nat])
  (RegionDo (ScalarInstruction 11 (binary Add) [9%nat;10%nat])
  (RegionDo (StoreInstruction 2 11 [7%nat]) (RegionEnd YieldExit []))))).
Definition bitwise:=RegionDo (LoadInstruction 8 0 [7%nat])
  (RegionDo (ScalarInstruction 9 (binary Xor) [8%nat;3%nat])
  (RegionDo (StoreInstruction 2 9 [7%nat]) (RegionEnd YieldExit []))).
Definition geometry:loop_geometry:={|geometry_lower:=0;geometry_upper_bound:=4;geometry_step:=1|}.
Definition accepted_sequence region:=match check_admission_sequence Index64 YieldExit local_facts region with Some _=>true | None=>false end.

Example modular_add_is_total : scalar_total_check Index64 (binary Add)=true.
Proof. vm_compute;reflexivity. Qed.
Example modular_multiply_is_total : scalar_total_check Index64 (binary Mul)=true.
Proof. vm_compute;reflexivity. Qed.
Example division_needs_more_evidence : scalar_total_check Index64 (binary DivS)=false.
Proof. vm_compute;reflexivity. Qed.
Example shifts_need_more_evidence : scalar_total_check Index64 (binary ShiftLeft)=false.
Proof. vm_compute;reflexivity. Qed.
Example invalid_constant_is_rejected : scalar_total_check Index32 (index_constant (2^32))=false.
Proof. vm_compute;reflexivity. Qed.
Example constant_index_keeps_an_exact_range :
  check_admission_instruction Index64 [] (ScalarInstruction 5 (index_constant 0) [])=
    Some [(5%nat,AdmissionIndex 0 1)].
Proof. vm_compute;reflexivity. Qed.
Example increment_uses_the_shared_checker : accepted_sequence increment=true.
Proof. vm_compute;reflexivity. Qed.
Example scaled_add_uses_the_shared_checker : accepted_sequence scaled_add=true.
Proof. vm_compute;reflexivity. Qed.
Example a_third_body_needs_no_production_proof : accepted_sequence bitwise=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_ssa_result_is_rejected : check_admission_instruction Index64 local_facts
  (ScalarInstruction 3 (integer_constant 1) [])=None.
Proof. vm_compute;reflexivity. Qed.
Example missing_operand_is_rejected : check_admission_instruction Index64 local_facts
  (ScalarInstruction 8 (binary Add) [3%nat;99%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_operand_type_is_rejected : check_admission_instruction Index64 local_facts
  (ScalarInstruction 8 (binary Add) [3%nat;7%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example a_read_from_an_output_has_no_initialization_fact : check_admission_instruction Index64 local_facts
  (LoadInstruction 8 2 [7%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example a_store_to_a_readonly_buffer_is_rejected : check_admission_instruction Index64 local_facts
  (StoreInstruction 0 3 [7%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example an_index_without_bounds_is_rejected : check_admission_instruction Index64 local_facts
  (LoadInstruction 8 0 [3%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example an_index_range_above_the_extent_is_rejected : check_admission_instruction Index64
  ((7%nat,AdmissionIndex 0 5)::facts) (LoadInstruction 8 0 [7%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example a_negative_index_range_is_rejected : check_admission_instruction Index64
  ((7%nat,AdmissionIndex (-1) 4)::facts) (LoadInstruction 8 0 [7%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example a_wrong_terminator_is_rejected : accepted_sequence (RegionEnd ReturnExit [])=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_results_are_outside_the_fragment : accepted_sequence (RegionEnd YieldExit [3%nat])=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_loops_are_outside_the_body_fragment : accepted_sequence
  (RegionDo (ForInstruction 5 4 6 12 [] [] [] [] increment) (RegionEnd YieldExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example synchronization_is_outside_the_fragment : accepted_sequence
  (RegionDo (UnsupportedInstruction "synchronization") (RegionEnd YieldExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example valid_loop_geometry_is_checked : check_loop_geometry Index64 facts 5 4 6 geometry=true.
Proof. vm_compute;reflexivity. Qed.
Example the_increment_loop_body_is_checked : check_loop_body Index64 facts 7 increment geometry=true.
Proof. vm_compute;reflexivity. Qed.
Example the_scaled_add_loop_body_is_checked : check_loop_body Index64 facts 7 scaled_add geometry=true.
Proof. vm_compute;reflexivity. Qed.
Example an_altered_upper_bound_is_rejected : check_loop_geometry Index64 facts 5 4 6
  {|geometry_lower:=0;geometry_upper_bound:=5;geometry_step:=1|}=false.
Proof. vm_compute;reflexivity. Qed.
Example an_altered_step_is_rejected : check_loop_geometry Index64 facts 5 4 6
  {|geometry_lower:=0;geometry_upper_bound:=4;geometry_step:=2|}=false.
Proof. vm_compute;reflexivity. Qed.
Example a_zero_step_is_rejected : check_loop_geometry Index64 ((6%nat,AdmissionIndex 0 1)::facts) 5 4 6
  {|geometry_lower:=0;geometry_upper_bound:=4;geometry_step:=0|}=false.
Proof. vm_compute;reflexivity. Qed.
Example the_last_induction_update_is_checked : check_loop_geometry Index32
  [(5%nat,AdmissionIndex 0 1);(4%nat,AdmissionIndex 0 (2^31));(6%nat,AdmissionIndex 2 3)] 5 4 6
  {|geometry_lower:=0;geometry_upper_bound:=2^31-1;geometry_step:=2|}=false.
Proof. vm_compute;reflexivity. Qed.

Theorem increment_loop_completes_for_every_modeled_state : forall cfg context base env memory,
  check_execution_context Index64 context=Returned tt ->
  admission_environment_models Index64 cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists final,eval_instruction_in_context Index64 cfg context 8 (eval_region_in_context 8 Index64 cfg context)
    (ForInstruction 5 4 6 7 [] [] [] [] increment) env memory=Returned (env,final) /\
    memory_initialized_extension base final.
Proof.
  intros;eapply (checked_loop_execution_total Index64 cfg context base facts env memory 5 4 6 7 increment geometry 8);
    try eassumption;vm_compute;repeat constructor.
Qed.

Definition binding:analysis_binding:={|binding_build:="build";binding_source:="source";binding_contract:="contract";
  binding_policy:="exact";binding_target:="target";binding_candidate:=0;binding_sites:=[1%nat;2%nat]|}.
Example exact_analysis_binding_is_reflexive : analysis_binding_eqb binding binding=true.
Proof. vm_compute;reflexivity. Qed.
Example changed_candidate_invalidates_analysis : analysis_binding_eqb binding
  {|binding_build:="build";binding_source:="source";binding_contract:="contract";binding_policy:="exact";
    binding_target:="target";binding_candidate:=1;binding_sites:=[1%nat;2%nat]|}=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_sites_invalidate_analysis : analysis_binding_eqb binding
  {|binding_build:="build";binding_source:="source";binding_contract:="contract";binding_policy:="exact";
    binding_target:="target";binding_candidate:=0;binding_sites:=[2%nat;1%nat]|}=false.
Proof. vm_compute;reflexivity. Qed.

Definition operand_proposal : analysis_proposal admission_facts operands_analysis :=
  @Build_analysis_proposal admission_facts operands_analysis binding "ssa.operand-types" 1
    {|queried_operands:=[3%nat;3%nat];queried_operand_types:=[i32;i32]|} tt.
Example a_typed_operand_query_is_accepted : validate_analysis _ operands_analysis facts binding operand_proposal=AnalysisAccepted.
Proof. vm_compute;reflexivity. Qed.
Definition range_proposal (upper extent:Z) : analysis_proposal admission_facts index_analysis :=
  @Build_analysis_proposal admission_facts index_analysis binding "scalar.index-range" 1
    {|queried_index:=7;queried_extent:=extent|} {|proposed_lower:=0;proposed_upper:=upper|}.
Example a_checked_range_witness_is_accepted : validate_analysis _ index_analysis local_facts binding (range_proposal 4 4)=AnalysisAccepted.
Proof. vm_compute;reflexivity. Qed.
Example altered_witness_endpoints_are_unproved : validate_analysis _ index_analysis local_facts binding (range_proposal 5 4)=AnalysisCannotProve.
Proof. vm_compute;reflexivity. Qed.
Example a_violated_bound_is_false : validate_analysis _ index_analysis local_facts binding (range_proposal 4 3)=AnalysisFalse.
Proof. vm_compute;reflexivity. Qed.
Example missing_range_facts_are_unproved : validate_analysis _ index_analysis facts binding (range_proposal 4 4)=AnalysisCannotProve.
Proof. vm_compute;reflexivity. Qed.
Example an_analysis_result_for_another_candidate_is_stale : validate_analysis _ index_analysis local_facts
  {|binding_build:="build";binding_source:="source";binding_contract:="contract";binding_policy:="exact";
    binding_target:="target";binding_candidate:=1;binding_sites:=[1%nat;2%nat]|} (range_proposal 4 4)=AnalysisStale.
Proof. vm_compute;reflexivity. Qed.
Example an_analysis_result_for_another_contract_is_stale : validate_analysis _ index_analysis local_facts
  {|binding_build:="build";binding_source:="source";binding_contract:="other";binding_policy:="exact";
    binding_target:="target";binding_candidate:=0;binding_sites:=[1%nat;2%nat]|} (range_proposal 4 4)=AnalysisStale.
Proof. vm_compute;reflexivity. Qed.
Example an_analysis_result_for_another_policy_is_stale : validate_analysis _ index_analysis local_facts
  {|binding_build:="build";binding_source:="source";binding_contract:="contract";binding_policy:="other";
    binding_target:="target";binding_candidate:=0;binding_sites:=[1%nat;2%nat]|} (range_proposal 4 4)=AnalysisStale.
Proof. vm_compute;reflexivity. Qed.
Example an_analysis_result_for_another_target_is_stale : validate_analysis _ index_analysis local_facts
  {|binding_build:="build";binding_source:="source";binding_contract:="contract";binding_policy:="exact";
    binding_target:="other";binding_candidate:=0;binding_sites:=[1%nat;2%nat]|} (range_proposal 4 4)=AnalysisStale.
Proof. vm_compute;reflexivity. Qed.
Example scalar_memory_effects_are_classified : analysis_check _ effects_analysis (ScalarInstruction 8 (binary Add) [3%nat;3%nat]) tt ScalarEffect=WitnessProved.
Proof. vm_compute;reflexivity. Qed.
Example an_altered_memory_effect_is_false : analysis_check _ effects_analysis (ScalarInstruction 8 (binary Add) [3%nat;3%nat]) tt WriteEffect=WitnessViolated.
Proof. vm_compute;reflexivity. Qed.
Example an_unsupported_memory_effect_is_unproved : analysis_check _ effects_analysis
  (ForInstruction 5 4 6 7 [] [] [] [] increment) tt ScalarEffect=WitnessUnproved.
Proof. vm_compute;reflexivity. Qed.

(** Identity checks test the engine boundary. They do not satisfy the AST-pass milestone. *)
Definition identity_extension program contract : proved_pass (exact_source_problem program contract).
Proof.
  refine {|pass_name:="test.identity";pass_version:=1;pass_stage:=NormalizedGpuStage;
    pass_check:=fun _ parameters=>match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
      | [],[],[]=>true | _,_,_=>false end;pass_rewrite:=fun current _=>Some current|}.
  - intros current parameters next Hfamily Hcheck E;inversion E;subst;exact Hfamily.
  - intros current parameters next Hfamily Hcheck E;inversion E;subst.
    apply program_refines_reflexive;exact (fun _ _ _ _=>I).
Defined.
Definition request name version stage sites : pass_request := {|requested_pass:=name;requested_version:=version;
  requested_stage:=stage;requested_parameters:={|parameter_sites:=sites;parameter_integers:=[];parameter_strings:=[]|}|}.
Example unknown_passes_are_rejected : forall program contract current,
  apply_proved_pass _ (identity_extension program contract) current
    (request "unknown" 1 NormalizedGpuStage [])=PassRejected UnknownPass.
Proof. reflexivity. Qed.
Example wrong_pass_versions_are_rejected : forall program contract current,
  apply_proved_pass _ (identity_extension program contract) current
    (request "test.identity" 2 NormalizedGpuStage [])=PassRejected WrongPassVersion.
Proof. reflexivity. Qed.
Example wrong_pass_stages_are_rejected : forall program contract current,
  apply_proved_pass _ (identity_extension program contract) current
    (request "test.identity" 1 LoweredGpuStage [])=PassRejected WrongCompilerStage.
Proof. reflexivity. Qed.
Example unsupported_pass_parameters_are_rejected : forall program contract current,
  source_candidate_stage _ current=NormalizedGpuStage ->
  apply_proved_pass _ (identity_extension program contract) current
    (request "test.identity" 1 NormalizedGpuStage [1%nat])=PassRejected UnprovedPassPremise.
Proof.
  intros program contract current Hstage;unfold apply_proved_pass;rewrite Hstage;reflexivity.
Qed.
Example an_empty_registry_rejects_a_pass : forall problem (current:source_candidate problem),
  apply_registered_pass problem [] current (request "test.identity" 1 NormalizedGpuStage [])=PassRejected UnknownPass.
Proof. reflexivity. Qed.
