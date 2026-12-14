(** Actual normalized sources exercise checked rectangular rewriting. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps RuntimeBinding ExecutionOutcome StructuredIR
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref KernelArguments LaunchContext ByteMemory FiniteMemory CompactParticipants ThreadStep Interleaving Barrier Progress FixedViews Trace.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import mapping.SerialRectangularForm mapping.RectangularCallerIdentities rewrite.NormalizedSourceRewrite mapping.RectangularLaunchGroups mapping.RectangularMappingRefinement readonly.ReadonlySetup mapping.NestedRowExecution base.LaunchInitialization memory.GlobalMemoryContext prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl.
From Kcert.Forms.loop_rectangular Require Import Rewrite Decoded Refinement.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Tests Require Import ContextualAdmissionRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Open Scope list_scope.
Definition rewrite_test_operation name operands results attrs regions : normalized_primitive :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attrs;
    primitive_region_count:=regions;primitive_static_site:=0|}.
Definition rewrite_test_do name operands results following :=
  NormalizedDo (NormalizedPrimitiveInstruction (rewrite_test_operation name operands results [] 0)) following.
Definition rewrite_test_index name result operands following := NormalizedDo (NormalizedPrimitiveInstruction
  (rewrite_test_operation name (map (fun id=>(id,NormalizedIndex)) operands) [(result,NormalizedIndex)]
    [("overflowFlags",IntegerOverflowFlags false false)] 0)) following.
Definition rewrite_test_constant id value following := NormalizedDo (NormalizedPrimitiveInstruction
  (rewrite_test_operation "arith.constant" [] [(id,NormalizedIndex)] [("value",IntegerLiteral value NormalizedIndex)] 0)) following.
Definition rewrite_test_region args body := NormalizedRegion
  {|normalized_block_count:=1;normalized_block_arguments:=args;normalized_region_attributes:=[]|} body.
Definition rewrite_test_scalar (floating:bool) := if floating then NormalizedFloating Binary32 else NormalizedInteger 32 Signless.
Definition rewrite_test_view (floating:bool) size := if floating then NormalizedFloatingMemref Binary32 GlobalSpace [Some size] NormalizedIdentity
  else NormalizedMemref 32 GlobalSpace [Some size] NormalizedIdentity.
Definition rewrite_test_parameters floating :=
  [(0%nat,rewrite_test_view floating 4);(1%nat,rewrite_test_view floating 16);(2%nat,rewrite_test_view floating 16);(3%nat,NormalizedIndex)].
Definition rewrite_test_elements floating := rewrite_test_region [(13%nat,NormalizedIndex)]
  (rewrite_test_index "arith.addi" 14 [12%nat;13%nat]
  (rewrite_test_do "memref.load" [(1%nat,rewrite_test_view floating 16);(14%nat,NormalizedIndex)] [(15%nat,rewrite_test_scalar floating)]
  (rewrite_test_do (if floating then "arith.mulf" else "arith.addi")
    [(11%nat,rewrite_test_scalar floating);(15%nat,rewrite_test_scalar floating)] [(16%nat,rewrite_test_scalar floating)]
  (rewrite_test_do "memref.store" [(16%nat,rewrite_test_scalar floating);(2%nat,rewrite_test_view floating 16);(14%nat,NormalizedIndex)] []
    (NormalizedEnd (rewrite_test_operation "scf.yield" [] [] [] 0)))))).
Definition rewrite_test_row floating := rewrite_test_region [(10%nat,NormalizedIndex)]
  (rewrite_test_do "memref.load" [(0%nat,rewrite_test_view floating 4);(10%nat,NormalizedIndex)] [(11%nat,rewrite_test_scalar floating)]
  (rewrite_test_index "arith.muli" 12 [10%nat;4%nat]
  (NormalizedDo (NormalizedForInstruction (rewrite_test_operation "scf.for" [(5%nat,NormalizedIndex);(4%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1)
    (rewrite_test_elements floating)) (NormalizedEnd (rewrite_test_operation "scf.yield" [] [] [] 0))))).
Definition rewrite_test_entry floating := rewrite_test_region (rewrite_test_parameters floating)
  (rewrite_test_constant 4 4 (rewrite_test_constant 5 0 (rewrite_test_constant 6 1
  (NormalizedDo (NormalizedForInstruction (rewrite_test_operation "scf.for" [(5%nat,NormalizedIndex);(3%nat,NormalizedIndex);(6%nat,NormalizedIndex)] [] [] 1)
    (rewrite_test_row floating)) (NormalizedEnd (rewrite_test_operation "gpu.return" [] [] [] 0)))))).
Definition rewrite_test_function floating : normalized_function :=
  {|function_operation:="gpu.func";function_symbol:="row_kernel";function_parameters:=rewrite_test_parameters floating;
    function_returns:=[];function_workgroup:=[];function_private:=[];function_attributes:=[("gpu.kernel",UnitDeclaration)];
    function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];function_body:=rewrite_test_entry floating|}.
Definition rewrite_test_envelope name : normalized_envelope_header :=
  {|envelope_operation:=name;envelope_region_count:=1;envelope_block_count:=1;envelope_block_arguments:=[];
    envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition rewrite_test_module floating : normalized_module :=
  {|module_header:=rewrite_test_envelope "builtin.module";module_symbol:=None;module_attributes:=[("gpu.container_module",UnitDeclaration)];
    module_items:=[GpuModuleItem {|gpu_module_header:=rewrite_test_envelope "gpu.module";gpu_module_symbol:="device";
      gpu_module_attributes:=[];gpu_module_functions:=[rewrite_test_function floating]|}]|}.
Definition rewrite_test_request site grid block := {|parameter_sites:=[site];parameter_integers:=[grid;block];parameter_strings:=[]|}.
Definition rewrite_test_body module := match module_items module with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>option_map (fun decoded=>decoded_body (decoded_function_region decoded)) (decode_normalized_function Index64 function)
    | _=>None end | _=>None end.
Definition rewrite_test_pair_checked floating := match rectangular_rewrite_source (rewrite_test_request 3 2 2) (rewrite_test_module floating) with
  | Some candidate=>match rewrite_test_body (rewrite_test_module floating),rewrite_test_body candidate with
    | Some original,Some next=>match certify_rectangular_decoded_mapping 17 3 original next with Some _=>true | None=>false end
    | _,_=>false end | None=>false end.
Example integer_source_decodes_to_the_modeled_baseline : rewrite_test_body (rewrite_test_module false)=Some nested_complete_source.
Proof. vm_compute;reflexivity. Qed.
Example integer_rewrite_has_checked_decoded_correspondence : rewrite_test_pair_checked false=true.
Proof. vm_compute;reflexivity. Qed.
Example fp32_rewrite_uses_the_same_checked_correspondence : rewrite_test_pair_checked true=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_queries_are_above_every_original_identity : normalized_rewrite_generated_ids (rewrite_test_function false) 4=[17%nat;18%nat;19%nat;20%nat].
Proof. vm_compute;reflexivity. Qed.
Example generated_queries_are_above_fp32_identities : normalized_rewrite_generated_ids (rewrite_test_function true) 4=[17%nat;18%nat;19%nat;20%nat].
Proof. vm_compute;reflexivity. Qed.
Example the_normalized_rewrite_changes_the_module : rectangular_rewrite_source (rewrite_test_request 3 2 2) (rewrite_test_module false)<>Some (rewrite_test_module false).
Proof. vm_compute;discriminate. Qed.
Example the_rewrite_has_checked_printing : match rectangular_rewrite_source (rewrite_test_request 3 2 2) (rewrite_test_module true) with
  | Some next=>match print_normalized_module_checked next with Some _=>true | None=>false end | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example zero_grid_parameters_are_rejected : rectangular_rewrite_source (rewrite_test_request 3 0 2) (rewrite_test_module false)=None.
Proof. vm_compute;reflexivity. Qed.
Example extra_launch_parameters_are_rejected : rectangular_rewrite_source
  {|parameter_sites:=[3%nat];parameter_integers:=[2;2;8];parameter_strings:=[]|} (rewrite_test_module false)=None.
Proof. vm_compute;reflexivity. Qed.
Example incorrect_normalized_site_is_rejected : rectangular_rewrite_source (rewrite_test_request 2 2 2) (rewrite_test_module false)=None.
Proof. vm_compute;reflexivity. Qed.
Definition rewrite_test_expected := rectangular_mapped_region nested_complete_source_prefix 17 3 10 contextual_test_setup 4 13 (admission_inner admission_int_add).
Example decoded_integer_rewrite_retains_all_source_code : match rectangular_rewrite_source (rewrite_test_request 3 2 2) (rewrite_test_module false) with
  | Some candidate=>rewrite_test_body candidate=Some rewrite_test_expected | None=>False end.
Proof. vm_compute;reflexivity. Qed.
Example wrong_decoded_site_is_rejected : match certify_rectangular_decoded_mapping 17 2 nested_complete_source rewrite_test_expected with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example changed_element_body_is_rejected : match certify_rectangular_decoded_mapping 17 3 nested_complete_source
  (rectangular_mapped_region nested_complete_source_prefix 17 3 10 contextual_test_setup 4 13 (admission_inner admission_fp_multiply)) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example colliding_generated_bound_is_rejected : match certify_rectangular_decoded_mapping 16 3 nested_complete_source rewrite_test_expected with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Definition rewrite_test_source_with_row row := fold_right RegionDo (iteration_loop_region 5 3 6 10 row) nested_complete_source_prefix.
Example store_in_row_setup_is_rejected : match certify_serial_rectangular_form 17
  (rewrite_test_source_with_row (readonly_row_region [StoreInstruction 2 11 [10%nat]] 5 4 6 13 (admission_inner admission_int_add))) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example setup_cannot_define_the_inner_induction : match certify_serial_rectangular_form 17
  (rewrite_test_source_with_row (readonly_row_region [nested_complete_constant 13 0] 5 4 6 13 (admission_inner admission_int_add))) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example source_prefix_cannot_define_the_row_induction : match certify_serial_rectangular_form 17
  (RegionDo (nested_complete_constant 10 0) nested_complete_source) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example carried_inner_values_are_rejected : match certify_serial_rectangular_form 17
  (rewrite_test_source_with_row (RegionDo (ForInstruction 5 4 6 13 [17%nat] [4%nat] [18%nat] [] (admission_inner admission_int_add)) (RegionEnd YieldExit []))) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example different_inner_lower_binding_is_rejected : match certify_serial_rectangular_form 17
  (rewrite_test_source_with_row (readonly_row_region contextual_test_setup 6 4 6 13 (admission_inner admission_int_add))) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example non_unit_source_step_is_rejected : match certify_serial_rectangular_form 17
  (fold_right RegionDo nested_complete_source_outer [admission_constant;nested_complete_constant 5 0;nested_complete_constant 6 2]) with Some _=>false | None=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example an_induction_parameter_is_rejected : rectangular_parameter_identities_check 17 10 13 [(10%nat,ScalarType Index)]=false.
Proof. vm_compute;reflexivity. Qed.
Example a_generated_parameter_is_rejected : rectangular_parameter_identities_check 17 10 13 [(17%nat,ScalarType Index)]=false.
Proof. vm_compute;reflexivity. Qed.
Example the_caller_signature_has_checked_freshness : rectangular_parameter_identities_check 17 10 13 contextual_test_parameters=true.
Proof. vm_compute;reflexivity. Qed.
Definition rewrite_test_checked_integer : checked_rectangular_decoded_mapping 17 3 nested_complete_source rewrite_test_expected.
Proof.
  destruct (certify_rectangular_decoded_mapping 17 3 nested_complete_source rewrite_test_expected) as [checked|] eqn:E.
  - exact checked.
  - vm_compute in E;discriminate.
Defined.
Definition rewrite_test_initial := initial_launch_state (contextual_test_settings (rectangular_launch 2 2)) contextual_test_capabilities
  (materialize_participants (rectangular_launch 2 2) CompleteLaunchParticipants) rewrite_test_expected
  (argument_environment (contextual_test_arguments 3)) (listed_memory contextual_test_entries).
Example checked_decoded_bodies_construct_complete_source_refinement : exists schedule events next,
  run_trace schedule rewrite_test_initial=Returned (next,events) /\ collective_finished next /\ collective_memory next=nested_complete_reference.
Proof.
  eapply checked_rectangular_mapping_complete with (checked:=rewrite_test_checked_integer)
    (settings:=contextual_test_settings (rectangular_launch 2 2)) (P:=fun _=>True) (parameters:=contextual_test_parameters)
    (values:=contextual_test_values 3) (arguments:=contextual_test_arguments 3) (first:=nested_complete_first)
    (source_context:=canonical_setup_serial_context) (fuel:=64%nat) (rows:=3) (columns:=4) (grid:=2) (block:=2).
  - reflexivity.
  - vm_compute;reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - vm_compute;reflexivity.
  - lia.
  - vm_compute;intuition discriminate.
  - vm_compute;intuition discriminate.
  - lia.
  - vm_compute;intuition discriminate.
  - vm_compute;intuition discriminate.
  - eapply caller_memory_global_domains;vm_compute;reflexivity.
  - vm_compute;repeat split;intros;try exact I;
      match goal with binding:runtime_binding |- _=>destruct binding;exact I end.
  - reflexivity.
  - reflexivity.
  - vm_compute;reflexivity.
Qed.
Print Assumptions describe_rectangular_row_sound.
Print Assumptions describe_serial_rectangular_sound.
Print Assumptions prefix_identity_frameb_sound.
Print Assumptions certify_serial_rectangular_form.
Print Assumptions checked_serial_rectangular_components.
Print Assumptions checked_serial_rectangular_canonical_shape.
Print Assumptions checked_serial_rectangular_prefix_fresh.
Print Assumptions attached_argument_identities.
Print Assumptions checked_rectangular_caller_fresh.
Print Assumptions normalized_rewrite_fold_max_bound.
Print Assumptions normalized_rewrite_generated_ids_fresh.
Print Assumptions normalized_rewrite_generated_ids_unique.
Print Assumptions normalized_rewrite_function_signature_preserved.
Print Assumptions rectangular_parameter_schema_exact.
Print Assumptions rectangular_generated_queries_exact.
Print Assumptions certify_rectangular_decoded_mapping.
Print Assumptions checked_rectangular_mapping_retains_source.
Print Assumptions checked_rectangular_mapping_complete.
Print Assumptions checked_decoded_bodies_construct_complete_source_refinement.
