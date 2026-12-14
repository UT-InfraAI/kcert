From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR StaticTypes SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualExactExports admission.PreciseContextualAdmission prefix.CheckedPrefixReplacement rewrite.LocalReplacement execution.StructuredInstructionChain.
From Kcert.Forms.loop_tile_ordered Require Import Checked Decoded.
From Kcert.Test.ir Require Import OrderedTileAdmissionRegression StructuredTilingRegression.
Import ListNotations.
Open Scope Z_scope.
Definition prefix_test_checker:=certify_contextual_launch_instruction Index64 fixture_launch.
Definition capture_index:=IfInstruction 4[12]%nat[ScalarType Index](RegionEnd YieldExit[0]%nat)(RegionEnd YieldExit[0]%nat).
Definition capture_result facts instruction:=match certify_contextual_exact_exports Index64(launch_context_scope fixture_launch)
 prefix_test_checker facts instruction with Some checked=>Some(contextual_instruction_next _ _ _ _ checked)|None=>None end.
Example copied_capture_keeps_an_index_range:
 match capture_result nested_tile_facts capture_index with Some facts=>admission_lookup facts 12|None=>None end=Some(AdmissionIndex 0 2).
Proof. vm_compute;reflexivity. Qed.
Example copied_capture_rejects_a_live_result:
 capture_result nested_tile_facts(IfInstruction 4[0]%nat[ScalarType Index](RegionEnd YieldExit[0]%nat)(RegionEnd YieldExit[0]%nat))=None.
Proof. vm_compute;reflexivity. Qed.
Example copied_capture_rejects_wrong_output_types:
 capture_result nested_tile_facts(IfInstruction 4[12]%nat[FloatingType Binary32](RegionEnd YieldExit[0]%nat)(RegionEnd YieldExit[0]%nat))=None.
Proof. vm_compute;reflexivity. Qed.
Example copied_capture_rejects_different_branches:
 capture_result nested_tile_facts(IfInstruction 4[12]%nat[ScalarType Index](RegionEnd YieldExit[0]%nat)(RegionEnd YieldExit[1]%nat))=None.
Proof. vm_compute;reflexivity. Qed.
Definition prefix_tile_checker facts source candidate:option(checked_local_replacement Index64(launch_context_scope fixture_launch)facts source candidate):=
 match certify_ordered_tile_local Index64(launch_context_scope fixture_launch)facts 100 4 2 prefix_test_checker source candidate with
 |Some local=>Some(ordered_tile_local_replacement _ _ _ _ _ _ _ _ local)|None=>None end.
Definition prefix_certified facts source candidate:=match certify_prefix_region Index64(launch_context_scope fixture_launch)
 prefix_test_checker prefix_tile_checker YieldExit facts source candidate with Some _=>true|None=>false end.
Definition capture_source:=ForInstruction 0 1 2 5[6]%nat[3]%nat[7]%nat[ScalarType Index]
 (RegionDo(IfInstruction 4[18]%nat[ScalarType Index](RegionEnd YieldExit[5]%nat)(RegionEnd YieldExit[5]%nat))
 (RegionDo(ScalarInstruction 19(nested_tile_index_operation Add)[18;6]%nat)(RegionEnd YieldExit[19]%nat))).
Definition capture_tile:=ordered_tile_runtime_instruction 100 4 2 capture_source.
Example nested_capture_candidate_has_precise_admission:
 match capture_tile with Some candidate=>match certify_ordered_tile_local Index64(launch_context_scope fixture_launch)nested_tile_facts
 100 4 2 prefix_test_checker capture_source candidate with Some _=>true|None=>false end|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition untouched_publication:=RegionDo(StoreInstruction 14 16[15]%nat)(RegionEnd YieldExit[]).
Definition prefix_scope source:=RegionDo(private_void_scope 4(RegionDo source untouched_publication))(RegionEnd YieldExit[]).
Example complete_local_checker_accepts_nested_scopes_and_retained_stores:
 match capture_tile with Some candidate=>prefix_certified nested_tile_facts(prefix_scope capture_source)(prefix_scope candidate)|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example complete_local_checker_rejects_an_extra_store:
 match capture_tile with Some candidate=>prefix_certified nested_tile_facts(prefix_scope capture_source)
 (RegionDo(private_void_scope 4(RegionDo candidate(RegionDo(StoreInstruction 14 16[15]%nat)untouched_publication)))(RegionEnd YieldExit[]))|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example complete_local_checker_rejects_a_changed_guard:
 match capture_tile with Some candidate=>prefix_certified nested_tile_facts(prefix_scope capture_source)
 (RegionDo(private_void_scope 3(RegionDo candidate untouched_publication))(RegionEnd YieldExit[]))|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Example complete_local_checker_rejects_different_exits:
 prefix_certified nested_tile_facts(RegionEnd YieldExit[])(RegionEnd ReturnExit[])=false.
Proof. vm_compute;reflexivity. Qed.
Example complete_local_checker_rejects_missing_boolean_facts:
 match capture_tile with Some candidate=>prefix_certified (filter(fun binding=>negb(Nat.eqb(fst binding)4))nested_tile_facts)
 (prefix_scope capture_source)(prefix_scope candidate)|None=>true end=false.
Proof. vm_compute;reflexivity. Qed.
Definition prefixed_scope source:=RegionDo capture_index(prefix_scope source).
Definition exported_source:=ForInstruction 12 1 2 5[6]%nat[3]%nat[7]%nat[ScalarType Index]
 (RegionDo(ScalarInstruction 19(nested_tile_index_operation Add)[5;6]%nat)(RegionEnd YieldExit[19]%nat)).
Example complete_local_checker_derives_exported_control_ranges:
 match ordered_tile_runtime_instruction 100 4 2 exported_source with Some candidate=>
 prefix_certified nested_tile_facts(prefixed_scope exported_source)(prefixed_scope candidate)|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example complete_local_checker_accepts_retained_fallback_stores:
 match capture_tile with Some candidate=>prefix_certified nested_tile_facts
 (RegionDo(IfInstruction 4[][](RegionDo capture_source untouched_publication)untouched_publication)(RegionEnd YieldExit[]))
 (RegionDo(IfInstruction 4[][](RegionDo candidate untouched_publication)untouched_publication)(RegionEnd YieldExit[]))|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example copied_capture_keeps_multiple_ranges:
 match capture_result nested_tile_facts(IfInstruction 4[12;13]%nat[ScalarType Index;ScalarType Index]
 (RegionEnd YieldExit[0;3]%nat)(RegionEnd YieldExit[0;3]%nat))with
 |Some facts=>[admission_lookup facts 12;admission_lookup facts 13]|None=>[]end=
 [Some(AdmissionIndex 0 2);Some(AdmissionIndex 7 8)].
Proof. vm_compute;reflexivity. Qed.
Definition capture_setup:=RegionDo(ScalarInstruction 18{|scalar_instruction:=Constant 7;scalar_operands:=[];
 scalar_result:=Index;scalar_properties:=[]|}[])(RegionEnd YieldExit[18]%nat).
Example copied_capture_keeps_a_setup_constant:
 match capture_result nested_tile_facts(IfInstruction 4[12]%nat[ScalarType Index]capture_setup capture_setup)with
 |Some facts=>admission_lookup facts 12|None=>None end=Some(AdmissionIndex 7 8).
Proof. vm_compute;reflexivity. Qed.
