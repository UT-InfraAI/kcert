(** Inferred nested reads, caller aliases, ranks, and derived store separation. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref FiniteMemory MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyFixedViews base.ContractArguments execution.IterationControl.
From Kcert.Test.ir Require Import ReadonlyFusionRegression.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Definition inferred_parameters:=[(0%nat,MemrefType(rank_one_constraints Store32 2))].
Definition inferred_values:=[MemrefBinding(F.fusion_view 0 GlobalSpace)].
Definition inferred_entries:=[{|entry_identity:=0;entry_allocation:=F.fusion_allocation GlobalDomain 7;entry_virtual_base:=0|}].
Definition inferred_schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}.
Definition inferred_plan:=match certify_readonly_view_plan inferred_parameters F.fusion_body with Some _=>true|None=>false end.
Example source_traversal_finds_the_nested_read:region_read_view_ids F.fusion_body=[0]%nat.
Proof. vm_compute;reflexivity. Qed.
Example source_parameters_certify_the_nested_plan:inferred_plan=true.
Proof. vm_compute;reflexivity. Qed.
Example a_missing_parameter_is_refused:
 match certify_readonly_view_plan[]F.fusion_body with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example a_scalar_parameter_cannot_supply_a_load_view:
 match certify_readonly_view_plan[(0%nat,ScalarType Index)]F.fusion_body with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition rank_two_constraints:memref_constraints:={|constraint_element:=Store16;constraint_space:=GlobalSpace;constraint_offset:=None;
 constraint_extents:=[None;Some 32];constraint_strides:=[None;Some 1];constraint_identity:=false|}.
Example rank_and_stride_do_not_need_a_new_read_plan:
 direct_read_view_parametersb[(0%nat,FloatingMemrefType Binary16 rank_two_constraints)][0]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Definition two_aliased_parameter_reads:=RegionDo(LoadInstruction 10 0[2]%nat)
 (RegionDo(LoadInstruction 11 1[2]%nat)(RegionEnd YieldExit[10;11]%nat)).
Example distinct_read_views_can_alias_the_same_global_allocation:
 match certify_readonly_view_plan[(0%nat,MemrefType(rank_one_constraints Store32 2));
 (1%nat,MemrefType(rank_one_constraints Store32 2))]two_aliased_parameter_reads with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example loaded_values_cannot_replace_a_selected_view:
 match certify_readonly_view_plan inferred_parameters(RegionDo(LoadInstruction 0 0[2]%nat)(RegionEnd YieldExit[0]%nat))
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example nested_writes_are_refused_by_inferred_plans:
 match certify_readonly_view_plan inferred_parameters(RegionDo(ForInstruction 2 3 4 10[11]%nat[2]%nat[12]%nat[ScalarType Index]
 (RegionDo(StoreInstruction 0 11[2]%nat)(RegionEnd YieldExit[11]%nat)))(RegionEnd YieldExit[12]%nat))
 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Lemma inferred_contract_valid:
 input_contract_valid Index64 F.fusion_config(map snd inferred_parameters)inferred_schema inferred_values inferred_entries.
Proof. apply check_input_contract_spec;vm_compute;reflexivity. Qed.
Lemma inferred_environment_parameters:parameter_environment inferred_parameters inferred_values(F.fusion_environment false).
Proof.
 intros[|position]id ty Position;cbn[inferred_parameters nth_error]in Position;try(destruct position;discriminate).
 injection Position as <- <-;eexists;split;reflexivity.
Qed.
Lemma inferred_actual_caller_presence:caller_allocations_present inferred_entries F.fusion_memory.
Proof.
 intros[|id]allocation Known;cbn[listed_memory lookup_allocation inferred_entries entry_identity]in Known;try discriminate.
 injection Known as <-;reflexivity.
Qed.
Example workgroup_store_separation_follows_from_the_actual_contract:
 fixed_views_store_separateb(region_read_view_ids F.fusion_body)(F.fusion_environment false)
 (MemrefBinding(F.fusion_view 1 WorkgroupSpace))=true.
Proof.
 eapply checked_caller_workgroup_store_separated with(iw:=Index64)(cfg:=F.fusion_config)
 (parameters:=inferred_parameters)(schema:=inferred_schema)(values:=inferred_values)(entries:=inferred_entries)(initial:=F.fusion_memory)(current:=F.fusion_memory).
 - exact inferred_contract_valid.
 - exact inferred_environment_parameters.
 - vm_compute;reflexivity.
 - exact inferred_actual_caller_presence.
 - apply memory_initialized_extension_refl.
 - vm_compute;reflexivity.
 - reflexivity.
Qed.
Example a_store_to_the_read_allocation_stays_refused:
 fixed_views_store_separateb[0]%nat(F.fusion_environment false)(MemrefBinding(F.fusion_view 0 GlobalSpace))=false.
Proof. vm_compute;reflexivity. Qed.
