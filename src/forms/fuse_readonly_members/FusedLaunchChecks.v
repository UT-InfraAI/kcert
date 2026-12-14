(** Finite syntax and caller-contract checks for the complete launch adapter. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout execution.BoundedStructured base.BoundedEnvironment readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames scheduling.WorkgroupScopedThread execution.InferredReadWriteFrames memory.InferredWriteOrigins boolean.RetainedDescriptorFrames.
Import ListNotations.
Definition fusion_launch_prefix_root bound phase:=fold_right RegionDo(RegionEnd YieldExit[])
 [fusion_source_truth(fusion_phase_truth phase);fusion_phase_private_prefix bound phase].
Definition fusion_launch_read_views bound phase:=region_read_view_ids(fusion_launch_prefix_root bound phase).
Definition fusion_launch_checks parameters schema owned bound phase:=
 fusion_setup_layout_checkb bound phase&&
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))&&
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))&&
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])(fusion_source_truth(fusion_phase_truth phase)::fusion_phase_prefix phase))&&
 fixed_views_instructionb(fusion_launch_read_views bound phase)(fusion_member_loop(fusion_phase_second phase))&&
 result_ids_disjointb(fusion_launch_read_views bound phase)(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))&&
 direct_read_view_parametersb parameters(fusion_launch_read_views bound phase)&&
 inferred_read_write_separationb parameters schema(fusion_launch_read_views bound phase)
 (inferred_parameter_write_ids parameters(fusion_phase_source_region phase))&&
 inferred_read_write_separationb parameters schema(fusion_launch_read_views bound phase)
 (inferred_parameter_write_ids parameters(fusion_phase_candidate_region bound phase))&&
 inferred_read_write_separationb parameters schema(fusion_launch_read_views bound phase)
 (inferred_parameter_write_ids parameters(fusion_launch_prefix_root bound phase))&&
 inferred_write_origin_checkb parameters owned(fusion_phase_source_region phase)&&
 inferred_write_origin_checkb parameters owned(fusion_phase_candidate_region bound phase)&&
 inferred_write_origin_checkb parameters owned(fusion_launch_prefix_root bound phase)&&
 forallb(fun id=>Nat.ltb id bound)(map fst parameters)&&
 forallb(fun id=>Nat.ltb id bound)owned&&
 retained_fixed_views_region(fusion_phase_candidate_region bound phase).
Record fusion_launch_facts parameters schema owned bound phase:Prop:={
 flf_layout:fusion_setup_layout_facts bound phase;
 flf_first_scoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))=true;
 flf_second_scoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))=true;
 flf_prefix_fixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])(fusion_source_truth(fusion_phase_truth phase)::fusion_phase_prefix phase))=true;
 flf_fixed:fixed_views_instructionb(fusion_launch_read_views bound phase)(fusion_member_loop(fusion_phase_second phase))=true;
 flf_setup_separate:result_ids_disjointb(fusion_launch_read_views bound phase)(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))=true;
 flf_direct:direct_read_view_parametersb parameters(fusion_launch_read_views bound phase)=true;
 flf_source_separate:inferred_read_write_separationb parameters schema(fusion_launch_read_views bound phase)(inferred_parameter_write_ids parameters(fusion_phase_source_region phase))=true;
 flf_candidate_separate:inferred_read_write_separationb parameters schema(fusion_launch_read_views bound phase)(inferred_parameter_write_ids parameters(fusion_phase_candidate_region bound phase))=true;
 flf_prefix_separate:inferred_read_write_separationb parameters schema(fusion_launch_read_views bound phase)(inferred_parameter_write_ids parameters(fusion_launch_prefix_root bound phase))=true;
 flf_source_writes:inferred_write_origin_checkb parameters owned(fusion_phase_source_region phase)=true;
 flf_candidate_writes:inferred_write_origin_checkb parameters owned(fusion_phase_candidate_region bound phase)=true;
 flf_prefix_writes:inferred_write_origin_checkb parameters owned(fusion_launch_prefix_root bound phase)=true;
 flf_parameters:identities_below bound(map fst parameters);
 flf_owned:identities_below bound owned;
 flf_descriptors:retained_fixed_views_region(fusion_phase_candidate_region bound phase)=true
}.
Theorem fusion_launch_checks_sound:forall parameters schema owned bound phase,
 fusion_launch_checks parameters schema owned bound phase=true->fusion_launch_facts parameters schema owned bound phase.
Proof.
 intros parameters schema owned bound phase Check;unfold fusion_launch_checks in Check;repeat rewrite Bool.andb_true_iff in Check.
 constructor;try tauto.
 - apply fusion_setup_layout_sound;tauto.
 - apply Forall_forall;intros id Member.
   assert(Bounds:forallb(fun id=>Nat.ltb id bound)(map fst parameters)=true)by tauto.
   apply forallb_forall with(x:=id)in Bounds;[apply Nat.ltb_lt;exact Bounds|exact Member].
 - apply Forall_forall;intros id Member.
   assert(Bounds:forallb(fun id=>Nat.ltb id bound)owned=true)by tauto.
   apply forallb_forall with(x:=id)in Bounds;[apply Nat.ltb_lt;exact Bounds|exact Member].
Qed.
