(** Finite syntax and caller-contract checks for the complete launch adapter. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout execution.BoundedStructured base.BoundedEnvironment readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames scheduling.WorkgroupScopedThread execution.InferredReadWriteFrames memory.InferredWriteOrigins boolean.RetainedDescriptorFrames.
From Kcert.Analyses Require Import fusion.FusedReplaceableJoint.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionJoint FlatFusionAdmittedPrefix.

Import ListNotations.
Definition flat_fusion_launch_prefix_root bound phase(plan:checked_flat_fusion_joint bound phase):=fold_right RegionDo(RegionEnd YieldExit[])
 [fusion_source_truth(fusion_phase_truth phase);fusion_prefix_with_joint bound phase(flat_fusion_joint _ _ plan)].
Definition flat_fusion_launch_read_views bound phase(plan:checked_flat_fusion_joint bound phase):=region_read_view_ids(flat_fusion_launch_prefix_root bound phase plan).
Definition flat_fusion_launch_checks parameters schema owned bound phase(plan:checked_flat_fusion_joint bound phase):=
 fusion_setup_layout_checkb bound phase&&
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))&&
 workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))&&
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])(fusion_source_truth(fusion_phase_truth phase)::fusion_phase_prefix phase))&&
 fixed_views_instructionb(flat_fusion_launch_read_views bound phase plan)(fusion_member_loop(fusion_phase_second phase))&&
 result_ids_disjointb(flat_fusion_launch_read_views bound phase plan)(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))&&
 direct_read_view_parametersb parameters(flat_fusion_launch_read_views bound phase plan)&&
 inferred_read_write_separationb parameters schema(flat_fusion_launch_read_views bound phase plan)
 (inferred_parameter_write_ids parameters(fusion_phase_source_region phase))&&
 inferred_read_write_separationb parameters schema(flat_fusion_launch_read_views bound phase plan)
 (inferred_parameter_write_ids parameters(flat_fusion_phase_candidate_region bound phase plan))&&
 inferred_read_write_separationb parameters schema(flat_fusion_launch_read_views bound phase plan)
 (inferred_parameter_write_ids parameters(flat_fusion_launch_prefix_root bound phase plan))&&
 inferred_write_origin_checkb parameters owned(fusion_phase_source_region phase)&&
 inferred_write_origin_checkb parameters owned(flat_fusion_phase_candidate_region bound phase plan)&&
 inferred_write_origin_checkb parameters owned(flat_fusion_launch_prefix_root bound phase plan)&&
 forallb(fun id=>Nat.ltb id bound)(map fst parameters)&&
 forallb(fun id=>Nat.ltb id bound)owned&&
 retained_fixed_views_region(flat_fusion_phase_candidate_region bound phase plan).
Record flat_fusion_launch_facts parameters schema owned bound phase(plan:checked_flat_fusion_joint bound phase):Prop:={
 fflf_layout:fusion_setup_layout_facts bound phase;
 fflf_first_scoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))=true;
 fflf_second_scoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))=true;
 fflf_prefix_fixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])(fusion_source_truth(fusion_phase_truth phase)::fusion_phase_prefix phase))=true;
 fflf_fixed:fixed_views_instructionb(flat_fusion_launch_read_views bound phase plan)(fusion_member_loop(fusion_phase_second phase))=true;
 fflf_setup_separate:result_ids_disjointb(flat_fusion_launch_read_views bound phase plan)(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))=true;
 fflf_direct:direct_read_view_parametersb parameters(flat_fusion_launch_read_views bound phase plan)=true;
 fflf_source_separate:inferred_read_write_separationb parameters schema(flat_fusion_launch_read_views bound phase plan)(inferred_parameter_write_ids parameters(fusion_phase_source_region phase))=true;
 fflf_candidate_separate:inferred_read_write_separationb parameters schema(flat_fusion_launch_read_views bound phase plan)(inferred_parameter_write_ids parameters(flat_fusion_phase_candidate_region bound phase plan))=true;
 fflf_prefix_separate:inferred_read_write_separationb parameters schema(flat_fusion_launch_read_views bound phase plan)(inferred_parameter_write_ids parameters(flat_fusion_launch_prefix_root bound phase plan))=true;
 fflf_source_writes:inferred_write_origin_checkb parameters owned(fusion_phase_source_region phase)=true;
 fflf_candidate_writes:inferred_write_origin_checkb parameters owned(flat_fusion_phase_candidate_region bound phase plan)=true;
 fflf_prefix_writes:inferred_write_origin_checkb parameters owned(flat_fusion_launch_prefix_root bound phase plan)=true;
 fflf_parameters:identities_below bound(map fst parameters);
 fflf_owned:identities_below bound owned;
 fflf_descriptors:retained_fixed_views_region(flat_fusion_phase_candidate_region bound phase plan)=true
}.
Theorem flat_fusion_launch_checks_sound:forall parameters schema owned bound phase(plan:checked_flat_fusion_joint bound phase),
 flat_fusion_launch_checks parameters schema owned bound phase plan=true->flat_fusion_launch_facts parameters schema owned bound phase plan.
Proof.
 intros parameters schema owned bound phase plan Check;unfold flat_fusion_launch_checks in Check;repeat rewrite Bool.andb_true_iff in Check.
 constructor;try tauto.
 - apply fusion_setup_layout_sound;tauto.
 - apply Forall_forall;intros id Member.
   assert(Bounds:forallb(fun id=>Nat.ltb id bound)(map fst parameters)=true)by tauto.
   apply forallb_forall with(x:=id)in Bounds;[apply Nat.ltb_lt;exact Bounds|exact Member].
 - apply Forall_forall;intros id Member.
   assert(Bounds:forallb(fun id=>Nat.ltb id bound)owned=true)by tauto.
   apply forallb_forall with(x:=id)in Bounds;[apply Nat.ltb_lt;exact Bounds|exact Member].
Qed.
