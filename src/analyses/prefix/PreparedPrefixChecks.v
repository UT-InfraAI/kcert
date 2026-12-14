(** Finite checks shared by exact rewrites before a retained barrier. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import FixedViews.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.BoundedEnvironment readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins boolean.RetainedDescriptorFrames.
Import ListNotations.
Definition prepared_prefix_root instructions:=fold_right RegionDo(RegionEnd YieldExit[])instructions.
Definition prepared_prefix_full instructions operation following:=fold_right RegionDo(RegionDo(BarrierInstruction operation[])following)instructions.
Definition prepared_prefix_checks parameters schema owned bound source candidate operation following:=
 let root:=prepared_prefix_root candidate in let views:=region_read_view_ids root in
 fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source)&&
 direct_read_view_parametersb parameters views&&
 inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters root)&&
 inferred_write_origin_checkb parameters owned root&&
 inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters(prepared_prefix_full candidate operation following))&&
 inferred_write_origin_checkb parameters owned(prepared_prefix_full candidate operation following)&&
 forallb(fun id=>Nat.ltb id bound)(map fst parameters)&&forallb(fun id=>Nat.ltb id bound)owned&&
 retained_fixed_views_region(prepared_prefix_full candidate operation following).
Record prepared_prefix_facts parameters schema owned bound source candidate operation following:Prop:={
 ppf_fixed:fixed_views_region(fold_right RegionDo(RegionEnd ReturnExit[])source)=true;
 ppf_direct:direct_read_view_parametersb parameters(region_read_view_ids(prepared_prefix_root candidate))=true;
 ppf_prefix_separate:inferred_read_write_separationb parameters schema(region_read_view_ids(prepared_prefix_root candidate))
 (inferred_parameter_write_ids parameters(prepared_prefix_root candidate))=true;
 ppf_prefix_writes:inferred_write_origin_checkb parameters owned(prepared_prefix_root candidate)=true;
 ppf_full_separate:inferred_read_write_separationb parameters schema(region_read_view_ids(prepared_prefix_root candidate))
 (inferred_parameter_write_ids parameters(prepared_prefix_full candidate operation following))=true;
 ppf_full_writes:inferred_write_origin_checkb parameters owned(prepared_prefix_full candidate operation following)=true;
 ppf_parameters:identities_below bound(map fst parameters);
 ppf_owned:identities_below bound owned;
 ppf_descriptors:retained_fixed_views_region(prepared_prefix_full candidate operation following)=true
}.
Theorem prepared_prefix_checks_sound:forall parameters schema owned bound source candidate operation following,
 prepared_prefix_checks parameters schema owned bound source candidate operation following=true->
 prepared_prefix_facts parameters schema owned bound source candidate operation following.
Proof.
 intros parameters schema owned bound source candidate operation following Check.
 unfold prepared_prefix_checks in Check;repeat rewrite Bool.andb_true_iff in Check.
 constructor;try tauto.
 - apply Forall_forall;intros id Member.
   assert(Bounds:forallb(fun id=>Nat.ltb id bound)(map fst parameters)=true)by tauto.
   apply forallb_forall with(x:=id)in Bounds;[apply Nat.ltb_lt;exact Bounds|exact Member].
 - apply Forall_forall;intros id Member.
   assert(Bounds:forallb(fun id=>Nat.ltb id bound)owned=true)by tauto.
   apply forallb_forall with(x:=id)in Bounds;[apply Nat.ltb_lt;exact Bounds|exact Member].
Qed.
