(** The finite scope plan constructs a readonly candidate for launch transport. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import readonly.ReadonlyRegion vector.VectorScalarRenaming memory.RenamedReadonlyChains memory.RenamedReadonlyScopeBody readonly.ReadonlyScopePlan readonly.ReadonlyScopePlanExecution fusion.FusedProgramObserved.
Import ListNotations.
Theorem checked_renamed_chain_candidate_readonly:forall source candidate bound rename other,
 Forall2(checked_renamed_readonly_instruction bound rename other)source candidate->forallb readonly_instructionb candidate=true.
Proof.
 intros source candidate bound rename other Checked;induction Checked;[reflexivity|].
 destruct H as[Bound Read Rename Frame].
 assert(Effect:readonly_instructionb y=true).
 { destruct x;cbn[vector_rename_instruction]in Rename;try discriminate;inversion Rename;subst;exact Read. }
 cbn[forallb];rewrite Effect,IHChecked;reflexivity.
Qed.
Theorem interleaved_readonly_chains:forall first second,
 forallb readonly_instructionb first=true->forallb readonly_instructionb second=true->
 forallb readonly_instructionb(interleave_primitive_chains first second)=true.
Proof.
 induction first as[|head tail IH];intros second First Second;[exact Second|].
 destruct second as[|other rest];[rewrite interleave_primitive_chains_nil;exact First|].
 cbn[forallb]in First,Second;apply Bool.andb_true_iff in First as[Head Tail];apply Bool.andb_true_iff in Second as[Other Rest].
 cbn[interleave_primitive_chains forallb];rewrite Head,Other,(IH _ Tail Rest);reflexivity.
Qed.
Theorem renamed_common_scope_readonly:forall condition left right left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs,
 forallb readonly_instructionb first_mapped=true->forallb readonly_instructionb second_mapped=true->
 readonly_regionb(renamed_common_scope condition left right left_arguments right_arguments left_input_types right_input_types
 left_operands right_operands first_mapped second_mapped left_outputs right_outputs)=true.
Proof.
 intros;unfold renamed_common_scope;cbn[readonly_regionb readonly_instructionb ScopedRegionApplication.scoped_value_alias].
 apply fusion_readonly_fold;[apply interleaved_readonly_chains;assumption|reflexivity].
Qed.
Theorem readonly_scope_plan_candidate_readonly:forall fresh source(plan:checked_readonly_scope_pair fresh source),
 readonly_regionb(readonly_scope_plan_candidate _ _ plan)=true.
Proof.
 intros;unfold readonly_scope_plan_candidate;apply renamed_common_scope_readonly.
 - eapply checked_renamed_chain_candidate_readonly;exact(rsp_left_checked _ _ plan).
 - eapply checked_renamed_chain_candidate_readonly;exact(rsp_right_checked _ _ plan).
Qed.
