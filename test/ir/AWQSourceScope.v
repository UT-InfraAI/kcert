(** Phase-specific source scopes retain caller facts and classify actual views. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome StructuredIR SequenceAdmission.
From Kcert.Analyses Require Import execution.StructuredControlFrame execution.StructuredFootprints prefix.PrefixExecution.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQLocalPublicationEntry.
Import ListNotations.
Definition awq_source_input_views:=[0%nat;1%nat;2%nat;3%nat].
Definition awq_source_postload_views:=awq_source_input_views++[60%nat;61%nat].
Definition phase_load_views_check views instruction:=match instruction with
 |LoadInstruction _ view _=>existsb(Nat.eqb view)views|StoreInstruction _ _ _=>false|_=>true end.
Definition phase_post_views_check instruction:=match instruction with
 |LoadInstruction _ view _=>existsb(Nat.eqb view)awq_source_postload_views
 |StoreInstruction view _ _=>Nat.eqb view 4|_=>true end.
Example actual_awq_local_body_input_scope :forallb(phase_load_views_check awq_source_input_views)(structured_instructions awq_local_body)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_postbarrier_view_scope :forallb phase_post_views_check(structured_instructions awq_postbarrier_suffix)=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_awq_idle_branch_has_no_instructions :structured_instructions awq_nonleader_branch=[] /\structured_instructions awq_outer_following=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem structured_prefix_scope_contains_following :forall prefix child following,
 structured_region_part child following ->structured_region_part child(fold_right RegionDo following prefix).
Proof. induction prefix;intros;cbn;[exact H|apply StructuredPartNext;apply IHprefix;exact H]. Qed.
Theorem actual_awq_local_body_source_scope :structured_region_part awq_local_body awq_parallel_body.
Proof.
 rewrite actual_awq_local_and_sink_decomposition,actual_awq_boolean_loop_syntax;apply structured_prefix_scope_contains_following.
 apply StructuredPartLoop;constructor.
Qed.
Theorem actual_awq_postbarrier_source_scope :structured_region_part awq_postbarrier_suffix awq_parallel_body.
Proof.
 assert(Split:awq_parallel_body=fold_right RegionDo
 (RegionDo(match awq_local_sink_region with RegionDo _ (RegionDo _ (RegionDo _ (RegionDo barrier _)))=>barrier|_=>StoreInstruction 60 73[62%nat]end)
 awq_postbarrier_suffix)awq_prebarrier_prefix)by(vm_compute;reflexivity).
 rewrite Split;apply structured_prefix_scope_contains_following;apply StructuredPartNext;constructor.
Qed.
Theorem actual_awq_leader_branch_source_scope :structured_region_part awq_leader_branch awq_parallel_body.
Proof.
 eapply structured_region_part_trans;[exact actual_awq_postbarrier_source_scope|].
 rewrite actual_awq_postbarrier_decomposition;apply structured_prefix_scope_contains_following;apply StructuredPartYes;constructor.
Qed.
Theorem actual_awq_local_load_is_original_input :forall result view indices,
 In(LoadInstruction result view indices)(structured_instructions awq_local_body)->In view awq_source_input_views.
Proof.
 intros result view indices Member;pose proof actual_awq_local_body_input_scope as Checked.
 apply forallb_forall with(x:=LoadInstruction result view indices)in Checked;[|exact Member].
 cbn[phase_load_views_check]in Checked;apply existsb_exists in Checked as[id[Inside Equal]];apply Nat.eqb_eq in Equal;subst;exact Inside.
Qed.
Theorem actual_awq_local_body_has_no_store :forall view value indices,
 ~In(StoreInstruction view value indices)(structured_instructions awq_local_body).
Proof.
 intros view value indices Member;pose proof actual_awq_local_body_input_scope as Checked.
 apply forallb_forall with(x:=StoreInstruction view value indices)in Checked;[|exact Member];discriminate.
Qed.
Theorem actual_awq_postload_is_input_or_owned_scratch :forall result view indices,
 In(LoadInstruction result view indices)(structured_instructions awq_postbarrier_suffix)->In view awq_source_input_views \/view=60%nat \/view=61%nat.
Proof.
 intros result view indices Member;pose proof actual_awq_postbarrier_view_scope as Checked.
 apply forallb_forall with(x:=LoadInstruction result view indices)in Checked;[|exact Member].
 cbn[phase_post_views_check]in Checked;apply existsb_exists in Checked as[id[Inside Equal]];apply Nat.eqb_eq in Equal;subst.
 unfold awq_source_postload_views in Inside;apply in_app_or in Inside.
 destruct Inside as[Original|Owned];[left;exact Original|right].
 cbn in Owned;destruct Owned as[Partial|[Flag|Empty]];
 [left;symmetry;exact Partial|right;symmetry;exact Flag|contradiction].
Qed.
Theorem actual_awq_poststore_is_original_output :forall view value indices,
 In(StoreInstruction view value indices)(structured_instructions awq_postbarrier_suffix)->view=4%nat.
Proof.
 intros view value indices Member;pose proof actual_awq_postbarrier_view_scope as Checked.
 apply forallb_forall with(x:=StoreInstruction view value indices)in Checked;[|exact Member];apply Nat.eqb_eq;exact Checked.
Qed.
Definition awq_post_retained_ids:=[0%nat;1%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;62%nat;73%nat;74%nat;75%nat].
Example actual_awq_post_entry_retains_source_tid_and_local_facts :
 map(admission_lookup awq_postguard_facts)awq_post_retained_ids=map(admission_lookup awq_prebarrier_facts)awq_post_retained_ids.
Proof. vm_compute;reflexivity. Qed.
Theorem actual_awq_postguards_preserve_actual_bindings :forall fuel cfg context env memory remaining local final,
 eval_instruction_prefix fuel Index64 cfg context awq_postguard_prefix env memory=Returned(remaining,(local,final))->
 forall id binding,env id=Some binding ->local id=Some binding.
Proof. intros;eapply instruction_prefix_preserves_existing;eassumption. Qed.
