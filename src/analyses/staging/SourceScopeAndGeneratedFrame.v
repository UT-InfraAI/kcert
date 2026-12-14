(** Checked source identity scopes and the actual fresh generated prefix. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence
 prefix.PurePrefix prefix.PurePrefixFreshness prefix.PurePrefixCorrespondence scheduling.ScopedIdentityAgreement
 staging.DenseOutputSource staging.DenseMemberSourceBinding staging.RegisterProductRegion mapping.SerialRectangularForm.
Import ListNotations.
Definition checked_source_identity_scope bound excluded id:=Nat.ltb id bound&&negb(existsb(Nat.eqb id)excluded).
Lemma checked_source_identity_scope_sound : forall bound excluded id,
 checked_source_identity_scope bound excluded id=true->(id<bound)%nat/\~In id excluded.
Proof.
 intros bound excluded id Check;apply Bool.andb_true_iff in Check as[Below Missing].
 apply Nat.ltb_lt in Below;apply Bool.negb_true_iff in Missing;split;[exact Below|].
 intros Inside;assert(Present:existsb(Nat.eqb id)excluded=true).
 { apply existsb_exists;exists id;split;[exact Inside|apply Nat.eqb_refl]. }
 rewrite Present in Missing;discriminate.
Qed.
Definition checked_source_setup_scope bound excluded instructions:=
 forallb(fun instruction=>forallb(checked_source_identity_scope bound excluded)(execution.BoundedStructured.structured_instruction_identities instruction))instructions.
Theorem checked_source_setup_scope_sound : forall bound excluded instructions,
 checked_source_setup_scope bound excluded instructions=true->
 Forall(scoped_structured_instruction(fun id=>(id<bound)%nat/\~In id excluded))instructions.
Proof.
 intros bound excluded instructions Checked;apply Forall_forall;intros instruction Member.
 unfold checked_source_setup_scope in Checked;apply forallb_forall with(x:=instruction)in Checked;[|exact Member].
 apply Forall_forall;intros id Inside;apply checked_source_identity_scope_sound.
 apply forallb_forall with(x:=id)in Checked;assumption.
Qed.
Lemma generated_offset_is_fresh : forall base start stride member bound,
 (bound<=base)%nat->forallb(fresh_pure_instructionb bound)(product_offset_prefix base start stride member)=true.
Proof.
 intros;unfold product_offset_prefix;cbn[forallb fresh_pure_instructionb pure_instruction_result];
 repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Theorem actual_product_generated_prefix_is_fresh : forall base geometry description,
 forallb(fresh_pure_instructionb base)(product_generated_prefix base geometry description)=true.
Proof.
 intros;unfold product_generated_prefix;rewrite !forallb_app;repeat rewrite Bool.andb_true_iff;repeat split.
 - cbn[forallb fresh_pure_instructionb pure_instruction_result];repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
 - apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[index[Present Included]].
   pose proof(generated_offset_is_fresh(base+3+3*index)%nat(rectangular_lower(dense_output_grid description))(rectangular_step(dense_output_grid description))index base ltac:(lia))as Fresh.
   apply forallb_forall with(x:=instruction)in Fresh;assumption.
 - apply forallb_forall;intros instruction Member;apply in_flat_map in Member as[index[Present Included]].
   pose proof(generated_offset_is_fresh(base+3+3*product_member_rows geometry+3*index)%nat(rectangular_inner_lower(rectangular_row(dense_output_grid description)))(rectangular_inner_step(rectangular_row(dense_output_grid description)))index base ltac:(lia))as Fresh.
   apply forallb_forall with(x:=instruction)in Fresh;assumption.
Qed.
Theorem actual_generated_prefix_preserves_source_scope : forall base geometry description iw context source_root generated,
 eval_pure_prefix iw context(product_generated_prefix base geometry description)source_root=Returned generated->
 environments_agree_below base source_root generated.
Proof. intros;eapply pure_prefix_preserves_below;[apply actual_product_generated_prefix_is_fresh|exact H]. Qed.
Theorem actual_generated_prefix_preserves_dot_scope : forall base geometry description iw context source_root generated,
 eval_pure_prefix iw context(product_generated_prefix base geometry description)source_root=Returned generated->
 environments_agree_in_scope(source_dot_scope base(dense_inner_induction(dense_output_inner description))(dense_inner_argument(dense_output_inner description)))source_root generated.
Proof. intros base geometry description iw context source_root generated Execute id[Below Missing].
 eapply actual_generated_prefix_preserves_source_scope;[exact Execute|exact Below]. Qed.
