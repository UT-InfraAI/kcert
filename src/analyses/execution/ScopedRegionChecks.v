(** Finite scope and effect checks for applying an original region. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence readonly.ReadonlyRegion rewrite.ScalarReplayFacts.
Import ListNotations.
Definition scoped_application_checksb bound condition arguments (input_types:list runtime_type) results (result_types:list runtime_type) body:=
 bounded_identitiesb bound arguments&&Nat.eqb(length arguments)(length input_types)&&
 replay_id_uniqueb arguments&&bounded_structured_regionb bound body&&readonly_regionb body&&
 Nat.leb bound condition&&forallb(fun id=>Nat.leb bound id)results&&
 replay_id_uniqueb results&&Nat.eqb(length results)(length result_types)&&
 forallb(fun id=>negb(Nat.eqb condition id))results.
Theorem scoped_application_checks_sound:forall bound condition arguments input_types results result_types body,
 scoped_application_checksb bound condition arguments input_types results result_types body=true->
 identities_below bound arguments/\length arguments=length input_types/\NoDup arguments/\
 bounded_structured_regionb bound body=true/\readonly_regionb body=true/\
 (bound<=condition)%nat/\Forall(fun id=>(bound<=id)%nat)results/\NoDup results/\
 length results=length result_types/\~In condition results.
Proof.
 intros bound condition arguments input_types results result_types body Checked.
 unfold scoped_application_checksb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 destruct Checked as[[[[[[[[[Ids Arity]Unique]Body]Readonly]Condition]Fresh]ResultsUnique]ResultsArity]Excluded].
 repeat split.
 - apply bounded_identitiesb_sound;exact Ids.
 - apply Nat.eqb_eq;exact Arity.
 - apply replay_id_uniqueb_spec;exact Unique.
 - exact Body.
 - exact Readonly.
 - apply Nat.leb_le;exact Condition.
 - apply Forall_forall;intros id Member;apply forallb_forall with(x:=id)in Fresh;[apply Nat.leb_le;exact Fresh|exact Member].
 - apply replay_id_uniqueb_spec;exact ResultsUnique.
 - apply Nat.eqb_eq;exact ResultsArity.
 - intro Member;apply forallb_forall with(x:=condition)in Excluded;[rewrite Nat.eqb_refl in Excluded;discriminate|exact Member].
Qed.
Record checked_scoped_application bound condition arguments input_types results result_types body:={
 scoped_application_checked:scoped_application_checksb bound condition arguments input_types results result_types body=true
}.
Definition certify_scoped_application bound condition arguments input_types results result_types body:
 option(checked_scoped_application bound condition arguments input_types results result_types body).
Proof.
 destruct(scoped_application_checksb bound condition arguments input_types results result_types body)eqn:Checked;
 [exact(Some{|scoped_application_checked:=Checked|})|exact None].
Defined.
