(** Finite checks build the renamed chain certificate inside the prover. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR StaticStructured.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence readonly.ReadonlyRegion vector.VectorScalarRenaming.
From Kcert.Analyses Require Import memory.RenamedReadonlyChains.
Import ListNotations.
Definition renamed_lane_frameb bound(other:nat->nat)candidate:=
 forallb(fun id=>negb(existsb(Nat.eqb(other id))(instruction_result_ids candidate)))(seq 0 bound).
Lemma renamed_lane_frameb_sound:forall bound other candidate,
 renamed_lane_frameb bound other candidate=true->renamed_lane_frame bound other candidate.
Proof.
 intros bound other candidate Check id Bound Member.
 apply forallb_forall with(x:=id)in Check;[|apply in_seq;lia].
 apply Bool.negb_true_iff in Check.
 assert(Found:existsb(Nat.eqb(other id))(instruction_result_ids candidate)=true).
 { apply existsb_exists;exists(other id);split;[exact Member|apply Nat.eqb_refl]. }
 congruence.
Qed.
Definition certify_renamed_readonly_instruction bound rename other source:
 option{candidate:structured_instruction|checked_renamed_readonly_instruction bound rename other source candidate}.
Proof.
 destruct(bounded_elementwise_instructionb bound source)eqn:Bounded;[|exact None].
 destruct(readonly_primitiveb source)eqn:Read;[|exact None].
 destruct(vector_rename_instruction rename source)as[candidate|]eqn:Rename;[|exact None].
 destruct(renamed_lane_frameb bound other candidate)eqn:Frame;[|exact None].
 refine(Some(exist _ candidate _));constructor.
 - apply bounded_elementwise_instructionb_sound;exact Bounded.
 - exact Read.
 - exact Rename.
 - apply renamed_lane_frameb_sound;exact Frame.
Defined.
Fixpoint certify_renamed_readonly_chain bound rename other source:
 option{candidate:list structured_instruction|Forall2(checked_renamed_readonly_instruction bound rename other)source candidate}.
Proof.
 destruct source as[|head tail].
 - exact(Some(exist _ [] (Forall2_nil _))).
 - destruct(certify_renamed_readonly_instruction bound rename other head)as[[mapped First]|];[|exact None].
   destruct(certify_renamed_readonly_chain bound rename other tail)as[[rest Remaining]|];[|exact None].
   refine(Some(exist _ (mapped::rest) _));constructor;assumption.
Defined.
Theorem checked_renamed_chain_readonly:forall source candidate bound rename other,
 Forall2(checked_renamed_readonly_instruction bound rename other)source candidate->
 forallb readonly_primitiveb source=true.
Proof.
 intros source candidate bound rename other Check;induction Check;[reflexivity|].
 cbn[forallb];rewrite(renamed_readonly_effect _ _ _ _ _ H),IHCheck;reflexivity.
Qed.
