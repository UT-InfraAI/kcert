(** * A decidable check for the group-body relation [gf_region] (#1639). *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredEquality RegionComparison.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupRegion.
Import ListNotations.

Section Check.
Variables (scope : list nat) (rename : nat -> nat) (Lv Sv Tv : nat -> bool) (target : nat -> nat) (S : Z).

Definition gf_view_okb instruction : bool := match instruction with
  | LoadInstruction _ v _ => Lv v
  | StoreInstruction v _ _ => Sv v
  | _ => true end.

Fixpoint gf_regionb facts body renamed {struct body} : bool :=
  match body with
  | RegionEnd kind ids =>
      structured_region_equalb renamed (RegionEnd kind (map rename ids)) && forallb (fun x => memb x scope) ids
  | RegionDo instruction following =>
      match gf_subst_load Tv instruction with
      | Some (x, v, idx) =>
          memb x scope && Nat.eqb (rename x) (target v) && gf_affineb facts idx 1 0 0 &&
          gf_regionb facts following renamed
      | None =>
          match renamed with
          | RegionDo instruction' following' =>
              (match instruction, instruction' with
               | ForInstruction lower upper step induction arguments initial results types nested,
                 ForInstruction _ _ _ _ _ _ _ _ nested' =>
                   structured_region_equalb (RegionDo instruction' (RegionEnd YieldExit []))
                     (RegionDo (ForInstruction (rename lower) (rename upper) (rename step) (rename induction)
                        (map rename arguments) (map rename initial) (map rename results) types nested')
                        (RegionEnd YieldExit [])) &&
                   forallb (fun x => memb x scope) (lower :: upper :: step :: induction :: arguments ++ initial ++ results) &&
                   gf_regionb facts nested nested'
               | IfInstruction condition results types yes no, IfInstruction _ _ _ yes' no' =>
                   structured_region_equalb (RegionDo instruction' (RegionEnd YieldExit []))
                     (RegionDo (IfInstruction (rename condition) (map rename results) types yes' no')
                        (RegionEnd YieldExit [])) &&
                   forallb (fun x => memb x scope) (condition :: results) &&
                   gf_regionb facts yes yes' && gf_regionb facts no no'
               | ForInstruction _ _ _ _ _ _ _ _ _, _ => false
               | IfInstruction _ _ _ _ _, _ => false
               | _, _ =>
                   (if certify_scoped_primitive scope rename instruction instruction' then true else false) &&
                   gf_view_okb instruction
               end) && gf_regionb (gf_fact_step S facts instruction) following following'
          | RegionEnd _ _ => false
          end
      end
  end.

Lemma forallb_memb_Forall : forall l, forallb (fun x => memb x scope) l = true -> Forall (fun x => In x scope) l.
Proof.
  intros l H; apply Forall_forall; intros x Hx; rewrite forallb_forall in H; apply memb_sound; exact (H x Hx).
Qed.

Theorem gf_regionb_sound : forall body facts renamed,
  gf_regionb facts body renamed = true ->
  gf_region (fun x => In x scope) rename Lv Sv Tv target S facts body renamed.
Proof.
  fix IH 1; intros body facts renamed H; destruct body as [kind ids|instruction following].
  - cbn [gf_regionb] in H; cbn [gf_region].
    apply andb_true_iff in H as [Eq Sc]; apply structured_region_equalb_spec in Eq; subst renamed.
    split; [reflexivity|split; [reflexivity|exact (forallb_memb_Forall _ Sc)]].
  - cbn [gf_regionb] in H; cbn [gf_region].
    destruct (gf_subst_load Tv instruction) as [[[x v] idx]|] eqn:Sub.
    + repeat rewrite andb_true_iff in H; destruct H as [[[Hx Ht] Hi] Hf].
      split; [apply memb_sound; exact Hx|split; [apply Nat.eqb_eq; exact Ht|split; [exact Hi|exact (IH _ _ _ Hf)]]].
    + destruct renamed as [|instruction' following']; [discriminate|].
      apply andb_true_iff in H as [Head Tail]; split; [|exact (IH _ _ _ Tail)].
      destruct instruction; destruct instruction'; try discriminate;
      repeat rewrite andb_true_iff in Head;
      try (destruct Head as [Cert Ok];
           destruct (certify_scoped_primitive scope rename _ _) as [[Ids Ren]|]; [|discriminate];
           split; [exact Ids|split; [exact Ren|cbn; cbn in Ok; first [exact Ok|exact I]]]).
      * destruct Head as [[[Eq Sc] Yes] No]; apply structured_region_equalb_spec in Eq; inversion Eq; subst.
        split; [reflexivity|split; [exact (forallb_memb_Forall _ Sc)|split; [exact (IH _ _ _ Yes)|exact (IH _ _ _ No)]]].
      * destruct Head as [[Eq Sc] Nest]; apply structured_region_equalb_spec in Eq; inversion Eq; subst.
        split; [reflexivity|split; [exact (forallb_memb_Forall _ Sc)|exact (IH _ _ _ Nest)]].
Qed.
End Check.
