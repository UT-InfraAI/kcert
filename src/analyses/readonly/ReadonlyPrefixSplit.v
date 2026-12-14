(** Split a maximal readonly primitive prefix without compiler-stage dependencies. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import readonly.ReadonlyRegion.
Import ListNotations.
Fixpoint readonly_prefix_split source := match source with
 |RegionDo instruction next=>if readonly_primitiveb instruction then
 let '(prefix,rest):=readonly_prefix_split next in(instruction::prefix,rest)else([],source)
 |_ =>([],source)end.
Theorem readonly_prefix_split_exact:forall source prefix rest,
 readonly_prefix_split source=(prefix,rest)->source=fold_right RegionDo rest prefix.
Proof.
 induction source as[kind values|instruction next IH];intros prefix rest Split;cbn[readonly_prefix_split]in Split.
 - injection Split as <- <-;reflexivity.
 - destruct(readonly_primitiveb instruction).
   + destruct(readonly_prefix_split next)as[following tail]eqn:Tail;injection Split as <- <-;
     cbn[fold_right];rewrite<-(IH _ _ eq_refl);reflexivity.
   + injection Split as <- <-;reflexivity.
Qed.
Theorem readonly_prefix_split_checked:forall source prefix rest,
 readonly_prefix_split source=(prefix,rest)->forallb readonly_primitiveb prefix=true.
Proof.
 induction source as[kind values|instruction next IH];intros prefix rest Split;cbn[readonly_prefix_split]in Split.
 - injection Split as <- <-;reflexivity.
 - destruct(readonly_primitiveb instruction)eqn:Read.
   + destruct(readonly_prefix_split next)as[following tail]eqn:Tail;injection Split as <- <-;
     cbn[forallb];rewrite Read,(IH _ _ eq_refl);reflexivity.
   + injection Split as <- <-;reflexivity.
Qed.
