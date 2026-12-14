(** Translation validation of the direct gather and the proposed Winograd source.
    Parse both decoded bodies. Bind the shape and all four argument roles so two
    equal-sized memrefs cannot be exchanged in the rewrite. Serial re-intake
    additionally checks the entire candidate signature and the original caller
    contract. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate.
From Kcert.Analyses.ordered_phase Require Import OrderedPhaseTemplate OrderedPhaseRecipe.
From Kcert.Analyses.winograd Require Import WinogradRecipe DirectShape.

Definition winograd_shape_eq_dec (a b:wg_shape) : {a=b}+{a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

Definition winograd_arguments_eq_dec (a b:nat*nat*nat*nat) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.

Definition winograd_direct_recipe (original:decoded_function) :=
  match xq_source_recipe original with
  | Some (_,ids,shape,args) =>
    match winograd_check_shape (tqi_dims (xqi_tq ids)) shape with
    | inl s => inl (s,args)
    | inr reason => inr reason end
  | None => inr WinogradSource end.

Definition winograd_validate_pair (original candidate:decoded_function) :=
  match winograd_direct_recipe original with
  | inr reason => inr reason
  | inl (shape,args) => match wg_source_recipe candidate with
    | Some (_,_,other,positions) =>
      if winograd_shape_eq_dec shape other then
        if winograd_arguments_eq_dec args positions then inl shape else inr WinogradSource
      else inr WinogradOutput
    | None => inr WinogradSource end end.

Theorem winograd_validate_pair_sound : forall original candidate s,
  winograd_validate_pair original candidate=inl s ->
  exists syntax ids shape args next_syntax next_ids,
    xq_source_recipe original=Some (syntax,ids,shape,args) /\
    winograd_check_shape (tqi_dims (xqi_tq ids)) shape=inl s /\
    wg_source_recipe candidate=Some (next_syntax,next_ids,s,args).
Proof.
  intros original candidate s. unfold winograd_validate_pair, winograd_direct_recipe.
  destruct (xq_source_recipe original) as [[[[syntax ids] shape] args]|] eqn:Before; [|discriminate].
  destruct (winograd_check_shape _ shape) as [expected|] eqn:Geometry; [|discriminate].
  destruct (wg_source_recipe candidate) as [[[[next_syntax next_ids] other] positions]|] eqn:After; [|discriminate].
  destruct (winograd_shape_eq_dec expected other) as [<-|]; [|discriminate].
  destruct (winograd_arguments_eq_dec args positions) as [<-|]; [|discriminate].
  intro Accepted; injection Accepted as <-. eauto 10.
Qed.

From Kcert.Analyses.ordered_conv Require Import ConvRecipe ConvSourceTemplate.
Definition winograd_forward_recipe (original:decoded_function) :=
  match cs_source_recipe original with
  | Some (_,ids,shape,args) =>
    match winograd_check_shape (csi_dims ids) (winograd_forward_geometry shape) with
    | inl s=>inl (s,args) | inr reason=>inr reason end
  | None=>inr WinogradSource end.
