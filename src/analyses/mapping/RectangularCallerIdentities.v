(** * Caller signature checks supply initial SSA freshness.
    Argument identities stay below the generated bound and exclude both loop
    induction identities. These checks depend only on the decoded signature. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import KernelArguments.
Import ListNotations.
Definition rectangular_parameter_identities_check bound row column (parameters:list parameter) :=
  forallb (fun parameter=>let id:=fst parameter in Nat.ltb id bound && negb (Nat.eqb id row) && negb (Nat.eqb id column)) parameters.
Theorem attached_argument_identities : forall parameters values arguments,
  attach_arguments parameters values=Returned arguments -> argument_ids arguments=map fst parameters.
Proof.
  intros parameters values arguments E;destruct (attach_arguments_exact _ _ _ E) as [Esignature Evalues].
  rewrite <-Esignature;unfold argument_ids,argument_signature;rewrite map_map;reflexivity.
Qed.
Theorem checked_rectangular_caller_fresh : forall bound row column parameters values arguments,
  rectangular_parameter_identities_check bound row column parameters=true -> attach_arguments parameters values=Returned arguments ->
  argument_environment arguments row=None /\ argument_environment arguments column=None /\
  (forall id,(bound<=id)%nat -> argument_environment arguments id=None).
Proof.
  intros bound row column parameters values arguments Hcheck Eattach.
  assert (Hfacts:forall id,In id (map fst parameters) -> (id<bound)%nat /\ id<>row /\ id<>column).
  { intros id Hin;apply in_map_iff in Hin as [[other ty] [Eid Hin]];cbn in Eid;subst other.
    apply forallb_forall with (x:=(id,ty)) in Hcheck;[|exact Hin].
    cbn in Hcheck;repeat rewrite Bool.andb_true_iff in Hcheck;destruct Hcheck as [[Hb Hr] Hc].
    apply Nat.ltb_lt in Hb;apply Bool.negb_true_iff in Hr,Hc;apply Nat.eqb_neq in Hr,Hc;auto. }
  split;[|split].
  - apply lookup_argument_absent;rewrite (attached_argument_identities _ _ _ Eattach);intros Hin.
    destruct (Hfacts _ Hin) as [Hb [Hr Hc]];contradiction.
  - apply lookup_argument_absent;rewrite (attached_argument_identities _ _ _ Eattach);intros Hin.
    destruct (Hfacts _ Hin) as [Hb [Hr Hc]];contradiction.
  - intros id Hid;apply lookup_argument_absent;rewrite (attached_argument_identities _ _ _ Eattach);intros Hin.
    destruct (Hfacts _ Hin) as [Hb Hrest];lia.
Qed.
