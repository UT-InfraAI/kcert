(** The existing structured-body check bounds every read, result, and nested
    binder. Scoped replay uses this fact without an extra caller premise. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence.
Import ListNotations.

Theorem checked_structured_identities:forall body bound,
 bounded_structured_regionb bound body=true ->bounded_structured_region bound body.
Proof.
 fix IH 1;intros body bound Checked;destruct body as[kind ids|instruction following].
 - apply bounded_identitiesb_sound;exact Checked.
 - apply bounded_structured_region_head in Checked as[Head Tail].
   unfold bounded_structured_region,identities_below;cbn[structured_region_identities];apply Forall_app;split.
   2:exact(IH following bound Tail).
   destruct instruction;cbn[bounded_structured_instructionb bounded_elementwise_instructionb elementwise_instruction_ids]in Head;
   try discriminate.
   all:try(exact(bounded_identitiesb_sound bound _ Head)).
   + repeat rewrite Bool.andb_true_iff in Head;destruct Head as[[Ids Yes]No].
     change(Forall(fun id=>(id<bound)%nat)
       ((condition::results)++(structured_region_identities yes++structured_region_identities no))).
     apply Forall_app;split;[exact(bounded_identitiesb_sound _ _ Ids)|].
     apply Forall_app;split;[exact(IH yes bound Yes)|exact(IH no bound No)].
   + apply Bool.andb_true_iff in Head as[Ids Body].
     assert(Whole:Forall(fun id=>(id<bound)%nat)
       ((lower::upper::step::induction::arguments++initial++results)++structured_region_identities body)).
     { apply Forall_app;split;[exact(bounded_identitiesb_sound _ _ Ids)|exact(IH body bound Body)]. }
     cbn[structured_instruction_identities app]in Whole|-*;repeat rewrite<-app_assoc in Whole;repeat rewrite<-app_assoc;exact Whole.
Qed.

Theorem checked_structured_identity_bound:forall body bound,
 bounded_structured_regionb bound body=true ->structured_identity_bound_check bound body=true.
Proof. intros body bound Checked;apply structured_identity_bound_check_spec;exact(checked_structured_identities _ _ Checked). Qed.
