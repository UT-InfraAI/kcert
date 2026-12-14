(** Attributed entries agree on every original non-root SSA identity. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import coalesce.CoalescedObservationBindings.
Import ListNotations.
Theorem coalesced_attributed_entry_agreement:forall first_declarations second_declarations arguments first_instances second_instances first_owner second_owner first second observations,
 map attribution_identity first_declarations=map attribution_identity second_declarations->
 (forall id,In id observations->~In id(map attribution_identity first_declarations))->
 bind_attributions arguments first_declarations first_instances first_owner=Returned first->
 bind_attributions arguments second_declarations second_instances second_owner=Returned second->
 environments_agree_on observations first second.
Proof.
 intros first_declarations second_declarations arguments first_instances second_instances first_owner second_owner first second observations
 Ids Observed First Second id Member.
 rewrite(bind_attributions_frame _ _ _ _ _ _ First(Observed id Member)).
 rewrite(bind_attributions_frame _ _ _ _ _ _ Second ltac:(rewrite <-Ids;apply Observed;exact Member));reflexivity.
Qed.
Theorem coalesced_attributed_observation_agreement:forall first_declarations second_declarations arguments first_instances second_instances first_owner second_owner first second bound,
 map attribution_identity first_declarations=map attribution_identity second_declarations->
 bind_attributions arguments first_declarations first_instances first_owner=Returned first->
 bind_attributions arguments second_declarations second_instances second_owner=Returned second->
 environments_agree_on(coalesced_observation_ids(map attribution_identity first_declarations)bound)first second.
Proof.
 intros;eapply coalesced_attributed_entry_agreement;[exact H| |exact H0|exact H1].
 intros id Member;apply coalesced_observation_ids_spec in Member;tauto.
Qed.
