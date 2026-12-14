(** Retain all established facts and upgrade owned scratch readability after publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryTotality TypedStorage.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Open Scope Z_scope.
Theorem admission_binding_initialized_transport : forall iw cfg owner first second fact binding,
 memory_initialized_extension first second ->admission_binding_models iw cfg owner first fact binding ->
 admission_binding_models iw cfg owner second fact binding.
Proof.
 intros iw cfg owner first second fact binding Extension Model;destruct fact;try exact Model.
 - destruct Model as[view[Binding[Width[Read Write]]]];exists view;split;[exact Binding|];split;[exact Width|];split.
   + intros index Range Enabled;destruct(Read index Range Enabled)as[raw Loaded].
     destruct(memref_load_initialized_extension _ _ _ _ _ _ _ _ Extension Loaded)as[actual Actual].
     rewrite Width in Actual;exists actual;exact Actual.
   + intros index Range Enabled;destruct(Write index Range Enabled)as[before Ready].
     rewrite <-Width in Ready.
     destruct(memref_store_ready_total _ _ _ _ _ _ _ _ _ _ Extension Ready(make_bits_well_formed iw(storage_type(view_element view))0))
     as[after[Stored Initialized]].
     rewrite Width in Stored;exists after;exact Stored.
 - destruct Model as[view[Binding[Typed[Read Write]]]];exists view;split;[exact Binding|];split;[exact Typed|];split.
   + intros index Range Enabled;destruct(Read index Range Enabled)as[raw Loaded].
     destruct(memref_load_initialized_extension _ _ _ _ _ _ _ _ Extension Loaded)as[actual Actual].
     change(view_element view=storage_representation(FloatingStorage format))in Typed.
     rewrite Typed in Actual;exists actual;exact Actual.
   + intros index Range Enabled;destruct(Write index Range Enabled)as[before Ready].
     change(view_element view=storage_representation(FloatingStorage format))in Typed.
     rewrite <-Typed in Ready.
     destruct(memref_store_ready_total _ _ _ _ _ _ _ _ _ _ Extension Ready(make_bits_well_formed iw(storage_type(view_element view))0))
     as[after[Stored Initialized]].
     rewrite Typed in Stored;exists after;exact Stored.
Qed.
Theorem admission_environment_initialized_transport : forall iw cfg owner first second facts env,
 memory_initialized_extension first second ->admission_environment_models iw cfg owner first facts env ->
 admission_environment_models iw cfg owner second facts env.
Proof.
 intros iw cfg owner first second facts env Extension Models id;specialize(Models id).
 destruct(admission_lookup facts id)as[fact|];[|exact Models].
 destruct Models as[binding[Known Model]];exists binding;split;[exact Known|].
 eapply admission_binding_initialized_transport;eassumption.
Qed.
Definition replace_admission_fact(facts:admission_facts)id fact :=
 map(fun entry=>if Nat.eqb(fst entry)id then(fst entry,fact)else entry)facts.
Theorem replaced_admission_lookup : forall facts replaced fact id,
 admission_lookup(replace_admission_fact facts replaced fact)id=
 match admission_lookup facts id with None=>None|Some old=>Some(if Nat.eqb id replaced then fact else old)end.
Proof.
 induction facts as[|[key old]rest IH];intros replaced fact id;cbn[replace_admission_fact admission_lookup fst map];[reflexivity|].
 destruct(Nat.eqb key replaced)eqn:Key;cbn[fst snd].
 - apply Nat.eqb_eq in Key;subst key;destruct(Nat.eqb id replaced)eqn:Same;[reflexivity|].
   specialize(IH replaced fact id);rewrite Same in IH;exact IH.
 - destruct(Nat.eqb id key)eqn:Here.
   + apply Nat.eqb_eq in Here;subst id;rewrite Key;reflexivity.
   + exact(IH replaced fact id).
Qed.
Theorem admission_environment_replace_existing : forall iw cfg owner memory facts env id old fact binding,
 admission_lookup facts id=Some old ->env id=Some binding ->admission_binding_models iw cfg owner memory fact binding ->
 admission_environment_models iw cfg owner memory facts env ->
 admission_environment_models iw cfg owner memory(replace_admission_fact facts id fact)env.
Proof.
 intros iw cfg owner memory facts env id old fact binding Present Binding Model Models other.
 rewrite replaced_admission_lookup;destruct(admission_lookup facts other)as[held|]eqn:Lookup.
 - destruct(Nat.eqb other id)eqn:Same.
   + apply Nat.eqb_eq in Same;subst other;exists binding;auto.
   + specialize(Models other);rewrite Lookup in Models;exact Models.
 - specialize(Models other);rewrite Lookup in Models;exact Models.
Qed.
Definition published_owned_entry_facts facts partial_id flag_id extent :=
 replace_admission_fact(replace_admission_fact facts partial_id(AdmissionFloatingView Binary32 extent true false))
 flag_id(AdmissionView Store32 extent true false).
Theorem actual_published_owned_entry_models : forall iw cfg owner first memory facts env partial_id flag_id extent partial_view flag_view partial_old flag_old,
 partial_id<>flag_id ->admission_lookup facts partial_id=Some partial_old ->admission_lookup facts flag_id=Some flag_old ->
 env partial_id=Some(FloatingMemrefBinding Binary32 partial_view)->env flag_id=Some(MemrefBinding flag_view)->
 admission_environment_models iw cfg owner first facts env ->memory_initialized_extension first memory ->
 dense_owned_word_access iw cfg owner memory partial_view extent ->published_dense_word_array iw cfg memory partial_view extent ->
 dense_owned_word_access iw cfg owner memory flag_view extent ->published_dense_word_array iw cfg memory flag_view extent ->
 admission_environment_models iw cfg owner memory(published_owned_entry_facts facts partial_id flag_id extent)env.
Proof.
 intros iw cfg owner first memory facts env partial_id flag_id extent partial_view flag_view partial_old flag_old
 Distinct PartialPresent FlagPresent PartialBinding FlagBinding Models Extension PartialAccess PartialPublished FlagAccess FlagPublished.
 assert(Transferred:admission_environment_models iw cfg owner memory facts env)by(eapply admission_environment_initialized_transport;eassumption).
 assert(PartialModel:admission_binding_models iw cfg owner memory(AdmissionFloatingView Binary32 extent true false)(FloatingMemrefBinding Binary32 partial_view))
 by(eapply dense_owned_published_floating_view_models;eassumption).
 assert(FlagModel:admission_binding_models iw cfg owner memory(AdmissionView Store32 extent true false)(MemrefBinding flag_view))
 by(eapply dense_owned_published_integer_view_models;eassumption).
 unfold published_owned_entry_facts;eapply admission_environment_replace_existing with(old:=flag_old).
 - rewrite replaced_admission_lookup,FlagPresent.
   rewrite(proj2(Nat.eqb_neq flag_id partial_id)ltac:(congruence));reflexivity.
 - exact FlagBinding.
 - exact FlagModel.
 - eapply admission_environment_replace_existing;eassumption.
Qed.
