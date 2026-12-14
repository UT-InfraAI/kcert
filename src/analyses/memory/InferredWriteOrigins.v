(** Actual nested store events retain caller or owned-scratch provenance. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames execution.IterationControl execution.StructuredControlFrame execution.StructuredBindingFrame readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.

Definition inferred_parameter_write_ids parameters body:=filter(fun id=>
 match find_read_view_parameter parameters id with Some _=>true|None=>false end)(region_write_view_ids body).
Definition inferred_write_origin_checkb parameters owned body:=forallb(fun id=>
 match find_read_view_parameter parameters id with Some _=>true|None=>existsb(Nat.eqb id)owned end)(region_write_view_ids body).
Definition owned_write_view_bindings owned(environment:runtime_environment):=
 forall id,In id owned->exists binding view,environment id=Some binding/\runtime_view_layout binding=Some view/\view_space view<>GlobalSpace.
Definition inferred_write_environment parameters values owned environment:=
 parameter_environment parameters values environment/\owned_write_view_bindings owned environment.

Theorem inferred_write_environment_frame:forall parameters values owned,
 environment_frame_property(inferred_write_environment parameters values owned).
Proof.
 intros parameters values owned before after Frame[Parameters Owned];split.
 - eapply parameter_environment_preserved;eassumption.
 - intros id Member;destruct(Owned _ Member)as[binding[view[Known[Layout Space]]]].
   exists binding,view;repeat split;try assumption;apply Frame;exact Known.
Qed.
Lemma structured_part_write_views:forall child root,
 structured_region_part child root->incl(region_write_view_ids child)(region_write_view_ids root).
Proof.
 intros child root Part;induction Part;intros view Member;cbn[region_write_view_ids];try exact Member.
 - apply in_or_app;right;apply IHPart;exact Member.
 - apply in_or_app;left;apply IHPart;exact Member.
 - apply in_or_app;left;apply in_or_app;left;apply IHPart;exact Member.
 - apply in_or_app;left;apply in_or_app;right;apply IHPart;exact Member.
Qed.

Lemma traced_store_global_view_space:forall iw cfg owner memory binding args value final event view,
 runtime_view_layout binding=Some view->traced_runtime_memref_store iw cfg owner memory binding args value=Returned(final,event)->
 event_domain event=GlobalDomain->view_space view=GlobalSpace.
Proof.
 intros iw cfg owner memory binding args value final event view Layout Store Global.
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[actual[container[Actual[Converted Recorded]]]].
 rewrite Layout in Actual;injection Actual as Same;subst actual.
 pose proof(traced_memref_store_result _ _ _ _ _ _ _ _ _ Recorded)as Execute.
 unfold eval_memref_store in Execute.
 destruct(admit_descriptor iw cfg memory view)as[[]|reason| |reason|reason]eqn:Admit;cbn[bind_execution]in Execute;try discriminate.
 destruct(admit_descriptor_sound _ _ _ _ Admit)as[_[allocation[Known[_[Space Rest]]]]].
 destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Recorded)as[Valid[_[_[Identity Tail]]]].
 destruct Valid as[other[Other[Domain RestValid]]];rewrite Identity,Known in Other;injection Other as Same;subst other.
 rewrite <-Domain,Global in Space;exact Space.
Qed.

Theorem checked_traced_store_write_origin:forall parameters values owned root id environment binding iw cfg owner memory args value final event,
 inferred_write_origin_checkb parameters owned root=true->In id(region_write_view_ids root)->
 inferred_write_environment parameters values owned environment->environment id=Some binding->
 traced_runtime_memref_store iw cfg owner memory binding args value=Returned(final,event)->
 inferred_write_event_origin parameters values(inferred_parameter_write_ids parameters root)event.
Proof.
 intros parameters values owned root id environment binding iw cfg owner memory args value final event
 Checked Member[Parameters Owned]Known Store.
 destruct(event_domain event)eqn:Domain;[right|left;congruence|left;congruence].
 destruct(traced_runtime_store_origin _ _ _ _ _ _ _ _ _ Store)as[view[container[Layout[Converted Recorded]]]].
 unfold inferred_write_origin_checkb in Checked;apply forallb_forall with(x:=id)in Checked;[|exact Member].
 destruct(find_read_view_parameter parameters id)as[position|]eqn:Found.
 - exists id,position,view;split.
   + unfold inferred_parameter_write_ids;apply filter_In;split;[exact Member|rewrite Found;reflexivity].
   + split;[exact Found|];split.
     * eapply inferred_parameter_argument_view;eassumption.
     * destruct(traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Recorded)as[_[_[_[Identity Rest]]]];exact Identity.
 - apply existsb_exists in Checked as[key[Present Equal]];apply Nat.eqb_eq in Equal;subst key.
   destruct(Owned _ Present)as[actual[descriptor[Binding[Actual NonGlobal]]]].
   rewrite Known in Binding;injection Binding as Same;subst actual;rewrite Layout in Actual;injection Actual as Same;subst descriptor.
   exfalso;apply NonGlobal;eapply traced_store_global_view_space;eassumption.
Qed.

Theorem checked_nested_thread_store_origin:forall parameters values owned root iw cfg context control memory event,
 inferred_write_origin_checkb parameters owned root=true->
 structured_control_frame root(inferred_write_environment parameters values owned)control->
 thread_access iw cfg context control memory=Returned(Some event)->event_mode event=WriteAccess->
 inferred_write_event_origin parameters values(inferred_parameter_write_ids parameters root)event.
Proof.
 intros parameters values owned root iw cfg context control memory event Checked Frame Access Write.
 destruct control as[expected types region environment rest|];[|discriminate].
 destruct Frame as[Part[Environment Parents]].
 destruct region as[kind ids|instruction following];[discriminate|].
 destruct instruction;cbn[thread_access]in Access;try discriminate.
 - destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason]eqn:View;cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_load iw cfg(execution_access_context context)memory binding args)as[[value recorded]|reason| |reason|reason]eqn:Load;
   cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   destruct(traced_runtime_load_faithful _ _ _ _ _ _ _ _ Load)as[_[[Mode Rest]Other]];congruence.
 - destruct(lookup_runtime_view environment view)as[binding|reason| |reason|reason]eqn:View;cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_binding environment value)as[stored|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(lookup_scalars environment indices)as[args|reason| |reason|reason];cbn[bind_execution]in Access;try discriminate.
   destruct(traced_runtime_memref_store iw cfg(execution_access_context context)memory binding args stored)as[[final recorded]|reason| |reason|reason]eqn:Store;
   cbn[bind_execution]in Access;try discriminate;injection Access as Same;subst recorded.
   unfold lookup_runtime_view in View.
   destruct(environment view)as[actual|]eqn:Known;cbn[bind_execution]in View;try discriminate.
   destruct actual;try discriminate;injection View as Same;subst binding.
   all:eapply checked_traced_store_write_origin;
    [exact Checked|eapply structured_part_write_views;[exact Part|cbn[region_write_view_ids];left;reflexivity]|exact Environment|exact Known|exact Store].
Qed.
