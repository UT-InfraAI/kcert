(** A compiler-built reached-index reference recovers defined original half
    operands without requiring a defined value for a dead actual carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeStructured RuntimeTypes
 StructuredIR ExecutionOutcome SequenceAdmission FloatingTransportTotality LoopTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.GuardedHalfDotLoopCoupling readonly.ReadonlyPrefixReadSetTransport admission.ValueRegionAdmission admission.AdmissionCertificate memory.RankOneAccess.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixAdmissionFacts.
From Kcert.Domains.halfdot Require Import HalfDotPrefixAdmission.
Import ListNotations.
Open Scope Z_scope.

Lemma same_first_pair_binding_outside_carry:forall environment induction carry index first_seed second_seed first second,
 bind_runtime_values environment[induction;carry][index;first_seed]=Returned first ->
 bind_runtime_values environment[induction;carry][index;second_seed]=Returned second ->
 forall id,id<>carry ->first id=second id.
Proof.
 intros environment induction carry index first_seed second_seed first second First Second id Different.
 cbn[bind_runtime_values]in First,Second.
 destruct(bind_fresh environment induction index)as[local|reason| |reason|reason]eqn:Index;
  cbn[bind_execution]in First,Second;try discriminate.
 destruct(bind_fresh local carry first_seed)as[one|reason| |reason|reason]eqn:One;
  cbn[bind_execution bind_runtime_values]in First;try discriminate.
 destruct(bind_fresh local carry second_seed)as[two|reason| |reason|reason]eqn:Two;
  cbn[bind_execution bind_runtime_values]in Second;try discriminate.
 inversion First;inversion Second;subst.
 rewrite(bind_fresh_outside_ids _ _ _ _ _ One Different),
  (bind_fresh_outside_ids _ _ _ _ _ Two Different);reflexivity.
Qed.

Definition half_dot_carry_unreadb carry form:=
 forallb(fun id=>negb(Nat.eqb id carry))
 (readonly_prefix_required_ids(half_dot_prefix form)
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)]).
Lemma half_dot_carry_unread:forall carry form,
 half_dot_carry_unreadb carry form=true ->
 forall id,In id(readonly_prefix_required_ids(half_dot_prefix form)
 [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)])->id<>carry.
Proof.
 intros carry form Checked id Member;unfold half_dot_carry_unreadb in Checked.
 apply forallb_forall with(x:=id)in Checked;[|exact Member].
 apply Bool.negb_true_iff in Checked;apply Nat.eqb_neq;exact Checked.
Qed.

Record checked_half_dot_reference iw facts induction carry upper form := {
 reference_index_facts:admission_facts;
 reference_body_facts:admission_facts;
 reference_index_bind:admission_bind facts induction(AdmissionIndex 0 upper)=Some reference_index_facts;
 reference_carry_bind:admission_bind_typed reference_index_facts[carry][FloatingType Binary32]=Some reference_body_facts;
 reference_prefix:checked_readonly_prefix_facts iw reference_body_facts(half_dot_prefix form);
 reference_index_headroom:upper<=scalar_half iw Index;
 reference_prefix_supported:readonly_prefix_checkb(half_dot_prefix form)=true;
 reference_results_absent:readonly_prefix_results_absentb reference_body_facts(half_dot_prefix form)=true;
 reference_left_half:admission_lookup(readonly_prefix_next_facts _ _ _ reference_prefix)
 (half_dot_left(half_dot_suffix form))=Some(AdmissionFloating Binary16);
 reference_right_half:admission_lookup(readonly_prefix_next_facts _ _ _ reference_prefix)
 (half_dot_right(half_dot_suffix form))=Some(AdmissionFloating Binary16);
 reference_carry_unread:half_dot_carry_unreadb carry form=true
}.

Definition half_factb facts id:=match admission_lookup facts id with
 |Some(AdmissionFloating Binary16)=>true|_=>false end.
Lemma half_factb_sound:forall facts id,half_factb facts id=true ->
 admission_lookup facts id=Some(AdmissionFloating Binary16).
Proof. intros facts id;unfold half_factb;destruct(admission_lookup facts id)as[[ty|lower upper|width extent readable writable|format|format extent readable writable|width literal|width lower upper]|];try discriminate;destruct format;congruence. Qed.

Definition certify_half_dot_reference(rules:list admission_rule) iw facts induction carry upper form:
 option(checked_half_dot_reference iw facts induction carry upper form).
Proof.
 destruct(upper<=?scalar_half iw Index)eqn:Headroom;[|exact None].
 destruct(admission_bind facts induction(AdmissionIndex 0 upper))as[indexfacts|]eqn:Index;[|exact None].
 destruct(admission_bind_typed indexfacts[carry][FloatingType Binary32])as[bodyfacts|]eqn:Carry;[|exact None].
 destruct(readonly_prefix_checkb(half_dot_prefix form))eqn:Supported;[|exact None].
 destruct(certify_readonly_prefix_facts rules iw bodyfacts(half_dot_prefix form))as[prefix|];[|exact None].
 destruct(readonly_prefix_results_absentb bodyfacts(half_dot_prefix form))eqn:Absent;[|exact None].
 destruct(half_factb(readonly_prefix_next_facts _ _ _ prefix)(half_dot_left(half_dot_suffix form)))eqn:Left;[|exact None].
 destruct(half_factb(readonly_prefix_next_facts _ _ _ prefix)(half_dot_right(half_dot_suffix form)))eqn:Right;[|exact None].
 destruct(half_dot_carry_unreadb carry form)eqn:Unread;[|exact None].
 refine(Some{|reference_index_facts:=indexfacts;reference_body_facts:=bodyfacts;
 reference_index_bind:=Index;reference_carry_bind:=Carry;reference_prefix:=prefix;
 reference_prefix_supported:=Supported;reference_results_absent:=Absent;
 reference_carry_unread:=Unread|}).
 - apply Z.leb_le;exact Headroom.
 - apply half_factb_sound;exact Left.
 - apply half_factb_sound;exact Right.
Defined.

Theorem admitted_half_dot_reference_state:forall iw facts induction carry upper form
 (checked:checked_half_dot_reference iw facts induction carry upper form)
 cfg context base parent index,
 admission_environment_models iw cfg(execution_access_context context)base facts parent ->
 0<=index<upper ->
 exists reference,bind_runtime_values parent[induction;carry]
 [ScalarBinding(make_bits iw Index index);FloatingBinding(FloatBits Binary32 0)]=Returned reference /\
 admission_environment_models iw cfg(execution_access_context context)base
 (reference_body_facts _ _ _ _ _ _ checked)reference.
Proof.
 intros iw facts induction carry upper form checked cfg context base parent index Model Range.
 pose proof(reference_index_headroom _ _ _ _ _ _ checked)as Headroom.
 assert(Valid:value_well_formed iw(Bits Index index)).
 { unfold value_well_formed;pose proof(index_half_modulus iw);lia. }
 assert(Value:admission_binding_models iw cfg(execution_access_context context)base
 (AdmissionIndex 0 upper)(ScalarBinding(make_bits iw Index index))).
 { exists index;unfold make_bits;rewrite(normalize_bits_small _ _ _ Valid);auto. }
 destruct(admission_bind_sound _ _ _ _ _ _ _ _ _ _
 (reference_index_bind _ _ _ _ _ _ checked)Model Value)as[with_index[Bind IndexModel]].
 assert(Seed:Forall2(defined_runtime_value iw)[FloatingType Binary32][FloatingBinding(FloatBits Binary32 0)]).
 { constructor;[split;[reflexivity|apply floating_raw_validb_spec;reflexivity]|constructor]. }
 destruct(admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _
 (reference_carry_bind _ _ _ _ _ _ checked)Seed IndexModel)as[reference[Carry ModelReference]].
 exists reference;split;[|exact ModelReference].
 cbn[bind_runtime_values];rewrite Bind;cbn[bind_execution];exact Carry.
Qed.

Theorem admitted_reached_half_dot_prefix_raw:forall iw facts induction carry upper form
 (checked:checked_half_dot_reference iw facts induction carry upper form)
 fuel cfg context base parent memory index seed actual,
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts parent ->
 memory_initialized_extension base memory ->0<=index<upper ->
 bind_runtime_values parent[induction;carry][ScalarBinding(make_bits iw Index index);seed]=Returned actual ->
 original_half_prefix_raw fuel iw cfg context form actual memory.
Proof.
 intros iw facts induction carry upper form checked fuel cfg context base parent memory index seed actual
 Context Model Memory Range Actual.
 destruct(admitted_half_dot_reference_state _ _ _ _ _ _ checked cfg context base parent index Model Range)
 as[reference[Reference ModelReference]].
 eapply admitted_reference_half_prefix_raw;try eassumption.
 - exact(reference_prefix_supported _ _ _ _ _ _ checked).
 - exact(reference_results_absent _ _ _ _ _ _ checked).
 - exact(reference_left_half _ _ _ _ _ _ checked).
 - exact(reference_right_half _ _ _ _ _ _ checked).
 - intros id Member;eapply same_first_pair_binding_outside_carry;[exact Actual|exact Reference|].
   eapply half_dot_carry_unread;[exact(reference_carry_unread _ _ _ _ _ _ checked)|exact Member].
Qed.
