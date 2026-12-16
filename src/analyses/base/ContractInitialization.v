(** * Universal initialization facts for admitted scalar sources.
    Runtime caller checks are independent of source execution. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory Memref AddressBinding FiniteMemory KernelArguments
  NormalizedInvocation FixedViews PhaseAdmission.
From Kcert.Spec.machine Require Import TypedStorage TypedMemref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractArguments admission.ArgumentAdmission.
Import ListNotations.

Definition integer_argument_type ty := match ty with ScalarType _ | MemrefType _=>true | _=>false end.
Theorem caller_integer_argument_checked : forall iw cfg memory ty binding,
  integer_argument_type ty=true -> runtime_binding_check iw ty binding=true ->
  caller_binding_valid iw cfg memory binding -> check_argument iw cfg memory ty binding=true.
Proof.
  intros iw cfg memory ty binding Hinteger Htype Hcaller.
  destruct ty as [scalar|constraints|format|format constraints];try discriminate;
    destruct binding as [[actual bits|actual]|view|floating|format view];try discriminate;try contradiction.
  - exact Htype.
  - apply runtime_memref_type_keeps_descriptor in Htype.
    destruct Hcaller as [Hglobal [Hadmit [allocation [Ea Hlive]]]].
    destruct (memref_cast_type_guarantee _ _ _ _ Htype) as [_ [_ [_ [Hspace _]]]].
    destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Eother [_ [Hdomain _]]]]].
    rewrite Ea in Eother;inversion Eother;subst other.
    assert (Hdomain_global:allocation_domain allocation=GlobalDomain).
    { rewrite Hglobal in Hdomain;destruct (allocation_domain allocation);cbn in Hdomain;congruence. }
    apply check_argument_spec;exists allocation;repeat split;try assumption;congruence.
Qed.

Definition serial_argument_type ty := match ty with
  | ScalarType _ | MemrefType _ | FloatingType _ | FloatingMemrefType _ _=>true end.
Theorem caller_serial_argument_checked : forall iw cfg memory ty binding,
  serial_argument_type ty=true -> runtime_binding_check iw ty binding=true ->
  caller_binding_valid iw cfg memory binding -> check_argument iw cfg memory ty binding=true.
Proof.
  intros iw cfg memory ty binding Hserial Htype Hcaller.
  destruct ty as [scalar|constraints|format|format constraints].
  - eapply caller_integer_argument_checked;eassumption || reflexivity.
  - eapply caller_integer_argument_checked;eassumption || reflexivity.
  - destruct binding as [scalar|view|[actual raw|actual]|actual view];cbn in Htype,Hcaller;try discriminate;try contradiction.
    exact Htype.
  - destruct binding as [scalar|view|floating|actual view];try discriminate.
    apply runtime_floating_memref_binding_spec in Htype;destruct Htype as [-> [Htyped Hcast]].
    destruct Hcaller as [Hglobal [Hadmit [allocation [Ea Hlive]]]].
    destruct (memref_cast_type_guarantee _ _ _ _ Hcast) as [_ [_ [_ [Hspace _]]]].
    destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Eother [_ [Hdomain _]]]]].
    rewrite Ea in Eother;inversion Eother;subst other.
    assert (Hdomain_global:allocation_domain allocation=GlobalDomain).
    { rewrite Hglobal in Hdomain;destruct (allocation_domain allocation);cbn in Hdomain;congruence. }
    apply check_argument_spec;split;[reflexivity|split;[exact Htyped|]].
    exists allocation;repeat split;try assumption;congruence.
Qed.

Lemma arguments_environment_checked : forall arguments iw env,
  Forall (fun argument=>env (argument_identity argument)=Some (argument_binding argument) /\
    runtime_binding_check iw (argument_type argument) (argument_binding argument)=true) arguments ->
  check_entry_environment iw (map argument_identity arguments) (map argument_type arguments) env=true.
Proof.
  intros arguments iw env H;induction H as [|argument arguments [Ebinding Htype] Hrest IH];
    cbn [check_entry_environment map];[reflexivity|rewrite Ebinding,Htype,IH;reflexivity].
Qed.

Theorem contract_entry_environment_checked : forall iw cfg parameters schema values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  NoDup (map fst parameters) -> attach_arguments parameters values=Returned arguments ->
  check_entry_environment iw (map fst parameters) (map snd parameters) (argument_environment arguments)=true.
Proof.
  intros iw cfg parameters schema values entries arguments Hi Hids Earguments.
  destruct (attach_arguments_exact _ _ _ Earguments) as [Esignature Evalues].
  assert (Hargument_ids:NoDup (argument_ids arguments)).
  { rewrite <-Esignature in Hids;unfold argument_signature in Hids;rewrite map_map in Hids;exact Hids. }
  rewrite <-Esignature;unfold argument_signature;rewrite !map_map.
  apply arguments_environment_checked;apply Forall_forall;intros argument Hin;split.
  - apply lookup_argument_member;assumption.
  - apply In_nth_error in Hin as [position Hargument].
    assert (Hparameter:nth_error parameters position=Some (argument_identity argument,argument_type argument)).
    { rewrite <-Esignature;unfold argument_signature;rewrite nth_error_map,Hargument;reflexivity. }
    eapply input_contract_argument_type;[exact Hi| |].
    + rewrite nth_error_map;exact (f_equal (option_map snd) Hparameter).
    + rewrite <-Evalues,nth_error_map;exact (f_equal (option_map argument_binding) Hargument).
Qed.

Definition identity_argument_type ty := match ty with
  | ScalarType _ | FloatingType _=>true
  | MemrefType constraints | FloatingMemrefType _ constraints=>constraint_identity constraints end.
Theorem contract_argument_environment_injective : forall iw cfg parameters schema values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  forallb (fun parameter=>identity_argument_type (snd parameter)) parameters=true ->
  attach_arguments parameters values=Returned arguments ->
  environment_views descriptor_injective (argument_environment arguments).
Proof.
  intros iw cfg parameters schema values entries arguments Hi Hidentity Earguments id binding Elookup.
  destruct (lookup_argument_entry _ _ _ Elookup) as [argument [Hin [Eid Evalue]]];subst binding.
  apply In_nth_error in Hin as [position Hargument].
  destruct (attach_arguments_exact _ _ _ Earguments) as [Esignature Evalues].
  assert (Hparameter:nth_error parameters position=Some (argument_identity argument,argument_type argument)).
  { rewrite <-Esignature;unfold argument_signature;rewrite nth_error_map,Hargument;reflexivity. }
  assert (Htype:runtime_binding_check iw (argument_type argument) (argument_binding argument)=true).
  { eapply input_contract_argument_type;[exact Hi| |].
    - rewrite nth_error_map;exact (f_equal (option_map snd) Hparameter).
    - rewrite <-Evalues,nth_error_map;exact (f_equal (option_map argument_binding) Hargument). }
  apply forallb_forall with (x:=(argument_identity argument,argument_type argument)) in Hidentity;
    [|eapply nth_error_In;exact Hparameter].
  destruct (argument_type argument) as [scalar|constraints|format|format constraints] eqn:Etype;
    cbn [identity_argument_type snd] in Hidentity;try discriminate;
    destruct (argument_binding argument) as [scalarbinding|view|floating|actual_format view] eqn:Ebinding;
    cbn [binding_views];try exact I;try rewrite Etype in Htype;try rewrite Ebinding in Htype;
    cbn [runtime_binding_check] in Htype;try discriminate.
  - apply identity_descriptor_injective.
    apply runtime_memref_type_keeps_descriptor in Htype.
    destruct (memref_cast_type_guarantee _ _ _ _ Htype) as [_ [_ [_ [_ [_ [_ [_ Hlayout]]]]]]].
    apply Hlayout;exact Hidentity.
  - apply identity_descriptor_injective.
    apply runtime_floating_memref_binding_spec in Htype;destruct Htype as [_ [_ Hcast]].
    destruct (memref_cast_type_guarantee _ _ _ _ Hcast) as [_ [_ [_ [_ [_ [_ [_ Hlayout]]]]]]].
    apply Hlayout;exact Hidentity.
Qed.

Theorem contract_finite_memory_checked : forall iw cfg signature schema values entries,
  input_contract_valid iw cfg signature schema values entries -> check_finite_memory cfg entries=true.
Proof.
  intros iw cfg signature schema values entries [_ [Hids [Hbindings _]]].
  unfold check_finite_memory;rewrite (proj2 (entry_ids_distinctb_spec _) Hids),
    (proj2 (check_canonical_bindings_spec _ _ _) Hbindings);reflexivity.
Qed.

Theorem contract_attached_arguments_checked : forall iw cfg parameters schema values entries arguments,
  input_contract_valid iw cfg (map snd parameters) schema values entries ->
  NoDup (map fst parameters) -> forallb (fun parameter=>serial_argument_type (snd parameter)) parameters=true ->
  attach_arguments parameters values=Returned arguments -> check_arguments iw cfg (listed_memory entries) arguments=true.
Proof.
  intros iw cfg parameters schema values entries arguments Hi Hids Hinteger Earguments.
  destruct (attach_arguments_exact _ _ _ Earguments) as [Esignature Evalues].
  unfold check_arguments;apply Bool.andb_true_iff;split.
  - apply mapping_ids_distinctb_spec;unfold argument_ids.
    rewrite <-Esignature in Hids;unfold argument_signature in Hids;rewrite map_map in Hids;exact Hids.
  - apply forallb_forall;intros argument Hin.
    apply In_nth_error in Hin as [position Hargument].
    assert (Hparameter:nth_error parameters position=Some (argument_identity argument,argument_type argument)).
    { rewrite <-Esignature;unfold argument_signature;rewrite nth_error_map,Hargument;reflexivity. }
    assert (Hvalue:nth_error values position=Some (argument_binding argument)).
    { rewrite <-Evalues,nth_error_map,Hargument;reflexivity. }
    assert (Htype:nth_error (map snd parameters) position=Some (argument_type argument)).
    { rewrite nth_error_map;exact (f_equal (option_map snd) Hparameter). }
    apply caller_serial_argument_checked.
    + apply forallb_forall with (x:=(argument_identity argument,argument_type argument)) in Hinteger;
        [exact Hinteger|eapply nth_error_In;exact Hparameter].
    + exact (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hi Htype Hvalue).
    + exact (input_contract_caller_binding _ _ _ _ _ _ _ _ Hi Hvalue).
Qed.
