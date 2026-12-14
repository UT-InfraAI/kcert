(** * Serial typed readonly conditionals.
    Both branches have completion certificates. Only the selected branch runs.
    Results are fresh scalar bindings in the saved parent environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ValueRegionAdmission readonly.ReadonlyRegion.
Import ListNotations.
Open Scope Z_scope.

Definition conditional_scalar_resultb types := match types with
  | [ScalarType _] | [FloatingType _]=>true | _=>false end.
Definition readonly_typed_ifb types yes no :=
  conditional_scalar_resultb types && readonly_regionb yes && readonly_regionb no.
Theorem readonly_typed_ifb_sound : forall types yes no,
  readonly_typed_ifb types yes no=true ->
  (exists ty,types=[ScalarType ty]) \/ (exists format,types=[FloatingType format]).
Proof.
  intros types yes no H;unfold readonly_typed_ifb in H.
  rewrite !Bool.andb_true_iff in H;destruct H as [[H _] _].
  destruct types as [|ty rest];cbn [conditional_scalar_resultb] in H;try discriminate.
  destruct ty;destruct rest;cbn [conditional_scalar_resultb] in H;try discriminate;
    eauto.

Qed.
Theorem readonly_typed_ifb_readonly : forall types yes no,
  readonly_typed_ifb types yes no=true ->
  readonly_regionb yes=true /\ readonly_regionb no=true.
Proof. intros;unfold readonly_typed_ifb in H;rewrite !Bool.andb_true_iff in H;tauto. Qed.

Lemma admitted_boolean_lookup : forall iw cfg ctx base facts env condition,
  admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]=true ->
  admission_environment_models iw cfg ctx base facts env ->
  exists bits,lookup_scalar env condition=Returned (Bits (Integer W1) bits) /\
    scalar_arguments_check iw [Integer W1] [Bits (Integer W1) bits]=true.
Proof.
  intros iw cfg ctx base facts env condition Hcheck Henv.
  destruct (admission_runtime_operands_sound [condition] [ScalarType (Integer W1)]
    iw cfg ctx base facts env Hcheck Henv) as [args [Eargs Hargs]].
  inversion Hargs as [|ty value types values Hvalue Hrest];subst.
  inversion Hrest;subst.
  destruct value as [[actual bits|actual]|view|floating|format view];cbn in Hvalue;try contradiction.
  destruct Hvalue as [-> Hbits].
  assert (Ebinding:env condition=Some (ScalarBinding (Bits (Integer W1) bits))).
  { cbn [lookup_bindings] in Eargs;destruct (env condition) as [binding|];
      cbn [bind_execution] in Eargs;try discriminate;inversion Eargs;reflexivity. }
  exists bits;split;[unfold lookup_scalar;rewrite Ebinding;reflexivity|].
  cbn [scalar_arguments_check value_type].
  rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl),(proj2 (value_wfb_spec iw (Bits (Integer W1) bits)) Hbits);reflexivity.
Qed.

Definition admit_readonly_typed_if iw facts condition results types yes no resultfacts
  (Heligible:readonly_typed_ifb types yes no=true)
  (Hcondition:admission_runtime_operands_check facts [condition] [ScalarType (Integer W1)]=true)
  (Eresults:admission_bind_typed facts results types=Some resultfacts)
  (yes_checked:value_region_admission iw YieldExit facts types yes)
  (no_checked:value_region_admission iw YieldExit facts types no) :
  instruction_admission iw facts (IfInstruction condition results types yes no).
Proof.
  refine {|instruction_admission_budget:=N.max (value_region_admission_budget _ _ _ _ _ yes_checked)
    (value_region_admission_budget _ _ _ _ _ no_checked);instruction_admission_next:=resultfacts|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_max in Hfuel.
  destruct (admitted_boolean_lookup iw cfg (execution_access_context context) base facts env condition
    Hcondition Henv) as [bits [Econdition Hbits]].
  assert (Hbranch:exists values final,
    (if bits=?0 then eval_region_in_context fuel iw cfg context YieldExit types no env memory
       else eval_region_in_context fuel iw cfg context YieldExit types yes env memory)=Returned (values,final) /\
    Forall2 (defined_runtime_value iw) types values /\ memory_initialized_extension base final).
  { destruct (bits=?0).
    - eapply (value_region_admission_total _ _ _ _ _ no_checked);[exact Hcontext|exact Henv|exact Hmemory|].
      pose proof (Nat.le_max_r (N.to_nat (value_region_admission_budget _ _ _ _ _ yes_checked))
        (N.to_nat (value_region_admission_budget _ _ _ _ _ no_checked)));lia.
    - eapply (value_region_admission_total _ _ _ _ _ yes_checked);[exact Hcontext|exact Henv|exact Hmemory|].
      pose proof (Nat.le_max_l (N.to_nat (value_region_admission_budget _ _ _ _ _ yes_checked))
        (N.to_nat (value_region_admission_budget _ _ _ _ _ no_checked)));lia. }
  destruct Hbranch as [values [final [Ebranch [Hvalues Hfinal]]]].
  destruct (admission_bind_typed_sound _ _ _ _ _ _ _ _ _ _ Eresults Hvalues Henv)
    as [local [Elocal Hlocal]].
  exists local,final;split;[|auto].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Econdition.
  cbn [bind_execution];unfold bind_instruction_results,eval_runtime_if,eval_typed_if.
  rewrite Hbits;destruct (bits=?0) eqn:Eselected;cbn beta iota in Ebranch |- *;
    rewrite Ebranch;unfold check_typed_region_result;cbn [bind_execution];
    rewrite (defined_runtime_arguments_checked _ _ _ Hvalues);cbn [bind_execution];rewrite Elocal;reflexivity.
Defined.

Theorem admitted_readonly_if_memory : forall iw cfg context fuel condition results types yes no env memory local final,
  readonly_typed_ifb types yes no=true ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (IfInstruction condition results types yes no) env memory=Returned (local,final) -> final=memory.
Proof.
  intros iw cfg context fuel condition results types yes no env memory local final Heligible E.
  destruct (readonly_typed_ifb_readonly _ _ _ Heligible) as [Hyes Hno].
  eapply readonly_instruction_memory with (instruction:=IfInstruction condition results types yes no);[change (readonly_regionb yes && readonly_regionb no=true);rewrite Hyes,Hno;reflexivity| |exact E].
  intros;eapply readonly_region_memory;eassumption.
Qed.
