(** * Checked semantic equivalence of integer regions.
    The checker compares decoded instructions, including loop metadata.
    It accepts exact primitive equality and proved binary operand commutation. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding
  RuntimeTypes StaticTypes StructuredIR RegionEquivalence ScalarCommutation FloatingOps.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep.
Import ListNotations.

Definition scalar_operation_eq_dec : forall first second:scalar_operation,{first=second}+{first<>second}.
Proof. exact scalar_operation_kdec. Defined.
Definition scalar_operation_eqb first second := if scalar_operation_eq_dec first second then true else false.
Lemma scalar_operation_eqb_spec : forall first second,scalar_operation_eqb first second=true <-> first=second.
Proof. intros;unfold scalar_operation_eqb;destruct (scalar_operation_eq_dec first second);intuition discriminate. Qed.
Definition nat_list_eqb := list_equalb Nat.eqb.
Lemma nat_list_eqb_spec : forall first second,nat_list_eqb first second=true <-> first=second.
Proof. intros;apply list_equalb_spec;apply Nat.eqb_eq. Qed.
Definition exit_equalb first second := match first,second with
  | ReturnExit,ReturnExit | YieldExit,YieldExit=>true | _,_=>false end.
Lemma exit_equalb_spec : forall first second,exit_equalb first second=true <-> first=second.
Proof. intros [] [];cbn;intuition discriminate. Qed.

Definition operand_commutation_check operation first second :=
  match scalar_instruction operation,scalar_operands operation,first,second with
  | Binary code,[ty;other],[lhs;rhs],[rhs';lhs']=>
      commutative_integer_opcode code && scalar_type_eqb ty other && Nat.eqb lhs lhs' && Nat.eqb rhs rhs'
  | _,_,_,_=>false end.
Theorem checked_operand_commutation : forall operation first second,
  operand_commutation_check operation first second=true -> forall iw cfg context fuel run result env memory,
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction result operation first) env memory=
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction result operation second) env memory.
Proof.
  intros operation first second H;unfold operand_commutation_check in H.
  destruct (scalar_instruction operation) as [literal|code|predicate|cast| |name] eqn:Ecode;try discriminate.
  destruct (scalar_operands operation) as [|ty [|other tail]] eqn:Etypes;try discriminate;destruct tail;try discriminate.
  destruct first as [|left [|right tail]];try discriminate;destruct tail;try discriminate.
  destruct second as [|right' [|left' tail]];try discriminate;destruct tail;try discriminate.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[[Hcode Htype] Hleft] Hright].
  apply scalar_type_eqb_spec in Htype;apply Nat.eqb_eq in Hleft,Hright;subst.
  intros;eapply integer_instruction_operands_commute;eassumption.
Qed.
Definition floating_operation_eq_dec : forall first second:floating_operation,{first=second}+{first<>second}.
Proof. repeat decide equality. Defined.
Definition floating_operation_eqb first second := if floating_operation_eq_dec first second then true else false.
Lemma floating_operation_eqb_spec : forall first second,floating_operation_eqb first second=true <-> first=second.
Proof. intros;unfold floating_operation_eqb;destruct (floating_operation_eq_dec first second);intuition discriminate. Qed.

Definition primitive_equivalence_check first second := match first,second with
  | FloatingInstruction id operation operands,FloatingInstruction next next_operation next_operands=>
      Nat.eqb id next && floating_operation_eqb operation next_operation && nat_list_eqb operands next_operands
  | ScalarInstruction id operation operands,ScalarInstruction next next_operation next_operands=>
      Nat.eqb id next && scalar_operation_eqb operation next_operation &&
        (nat_list_eqb operands next_operands || operand_commutation_check operation operands next_operands)
  | LoadInstruction id view indices,LoadInstruction next next_view next_indices
  | StoreInstruction id view indices,StoreInstruction next next_view next_indices=>
      Nat.eqb id next && Nat.eqb view next_view && nat_list_eqb indices next_indices
  | _,_=>false end.
Theorem primitive_equivalence_check_sound : forall first second,
  primitive_equivalence_check first second=true -> primitive_instruction first=true /\ primitive_instruction second=true /\
  forall iw cfg context fuel run env memory,eval_instruction_in_context iw cfg context fuel run first env memory=
    eval_instruction_in_context iw cfg context fuel run second env memory.
Proof.
  intros first second H;destruct first;destruct second;cbn [primitive_equivalence_check] in H;try discriminate;
    repeat rewrite Bool.andb_true_iff in H.
  - destruct H as [[Hid Hop] Hargs];apply Nat.eqb_eq in Hid;apply scalar_operation_eqb_spec in Hop;subst.
    split;[reflexivity|];split;[reflexivity|].
    apply Bool.orb_true_iff in Hargs as [E|H].
    + apply nat_list_eqb_spec in E;subst;reflexivity.
    + intros;eapply checked_operand_commutation;exact H.
  - destruct H as [[Hid Hview] Hargs];apply Nat.eqb_eq in Hid,Hview;apply nat_list_eqb_spec in Hargs;subst;repeat split;reflexivity.
  - destruct H as [[Hid Hview] Hargs];apply Nat.eqb_eq in Hid,Hview;apply nat_list_eqb_spec in Hargs;subst;repeat split;reflexivity.
  - destruct H as [[Hid Hop] Hargs];apply Nat.eqb_eq in Hid;apply floating_operation_eqb_spec in Hop;
      apply nat_list_eqb_spec in Hargs;subst;repeat split;reflexivity.
Qed.
Fixpoint region_equivalence_check first second := match first,second with
  | RegionEnd kind values,RegionEnd next_kind next_values=>exit_equalb kind next_kind && nat_list_eqb values next_values
  | RegionDo (ForInstruction lower upper step induction arguments initial results types body) following,
    RegionDo (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) next=>
      Nat.eqb lower next_lower && Nat.eqb upper next_upper && Nat.eqb step next_step && Nat.eqb induction next_induction &&
      nat_list_eqb arguments next_arguments && nat_list_eqb initial next_initial && nat_list_eqb results next_results &&
      list_equalb runtime_type_eqb types next_types && region_equivalence_check body next_body && region_equivalence_check following next
  | RegionDo instruction following,RegionDo next_instruction next=>
      primitive_equivalence_check instruction next_instruction && region_equivalence_check following next
  | _,_=>false end.
Theorem region_equivalence_check_sound : forall first second,
  region_equivalence_check first second=true -> regions_equivalent first second.
Proof.
  fix IH 1;intros first second H;destruct first as [kind values|instruction following].
  - destruct second as [next_kind next_values|next_instruction next];cbn [region_equivalence_check] in H;try discriminate.
    apply Bool.andb_true_iff in H as [Hkind Hvalues].
    apply exit_equalb_spec in Hkind;apply nat_list_eqb_spec in Hvalues;subst;constructor.
  - destruct instruction;destruct second as [next_kind next_values|next_instruction next];
      try (cbn [region_equivalence_check] in H;discriminate);
      destruct next_instruction;cbn [region_equivalence_check] in H;try discriminate;
      repeat rewrite Bool.andb_true_iff in H;
      try (destruct H as [Hp Hnext];destruct (primitive_equivalence_check_sound _ _ Hp) as [Hfirst [Hsecond Heq]];
        eapply EquivalentPrimitive;[exact Hfirst|exact Hsecond|exact Heq|apply IH;exact Hnext]).
    destruct H as [[[[[[[[[Hlo Hhi] Hstep] Hiv] Hargs] Hinitial] Hresults] Htypes] Hbody] Hnext].
    apply Nat.eqb_eq in Hlo,Hhi,Hstep,Hiv;apply nat_list_eqb_spec in Hargs,Hinitial,Hresults.
    apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Htypes;subst.
    constructor;apply IH;assumption.
Qed.
Theorem checked_regions_execute_identically : forall first second,
  region_equivalence_check first second=true -> forall fuel iw cfg context expected types env memory,
  eval_region_in_context fuel iw cfg context expected types first env memory=
    eval_region_in_context fuel iw cfg context expected types second env memory.
Proof. intros;eapply equivalent_regions_execute_identically;apply region_equivalence_check_sound;exact H. Qed.
