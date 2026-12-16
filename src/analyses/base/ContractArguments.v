(** * Source-derived argument and bound facts for generic admission.
    The source signature determines types. Contract clauses provide caller facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue ExecutionOutcome RuntimeBinding RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref RankedLayout FiniteMemory KernelArguments TypedStorage TypedMemref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InputFacts.
Import ListNotations.
Open Scope Z_scope.

Theorem input_contract_argument_type : forall iw cfg signature schema values entries position ty value,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error signature position=Some ty -> nth_error values position=Some value ->
  runtime_binding_check iw ty value=true.
Proof.
  intros iw cfg signature schema values entries position ty value [Htypes _].
  revert position ty value;induction Htypes as [|head binding types values Hhead Htail IH];
    intros [|position] ty value Ety Evalue;cbn in Ety,Evalue;try discriminate.
  - inversion Ety;inversion Evalue;subst;exact Hhead.
  - eapply IH;eassumption.
Qed.

Theorem input_contract_caller_binding : forall iw cfg signature schema values entries position value,
  input_contract_valid iw cfg signature schema values entries -> nth_error values position=Some value ->
  caller_binding_valid iw cfg (listed_memory entries) value.
Proof.
  intros iw cfg signature schema values entries position value [_ [_ [_ [Hbindings _]]]] E.
  apply Forall_forall with (x:=value) in Hbindings;[exact Hbindings|eapply nth_error_In;exact E].
Qed.

Theorem input_contract_integer_argument : forall iw cfg signature schema values entries position ty value,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error signature position=Some (ScalarType ty) -> nth_error values position=Some value ->
  exists bits,value=ScalarBinding (Bits ty bits) /\ value_well_formed iw (Bits ty bits).
Proof.
  intros iw cfg signature schema values entries position ty value Hi Hty Hv.
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hi Hty Hv) as Htype.
  pose proof (input_contract_caller_binding _ _ _ _ _ _ _ _ Hi Hv) as Hdefined.
  destruct value as [[actual bits|actual]|view|floating|format view];cbn in Htype,Hdefined;try contradiction;try discriminate.
  apply Bool.andb_true_iff in Htype as [Etype Hvalid];apply scalar_type_eqb_spec in Etype;subst actual.
  exists bits;split;[reflexivity|apply value_wfb_spec;exact Hvalid].
Qed.

Theorem input_contract_floating_argument : forall iw cfg signature schema values entries position format value,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error signature position=Some (FloatingType format) -> nth_error values position=Some value ->
  exists raw,value=FloatingBinding (FloatBits format raw) /\ floating_raw_valid format raw.
Proof.
  intros iw cfg signature schema values entries position format value Hi Hty Hv.
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hi Hty Hv) as Htype.
  pose proof (input_contract_caller_binding _ _ _ _ _ _ _ _ Hi Hv) as Hdefined.
  destruct value as [scalar|view|[actual raw|actual]|actual view];cbn in Htype,Hdefined;try contradiction;try discriminate.
  apply Bool.andb_true_iff in Htype as [Eformat Hvalid];apply floating_format_eqb_spec in Eformat;subst actual.
  exists raw;split;[reflexivity|exact Hdefined].
Qed.

Definition rank_one_constraints width extent : memref_constraints :=
  {|constraint_element:=width;constraint_space:=GlobalSpace;constraint_offset:=Some 0;
    constraint_extents:=[Some extent];constraint_strides:=[Some 1];constraint_identity:=true|}.

Lemma known_dimensions_single : forall dimensions value,
  Forall2 known_dimension dimensions [Some value] -> dimensions=[value].
Proof.
  intros dimensions value H;inversion H as [|head expected tail rest Hhead Htail];subst.
  inversion Htail;subst;cbn [known_dimension] in Hhead;subst;reflexivity.
Qed.

Theorem input_contract_rank_one_view : forall iw cfg signature schema values entries position width extent value,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error signature position=Some (MemrefType (rank_one_constraints width extent)) ->
  nth_error values position=Some value ->
  exists view allocation,value=MemrefBinding view /\ argument_view values position=Some view /\
    listed_memory entries (view_allocation view)=Some allocation /\
    allocation_live allocation=true /\ allocation_domain allocation=GlobalDomain /\
    admit_descriptor iw cfg (listed_memory entries) view=Returned tt /\
    view_element view=width /\ view_space view=GlobalSpace /\ view_offset view=0 /\
    view_extents view=[extent] /\ view_strides view=[1].
Proof.
  intros iw cfg signature schema values entries position width extent value Hi Hty Hv.
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hi Hty Hv) as Htype.
  pose proof (input_contract_caller_binding _ _ _ _ _ _ _ _ Hi Hv) as Hbinding.
  destruct value as [scalar|view|floating|format view];cbn in Htype;try discriminate.
  apply runtime_memref_type_keeps_descriptor in Htype.
  destruct (memref_cast_type_guarantee _ _ _ _ Htype) as [_ [Hshape [Hwidth [Hspace [Hoffset [Hext [Hstr _]]]]]]].
  cbn [rank_one_constraints constraint_element constraint_space constraint_offset constraint_extents constraint_strides]
    in Hwidth,Hspace,Hoffset,Hext,Hstr.
  unfold known_dimension in Hoffset.
  apply known_dimensions_single in Hext,Hstr.
  cbn [caller_binding_valid caller_view_valid] in Hbinding.
  destruct Hbinding as [Hglobal [Hadmit [allocation [Ha Hlive]]]].
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Ho [_ [Hdomain _]]]]].
  rewrite Ha in Ho;inversion Ho;subst other.
  assert (Hallocation:allocation_domain allocation=GlobalDomain).
  { rewrite Hglobal in Hdomain;destruct (allocation_domain allocation);cbn in Hdomain;congruence. }
  exists view,allocation;repeat split;try assumption;try reflexivity.
  unfold argument_view;rewrite Hv;reflexivity.
Qed.

Theorem input_contract_rank_one_floating_view : forall iw cfg signature schema values entries position format width extent value,
  input_contract_valid iw cfg signature schema values entries ->
  nth_error signature position=Some (FloatingMemrefType format (rank_one_constraints width extent)) ->
  nth_error values position=Some value ->
  exists view allocation,value=FloatingMemrefBinding format view /\ argument_view values position=Some view /\
    listed_memory entries (view_allocation view)=Some allocation /\
    allocation_live allocation=true /\ allocation_domain allocation=GlobalDomain /\
    admit_descriptor iw cfg (listed_memory entries) view=Returned tt /\
    view_element view=width /\ view_space view=GlobalSpace /\ view_offset view=0 /\
    view_extents view=[extent] /\ view_strides view=[1] /\
    typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|}.
Proof.
  intros iw cfg signature schema values entries position format width extent value Hi Hty Hv.
  pose proof (input_contract_argument_type _ _ _ _ _ _ _ _ _ Hi Hty Hv) as Htype.
  pose proof (input_contract_caller_binding _ _ _ _ _ _ _ _ Hi Hv) as Hbinding.
  destruct value as [scalar|view|floating|actual view];try discriminate.
  apply runtime_floating_memref_binding_spec in Htype.
  destruct Htype as [-> [Htyped Htype]].
  destruct (memref_cast_type_guarantee _ _ _ _ Htype) as [_ [Hshape [Hwidth [Hspace [Hoffset [Hext [Hstr _]]]]]]].
  cbn [rank_one_constraints constraint_element constraint_space constraint_offset constraint_extents constraint_strides]
    in Hwidth,Hspace,Hoffset,Hext,Hstr.
  unfold known_dimension in Hoffset.
  apply known_dimensions_single in Hext,Hstr.
  cbn [caller_binding_valid caller_view_valid] in Hbinding.
  destruct Hbinding as [Hglobal [Hadmit [allocation [Ha Hlive]]]].
  destruct (admit_descriptor_sound _ _ _ _ Hadmit) as [_ [other [Ho [_ [Hdomain _]]]]].
  rewrite Ha in Ho;inversion Ho;subst other.
  assert (Hallocation:allocation_domain allocation=GlobalDomain).
  { rewrite Hglobal in Hdomain;destruct (allocation_domain allocation);cbn in Hdomain;congruence. }
  exists view,allocation;repeat split;try assumption;try reflexivity.
  unfold argument_view;rewrite Hv;reflexivity.
Qed.

Fixpoint find_scalar_requirement schema position : option scalar_requirement :=
  match schema with
  | []=>None
  | head::rest=>if Nat.eqb position (scalar_argument head) then Some head else find_scalar_requirement rest position
  end.
Theorem find_scalar_requirement_sound : forall requirements position requirement,
  find_scalar_requirement requirements position=Some requirement ->
  In requirement requirements /\ scalar_argument requirement=position.
Proof.
  induction requirements as [|head rest IH];intros position requirement E;cbn in E;[discriminate|].
  destruct (Nat.eqb position (scalar_argument head)) eqn:Eposition.
  - inversion E;subst;apply Nat.eqb_eq in Eposition;split;[left;reflexivity|congruence].
  - destruct (IH _ _ E) as [Hin He];split;[right;exact Hin|exact He].
Qed.

Theorem checked_argument_bound : forall iw cfg signature schema values entries position requirement,
  input_contract_valid iw cfg signature schema values entries ->
  find_scalar_requirement (contract_scalars schema) position=Some requirement ->
  exists number,argument_integer iw values position=Some number /\
    scalar_lower requirement<=number<=scalar_upper requirement.
Proof.
  intros;destruct (find_scalar_requirement_sound _ _ _ H0) as [Hin He].
  destruct (input_contract_scalar_fact _ _ _ _ _ _ _ H Hin) as [number [E Hbounds]].
  rewrite He in E;exists number;auto.
Qed.
