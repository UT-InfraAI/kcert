(** * Typed, uniform caller arguments for an internal GPU function invocation *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory Memref AddressBinding Ordering TypedStorage TypedMemref.
Import ListNotations.
Definition returned_unitb (result : execution_outcome unit) := match result with Returned tt => true | _ => false end.
Lemma returned_unitb_spec : forall result, returned_unitb result=true <-> result=Returned tt.
Proof. intros [[]|r| |r|r];cbn;split;intros;congruence. Qed.
Definition cast_acceptsb iw view ty := match eval_memref_cast iw view ty with Returned _ => true | _ => false end.
Lemma cast_acceptsb_spec : forall iw view ty, cast_acceptsb iw view ty=true <-> eval_memref_cast iw view ty=Returned view.
Proof.
  intros. unfold cast_acceptsb. destruct (eval_memref_cast iw view ty) as [result|r| |r|r] eqn:E;
  split;intros;try discriminate;try reflexivity.
  pose proof (memref_cast_keeps_descriptor _ _ _ _ E). congruence.
Qed.
Definition check_global_memref_argument iw cfg (memory:byte_memory) expected view :=
  match memory (view_allocation view) with
  | Some allocation=>allocation_live allocation && domain_eqb (allocation_domain allocation) GlobalDomain &&
      space_eqb (constraint_space expected) GlobalSpace &&
      returned_unitb (admit_descriptor iw cfg memory view) && cast_acceptsb iw view expected
  | None=>false end.
Definition global_memref_argument_valid iw cfg (memory:byte_memory) expected view : Prop :=
  exists allocation,memory (view_allocation view)=Some allocation /\ allocation_live allocation=true /\
    allocation_domain allocation=GlobalDomain /\ constraint_space expected=GlobalSpace /\
    admit_descriptor iw cfg memory view=Returned tt /\ eval_memref_cast iw view expected=Returned view.
Theorem check_global_memref_argument_spec : forall iw cfg memory expected view,
  check_global_memref_argument iw cfg memory expected view=true <-> global_memref_argument_valid iw cfg memory expected view.
Proof.
  intros;unfold check_global_memref_argument,global_memref_argument_valid.
  destruct (memory (view_allocation view)) as [allocation|] eqn:E.
  - rewrite !Bool.andb_true_iff,domain_eqb_spec,space_eqb_spec,returned_unitb_spec,cast_acceptsb_spec.
    split;[intros H;exists allocation;split;[reflexivity|tauto]|intros [a [Ha Hrest]];inversion Ha;subst;tauto].
  - split;[discriminate|intros [a [Ha _]];discriminate].
Qed.
Definition check_argument iw cfg (memory:byte_memory) ty binding :=
  match ty,binding with
  | ScalarType expected,ScalarBinding (Bits actual value)=>
      scalar_type_eqb actual expected && value_wfb iw (Bits actual value)
  | MemrefType expected,MemrefBinding view=>check_global_memref_argument iw cfg memory expected view
  | FloatingType expected,FloatingBinding (FloatBits actual raw)=>
      floating_format_eqb actual expected && floating_raw_validb actual raw
  | FloatingMemrefType expected constraints,FloatingMemrefBinding actual view=>
      floating_format_eqb actual expected &&
      typed_view_check {|typed_view_kind:=FloatingStorage actual;typed_view_layout:=view|} &&
      check_global_memref_argument iw cfg memory constraints view
  | _,_=>false end.
Definition argument_valid iw cfg (memory:byte_memory) ty binding : Prop :=
  match ty,binding with
  | ScalarType expected,ScalarBinding (Bits actual value)=>actual=expected /\ value_well_formed iw (Bits actual value)
  | MemrefType expected,MemrefBinding view=>global_memref_argument_valid iw cfg memory expected view
  | FloatingType expected,FloatingBinding (FloatBits actual raw)=>actual=expected /\ floating_raw_valid actual raw
  | FloatingMemrefType expected constraints,FloatingMemrefBinding actual view=>actual=expected /\
      typed_view_valid {|typed_view_kind:=FloatingStorage actual;typed_view_layout:=view|} /\
      global_memref_argument_valid iw cfg memory constraints view
  | _,_=>False end.
Theorem check_argument_spec : forall iw cfg memory ty binding,
  check_argument iw cfg memory ty binding=true <-> argument_valid iw cfg memory ty binding.
Proof.
  intros iw cfg memory [ty|ty|format|format ty] [value|view|[actual raw|actual]|actual view];try (destruct value);
    cbn [check_argument argument_valid];try (split;intros;discriminate || contradiction).
  - rewrite Bool.andb_true_iff,scalar_type_eqb_spec,value_wfb_spec;tauto.
  - apply check_global_memref_argument_spec.
  - rewrite Bool.andb_true_iff,floating_format_eqb_spec,floating_raw_validb_spec;tauto.
  - rewrite !Bool.andb_true_iff,floating_format_eqb_spec,typed_view_check_spec,check_global_memref_argument_spec;tauto.
Qed.
Theorem checked_floating_argument_defined : forall iw cfg memory format value,
  check_argument iw cfg memory (FloatingType format) (FloatingBinding value)=true ->
  exists raw,value=FloatBits format raw /\ floating_raw_valid format raw.
Proof.
  intros iw cfg memory format [actual raw|actual] H;[|discriminate].
  apply check_argument_spec in H;cbn in H;destruct H as [-> Hraw];exists raw;auto.
Qed.
Theorem checked_floating_memref_argument : forall iw cfg memory format constraints actual view,
  check_argument iw cfg memory (FloatingMemrefType format constraints) (FloatingMemrefBinding actual view)=true ->
  actual=format /\ typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} /\
  global_memref_argument_valid iw cfg memory constraints view.
Proof. intros;apply check_argument_spec in H;cbn in H;destruct H as [-> H];auto. Qed.
Record kernel_argument := { argument_identity : nat; argument_type : runtime_type; argument_binding : runtime_binding }.
Definition argument_ids (arguments : list kernel_argument) := map argument_identity arguments.
Fixpoint lookup_argument arguments id : option runtime_binding := match arguments with
  | [] => None | argument::rest => if Nat.eqb id (argument_identity argument)
      then Some (argument_binding argument) else lookup_argument rest id end.
Definition argument_environment arguments : runtime_environment := lookup_argument arguments.
Definition check_arguments iw cfg memory arguments :=
  mapping_ids_distinctb (argument_ids arguments) &&
  forallb (fun argument => check_argument iw cfg memory (argument_type argument) (argument_binding argument)) arguments.
Definition arguments_valid iw cfg memory arguments : Prop :=
  NoDup (argument_ids arguments) /\
  Forall (fun argument => argument_valid iw cfg memory (argument_type argument) (argument_binding argument)) arguments.
Theorem check_arguments_spec : forall iw cfg memory arguments,
  check_arguments iw cfg memory arguments=true <-> arguments_valid iw cfg memory arguments.
Proof.
  intros. unfold check_arguments,arguments_valid.
  rewrite Bool.andb_true_iff,mapping_ids_distinctb_spec,forallb_forall,Forall_forall.
  setoid_rewrite check_argument_spec. tauto.
Qed.
Lemma lookup_argument_member : forall arguments argument,
  NoDup (argument_ids arguments) -> In argument arguments ->
  argument_environment arguments (argument_identity argument)=Some (argument_binding argument).
Proof.
  induction arguments as [|head rest IH];intros argument Hids Hin;[contradiction|].
  inversion Hids as [|id ids Hnot Htail];subst. destruct Hin as [E|Hin].
  - subst argument. cbn. rewrite Nat.eqb_refl. reflexivity.
  - cbn. destruct (Nat.eqb (argument_identity argument) (argument_identity head)) eqn:E.
    + apply Nat.eqb_eq in E. exfalso. apply Hnot. unfold argument_ids. rewrite <- E. apply in_map. exact Hin.
    + apply IH;assumption.
Qed.
Lemma lookup_argument_entry : forall arguments id value,
  argument_environment arguments id=Some value -> exists argument,
  In argument arguments /\ argument_identity argument=id /\ argument_binding argument=value.
Proof.
  induction arguments as [|head rest IH];intros id value H;[discriminate|]. cbn in H.
  destruct (Nat.eqb id (argument_identity head)) eqn:E.
  - inversion H;subst value. apply Nat.eqb_eq in E. exists head. split;[left;reflexivity|]. split;[congruence|reflexivity].
  - destruct (IH _ _ H) as [argument [Hin Hr]]. exists argument. split;[right;exact Hin|exact Hr].
Qed.
Theorem checked_environment_arguments : forall iw cfg memory arguments id value,
  check_arguments iw cfg memory arguments=true -> argument_environment arguments id=Some value ->
  exists ty, argument_valid iw cfg memory ty value.
Proof.
  intros iw cfg memory arguments id value Hcheck Hlookup.
  destruct (proj1 (check_arguments_spec _ _ _ _) Hcheck) as [_ Hvalid].
  destruct (lookup_argument_entry _ _ _ Hlookup) as [argument [Hin [_ Ev]]].
  rewrite Forall_forall in Hvalid. exists (argument_type argument). rewrite <- Ev. apply Hvalid. exact Hin.
Qed.
Lemma lookup_argument_absent : forall arguments id,
  ~ In id (argument_ids arguments) -> argument_environment arguments id=None.
Proof.
  induction arguments as [|head rest IH];intros id H;[reflexivity|]. cbn.
  destruct (Nat.eqb id (argument_identity head)) eqn:E.
  - apply Nat.eqb_eq in E. exfalso. apply H. cbn. left. congruence.
  - apply IH. intros Hin. apply H. cbn. right. exact Hin.
Qed.
Theorem checked_argument_exact : forall iw cfg memory arguments argument,
  check_arguments iw cfg memory arguments=true -> In argument arguments ->
  argument_environment arguments (argument_identity argument)=Some (argument_binding argument) /\
  argument_valid iw cfg memory (argument_type argument) (argument_binding argument).
Proof.
  intros iw cfg memory arguments argument H Hin.
  destruct (proj1 (check_arguments_spec _ _ _ _) H) as [Hids Hvalid].
  split;[apply lookup_argument_member;assumption|]. rewrite Forall_forall in Hvalid. apply Hvalid. exact Hin.
Qed.
Definition scalar_defined value : Prop := exists ty bits,value=Bits ty bits.
Theorem checked_scalar_argument_defined : forall iw cfg memory ty value,
  check_argument iw cfg memory (ScalarType ty) (ScalarBinding value)=true ->
  scalar_defined value /\ value_type value=ty /\ value_well_formed iw value.
Proof.
  intros iw cfg memory ty [actual bits|actual] H;[|discriminate].
  apply check_argument_spec in H. cbn in H. destruct H as [Et Hv]. subst actual.
  split;[exists ty,bits;reflexivity|]. split;[reflexivity|exact Hv].
Qed.
Theorem checked_memref_argument_global_live : forall iw cfg memory ty view,
  check_argument iw cfg memory (MemrefType ty) (MemrefBinding view)=true -> exists allocation,
    memory (view_allocation view)=Some allocation /\ allocation_live allocation=true /\
    allocation_domain allocation=GlobalDomain /\ descriptor_shape iw view /\
    allocation_valid cfg allocation /\ view_byte_end view <= allocation_size allocation.
Proof.
  intros iw cfg memory ty view H. apply check_argument_spec in H.
  destruct H as [allocation [Ha [Hl [Hg [_ [Hd _]]]]]].
  destruct (admit_descriptor_sound _ _ _ _ Hd) as [Hshape [other [Hother [Hv [_ [_ Hend]]]]]].
  rewrite Ha in Hother. inversion Hother;subst other. exists allocation. split;[exact Ha|]. split;[exact Hl|]. split;[exact Hg|].
  split;[exact Hshape|]. split;[exact Hv|exact Hend].
Qed.

Definition parameter := (nat * runtime_type)%type.
Fixpoint attach_arguments (parameters : list parameter) (values : list runtime_binding)
    : execution_outcome (list kernel_argument) :=
  match parameters,values with
  | [],[] => Returned []
  | (id,ty)::rest,value::later => bind_execution (attach_arguments rest later) (fun arguments =>
      Returned ({|argument_identity:=id;argument_type:=ty;argument_binding:=value|}::arguments))
  | _,_ => Unsupported "kernel argument arity" end.
Definition argument_signature arguments := map (fun argument => (argument_identity argument,argument_type argument)) arguments.
Theorem attach_arguments_exact : forall parameters values arguments,
  attach_arguments parameters values=Returned arguments ->
  argument_signature arguments=parameters /\ map argument_binding arguments=values.
Proof.
  induction parameters as [|[id ty] rest IH];intros [|value later] arguments H;cbn in H;try discriminate.
  - inversion H;subst. auto.
  - destruct (attach_arguments rest later) as [tail|r| |r|r] eqn:E;cbn in H;try discriminate.
    inversion H;subst arguments. destruct (IH _ _ E) as [Hs Hv]. unfold argument_signature in *;cbn.
    rewrite Hs,Hv. auto.
Qed.
Theorem attach_arguments_complete : forall parameters values,
  length parameters=length values -> exists arguments, attach_arguments parameters values=Returned arguments.
Proof.
  induction parameters as [|[id ty] rest IH];intros [|value later] H;cbn in H;try discriminate.
  - exists [];reflexivity.
  - inversion H as [E]. destruct (IH _ E) as [arguments Ha]. cbn. rewrite Ha. cbn. eexists. reflexivity.
Qed.
