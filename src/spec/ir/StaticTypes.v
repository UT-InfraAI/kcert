(** * Shared static types and scoped SSA bindings; normalized admission checks retained scalar interpretation *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.machine Require Import Memref ByteEncoding RankedLayout TypedStorage.
Import ListNotations.
Open Scope Z_scope.

Definition optional_z_eqb (a b : option Z) : bool :=
  match a,b with None,None => true | Some x,Some y => Z.eqb x y | _,_ => false end.
Lemma optional_z_eqb_spec : forall a b, optional_z_eqb a b=true <-> a=b.
Proof. intros [a|] [b|];cbn;try (split;intros H;discriminate).
- rewrite Z.eqb_eq. split;[intros ->;reflexivity|intros H;inversion H;reflexivity].
- tauto. Qed.
Fixpoint list_equalb {A} (eqb:A->A->bool) (a b:list A) : bool :=
  match a,b with [],[]=>true | x::xs,y::ys=>eqb x y && list_equalb eqb xs ys | _,_=>false end.
Lemma list_equalb_spec : forall A (eqb:A->A->bool),
  (forall a b,eqb a b=true <-> a=b) -> forall a b,list_equalb eqb a b=true <-> a=b.
Proof.
  intros A eqb He a;induction a as [|x xs IH];intros [|y ys];cbn;try (split;intros H;discriminate).
  - tauto.
  - rewrite Bool.andb_true_iff,He,IH. split;[intros [-> ->];reflexivity|intros H;inversion H;auto].
Qed.
Lemma storage_eqb_spec : forall a b,storage_eqb a b=true <-> a=b.
Proof. destruct a,b;cbn;split;intros H;try discriminate;congruence. Qed.
Definition memref_type_eqb (a b:memref_constraints) : bool :=
  storage_eqb (constraint_element a) (constraint_element b) &&
  space_eqb (constraint_space a) (constraint_space b) &&
  optional_z_eqb (constraint_offset a) (constraint_offset b) &&
  list_equalb optional_z_eqb (constraint_extents a) (constraint_extents b) &&
  list_equalb optional_z_eqb (constraint_strides a) (constraint_strides b) &&
  Bool.eqb (constraint_identity a) (constraint_identity b).
Lemma memref_type_eqb_spec : forall a b,memref_type_eqb a b=true <-> a=b.
Proof.
  intros [ae aspace ao ax ast ai] [be bspace bo bx bst bi]. unfold memref_type_eqb;cbn.
  rewrite !Bool.andb_true_iff,storage_eqb_spec,space_eqb_spec,optional_z_eqb_spec,
    !(list_equalb_spec _ optional_z_eqb optional_z_eqb_spec),Bool.eqb_true_iff.
  split;[intros [[[[[-> ->] ->] ->] ->] ->];reflexivity|intros H;inversion H;repeat split;reflexivity].
Qed.
Definition runtime_type_eqb (a b:runtime_type) : bool :=
  match a,b with ScalarType x,ScalarType y=>scalar_type_eqb x y
  | MemrefType x,MemrefType y=>memref_type_eqb x y
  | FloatingType x,FloatingType y=>floating_format_eqb x y
  | FloatingMemrefType f x,FloatingMemrefType g y=>floating_format_eqb f g && memref_type_eqb x y
  | _,_=>false end.
Lemma runtime_type_eqb_spec : forall a b,runtime_type_eqb a b=true <-> a=b.
Proof.
  intros [a|a|a|f a] [b|b|b|g b];cbn;try (split;intros H;discriminate).
  - rewrite scalar_type_eqb_spec. split;[intros ->;reflexivity|intros H;inversion H;reflexivity].
  - rewrite memref_type_eqb_spec. split;[intros ->;reflexivity|intros H;inversion H;reflexivity].
  - rewrite floating_format_eqb_spec. split;[intros ->;reflexivity|intros H;inversion H;reflexivity].
  - rewrite Bool.andb_true_iff,floating_format_eqb_spec,memref_type_eqb_spec.
    split;[intros [-> ->];reflexivity|intros H;inversion H;auto].
Qed.
Definition optional_constraint (P:Z->Prop) (c:option Z) : Prop :=
  match c with None=>True | Some z=>P z end.
Definition optional_constraintb (P:Z->bool) (c:option Z) : bool :=
  match c with None=>true | Some z=>P z end.
Lemma optional_constraintb_spec : forall P Pb,
  (forall z,Pb z=true <-> P z) -> forall c,optional_constraintb Pb c=true <-> optional_constraint P c.
Proof. intros P Pb He [z|];cbn;[apply He|tauto]. Qed.
Definition positive_index iw z : Prop := 0<z /\ nonnegative_index iw z.
Definition positive_indexb iw z : bool := (0<?z) && nonnegative_indexb iw z.
Lemma positive_indexb_spec : forall iw z,positive_indexb iw z=true <-> positive_index iw z.
Proof. intros;unfold positive_indexb,positive_index;rewrite Bool.andb_true_iff,Z.ltb_lt,nonnegative_indexb_spec;tauto. Qed.
Definition identity_type_constraints ty : Prop :=
  constraint_identity ty=true -> constraint_offset ty=Some 0 /\
    constraint_strides ty=partial_row_major_strides (constraint_extents ty).
Definition identity_type_constraintsb ty : bool :=
  if constraint_identity ty then optional_z_eqb (constraint_offset ty) (Some 0) &&
    list_equalb optional_z_eqb (constraint_strides ty) (partial_row_major_strides (constraint_extents ty)) else true.
Lemma identity_type_constraintsb_spec : forall ty,
  identity_type_constraintsb ty=true <-> identity_type_constraints ty.
Proof.
  intros ty;unfold identity_type_constraintsb,identity_type_constraints.
  destruct (constraint_identity ty);[|split;intros H;[intros Hbad;discriminate|reflexivity]].
  rewrite Bool.andb_true_iff,optional_z_eqb_spec,(list_equalb_spec _ _ optional_z_eqb_spec);tauto.
Qed.
Definition memref_type_valid iw ty : Prop :=
  length (constraint_extents ty)=length (constraint_strides ty) /\
  optional_constraint (nonnegative_index iw) (constraint_offset ty) /\
  Forall (optional_constraint (nonnegative_index iw)) (constraint_extents ty) /\
  Forall (optional_constraint (positive_index iw)) (constraint_strides ty) /\ identity_type_constraints ty.
Definition memref_type_validb iw ty : bool :=
  Nat.eqb (length (constraint_extents ty)) (length (constraint_strides ty)) &&
  optional_constraintb (nonnegative_indexb iw) (constraint_offset ty) &&
  forallb (optional_constraintb (nonnegative_indexb iw)) (constraint_extents ty) &&
  forallb (optional_constraintb (positive_indexb iw)) (constraint_strides ty) && identity_type_constraintsb ty.
Lemma forallb_Forall_spec : forall A (P:A->Prop) Pb,
  (forall x,Pb x=true <-> P x) -> forall xs,forallb Pb xs=true <-> Forall P xs.
Proof. intros A P Pb He xs;induction xs;cbn;[split;constructor|rewrite Bool.andb_true_iff,He,IHxs;split;intros H;[destruct H;constructor;assumption|inversion H;auto]]. Qed.
Lemma memref_type_validb_spec : forall iw ty,memref_type_validb iw ty=true <-> memref_type_valid iw ty.
Proof.
  intros;unfold memref_type_validb,memref_type_valid. rewrite !Bool.andb_true_iff,Nat.eqb_eq.
  rewrite (optional_constraintb_spec _ _ (nonnegative_indexb_spec iw)).
  rewrite (forallb_Forall_spec _ _ _ (optional_constraintb_spec _ _ (nonnegative_indexb_spec iw))).
  rewrite (forallb_Forall_spec _ _ _ (optional_constraintb_spec _ _ (positive_indexb_spec iw))),identity_type_constraintsb_spec. tauto.
Qed.
Definition runtime_type_valid iw ty : Prop :=
  match ty with ScalarType _ | FloatingType _=>True | MemrefType m=>memref_type_valid iw m
  | FloatingMemrefType f m=>memref_type_valid iw m /\ constraint_element m=storage_representation (FloatingStorage f) end.
Definition runtime_type_validb iw ty : bool :=
  match ty with ScalarType _ | FloatingType _=>true | MemrefType m=>memref_type_validb iw m
  | FloatingMemrefType f m=>memref_type_validb iw m && storage_eqb (constraint_element m) (storage_representation (FloatingStorage f)) end.
Lemma runtime_type_validb_spec : forall iw ty,runtime_type_validb iw ty=true <-> runtime_type_valid iw ty.
Proof.
  intros iw [ty|ty|ty|f ty];cbn;try tauto;try apply memref_type_validb_spec.
  rewrite Bool.andb_true_iff,memref_type_validb_spec,storage_eqb_spec;tauto.
Qed.

Definition type_environment := nat -> option runtime_type.
Definition empty_type_environment : type_environment := fun _=>None.
Definition extend_type (env:type_environment) id ty : type_environment :=
  fun other=>if Nat.eqb other id then Some ty else env other.
Definition bind_type (env:type_environment) id ty : option type_environment :=
  match env id with None=>Some (extend_type env id ty) | Some _=>None end.
Fixpoint bind_types (env:type_environment) ids types : option type_environment :=
  match ids,types with [],[]=>Some env
  | id::rest,ty::tail=>match bind_type env id ty with Some next=>bind_types next rest tail | None=>None end
  | _,_=>None end.
Inductive fresh_type_bindings : type_environment -> list nat -> list runtime_type -> type_environment -> Prop :=
| FreshTypesNil : forall env,fresh_type_bindings env [] [] env
| FreshTypesCons : forall env id ty ids types final,
    env id=None -> fresh_type_bindings (extend_type env id ty) ids types final ->
    fresh_type_bindings env (id::ids) (ty::types) final.
Lemma bind_types_sound : forall ids env types final,
  bind_types env ids types=Some final -> fresh_type_bindings env ids types final.
Proof.
  induction ids as [|id ids IH];intros env [|ty types] final H;cbn in H;try discriminate.
  - inversion H;constructor.
  - unfold bind_type in H. destruct (env id) eqn:E;[discriminate|].
    econstructor;[exact E|apply IH;exact H].
Qed.
Lemma fresh_type_bindings_length : forall env ids types final,
  fresh_type_bindings env ids types final -> length ids=length types.
Proof. intros;induction H;cbn;congruence. Qed.
Lemma extend_type_here : forall env id ty,extend_type env id ty id=Some ty.
Proof. intros;unfold extend_type;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma extend_type_other : forall env id other ty,id<>other -> extend_type env id ty other=env other.
Proof. intros;unfold extend_type;destruct (Nat.eqb other id) eqn:E;[apply Nat.eqb_eq in E;congruence|reflexivity]. Qed.
Lemma fresh_type_bindings_preserve : forall env ids types final,
  fresh_type_bindings env ids types final -> forall id ty,env id=Some ty -> final id=Some ty.
Proof.
  intros env ids types final H;induction H;intros other t E;[exact E|]. apply IHfresh_type_bindings.
  rewrite extend_type_other;[exact E|congruence].
Qed.
Lemma fresh_type_bindings_absent : forall env ids types final,
  fresh_type_bindings env ids types final -> forall id ty,env id=Some ty -> ~In id ids.
Proof.
  intros env ids types final H;induction H;intros other t E;cbn;[tauto|].
  intros [He|Hi];[subst;congruence|]. eapply IHfresh_type_bindings;[|exact Hi].
  rewrite extend_type_other;[exact E|congruence].
Qed.
Lemma fresh_type_bindings_nodup : forall env ids types final,
  fresh_type_bindings env ids types final -> NoDup ids.
Proof.
  intros env ids types final H;induction H;constructor;[|assumption].
  eapply fresh_type_bindings_absent;[exact H0|apply extend_type_here].
Qed.
Definition operand_types (env:type_environment) ids types : Prop :=
  Forall2 (fun id ty=>env id=Some ty) ids types.
Fixpoint operand_typesb (env:type_environment) ids types : bool :=
  match ids,types with [],[]=>true | id::rest,ty::tail=>
    match env id with Some actual=>runtime_type_eqb actual ty && operand_typesb env rest tail | None=>false end
  | _,_=>false end.
Lemma operand_typesb_spec : forall ids env types,operand_typesb env ids types=true <-> operand_types env ids types.
Proof.
  induction ids as [|id ids IH];intros env [|ty types];cbn;unfold operand_types;
    try (split;intros H;[discriminate|inversion H]).
  - split;intros;constructor.
  - destruct (env id) as [actual|] eqn:E;cbn.
    + rewrite Bool.andb_true_iff,runtime_type_eqb_spec,IH. unfold operand_types.
      split;[intros [-> Hr];constructor;[exact E|exact Hr]|intros H;inversion H;subst;split;[congruence|assumption]].
    + split;[discriminate|intros H;inversion H;congruence].
Qed.
