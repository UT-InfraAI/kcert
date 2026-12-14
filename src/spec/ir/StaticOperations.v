(** * Static schemas for internal scalar, view, memory, and GPU instructions
    Static checks do not prove runtime bounds, defined arithmetic, or synchronization. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps RuntimeBinding MixedOperands StructuredIR StaticTypes.
From Kcert.Spec.machine Require Import Memref ByteEncoding LaunchContext.
From Kcert.Spec.target Require Import Barrier.
Import ListNotations.
Open Scope Z_scope.

Definition compatible_constraint (a b:option Z) : Prop :=
  match a,b with Some x,Some y=>x=y | _,_=>True end.
Definition compatible_constraintb (a b:option Z) : bool :=
  match a,b with Some x,Some y=>Z.eqb x y | _,_=>true end.
Lemma compatible_constraintb_spec : forall a b,
  compatible_constraintb a b=true <-> compatible_constraint a b.
Proof. intros [a|] [b|];cbn;try apply Z.eqb_eq;tauto. Qed.
Fixpoint pairwiseb {A B} (f:A->B->bool) (xs:list A) (ys:list B) : bool :=
  match xs,ys with [],[]=>true | x::xs,y::ys=>f x y && pairwiseb f xs ys | _,_=>false end.
Lemma pairwiseb_spec : forall A B (P:A->B->Prop) f,
  (forall x y,f x y=true <-> P x y) -> forall xs ys,pairwiseb f xs ys=true <-> Forall2 P xs ys.
Proof.
  intros A B P f He xs;induction xs as [|x xs IH];intros [|y ys];cbn;
    try (split;intros H;[discriminate|inversion H]).
  - split;intros;constructor.
  - rewrite Bool.andb_true_iff,He,IH. split;[intros [H Hr];constructor;assumption|intros H;inversion H;auto].
Qed.
Definition view_base_compatible (a b:memref_constraints) : Prop :=
  constraint_element a=constraint_element b /\ constraint_space a=constraint_space b /\
  length (constraint_extents a)=length (constraint_extents b).
Definition view_base_compatibleb (a b:memref_constraints) : bool :=
  storage_eqb (constraint_element a) (constraint_element b) &&
  space_eqb (constraint_space a) (constraint_space b) &&
  Nat.eqb (length (constraint_extents a)) (length (constraint_extents b)).
Lemma view_base_compatibleb_spec : forall a b,
  view_base_compatibleb a b=true <-> view_base_compatible a b.
Proof. intros;unfold view_base_compatibleb,view_base_compatible;rewrite !Bool.andb_true_iff,storage_eqb_spec,space_eqb_spec,Nat.eqb_eq;tauto. Qed.
Definition cast_types_compatible a b : Prop :=
  view_base_compatible a b /\ compatible_constraint (constraint_offset a) (constraint_offset b) /\
  Forall2 compatible_constraint (constraint_extents a) (constraint_extents b) /\
  Forall2 compatible_constraint (constraint_strides a) (constraint_strides b).
Definition cast_types_compatibleb a b : bool :=
  view_base_compatibleb a b && compatible_constraintb (constraint_offset a) (constraint_offset b) &&
  pairwiseb compatible_constraintb (constraint_extents a) (constraint_extents b) &&
  pairwiseb compatible_constraintb (constraint_strides a) (constraint_strides b).
Lemma cast_types_compatibleb_spec : forall a b,
  cast_types_compatibleb a b=true <-> cast_types_compatible a b.
Proof.
  intros;unfold cast_types_compatibleb,cast_types_compatible;rewrite !Bool.andb_true_iff,
    view_base_compatibleb_spec,compatible_constraintb_spec,
    !(pairwiseb_spec _ _ _ _ compatible_constraintb_spec);tauto.
Qed.
Definition mixed_index_typed iw (env:type_environment) (positive:bool) operand : Prop :=
  match operand with StaticIndex z=>if positive then positive_index iw z else nonnegative_index iw z
  | DynamicIndex id=>env id=Some (ScalarType Index) end.
Definition mixed_index_typedb iw (env:type_environment) (positive:bool) operand : bool :=
  match operand with StaticIndex z=>if positive then positive_indexb iw z else nonnegative_indexb iw z
  | DynamicIndex id=>operand_typesb env [id] [ScalarType Index] end.
Lemma mixed_index_typedb_spec : forall iw env positive operand,
  mixed_index_typedb iw env positive operand=true <-> mixed_index_typed iw env positive operand.
Proof.
  intros iw env positive [z|id];cbn.
  - destruct positive;[apply positive_indexb_spec|apply nonnegative_indexb_spec].
  - change (operand_typesb env [id] [ScalarType Index]=true <-> env id=Some (ScalarType Index)).
    rewrite operand_typesb_spec. unfold operand_types. split;[intros H;inversion H;assumption|intros H;constructor;[exact H|constructor]].
Qed.
Definition static_index operand : option Z := match operand with StaticIndex z=>Some z | DynamicIndex _=>None end.
Definition optional_add a b := match a,b with Some x,Some y=>Some (x+y) | _,_=>None end.
Definition optional_mul a b := match a,b with Some x,Some y=>Some (x*y) | _,_=>None end.
Fixpoint static_dot offsets strides : option Z :=
  match offsets,strides with [],[]=>Some 0 | o::os,s::ss=>optional_add (optional_mul (static_index o) s) (static_dot os ss) | _,_=>None end.
Fixpoint static_strides strides steps : list (option Z) :=
  match strides,steps with s::ss,t::ts=>optional_mul s (static_index t)::static_strides ss ts | _,_=>[] end.
Definition subview_types_compatible src offsets sizes steps dst : Prop :=
  view_base_compatible src dst /\
  length offsets=length (constraint_extents src) /\
  length sizes=length (constraint_extents src) /\
  length steps=length (constraint_extents src) /\
  compatible_constraint (optional_add (constraint_offset src) (static_dot offsets (constraint_strides src))) (constraint_offset dst) /\
  Forall2 compatible_constraint (map static_index sizes) (constraint_extents dst) /\
  Forall2 compatible_constraint (static_strides (constraint_strides src) steps) (constraint_strides dst).
Definition subview_types_compatibleb src offsets sizes steps dst : bool :=
  view_base_compatibleb src dst &&
  Nat.eqb (length offsets) (length (constraint_extents src)) &&
  Nat.eqb (length sizes) (length (constraint_extents src)) &&
  Nat.eqb (length steps) (length (constraint_extents src)) &&
  compatible_constraintb (optional_add (constraint_offset src) (static_dot offsets (constraint_strides src))) (constraint_offset dst) &&
  pairwiseb compatible_constraintb (map static_index sizes) (constraint_extents dst) &&
  pairwiseb compatible_constraintb (static_strides (constraint_strides src) steps) (constraint_strides dst).
Lemma subview_types_compatibleb_spec : forall src offsets sizes steps dst,
  subview_types_compatibleb src offsets sizes steps dst=true <-> subview_types_compatible src offsets sizes steps dst.
Proof.
  intros;unfold subview_types_compatibleb,subview_types_compatible.
  rewrite !Bool.andb_true_iff,view_base_compatibleb_spec,!Nat.eqb_eq,
    compatible_constraintb_spec,!(pairwiseb_spec _ _ _ _ compatible_constraintb_spec);tauto.
Qed.
Definition identity_declaration_valid op : Prop :=
  identity_result op=Index /\ identity_operands op=[] /\ identity_properties op=[].
Lemma identity_declaration_check_spec : forall op,
  identity_declaration_check op=true <-> identity_declaration_valid op.
Proof.
  intros [k a r operands properties]. unfold identity_declaration_check,identity_declaration_valid;cbn.
  rewrite Bool.andb_true_iff,scalar_type_eqb_spec.
  destruct operands,properties;cbn;split;intros H;intuition discriminate.
Qed.

Inductive primitive_typed (iw:index_width) (env:type_environment) : structured_instruction -> list nat -> list runtime_type -> Prop :=
| TypedScalar : forall result op operands,
    scalar_operation_well_formed iw op -> operand_types env operands (map ScalarType (scalar_operands op)) ->
    primitive_typed iw env (ScalarInstruction result op operands) [result] [ScalarType (scalar_result op)]
| TypedLoad : forall result view indices ty,
    env view=Some (MemrefType ty) -> memref_type_valid iw ty ->
    operand_types env indices (repeat (ScalarType Index) (length (constraint_extents ty))) ->
    primitive_typed iw env (LoadInstruction result view indices) [result] [ScalarType (storage_type (constraint_element ty))]
| TypedStore : forall view value indices ty,
    env view=Some (MemrefType ty) -> memref_type_valid iw ty ->
    operand_types env (value::indices) (ScalarType (storage_type (constraint_element ty))::repeat (ScalarType Index) (length (constraint_extents ty))) ->
    primitive_typed iw env (StoreInstruction view value indices) [] []
| TypedDim : forall result view dimension ty,
    env view=Some (MemrefType ty) -> memref_type_valid iw ty -> operand_types env [dimension] [ScalarType Index] ->
    primitive_typed iw env (DimInstruction result view dimension) [result] [ScalarType Index]
| TypedCast : forall result source src dst,
    env source=Some (MemrefType src) -> memref_type_valid iw src -> memref_type_valid iw dst ->
    cast_types_compatible src dst -> primitive_typed iw env (CastInstruction result source dst) [result] [MemrefType dst]
| TypedSubview : forall result source src offsets sizes steps dst,
    env source=Some (MemrefType src) -> memref_type_valid iw src -> memref_type_valid iw dst ->
    Forall (mixed_index_typed iw env false) offsets -> Forall (mixed_index_typed iw env false) sizes ->
    Forall (mixed_index_typed iw env true) steps -> subview_types_compatible src offsets sizes steps dst ->
    primitive_typed iw env (SubViewInstruction result source offsets sizes steps dst) [result] [MemrefType dst]
| TypedFloatingLoad : forall result view indices format ty,
    env view=Some (FloatingMemrefType format ty) -> runtime_type_valid iw (FloatingMemrefType format ty) ->
    operand_types env indices (repeat (ScalarType Index) (length (constraint_extents ty))) ->
    primitive_typed iw env (LoadInstruction result view indices) [result] [FloatingType format]
| TypedFloatingStore : forall view value indices format ty,
    env view=Some (FloatingMemrefType format ty) -> runtime_type_valid iw (FloatingMemrefType format ty) ->
    operand_types env (value::indices) (FloatingType format::repeat (ScalarType Index) (length (constraint_extents ty))) ->
    primitive_typed iw env (StoreInstruction view value indices) [] []
| TypedFloatingDim : forall result view dimension format ty,
    env view=Some (FloatingMemrefType format ty) -> runtime_type_valid iw (FloatingMemrefType format ty) ->
    operand_types env [dimension] [ScalarType Index] ->
    primitive_typed iw env (DimInstruction result view dimension) [result] [ScalarType Index]
| TypedFloatingCast : forall result source format src dst,
    env source=Some (FloatingMemrefType format src) -> runtime_type_valid iw (FloatingMemrefType format src) ->
    runtime_type_valid iw (FloatingMemrefType format dst) -> cast_types_compatible src dst ->
    primitive_typed iw env (CastInstruction result source dst) [result] [FloatingMemrefType format dst]
| TypedFloatingSubview : forall result source format src offsets sizes steps dst,
    env source=Some (FloatingMemrefType format src) -> runtime_type_valid iw (FloatingMemrefType format src) ->
    runtime_type_valid iw (FloatingMemrefType format dst) ->
    Forall (mixed_index_typed iw env false) offsets -> Forall (mixed_index_typed iw env false) sizes ->
    Forall (mixed_index_typed iw env true) steps -> subview_types_compatible src offsets sizes steps dst ->
    primitive_typed iw env (SubViewInstruction result source offsets sizes steps dst) [result] [FloatingMemrefType format dst]
| TypedIdentity : forall result op,
    identity_declaration_valid op -> primitive_typed iw env (GpuIdentityInstruction result op []) [result] [ScalarType Index]
| TypedBarrier : forall op,
    barrier_operand_types op=[] -> barrier_result_types op=[] -> barrier_properties op=[] ->
    primitive_typed iw env (BarrierInstruction op []) [] []
| TypedGridBarrier : forall op,
    barrier_operand_types op=[] -> barrier_result_types op=[] -> barrier_properties op=barrier_grid_properties ->
    primitive_typed iw env (BarrierInstruction op []) [] []
| TypedFloating : forall result op operands,
    floating_operation_valid op -> operand_types env operands (floating_operation_operands op) ->
    primitive_typed iw env (FloatingInstruction result op operands) [result] [floating_operation_result op].

Definition primitive_signature iw (env:type_environment) instruction : option (list nat * list runtime_type) :=
  match instruction with
  | ScalarInstruction result op operands =>
      if validate_scalar_operation iw op && operand_typesb env operands (map ScalarType (scalar_operands op))
      then Some ([result],[ScalarType (scalar_result op)]) else None
  | LoadInstruction result view indices => match env view with Some (MemrefType ty)=>
      if memref_type_validb iw ty && operand_typesb env indices (repeat (ScalarType Index) (length (constraint_extents ty)))
      then Some ([result],[ScalarType (storage_type (constraint_element ty))]) else None | Some (FloatingMemrefType format ty)=>
      if runtime_type_validb iw (FloatingMemrefType format ty) && operand_typesb env indices (repeat (ScalarType Index) (length (constraint_extents ty)))
      then Some ([result],[FloatingType format]) else None | _=>None end
  | StoreInstruction view value indices => match env view with Some (MemrefType ty)=>
      if memref_type_validb iw ty && operand_typesb env (value::indices)
        (ScalarType (storage_type (constraint_element ty))::repeat (ScalarType Index) (length (constraint_extents ty)))
      then Some ([],[]) else None | Some (FloatingMemrefType format ty)=>
      if runtime_type_validb iw (FloatingMemrefType format ty) && operand_typesb env (value::indices)
        (FloatingType format::repeat (ScalarType Index) (length (constraint_extents ty)))
      then Some ([],[]) else None | _=>None end
  | DimInstruction result view dimension => match env view with Some (MemrefType ty)=>
      if memref_type_validb iw ty && operand_typesb env [dimension] [ScalarType Index]
      then Some ([result],[ScalarType Index]) else None | Some (FloatingMemrefType format ty)=>
      if runtime_type_validb iw (FloatingMemrefType format ty) && operand_typesb env [dimension] [ScalarType Index]
      then Some ([result],[ScalarType Index]) else None | _=>None end
  | CastInstruction result source dst => match env source with Some (MemrefType src)=>
      if memref_type_validb iw src && memref_type_validb iw dst && cast_types_compatibleb src dst
      then Some ([result],[MemrefType dst]) else None | Some (FloatingMemrefType format src)=>
      if runtime_type_validb iw (FloatingMemrefType format src) && runtime_type_validb iw (FloatingMemrefType format dst) && cast_types_compatibleb src dst
      then Some ([result],[FloatingMemrefType format dst]) else None | _=>None end
  | SubViewInstruction result source offsets sizes steps dst => match env source with Some (MemrefType src)=>
      if memref_type_validb iw src && memref_type_validb iw dst &&
        forallb (mixed_index_typedb iw env false) offsets && forallb (mixed_index_typedb iw env false) sizes &&
        forallb (mixed_index_typedb iw env true) steps && subview_types_compatibleb src offsets sizes steps dst
      then Some ([result],[MemrefType dst]) else None | Some (FloatingMemrefType format src)=>
      if runtime_type_validb iw (FloatingMemrefType format src) && runtime_type_validb iw (FloatingMemrefType format dst) &&
        forallb (mixed_index_typedb iw env false) offsets && forallb (mixed_index_typedb iw env false) sizes &&
        forallb (mixed_index_typedb iw env true) steps && subview_types_compatibleb src offsets sizes steps dst
      then Some ([result],[FloatingMemrefType format dst]) else None | _=>None end
  | GpuIdentityInstruction result op [] => if identity_declaration_check op then Some ([result],[ScalarType Index]) else None
  | BarrierInstruction op [] => if barrier_declaration_check op || barrier_grid_check op then Some ([],[]) else None
  | FloatingInstruction result op operands =>
      if floating_operation_check op && operand_typesb env operands (floating_operation_operands op)
      then Some ([result],[floating_operation_result op]) else None
  | _=>None end.
Theorem primitive_signature_sound : forall iw env instruction ids types,
  primitive_signature iw env instruction=Some (ids,types) -> primitive_typed iw env instruction ids types.
Proof.
  intros iw env instruction ids types H;destruct instruction;cbn -[operand_typesb runtime_type_validb] in H;try discriminate.
  - destruct (validate_scalar_operation iw operation && operand_typesb env operands (map ScalarType (scalar_operands operation))) eqn:E;[|discriminate].
    inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. constructor;[apply validate_scalar_operation_sound|apply operand_typesb_spec];assumption.
  - destruct (env view) as [[s|ty|floating|format ty]|] eqn:Ev;try discriminate.
    + destruct (memref_type_validb iw ty && operand_typesb env indices (repeat (ScalarType Index) (length (constraint_extents ty)))) eqn:E;[|discriminate].
      inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. econstructor;[exact Ev|apply memref_type_validb_spec;exact Es|apply operand_typesb_spec;exact Et].
    + destruct (runtime_type_validb iw (FloatingMemrefType format ty) && operand_typesb env indices (repeat (ScalarType Index) (length (constraint_extents ty)))) eqn:E;[|discriminate].
      inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. eapply TypedFloatingLoad;[exact Ev|apply runtime_type_validb_spec;exact Es|apply operand_typesb_spec;exact Et].
  - destruct (env view) as [[s|ty|floating|format ty]|] eqn:Ev;try discriminate.
    + destruct (memref_type_validb iw ty && operand_typesb env (value::indices) (ScalarType (storage_type (constraint_element ty))::repeat (ScalarType Index) (length (constraint_extents ty)))) eqn:E;[|discriminate].
      inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. econstructor;[exact Ev|apply memref_type_validb_spec;exact Es|apply operand_typesb_spec;exact Et].
    + destruct (runtime_type_validb iw (FloatingMemrefType format ty) && operand_typesb env (value::indices) (FloatingType format::repeat (ScalarType Index) (length (constraint_extents ty)))) eqn:E;[|discriminate].
      inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. eapply TypedFloatingStore;[exact Ev|apply runtime_type_validb_spec;exact Es|apply operand_typesb_spec;exact Et].
  - destruct (env view) as [[s|ty|floating|format ty]|] eqn:Ev;try discriminate.
    + destruct (memref_type_validb iw ty && operand_typesb env [dimension] [ScalarType Index]) eqn:E;[|discriminate].
      inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. econstructor;[exact Ev|apply memref_type_validb_spec;exact Es|apply operand_typesb_spec;exact Et].
    + destruct (runtime_type_validb iw (FloatingMemrefType format ty) && operand_typesb env [dimension] [ScalarType Index]) eqn:E;[|discriminate].
      inversion H;subst;apply Bool.andb_true_iff in E as [Es Et]. eapply TypedFloatingDim;[exact Ev|apply runtime_type_validb_spec;exact Es|apply operand_typesb_spec;exact Et].
  - destruct (env source) as [[s|src|floating|format src]|] eqn:Ev;try discriminate.
    + destruct (memref_type_validb iw src && memref_type_validb iw ty && cast_types_compatibleb src ty) eqn:E;[|discriminate].
      inversion H;subst;repeat rewrite Bool.andb_true_iff in E;destruct E as [[Es Ed] Ec].
      econstructor;[exact Ev|apply memref_type_validb_spec;exact Es|apply memref_type_validb_spec;exact Ed|apply cast_types_compatibleb_spec;exact Ec].
    + destruct (runtime_type_validb iw (FloatingMemrefType format src) && runtime_type_validb iw (FloatingMemrefType format ty) && cast_types_compatibleb src ty) eqn:E;[|discriminate].
      inversion H;subst;repeat rewrite Bool.andb_true_iff in E;destruct E as [[Es Ed] Ec].
      eapply TypedFloatingCast;[exact Ev|apply runtime_type_validb_spec;exact Es|apply runtime_type_validb_spec;exact Ed|apply cast_types_compatibleb_spec;exact Ec].
  - destruct (env source) as [[s|src|floating|format src]|] eqn:Ev;try discriminate.
    + destruct (memref_type_validb iw src && memref_type_validb iw ty &&
        forallb (mixed_index_typedb iw env false) offsets && forallb (mixed_index_typedb iw env false) sizes &&
        forallb (mixed_index_typedb iw env true) steps && subview_types_compatibleb src offsets sizes steps ty) eqn:E;[|discriminate].
      inversion H;subst;repeat rewrite Bool.andb_true_iff in E;destruct E as [[[[[Es Ed] Eo] En] Et] Ec].
      econstructor;[exact Ev|apply memref_type_validb_spec;exact Es|apply memref_type_validb_spec;exact Ed|
        apply forallb_Forall_spec with (Pb:=mixed_index_typedb iw env false);[apply mixed_index_typedb_spec|exact Eo]|
        apply forallb_Forall_spec with (Pb:=mixed_index_typedb iw env false);[apply mixed_index_typedb_spec|exact En]|
        apply forallb_Forall_spec with (Pb:=mixed_index_typedb iw env true);[apply mixed_index_typedb_spec|exact Et]|
        apply subview_types_compatibleb_spec;exact Ec].
    + destruct (runtime_type_validb iw (FloatingMemrefType format src) && runtime_type_validb iw (FloatingMemrefType format ty) &&
        forallb (mixed_index_typedb iw env false) offsets && forallb (mixed_index_typedb iw env false) sizes &&
        forallb (mixed_index_typedb iw env true) steps && subview_types_compatibleb src offsets sizes steps ty) eqn:E;[|discriminate].
      inversion H;subst;repeat rewrite Bool.andb_true_iff in E;destruct E as [[[[[Es Ed] Eo] En] Et] Ec].
      eapply TypedFloatingSubview;[exact Ev|apply runtime_type_validb_spec;exact Es|apply runtime_type_validb_spec;exact Ed|
        apply forallb_Forall_spec with (Pb:=mixed_index_typedb iw env false);[apply mixed_index_typedb_spec|exact Eo]|
        apply forallb_Forall_spec with (Pb:=mixed_index_typedb iw env false);[apply mixed_index_typedb_spec|exact En]|
        apply forallb_Forall_spec with (Pb:=mixed_index_typedb iw env true);[apply mixed_index_typedb_spec|exact Et]|
        apply subview_types_compatibleb_spec;exact Ec].
  - destruct operands;[|discriminate]. destruct (identity_declaration_check operation) eqn:E;[|discriminate].
    inversion H;subst;constructor;apply identity_declaration_check_spec;exact E.
  - destruct operands;[|discriminate]. destruct (barrier_declaration_check operation) eqn:E.
    + inversion H;subst;apply barrier_declaration_check_spec in E as [Eo [Er Ep]]. constructor;assumption.
    + destruct (barrier_grid_check operation) eqn:Eg;[|discriminate].
      inversion H;subst;apply barrier_grid_check_spec in Eg as [Eo [Er Ep]]. apply TypedGridBarrier;assumption.
  - destruct (floating_operation_check operation && operand_typesb env operands (floating_operation_operands operation)) eqn:E;[|discriminate].
    inversion H;subst;apply Bool.andb_true_iff in E as [Ho Ha].
    constructor;[exact Ho|apply operand_typesb_spec;exact Ha].
Qed.
Theorem primitive_results_valid : forall iw env instruction ids types,
  primitive_typed iw env instruction ids types -> Forall (runtime_type_valid iw) types.
Proof. intros iw env instruction ids types H;destruct H;try solve [constructor].
all: constructor;[cbn [runtime_type_valid];auto|constructor].
  destruct op;try destruct to_floating;exact I.
Qed.
