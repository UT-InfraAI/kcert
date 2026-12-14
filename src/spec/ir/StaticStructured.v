(** * Static validation of nested structured regions
    The checker validates both branches and restores the outer SSA scope. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes StaticOperations.
Import ListNotations.

Inductive region_typed (iw:index_width) : type_environment -> region_exit -> list runtime_type -> structured_region -> Prop :=
| TypedEnd : forall env expected types ids,
    operand_types env ids types -> region_typed iw env expected types (RegionEnd expected ids)
| TypedSequence : forall env expected types instruction next middle,
    instruction_typed iw env instruction middle -> region_typed iw middle expected types next ->
    region_typed iw env expected types (RegionDo instruction next)
with instruction_typed (iw:index_width) : type_environment -> structured_instruction -> type_environment -> Prop :=
| TypedPrimitive : forall env instruction ids types final,
    primitive_typed iw env instruction ids types -> fresh_type_bindings env ids types final ->
    instruction_typed iw env instruction final
| TypedIf : forall env condition results types yes no final,
    operand_types env [condition] [ScalarType (Integer W1)] ->
    Forall (runtime_type_valid iw) types -> region_typed iw env YieldExit types yes ->
    region_typed iw env YieldExit types no -> fresh_type_bindings env results types final ->
    instruction_typed iw env (IfInstruction condition results types yes no) final
| TypedFor : forall env lower upper step induction arguments initial results types body local final,
    operand_types env [lower;upper;step] (repeat (ScalarType Index) 3) ->
    operand_types env initial types -> Forall (runtime_type_valid iw) types ->
    fresh_type_bindings env (induction::arguments) (ScalarType Index::types) local ->
    region_typed iw local YieldExit types body -> fresh_type_bindings env results types final ->
    instruction_typed iw env (ForInstruction lower upper step induction arguments initial results types body) final.

Definition check_primitive_instruction iw env instruction : option type_environment :=
  match primitive_signature iw env instruction with
  | Some (ids,types)=>bind_types env ids types | None=>None end.
Fixpoint check_region iw env expected types (region:structured_region) {struct region} : bool :=
  match region with
  | RegionEnd kind ids => exit_eqb kind expected && operand_typesb env ids types
  | RegionDo instruction next => match check_instruction iw env instruction with
      Some middle=>check_region iw middle expected types next | None=>false end
  end
with check_instruction iw env (instruction:structured_instruction) {struct instruction} : option type_environment :=
  match instruction with
  | IfInstruction condition results types yes no =>
      if operand_typesb env [condition] [ScalarType (Integer W1)] && forallb (runtime_type_validb iw) types &&
        check_region iw env YieldExit types yes && check_region iw env YieldExit types no
      then bind_types env results types else None
  | ForInstruction lower upper step induction arguments initial results types body =>
      if operand_typesb env [lower;upper;step] (repeat (ScalarType Index) 3) &&
        operand_typesb env initial types && forallb (runtime_type_validb iw) types then
        match bind_types env (induction::arguments) (ScalarType Index::types) with
        | Some local => if check_region iw local YieldExit types body then bind_types env results types else None
        | None=>None end
      else None
  | _=>check_primitive_instruction iw env instruction
  end.
Lemma exit_eqb_spec : forall a b,exit_eqb a b=true <-> a=b.
Proof. destruct a,b;cbn;split;intros H;try discriminate;congruence. Qed.
Lemma check_primitive_instruction_sound : forall iw env instruction final,
  check_primitive_instruction iw env instruction=Some final -> instruction_typed iw env instruction final.
Proof.
  intros iw env instruction final H;unfold check_primitive_instruction in H.
  destruct (primitive_signature iw env instruction) as [[ids types]|] eqn:E;[|discriminate].
  econstructor;[apply primitive_signature_sound;exact E|apply bind_types_sound;exact H].
Qed.
Scheme structured_region_static_ind := Induction for structured_region Sort Prop
with structured_instruction_static_ind := Induction for structured_instruction Sort Prop.
Combined Scheme structured_static_ind from structured_region_static_ind,structured_instruction_static_ind.
Theorem static_checking_sound : forall iw,
  (forall region env expected types,check_region iw env expected types region=true -> region_typed iw env expected types region) /\
  (forall instruction env final,check_instruction iw env instruction=Some final -> instruction_typed iw env instruction final).
Proof.
  intro iw;apply structured_static_ind.
  - intros kind values env expected types H;cbn in H;apply Bool.andb_true_iff in H as [Ek Et].
    apply exit_eqb_spec in Ek;subst;constructor;apply operand_typesb_spec;exact Et.
  - intros instruction IHinstruction next IHnext env expected types H;cbn in H.
    destruct (check_instruction iw env instruction) as [middle|] eqn:E;[|discriminate].
    econstructor;[apply IHinstruction;exact E|apply IHnext;exact H].
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros condition results types yes IHyes no IHno env final H;cbn -[operand_typesb check_region] in H.
    destruct (operand_typesb env [condition] [ScalarType (Integer W1)] && forallb (runtime_type_validb iw) types &&
      check_region iw env YieldExit types yes && check_region iw env YieldExit types no) eqn:E;[|discriminate].
    repeat rewrite Bool.andb_true_iff in E;destruct E as [[[Ec Et] Ey] En].
    apply TypedIf;[apply operand_typesb_spec;exact Ec|
      apply forallb_Forall_spec with (Pb:=runtime_type_validb iw);[apply runtime_type_validb_spec|exact Et]|
      apply IHyes;exact Ey|apply IHno;exact En|apply bind_types_sound;exact H].
  - intros lower upper step induction arguments initial results types body IHbody env final H;cbn -[operand_typesb check_region repeat bind_types] in H.
    destruct (operand_typesb env [lower;upper;step] (repeat (ScalarType Index) 3) &&
      operand_typesb env initial types && forallb (runtime_type_validb iw) types) eqn:E;[|discriminate].
    destruct (bind_types env (induction::arguments) (ScalarType Index::types)) as [local|] eqn:El;[|discriminate].
    destruct (check_region iw local YieldExit types body) eqn:Eb;[|discriminate].
    repeat rewrite Bool.andb_true_iff in E;destruct E as [[Ebounds Ei] Et].
    eapply TypedFor;[apply operand_typesb_spec;exact Ebounds|apply operand_typesb_spec;exact Ei|
      apply forallb_Forall_spec with (Pb:=runtime_type_validb iw);[apply runtime_type_validb_spec|exact Et]|
      apply bind_types_sound;exact El|apply IHbody;exact Eb|apply bind_types_sound;exact H].
  - intros;apply check_primitive_instruction_sound;assumption.
  - intros;cbn in H;discriminate.
Qed.
Theorem check_region_sound : forall iw env expected types region,
  check_region iw env expected types region=true -> region_typed iw env expected types region.
Proof. intros;apply (proj1 (static_checking_sound iw));assumption. Qed.
Theorem check_instruction_sound : forall iw env instruction final,
  check_instruction iw env instruction=Some final -> instruction_typed iw env instruction final.
Proof. intros;apply (proj2 (static_checking_sound iw));assumption. Qed.
Theorem typed_instruction_preserves : forall iw env instruction final,
  instruction_typed iw env instruction final -> forall id ty,env id=Some ty -> final id=Some ty.
Proof.
  intros iw env instruction final H;destruct H;intros id ty E;
    eapply fresh_type_bindings_preserve;eassumption.
Qed.
Definition type_environment_valid iw (env:type_environment) : Prop :=
  forall id ty,env id=Some ty -> runtime_type_valid iw ty.
Lemma fresh_types_environment_valid : forall iw env ids types final,
  fresh_type_bindings env ids types final -> type_environment_valid iw env ->
  Forall (runtime_type_valid iw) types -> type_environment_valid iw final.
Proof.
  intros iw env ids types final H;induction H;intros Henv Htypes;[exact Henv|].
  inversion Htypes;subst. apply IHfresh_type_bindings;[|assumption].
  intros other t E;unfold extend_type in E;destruct (Nat.eqb other id);[inversion E;subst;assumption|eapply Henv;exact E].
Qed.
Theorem typed_instruction_environment_valid : forall iw env instruction final,
  instruction_typed iw env instruction final -> type_environment_valid iw env -> type_environment_valid iw final.
Proof.
  intros iw env instruction final H He;destruct H;
    eapply fresh_types_environment_valid;eauto using primitive_results_valid.
Qed.
Definition validate_function_body iw parameters types returns body : bool :=
  forallb (runtime_type_validb iw) types && forallb (runtime_type_validb iw) returns &&
  match bind_types empty_type_environment parameters types with
  | Some env=>check_region iw env ReturnExit returns body | None=>false end.
Theorem validate_function_body_sound : forall iw parameters types returns body,
  validate_function_body iw parameters types returns body=true ->
  Forall (runtime_type_valid iw) types /\ Forall (runtime_type_valid iw) returns /\
  exists env,fresh_type_bindings empty_type_environment parameters types env /\
    type_environment_valid iw env /\ region_typed iw env ReturnExit returns body.
Proof.
  intros iw parameters types returns body H;unfold validate_function_body in H.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[Et Er] Eb].
  apply forallb_Forall_spec with (P:=runtime_type_valid iw) in Et;[|apply runtime_type_validb_spec].
  apply forallb_Forall_spec with (P:=runtime_type_valid iw) in Er;[|apply runtime_type_validb_spec].
  destruct (bind_types empty_type_environment parameters types) as [env|] eqn:E;[|discriminate].
  split;[exact Et|]. split;[exact Er|]. exists env;pose proof (bind_types_sound _ _ _ _ E) as Hbind.
  split;[exact Hbind|]. split.
  - eapply fresh_types_environment_valid;[exact Hbind|intros id ty Hbad;discriminate|exact Et].
  - apply check_region_sound;exact Eb.
Qed.

Lemma fresh_type_bindings_scope : forall env ids types final,
  fresh_type_bindings env ids types final -> forall id,~In id ids -> final id=env id.
Proof.
  intros env ids types final H;induction H;intros other Houtside;[reflexivity|].
  rewrite IHfresh_type_bindings by (intros Hin;apply Houtside;right;exact Hin).
  apply extend_type_other;intros He;subst;apply Houtside;left;reflexivity.
Qed.
Definition instruction_result_ids instruction : list nat :=
  match instruction with
  | ScalarInstruction result _ _ | LoadInstruction result _ _ | DimInstruction result _ _
  | CastInstruction result _ _ | SubViewInstruction result _ _ _ _ _ | GpuIdentityInstruction result _ _
  | FloatingInstruction result _ _ => [result]
  | IfInstruction _ results _ _ _ | ForInstruction _ _ _ _ _ _ results _ _ => results
  | _=>[] end.
Theorem typed_instruction_bindings : forall iw env instruction final,
  instruction_typed iw env instruction final ->
  exists types,fresh_type_bindings env (instruction_result_ids instruction) types final.
Proof.
  intros iw env instruction final H;destruct H.
  - destruct H;cbn;eexists;exact H0.
  - cbn;eexists;exact H3.
  - cbn;eexists;exact H4.
Qed.
Theorem typed_instruction_scope : forall iw env instruction final,
  instruction_typed iw env instruction final -> forall id,
  ~In id (instruction_result_ids instruction) -> final id=env id.
Proof.
  intros iw env instruction final H id Houtside.
  destruct (typed_instruction_bindings _ _ _ _ H) as [types Hbind].
  eapply fresh_type_bindings_scope;eassumption.
Qed.
Theorem typed_instruction_unique_results : forall iw env instruction final,
  instruction_typed iw env instruction final -> NoDup (instruction_result_ids instruction).
Proof. intros;destruct (typed_instruction_bindings _ _ _ _ H) as [types Hbind];eapply fresh_type_bindings_nodup;exact Hbind. Qed.
