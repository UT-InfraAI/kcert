(** * Source-derived affine facts for scalar SSA indices.
    The checker follows constants, sums, differences, and multiplication by a
    constant. Its soundness follows actual successful primitive instructions.
    Arithmetic facts retain index-width normalization. Admission supplies
    completion; access consumers separately prove that an index does not wrap. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints mapping.NestedOwnership prefix.PurePrefix.
Import ListNotations.
Open Scope Z_scope.

Record affine_index := {
  affine_row:Z; affine_column:Z; affine_constant:Z
}.
Definition affine_value expression row column :=
  affine_row expression*row+affine_column expression*column+affine_constant expression.
Definition affine_literal value := {|affine_row:=0;affine_column:=0;affine_constant:=value|}.
Definition affine_row_index := {|affine_row:=1;affine_column:=0;affine_constant:=0|}.
Definition affine_column_index := {|affine_row:=0;affine_column:=1;affine_constant:=0|}.
Lemma affine_value_row : forall row column,affine_value affine_row_index row column=row.
Proof. intros;change (1*row+0*column+0=row);ring. Qed.
Lemma affine_value_column : forall row column,affine_value affine_column_index row column=column.
Proof. intros;change (0*row+1*column+0=column);ring. Qed.
Definition affine_add lhs rhs :=
  {|affine_row:=affine_row lhs+affine_row rhs;
    affine_column:=affine_column lhs+affine_column rhs;
    affine_constant:=affine_constant lhs+affine_constant rhs|}.
Definition affine_subtract lhs rhs :=
  {|affine_row:=affine_row lhs-affine_row rhs;
    affine_column:=affine_column lhs-affine_column rhs;
    affine_constant:=affine_constant lhs-affine_constant rhs|}.
Definition affine_scale factor expression :=
  {|affine_row:=factor*affine_row expression;
    affine_column:=factor*affine_column expression;
    affine_constant:=factor*affine_constant expression|}.
Definition affine_constantb expression := (affine_row expression=?0) && (affine_column expression=?0).
Definition affine_multiply lhs rhs :=
  if affine_constantb lhs then Some (affine_scale (affine_constant lhs) rhs)
  else if affine_constantb rhs then Some (affine_scale (affine_constant rhs) lhs)
  else None.
Definition affine_facts := list (nat*affine_index).
Fixpoint affine_lookup (facts:affine_facts) id := match facts with
  | []=>None
  | (bound,expression)::rest=>if Nat.eqb id bound then Some expression else affine_lookup rest id end.
Definition affine_environment_models iw row column facts (env:runtime_environment) :=
  forall id expression,In (id,expression) facts ->
    env id=Some (ScalarBinding (make_bits iw Index (affine_value expression row column))).

Definition derive_affine_binary facts opcode first second :=
  match affine_lookup facts first,affine_lookup facts second with
  | Some lhs,Some rhs=>match opcode with
      | Add=>Some (affine_add lhs rhs)
      | Sub=>Some (affine_subtract lhs rhs)
      | Mul=>affine_multiply lhs rhs
      | _=>None end
  | _,_=>None end.
Definition derive_affine_scalar facts operation operands :=
  match scalar_result operation with
  | Index=>match scalar_instruction operation,operands with
      | Constant value,[]=>Some (affine_literal value)
      | Binary opcode,[first;second]=>derive_affine_binary facts opcode first second
      | _,_=>None end
  | _=>None end.
Definition affine_instruction_facts facts instruction := match instruction with
  | ScalarInstruction result operation operands=>match derive_affine_scalar facts operation operands with
      | Some expression=>(result,expression)::facts | None=>facts end
  | _=>facts end.
Fixpoint affine_prefix_facts facts prefix := match prefix with
  | []=>facts
  | instruction::rest=>affine_prefix_facts (affine_instruction_facts facts instruction) rest end.

Lemma affine_lookup_member : forall facts id expression,
  affine_lookup facts id=Some expression -> In (id,expression) facts.
Proof.
  induction facts as [|[bound value] rest IH];intros id expression E;cbn in E;[discriminate|].
  destruct (Nat.eqb id bound) eqn:Hid.
  - apply Nat.eqb_eq in Hid;inversion E;subst;left;reflexivity.
  - right;eapply IH;exact E.
Qed.
Lemma affine_environment_preserved : forall iw row column facts env local,
  affine_environment_models iw row column facts env -> existing_bindings_preserved env local ->
  affine_environment_models iw row column facts local.
Proof. intros iw row column facts env local H Hpreserve id expression Hin;eapply Hpreserve;eapply H;exact Hin. Qed.
Lemma affine_value_add : forall lhs rhs row column,
  affine_value (affine_add lhs rhs) row column=affine_value lhs row column+affine_value rhs row column.
Proof. intros;unfold affine_value,affine_add;cbn;ring. Qed.
Lemma affine_value_subtract : forall lhs rhs row column,
  affine_value (affine_subtract lhs rhs) row column=affine_value lhs row column-affine_value rhs row column.
Proof. intros;unfold affine_value,affine_subtract;cbn;ring. Qed.
Lemma affine_value_multiply : forall lhs rhs expression row column,
  affine_multiply lhs rhs=Some expression ->
  affine_value expression row column=affine_value lhs row column*affine_value rhs row column.
Proof.
  intros lhs rhs expression row column E;unfold affine_multiply in E.
  destruct (affine_constantb lhs) eqn:Hl.
  - unfold affine_constantb in Hl;apply Bool.andb_true_iff in Hl as [Hr Hc].
    apply Z.eqb_eq in Hr;apply Z.eqb_eq in Hc;inversion E;subst expression.
    unfold affine_value,affine_scale;cbn;rewrite Hr,Hc;ring.
  - destruct (affine_constantb rhs) eqn:Hr;[|discriminate].
    unfold affine_constantb in Hr;apply Bool.andb_true_iff in Hr as [Hrow Hcolumn].
    apply Z.eqb_eq in Hrow;apply Z.eqb_eq in Hcolumn;inversion E;subst expression.
    unfold affine_value,affine_scale;cbn;rewrite Hrow,Hcolumn;ring.
Qed.
Lemma normalize_affine_add : forall iw x y,
  normalize_bits iw Index (normalize_bits iw Index x+normalize_bits iw Index y)=normalize_bits iw Index (x+y).
Proof.
  intros;unfold normalize_bits.
  rewrite Z.add_mod by (pose proof (scalar_modulus_positive iw Index);lia).
  repeat rewrite Z.mod_mod by (pose proof (scalar_modulus_positive iw Index);lia).
  rewrite <-Z.add_mod by (pose proof (scalar_modulus_positive iw Index);lia);reflexivity.
Qed.
Lemma normalize_affine_subtract : forall iw x y,
  normalize_bits iw Index (normalize_bits iw Index x-normalize_bits iw Index y)=normalize_bits iw Index (x-y).
Proof.
  intros;unfold normalize_bits.
  rewrite Zminus_mod by (pose proof (scalar_modulus_positive iw Index);lia).
  repeat rewrite Z.mod_mod by (pose proof (scalar_modulus_positive iw Index);lia).
  rewrite <-Zminus_mod by (pose proof (scalar_modulus_positive iw Index);lia);reflexivity.
Qed.
Lemma normalize_affine_multiply : forall iw x y,
  normalize_bits iw Index (normalize_bits iw Index x*normalize_bits iw Index y)=normalize_bits iw Index (x*y).
Proof.
  intros;unfold normalize_bits.
  rewrite Z.mul_mod by (pose proof (scalar_modulus_positive iw Index);lia).
  repeat rewrite Z.mod_mod by (pose proof (scalar_modulus_positive iw Index);lia).
  rewrite <-Z.mul_mod by (pose proof (scalar_modulus_positive iw Index);lia);reflexivity.
Qed.

Lemma derive_affine_scalar_value : forall iw row column facts env operation operands expression values value,
  affine_environment_models iw row column facts env ->
  derive_affine_scalar facts operation operands=Some expression ->
  lookup_scalars env operands=Returned values -> eval_scalar iw operation values=Returned value ->
  value=make_bits iw Index (affine_value expression row column).
Proof.
  intros iw row column facts env operation operands expression values value Henv Hderive Elookup Evalue.
  unfold derive_affine_scalar in Hderive.
  destruct (scalar_result operation) eqn:Etype;[discriminate|].
  destruct (scalar_instruction operation) eqn:Eopcode;try discriminate.
  - destruct operands;[|discriminate];inversion Hderive;subst expression.
    cbn [lookup_scalars] in Elookup;inversion Elookup;subst values.
    unfold eval_scalar in Evalue;destruct (validate_scalar_operation _ _);[|discriminate].
    destruct (scalar_arguments_check _ _ _);[|discriminate].
    unfold eval_scalar_payload in Evalue;rewrite Eopcode,Etype in Evalue;cbn [bind_execution pack_scalar] in Evalue.
    inversion Evalue;subst value;unfold affine_value,affine_literal;cbn;f_equal;ring.
  - destruct operands as [|first [|second [|third rest]]];try discriminate.
    unfold derive_affine_binary in Hderive.
    destruct (affine_lookup facts first) as [lhs|] eqn:Efirst;[|discriminate].
    destruct (affine_lookup facts second) as [rhs|] eqn:Esecond;[|discriminate].
    pose proof (Henv _ _ (affine_lookup_member _ _ _ Efirst)) as Hfirst.
    pose proof (Henv _ _ (affine_lookup_member _ _ _ Esecond)) as Hsecond.
    cbn [lookup_scalars] in Elookup;rewrite Hfirst,Hsecond in Elookup;cbn [bind_execution] in Elookup.
    inversion Elookup;subst values.
    unfold eval_scalar in Evalue;destruct (validate_scalar_operation _ _);[|discriminate].
    destruct (scalar_arguments_check _ _ _);[|discriminate].
    unfold eval_scalar_payload in Evalue;rewrite Eopcode,Etype in Evalue.
    destruct opcode;try discriminate.
    + inversion Hderive;subst expression;cbn [eval_binary_payload payload_of bind_execution pack_scalar make_bits] in Evalue.
      inversion Evalue;subst value;rewrite affine_value_add;unfold make_bits;f_equal;apply normalize_affine_add.
    + inversion Hderive;subst expression;cbn [eval_binary_payload payload_of bind_execution pack_scalar make_bits] in Evalue.
      inversion Evalue;subst value;rewrite affine_value_subtract;unfold make_bits;f_equal;apply normalize_affine_subtract.
    + cbn [eval_binary_payload payload_of bind_execution pack_scalar make_bits] in Evalue.
      inversion Evalue;subst value;rewrite (affine_value_multiply _ _ _ _ _ Hderive);unfold make_bits;f_equal;apply normalize_affine_multiply.
Qed.

Definition affine_primitiveb instruction :=
  nested_leaf_instructionb instruction || pure_prefix_instruction instruction.
Lemma affine_primitive_preserves_existing : forall instruction iw cfg context fuel run env memory local final,
  affine_primitiveb instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  existing_bindings_preserved env local.
Proof.
  intros instruction iw cfg context fuel run env memory local final H E.
  unfold affine_primitiveb in H;apply Bool.orb_true_iff in H as [H|H].
  - eapply nested_leaf_preserves_existing;eassumption.
  - rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ H) in E.
    destruct (eval_pure_instruction iw context instruction env) as [next|r| |r|r] eqn:Erun;
      cbn [bind_execution] in E;try discriminate.
    inversion E;subst;eapply pure_instruction_preserves_existing;exact Erun.
Qed.

Theorem affine_instruction_facts_sound : forall instruction iw cfg context fuel run row column facts env memory local final,
  affine_primitiveb instruction=true -> affine_environment_models iw row column facts env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  affine_environment_models iw row column (affine_instruction_facts facts instruction) local.
Proof.
  intros instruction iw cfg context fuel run row column facts env memory local final Hleaf Henv E.
  pose proof (affine_primitive_preserves_existing _ _ _ _ _ _ _ _ _ _ Hleaf E) as Hpreserve.
  destruct instruction;cbn [affine_instruction_facts];try (eapply affine_environment_preserved;eassumption).
  destruct (derive_affine_scalar facts operation operands) as [expression|] eqn:Hderive;
    [|eapply affine_environment_preserved;eassumption].
  assert (Hresult:local result=Some (ScalarBinding (make_bits iw Index (affine_value expression row column)))).
  { unfold eval_instruction_in_context in E.
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
    destruct (lookup_scalars env operands) as [values|r| |r|r] eqn:Elookup;cbn [bind_execution] in E;try discriminate.
    destruct (eval_scalar iw operation values) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in E;try discriminate.
    pose proof (derive_affine_scalar_value _ _ _ _ _ _ _ _ _ _ Henv Hderive Elookup Evalue) as Hvalue;subst value.
    destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst;eapply bind_fresh_lookup;exact Ebind. }
  intros id held Hin;destruct Hin as [Epair|Hin].
  - inversion Epair;subst;exact Hresult.
  - eapply Hpreserve;eapply Henv;exact Hin.
Qed.

(** The execution relation allows a different memory before each instruction.
    A collective scheduler can therefore use it for each participant prefix. *)
Inductive affine_prefix_execution iw cfg context : list structured_instruction->runtime_environment->runtime_environment->Prop :=
  | AffinePrefixEmpty : forall env,affine_prefix_execution iw cfg context [] env env
  | AffinePrefixStep : forall instruction following env local final fuel run memory state,
      affine_primitiveb instruction=true ->
      eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,state) ->
      affine_prefix_execution iw cfg context following local final ->
      affine_prefix_execution iw cfg context (instruction::following) env final.
Theorem affine_prefix_facts_sound : forall prefix iw (cfg:byte_memory_config) context row column facts first last,
  affine_prefix_execution iw cfg context prefix first last -> affine_environment_models iw row column facts first ->
  affine_environment_models iw row column (affine_prefix_facts facts prefix) last.
Proof.
  intros prefix iw cfg context row column facts first last H;revert facts;induction H;intros facts Henv.
  - exact Henv.
  - cbn [affine_prefix_facts];apply IHaffine_prefix_execution;eapply affine_instruction_facts_sound;eassumption.
Qed.
Theorem affine_prefix_execution_append : forall first second iw cfg context initial middle final,
  affine_prefix_execution iw cfg context first initial middle ->
  affine_prefix_execution iw cfg context second middle final ->
  affine_prefix_execution iw cfg context (first++second) initial final.
Proof.
  intros first second iw cfg context initial middle final Hfirst;revert second final.
  induction Hfirst;intros second output Hsecond;cbn [app];[exact Hsecond|].
  econstructor;[eassumption|eassumption|apply IHHfirst;exact Hsecond].
Qed.
Theorem affine_fact_exact_index : forall iw row column facts env id expression,
  affine_environment_models iw row column facts env -> affine_lookup facts id=Some expression ->
  0<=affine_value expression row column<scalar_modulus iw Index ->
  env id=Some (ScalarBinding (Bits Index (affine_value expression row column))).
Proof.
  intros iw row column facts env id expression Henv Hlookup Hrange.
  rewrite (Henv _ _ (affine_lookup_member _ _ _ Hlookup));unfold make_bits;rewrite normalize_bits_small by exact Hrange;reflexivity.
Qed.
Definition affine_column_freeb (facts:affine_facts) := forallb (fun pair=>affine_column (snd pair)=?0) facts.
Theorem affine_column_free_rebind : forall iw row first_column second_column facts env,
  affine_column_freeb facts=true -> affine_environment_models iw row first_column facts env ->
  affine_environment_models iw row second_column facts env.
Proof.
  intros iw row first_column second_column facts env Hfree Henv id expression Hin.
  unfold affine_column_freeb in Hfree;apply forallb_forall with (x:=(id,expression)) in Hfree;[|exact Hin].
  cbn in Hfree;apply Z.eqb_eq in Hfree.
  rewrite (Henv _ _ Hin);unfold affine_value;rewrite Hfree;reflexivity.
Qed.

Theorem affine_pure_prefix_facts_sound : forall prefix iw (cfg:byte_memory_config) context row column facts first last,
  Forall (fun instruction=>pure_prefix_instruction instruction=true) prefix ->
  eval_pure_prefix iw context prefix first=Returned last ->
  affine_environment_models iw row column facts first ->
  affine_environment_models iw row column (affine_prefix_facts facts prefix) last.
Proof.
  induction prefix as [|instruction rest IH];intros iw cfg context row column facts first last Hpure E Henv.
  - inversion E;subst;exact Henv.
  - inversion Hpure as [|? ? Hin Hrest];subst.
    cbn [eval_pure_prefix] in E.
    destruct (eval_pure_instruction iw context instruction first) as [local|r| |r|r] eqn:Elocal;
      cbn [bind_execution] in E;try discriminate.
    cbn [affine_prefix_facts];eapply (IH iw cfg);[exact Hrest|exact E|].
    eapply (affine_instruction_facts_sound instruction iw cfg context 0
      (fun _ _ _ _ state=>Returned ([],state)) row column facts first (fun _=>None) local (fun _=>None)).
    + unfold affine_primitiveb;rewrite Hin,Bool.orb_true_r;reflexivity.
    + exact Henv.
    + rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hin),Elocal;reflexivity.
Qed.
Definition affine_row_freeb (facts:affine_facts) := forallb (fun pair=>affine_row (snd pair)=?0) facts.
Theorem affine_row_free_rebind : forall iw first_row second_row column facts env,
  affine_row_freeb facts=true -> affine_environment_models iw first_row column facts env ->
  affine_environment_models iw second_row column facts env.
Proof.
  intros iw first_row second_row column facts env Hfree Henv id expression Hin.
  unfold affine_row_freeb in Hfree;apply forallb_forall with (x:=(id,expression)) in Hfree;[|exact Hin].
  cbn in Hfree;apply Z.eqb_eq in Hfree.
  rewrite (Henv _ _ Hin);unfold affine_value;rewrite Hfree;reflexivity.
Qed.
Lemma affine_bind_seed_sound : forall iw row column facts first id expression last,
  affine_environment_models iw row column facts first ->
  bind_fresh first id (ScalarBinding (make_bits iw Index (affine_value expression row column)))=Returned last ->
  affine_environment_models iw row column ((id,expression)::facts) last.
Proof.
  intros iw row column facts first id expression last Henv E bound value Hin;destruct Hin as [Hpair|Hin].
  - inversion Hpair;subst;eapply bind_fresh_lookup;exact E.
  - eapply bind_fresh_preserves_existing;[exact E|eapply Henv;exact Hin].
Qed.
