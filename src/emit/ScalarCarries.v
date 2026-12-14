(** * Checked scalar carry lists in normalized loop emission.
    These facts bind the loop metadata, scalar types, and ordered SSA results.
    Parser and backend correspondence remain external premises. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.
Theorem normalized_scalar_for_shape_sound : forall operation shape,
  describe_normalized_scalar_for operation=Some shape ->
  primitive_name operation="scf.for" /\ primitive_region_count operation=1%nat /\ structured_attributes_validb "scf.for" (primitive_attributes operation)=true /\
  primitive_operands operation=([(scalar_for_lower shape,NormalizedIndex);(scalar_for_upper shape,NormalizedIndex);
    (scalar_for_step shape,NormalizedIndex)]++scalar_for_initial shape)%list /\
  primitive_results operation=scalar_for_results shape /\
  exists types,decode_annotations Index64 (scalar_for_initial shape)=Some types /\
    decode_annotations Index64 (scalar_for_results shape)=Some types /\
    forallb normalized_runtime_scalar_typeb types=true.
Proof.
  intros [name operands results attrs regions site] shape H;unfold describe_normalized_scalar_for in H;cbn in H.
  destruct (String.eqb name "scf.for" && Nat.eqb regions 1 && structured_attributes_validb "scf.for" attrs) eqn:E;[|discriminate].
  repeat rewrite Bool.andb_true_iff in E;destruct E as [[Ename Eregions] Eattrs].
  apply String.eqb_eq in Ename;apply Nat.eqb_eq in Eregions;subst name regions.
  destruct operands as [|[lower lt] rest];[discriminate|];destruct lt;try discriminate.
  destruct rest as [|[upper ut] rest];[discriminate|];destruct ut;try discriminate.
  destruct rest as [|[step st] initial];[discriminate|];destruct st;try discriminate.
  destruct (decode_annotations Index64 initial) as [inputs|] eqn:Einputs;[|discriminate].
  destruct (decode_annotations Index64 results) as [outputs|] eqn:Eoutputs;[|discriminate].
  destruct (list_equalb runtime_type_eqb inputs outputs && forallb normalized_runtime_scalar_typeb outputs) eqn:Echecked;[|discriminate].
  apply Bool.andb_true_iff in Echecked as [Etypes Escalar].
  apply (list_equalb_spec _ _ runtime_type_eqb_spec) in Etypes;subst inputs.
  inversion H;subst shape;cbn;repeat split;try reflexivity;try assumption.
  exists outputs;repeat split;assumption.
Qed.
Lemma scalar_carry_annotations_length : forall iw annotations types,
  decode_annotations iw annotations=Some types -> List.length annotations=List.length types.
Proof.
  intros iw annotations;induction annotations as [|[id ty] annotations IH];intros types H;cbn in H.
  - inversion H;reflexivity.
  - destruct (decode_normalized_type iw ty) as [head|];[|discriminate].
    destruct (decode_annotations iw annotations) as [tail|] eqn:E;[|discriminate].
    inversion H;subst;cbn;f_equal;eapply IH;reflexivity.
Qed.
Theorem normalized_scalar_for_shape_arities : forall operation shape,
  describe_normalized_scalar_for operation=Some shape ->
  List.length (scalar_for_initial shape)=List.length (scalar_for_results shape) /\
  List.length (primitive_operands operation)=(3+List.length (primitive_results operation))%nat.
Proof.
  intros operation shape H;destruct (normalized_scalar_for_shape_sound _ _ H) as [_ [_ [_ [Operands [Results [types [Inputs [Outputs _]]]]]]]].
  pose proof (scalar_carry_annotations_length _ _ _ Inputs) as Ei.
  pose proof (scalar_carry_annotations_length _ _ _ Outputs) as Eo.
  split;[rewrite Ei,Eo;reflexivity|rewrite Operands,Results;cbn;rewrite Ei,Eo;reflexivity].
Qed.
Theorem normalized_scalar_for_results_print_in_order : forall results,
  normalized_for_result_text results=match results with []=>"" | _=>
    normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) results)++" = " end.
Proof. reflexivity. Qed.
Theorem normalized_scalar_for_printed : forall operation shape body inputs outputs attrs,
  describe_normalized_scalar_for operation=Some shape ->
  normalized_print_types (primitive_operands operation)=Some inputs ->
  normalized_print_types (primitive_results operation)=Some outputs ->
  normalized_print_loop_attributes (primitive_attributes operation)=Some attrs ->
  normalized_print_for operation body=Some ("      " ++ normalized_for_result_text (scalar_for_results shape) ++ """scf.for""(" ++
    normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_operands operation)) ++
    ") ({" ++ normalized_newline ++ body ++ "      })" ++ attrs ++ " : (" ++ normalized_join ", " inputs ++
    ") -> (" ++ normalized_join ", " outputs ++ ")" ++ normalized_newline).
Proof.
  intros operation shape body inputs outputs attrs Shape Inputs Outputs Attrs.
  unfold normalized_print_for;rewrite Shape,Inputs,Outputs,Attrs.
  destruct (normalized_scalar_for_shape_sound _ _ Shape) as [_ [_ [_ [_ [Results _]]]]];rewrite Results;reflexivity.
Qed.
Theorem normalized_scalar_for_decoded_order : forall iw env operation region shape instruction final,
  describe_normalized_scalar_for operation=Some shape ->
  decode_normalized_instruction iw env (NormalizedForInstruction operation region)=Some (instruction,final) ->
  exists induction arguments types body,
    instruction=ForInstruction (scalar_for_lower shape) (scalar_for_upper shape) (scalar_for_step shape)
      induction arguments (map fst (scalar_for_initial shape)) (map fst (scalar_for_results shape)) types body.
Proof.
  intros iw env operation region shape instruction final Shape Decode.
  destruct (normalized_scalar_for_shape_sound _ _ Shape) as [Name [Regions [Attrs [Operands [Results _]]]]].
  cbn [decode_normalized_instruction] in Decode.
  destruct (decode_structured_header iw env "scf.for" 1 operation) as [[inputs outputs]|] eqn:Header;[|discriminate].
  rewrite Operands in Decode;cbn [map app] in Decode.
  destruct (decode_normalized_region iw env YieldTerminator outputs region) as [local|] eqn:Body;[|discriminate].
  destruct (decoded_argument_ids local) as [|induction arguments] eqn:Arguments;[discriminate|].
  destruct (list_equalb runtime_type_eqb (decoded_argument_types local) (ScalarType Index::outputs));[|discriminate].
  destruct (finish_decoded_instruction_sound _ _ _ _ _ _ Decode) as [Equal Typed].
  exists induction,arguments,outputs,(decoded_body local);rewrite Results in Equal;exact Equal.
Qed.
Theorem normalized_scalar_for_bad_arity_refused : forall operation,
  List.length (primitive_operands operation)<>(3+List.length (primitive_results operation))%nat ->
  describe_normalized_scalar_for operation=None.
Proof.
  intros operation Bad;destruct (describe_normalized_scalar_for operation) as [shape|] eqn:H;[|reflexivity].
  exfalso;apply Bad;exact (proj2 (normalized_scalar_for_shape_arities _ _ H)).
Qed.
Theorem normalized_scalar_for_unrecognized_refused : forall operation body,
  describe_normalized_scalar_for operation=None -> normalized_print_for operation body=None.
Proof. intros;unfold normalized_print_for;rewrite H;reflexivity. Qed.

Theorem normalized_scalar_for_zero_results_stable : normalized_for_result_text []="".
Proof. reflexivity. Qed.
Theorem normalized_scalar_for_one_result_stable : forall id ty,
  normalized_for_result_text [(id,ty)]=normalized_ssa id++" = ".
Proof. reflexivity. Qed.

Theorem normalized_scalar_for_empty_print_stable : forall operation shape body inputs,
  describe_normalized_scalar_for operation=Some shape -> primitive_results operation=[] ->
  normalized_print_types (primitive_operands operation)=Some inputs ->
  normalized_print_loop_attributes (primitive_attributes operation)=Some "" ->
  normalized_print_for operation body=Some ("      " ++ """scf.for""(" ++
    normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_operands operation)) ++
    ") ({" ++ normalized_newline ++ body ++ "      }) : (" ++ normalized_join ", " inputs ++
    ") -> ()" ++ normalized_newline).
Proof. intros operation shape body inputs Shape Results Inputs Attrs.
  unfold normalized_print_for;rewrite Shape,Inputs,Results,Attrs;reflexivity. Qed.
Theorem normalized_scalar_for_single_print_stable : forall operation shape body inputs outputs id ty,
  describe_normalized_scalar_for operation=Some shape -> primitive_results operation=[(id,ty)] ->
  normalized_print_types (primitive_operands operation)=Some inputs ->
  normalized_print_types (primitive_results operation)=Some outputs ->
  normalized_print_loop_attributes (primitive_attributes operation)=Some "" ->
  normalized_print_for operation body=Some ("      " ++ normalized_ssa id ++ " = " ++ """scf.for""(" ++
    normalized_join ", " (map (fun binding=>normalized_ssa (fst binding)) (primitive_operands operation)) ++
    ") ({" ++ normalized_newline ++ body ++ "      }) : (" ++ normalized_join ", " inputs ++
    ") -> (" ++ normalized_join ", " outputs ++ ")" ++ normalized_newline).
Proof. intros operation shape body inputs outputs id ty Shape Results Inputs Outputs Attrs.
  unfold normalized_print_for;rewrite Shape,Inputs,Outputs,Results,Attrs.
  cbn [normalized_for_result_text map normalized_join fst].
  assert (Assoc : forall first second third:string,(first++second)++third=first++(second++third)).
  { induction first;intros;cbn;[reflexivity|rewrite IHfirst;reflexivity]. }
  rewrite Assoc;reflexivity. Qed.
