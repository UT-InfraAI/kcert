(** * Exact unsigned index remainder by a checked positive constant.
    The existing scalar interpreter supplies remainder semantics. The checker
    excludes zero divisors and proves portable nonpoison result bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding
  StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Definition index_remainder_operation : scalar_operation :=
  {|scalar_instruction:=Binary RemU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition derive_index_remainder_fact iw facts first second :=
  match admission_lookup facts first,admission_lookup facts second with
  | Some (AdmissionIndex lower upper),Some (AdmissionIndex divisor divisor_end)=>
    if (0<=?lower) && (lower<?upper) && (upper<=?scalar_half iw Index) &&
       (0<?divisor) && (divisor_end=?divisor+1) && (divisor_end<=?scalar_half iw Index)
    then Some (AdmissionIndex 0 divisor) else None
  | _,_=>None end.
Theorem index_remainder_eval : forall iw numerator divisor,
  value_well_formed iw (Bits Index numerator) -> value_well_formed iw (Bits Index divisor) -> 0<divisor ->
  eval_scalar iw index_remainder_operation [Bits Index numerator;Bits Index divisor]=
    Returned (make_bits iw Index (numerator mod divisor)).
Proof.
  intros iw numerator divisor Hnumerator Hdivisor Hpositive;unfold eval_scalar.
  assert (Hop:validate_scalar_operation iw index_remainder_operation=true) by reflexivity.
  rewrite Hop;cbn [scalar_arguments_check index_remainder_operation scalar_operands value_type scalar_type_eqb].
  rewrite (proj2 (value_wfb_spec _ _) Hnumerator),(proj2 (value_wfb_spec _ _) Hdivisor).
  cbn [andb eval_scalar_payload index_remainder_operation scalar_instruction scalar_result
    eval_binary_payload payload_of bind_execution pack_scalar].
  rewrite (proj2 (Z.eqb_neq divisor 0) ltac:(lia));reflexivity.
Qed.
Theorem derived_index_remainder_total : forall iw cfg ctx base facts env first second fact,
  derive_index_remainder_fact iw facts first second=Some fact ->
  admission_environment_models iw cfg ctx base facts env ->
  exists args,lookup_scalars env [first;second]=Returned args /\
    exists value,eval_scalar iw index_remainder_operation args=Returned value /\
      admission_binding_models iw cfg ctx base fact (ScalarBinding value).
Proof.
  intros iw cfg ctx base facts env first second fact Hcheck Henv;unfold derive_index_remainder_fact in Hcheck.
  destruct (admission_lookup facts first) as [[ty|lo hi|width extent read write|format|format extent read write|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Efirst;try discriminate.
  destruct (admission_lookup facts second) as [[ty|divisor divisor_end|width extent read write|format|format extent read write|constant_width constant_literal|range_width range_lower range_upper]|] eqn:Esecond;try discriminate.
  destruct (_ && _)%bool eqn:Eranges;[|discriminate];inversion Hcheck;subst fact.
  repeat rewrite Bool.andb_true_iff in Eranges.
  destruct Eranges as [[[[[Hlo Hhi] Hbound] Hpositive] Hend] Hdivisor_bound].
  apply Z.leb_le in Hlo,Hbound,Hdivisor_bound.
  apply Z.ltb_lt in Hhi,Hpositive;apply Z.eqb_eq in Hend.
  pose proof (Henv first) as Hfirst;rewrite Efirst in Hfirst.
  pose proof (Henv second) as Hsecond;rewrite Esecond in Hsecond.
  destruct Hfirst as [first_binding [Efirst_binding [x [-> [Hx Hxrange]]]]].
  destruct Hsecond as [second_binding [Esecond_binding [y [-> [Hy Hyrange]]]]].
  assert (Ey:y=divisor) by lia;subst y.
  pose proof (Z.mod_pos_bound x divisor Hpositive) as Hremainder.
  assert (Hvalid:value_well_formed iw (Bits Index (x mod divisor))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  exists [Bits Index x;Bits Index divisor];split.
  - cbn [lookup_scalars];rewrite Efirst_binding,Esecond_binding;reflexivity.
  - exists (make_bits iw Index (x mod divisor));split;[apply index_remainder_eval;assumption|].
    unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalid).
    exists (x mod divisor);split;[reflexivity|];split;[exact Hvalid|lia].
Qed.
Definition generated_index_remainder_rule iw facts instruction : option (nat*admission_fact) := match instruction with
  | ScalarInstruction result {|scalar_instruction:=Binary RemU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [first;second]=>
    match derive_index_remainder_fact iw facts first second with Some fact=>Some (result,fact) | None=>None end
  | _=>None end.
Theorem generated_index_remainder_rule_total : forall iw cfg context fuel run base facts env memory instruction result fact next,
  check_execution_context iw context=Returned tt ->
  generated_index_remainder_rule iw facts instruction=Some (result,fact) ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  admission_bind facts result fact=Some next ->
  exists local,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
    admission_environment_models iw cfg (execution_access_context context) base next local.
Proof.
  intros iw cfg context fuel run base facts env memory instruction result fact next Hcontext Hrule Henv Hbind.
  destruct instruction as [id [opcode inputs output properties] operands| | | | | | | | | | |];
    cbn [generated_index_remainder_rule] in Hrule;try discriminate.
  destruct opcode as [literal|code| | | |];try discriminate;destruct code;try discriminate;
    destruct inputs as [|[width|] [|[other_width|] [|extra tail]]];try discriminate;
    destruct output as [width|];try discriminate;destruct properties;try discriminate;
    destruct operands as [|first [|second [|extra tail]]];try discriminate.
  destruct (derive_index_remainder_fact _ _ _ _) as [derived|] eqn:Ederived;[|discriminate].
  inversion Hrule;subst result fact.
  destruct (derived_index_remainder_total _ _ _ _ _ _ _ _ _ Ederived Henv)
    as [args [Eargs [value [Evalue Hvalue]]]].
  destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hbind Henv Hvalue) as [local [Elocal Hlocal]].
  exists local;split;[|exact Hlocal].
  unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];unfold index_remainder_operation in Evalue;rewrite Evalue;cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.
