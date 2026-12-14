(** * Exact scalar steps used by checked software arithmetic expansions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingBits FloatingCompute FloatingOps FloatingBitcast FloatingSoftware FloatingExpExpansionTrace.
Import ListNotations.
Open Scope string_scope.
Theorem eval_floating_binary_bits : forall iw format mode code first second result,
 floating_raw_valid format first -> floating_raw_valid format second ->
 floating_compute_binary format mode code first second=Some result ->
 eval_floating iw (FloatBinary format mode code)
  [FloatingBinding (FloatBits format first);FloatingBinding (FloatBits format second)]=
  Returned (FloatingBinding (FloatBits format result)).
Proof.
 intros iw format mode code first second result First Second Computed.
 pose proof (proj2 (floating_format_eqb_spec format format) eq_refl) as Format.
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Computed) as Valid.
 apply floating_raw_validb_spec in First,Second,Valid.
 apply eval_floating_checked_payload;[reflexivity| | |].
 - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format floating_value_validb].
   rewrite Format,First,Second;reflexivity.
 - cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
 - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb].
   rewrite Format,Valid;reflexivity.
Qed.
Theorem eval_floating_constant_bits : forall iw format raw,
 floating_raw_valid format raw -> eval_floating iw (FloatConstant format raw) []=
 Returned (FloatingBinding (FloatBits format raw)).
Proof.
 intros iw format raw Valid;apply floating_raw_validb_spec in Valid.
 apply eval_floating_checked_payload;try reflexivity.
 - exact Valid.
 - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb].
   rewrite (proj2 (floating_format_eqb_spec format format) eq_refl),Valid;reflexivity.
Qed.
Theorem eval_floating_to_word_bits : forall iw format raw,
 floating_raw_valid format raw -> eval_floating iw (FloatBitcast false format)
 [FloatingBinding (FloatBits format raw)]=Returned (floating_bitcast_to_integer format raw).
Proof.
 intros iw format raw Valid;pose proof Valid as ValidProp;apply floating_raw_validb_spec in Valid.
 apply eval_floating_checked_payload;try reflexivity.
 - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format floating_value_validb].
   rewrite (proj2 (floating_format_eqb_spec format format) eq_refl),Valid;reflexivity.
 - apply floating_bitcast_to_integer_checked;assumption.
Qed.
Theorem eval_floating_from_word_bits : forall iw format raw,
 floating_raw_valid format raw -> eval_floating iw (FloatBitcast true format)
 [floating_bitcast_to_integer format raw]=Returned (FloatingBinding (FloatBits format raw)).
Proof.
 intros iw format raw Valid.
 apply eval_floating_checked_payload;try reflexivity.
 - cbn [floating_operation_operands runtime_arguments_check].
   rewrite (floating_bitcast_to_integer_checked iw format raw Valid);reflexivity.
 - apply floating_bitcast_from_integer_checked.
   change (0<=raw<scalar_modulus iw (Integer (floating_bitcast_width format)))%Z.
   rewrite floating_bitcast_capacity;assumption.
Qed.
Definition software_word_constant raw : scalar_operation := {|
 scalar_instruction:=Constant raw;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition software_word_binary code : scalar_operation := {|
 scalar_instruction:=Binary code;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition software_word_compare predicate : scalar_operation := {|
 scalar_instruction:=Compare predicate;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W1;scalar_properties:=[]|}.
Theorem eval_software_word_constant : forall iw raw,
 floating_raw_valid Binary32 raw ->
 eval_scalar iw (software_word_constant raw) []=Returned (make_bits iw (Integer W32) raw).
Proof.
 intros iw raw Valid.
 assert (RawB:value_wfb iw (Bits (Integer W32) raw)=true).
 { apply value_wfb_spec;change (0<=raw<scalar_modulus iw (Integer W32))%Z.
   change W32 with (floating_bitcast_width Binary32);rewrite floating_bitcast_capacity;assumption. }
 unfold eval_scalar,software_word_constant.
 cbn [validate_scalar_operation scalar_shape_check properties_check literal_check scalar_instruction
  scalar_operands scalar_result scalar_properties scalar_arguments_check].
 change ((if value_wfb iw (Bits (Integer W32) raw) then Returned (make_bits iw (Integer W32) raw)
   else Unsupported "scalar operation schema")=Returned (make_bits iw (Integer W32) raw)).
 rewrite RawB;reflexivity.
Qed.
Theorem eval_software_word_compare : forall iw predicate first second,
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 eval_scalar iw (software_word_compare predicate) [Bits (Integer W32) first;Bits (Integer W32) second]=
 Returned (make_bits iw (Integer W1) (if compare_bits iw (Integer W32) predicate first second then 1 else 0)).
Proof.
 intros iw predicate first second First Second.
 assert (FirstB:value_wfb iw (Bits (Integer W32) first)=true).
 { apply value_wfb_spec;change (0<=first<scalar_modulus iw (Integer W32))%Z.
   change W32 with (floating_bitcast_width Binary32);rewrite floating_bitcast_capacity;assumption. }
 assert (SecondB:value_wfb iw (Bits (Integer W32) second)=true).
 { apply value_wfb_spec;change (0<=second<scalar_modulus iw (Integer W32))%Z.
   change W32 with (floating_bitcast_width Binary32);rewrite floating_bitcast_capacity;assumption. }
 unfold eval_scalar;change ((if value_wfb iw (Bits (Integer W32) first) &&
    (value_wfb iw (Bits (Integer W32) second) && true) then
    Returned (make_bits iw (Integer W1) (if compare_bits iw (Integer W32) predicate first second then 1 else 0))
    else Unsupported "scalar operand binding")=
    Returned (make_bits iw (Integer W1) (if compare_bits iw (Integer W32) predicate first second then 1 else 0))).
 rewrite FirstB,SecondB;reflexivity.
Qed.
Theorem eval_software_clear_sign : forall iw raw,
 floating_raw_valid Binary32 raw ->
 eval_scalar iw (software_word_binary And) [Bits (Integer W32) raw;Bits (Integer W32) 2147483647]=
 Returned (Bits (Integer W32) (raw mod 2147483648)).
Proof.
 intros iw raw Valid.
 assert (RawB:value_wfb iw (Bits (Integer W32) raw)=true).
 { apply value_wfb_spec;change (0<=raw<scalar_modulus iw (Integer W32))%Z.
   change W32 with (floating_bitcast_width Binary32);rewrite floating_bitcast_capacity;assumption. }
 unfold eval_scalar;change ((if value_wfb iw (Bits (Integer W32) raw) && true then
   Returned (make_bits iw (Integer W32) (Z.land raw 2147483647))
   else Unsupported "scalar operand binding")=Returned (Bits (Integer W32) (raw mod 2147483648))).
 rewrite RawB;cbn [software_word_binary eval_scalar_payload eval_binary_payload payload_of scalar_instruction scalar_result
   bind_execution pack_scalar].
 unfold make_bits,normalize_bits;rewrite fp32_exp_sign_mask.
 replace (scalar_modulus iw (Integer W32)) with 4294967296%Z by reflexivity.
 rewrite (Z.mod_small (raw mod 2147483648) 4294967296)
   by (pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia));lia).
 reflexivity.
Qed.
Theorem eval_software_select : forall iw format (condition:bool) yes no,
 floating_raw_valid format yes -> floating_raw_valid format no ->
 eval_floating iw (FloatSelect format)
 [ScalarBinding (make_bits iw (Integer W1) (if condition then 1 else 0));
  FloatingBinding (FloatBits format yes);FloatingBinding (FloatBits format no)]=
 Returned (FloatingBinding (FloatBits format (if condition then yes else no))).
Proof.
 intros iw format condition yes no Yes No;destruct condition.
 all:replace (make_bits iw (Integer W1) 1) with (Bits (Integer W1) 1) by (destruct iw;reflexivity).
 all:replace (make_bits iw (Integer W1) 0) with (Bits (Integer W1) 0) by (destruct iw;reflexivity).
 all:pose proof (proj2 (floating_format_eqb_spec format format) eq_refl) as Format.
 all:apply floating_raw_validb_spec in Yes,No.
 all:unfold eval_floating;cbn [floating_operation_check floating_operation_operands runtime_arguments_check
  runtime_binding_check floating_value_format floating_value_validb make_bits normalize_bits scalar_modulus scalar_bits
  integer_bits scalar_type_eqb integer_width_eqb value_type value_wfb].
 all:rewrite Format,Yes,No;cbn [eval_floating_payload floating_raw_outcome bind_execution floating_operation_result
  runtime_binding_check floating_value_format floating_value_validb].
 all:replace (scalar_modulus iw (Integer W1)) with 2%Z by reflexivity.
 all:cbn [Z.eqb Z.leb Z.ltb andb floating_value_format floating_value_validb];rewrite ?Format,?Yes,?No;reflexivity.
Qed.
Theorem eval_floating_software_bits : forall iw algorithm raw result,
 floating_raw_valid Binary32 raw -> floating_software_compute algorithm raw=Some result ->
 eval_floating iw (FloatSoftwareUnary algorithm) [FloatingBinding (FloatBits Binary32 raw)]=
 Returned (FloatingBinding (FloatBits Binary32 result)).
Proof.
 intros iw algorithm raw result Valid Computed.
 pose proof (floating_software_valid algorithm raw result Computed) as ResultValid.
 apply floating_raw_validb_spec in Valid,ResultValid.
 apply eval_floating_checked_payload;[reflexivity| | |].
 - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
   rewrite Valid;reflexivity.
 - cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Computed;reflexivity.
 - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
   rewrite ResultValid;reflexivity.
Qed.
