(** * Checked scalar floating-point operations for the shared runtime. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
  FloatingCompute FloatingUnary FloatingConversions FloatingResult FloatingBitcast FloatingSoftware FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive floating_operation :=
  | FloatConstant (format : floating_format) (raw : Z)
  | FloatBinary (format : floating_format) (rounding : floating_rounding)
      (operation : floating_compute_binary_operation)
  | FloatUnary (format : floating_format) (rounding : floating_rounding)
      (operation : floating_compute_unary_operation)
  | FloatFMA (format : floating_format) (rounding : floating_rounding)
  | FloatCompare (format : floating_format) (predicate : floating_predicate)
  | FloatExtend
  | FloatTruncate (rounding : floating_rounding)
  | FloatFromInteger (signed : bool) (width : integer_width)
      (format : floating_format) (rounding : floating_rounding)
  | FloatToInteger (format : floating_format) (signed : bool) (width : integer_width)
  | FloatSelect (format : floating_format)
  | FloatBitcast (to_floating:bool) (format:floating_format)
  | FloatSoftwareUnary (algorithm:floating_software_algorithm)
  | FloatSoftwareBinary (algorithm:floating_software_binary_algorithm)
  (** [FloatGuardedSoftwareUnary algorithm] with operands [condition; x]
      evaluates the declared algorithm on [x] when [condition] is true and
      returns the binding of [x] unchanged otherwise. It is the decoded form of
      a readonly conditional that runs one declared software unary lazily. *)
  | FloatGuardedSoftwareUnary (algorithm:floating_software_algorithm)
  (** Declared hardware arithmetic (#370). The result is an instruction
      function of a hardware model (spec/target/HardwareArithmetic.v) composed
      with strict IEEE multiplications. [eval_floating] has no model and
      refuses it; [eval_floating_in hw] evaluates it with the model [hw]. *)
  | FloatHardwareUnary (algorithm:floating_hardware_algorithm)
  | FloatHardwareBinary (algorithm:floating_hardware_binary_algorithm)
  | FloatConvert (source destination : floating_format) (rounding : floating_rounding)
      (saturate : bool).
Definition floating_operation_result operation : runtime_type :=
  match operation with
  | FloatConstant format _ | FloatBinary format _ _ | FloatUnary format _ _ | FloatFMA format _
  | FloatFromInteger _ _ format _ | FloatSelect format => FloatingType format
  | FloatCompare _ _ => ScalarType (Integer W1)
  | FloatExtend => FloatingType Binary32
  | FloatTruncate _ => FloatingType Binary16
  | FloatConvert _ destination _ _ => FloatingType destination
  | FloatToInteger _ _ width => ScalarType (Integer width)
  | FloatBitcast true format=>FloatingType format
  | FloatBitcast false format=>ScalarType (Integer (floating_bitcast_width format))
  | FloatSoftwareUnary _ | FloatSoftwareBinary _ | FloatGuardedSoftwareUnary _
  | FloatHardwareUnary _ | FloatHardwareBinary _=>FloatingType Binary32
  end.
Definition floating_operation_operands operation : list runtime_type :=
  match operation with
  | FloatConstant _ _ => []
  | FloatBinary format _ _ | FloatCompare format _ => [FloatingType format;FloatingType format]
  | FloatUnary format _ _ => [FloatingType format]
  | FloatFMA format _ => repeat (FloatingType format) 3
  | FloatExtend => [FloatingType Binary16]
  | FloatTruncate _ => [FloatingType Binary32]
  | FloatConvert source _ _ _ => [FloatingType source]
  | FloatFromInteger _ width _ _ => [ScalarType (Integer width)]
  | FloatToInteger format _ _ => [FloatingType format]
  | FloatSelect format => [ScalarType (Integer W1);FloatingType format;FloatingType format]
  | FloatBitcast true format=>[ScalarType (Integer (floating_bitcast_width format))]
  | FloatBitcast false format=>[FloatingType format]
  | FloatSoftwareUnary _=>[FloatingType Binary32]
  | FloatSoftwareBinary _=>[FloatingType Binary32;FloatingType Binary32]
  | FloatGuardedSoftwareUnary _=>[ScalarType (Integer W1);FloatingType Binary32]
  | FloatHardwareUnary _=>[FloatingType Binary32]
  | FloatHardwareBinary _=>[FloatingType Binary32;FloatingType Binary32]
  end.
Definition floating_operation_check operation : bool :=
  match operation with FloatConstant format raw => floating_raw_validb format raw | _ => true end.
Definition floating_operation_valid operation := floating_operation_check operation=true.
Definition floating_operation_poison operation : runtime_binding :=
  match floating_operation_result operation with
  | FloatingType format => FloatingBinding (FloatPoison format)
  | ScalarType ty => ScalarBinding (Poison ty)
  | MemrefType _ | FloatingMemrefType _ _ => ScalarBinding (Poison (Integer W1))
  end.
Definition floating_raw_outcome format (outcome : option Z) :=
  match outcome with Some raw => Returned (FloatingBinding (FloatBits format raw))
  | None => Unsupported "invalid floating operand representation" end.
Definition eval_floating_payload iw operation (args : list runtime_binding)
    : execution_outcome runtime_binding :=
  match operation,args with
  | FloatConstant format raw,[] => Returned (FloatingBinding (FloatBits format raw))
  | FloatBinary format mode code,[FloatingBinding (FloatBits _ x);FloatingBinding (FloatBits _ y)] =>
      floating_raw_outcome format (floating_compute_binary format mode code x y)
  | FloatUnary format mode code,[FloatingBinding (FloatBits _ raw)] =>
      floating_raw_outcome format (floating_compute_unary format mode code raw)
  | FloatFMA format mode,[FloatingBinding (FloatBits _ x);FloatingBinding (FloatBits _ y);FloatingBinding (FloatBits _ z)] =>
      floating_raw_outcome format (floating_compute_fma format mode x y z)
  | FloatCompare format predicate,[FloatingBinding (FloatBits _ x);FloatingBinding (FloatBits _ y)] =>
      match floating_compute_compare format predicate x y with
      | Some result => Returned (ScalarBinding (make_bits iw (Integer W1) (if result then 1 else 0)))
      | None => Unsupported "invalid comparison operand representation" end
  | FloatExtend,[FloatingBinding (FloatBits _ raw)] =>
      floating_raw_outcome Binary32 (floating_compute_format_sat Binary16 Binary32 NearestEven false raw)
  | FloatTruncate mode,[FloatingBinding (FloatBits _ raw)] =>
      floating_raw_outcome Binary16 (floating_compute_format_sat Binary32 Binary16 mode false raw)
  | FloatConvert source destination mode saturate,[FloatingBinding (FloatBits _ raw)] =>
      floating_raw_outcome destination (floating_compute_format_sat source destination mode saturate raw)
  | FloatFromInteger signed width format mode,[ScalarBinding (Bits _ raw)] =>
      Returned (FloatingBinding (FloatBits format (floating_compute_from_integer format mode
        (if signed then signed_bits iw (Integer width) raw else raw))))
  | FloatToInteger format signed width,[FloatingBinding (FloatBits _ raw)] =>
      match floating_compute_to_integer format signed width raw with
      | Some value => Returned (ScalarBinding value)
      | None => Unsupported "invalid conversion operand representation" end
  | FloatSelect _,[ScalarBinding (Bits _ condition);yes;no] =>
      Returned (if condition =? 0 then no else yes)
  | FloatSelect _,[ScalarBinding (Poison _);_;_] => Returned (floating_operation_poison operation)
  | FloatBitcast true format,[ScalarBinding (Bits _ raw)]=>Returned (floating_bitcast_from_integer format raw)
  | FloatBitcast false format,[FloatingBinding (FloatBits _ raw)]=>Returned (floating_bitcast_to_integer format raw)
  | FloatSoftwareUnary algorithm,[FloatingBinding (FloatBits _ raw)]=>
      floating_raw_outcome Binary32 (floating_software_compute algorithm raw)
  | FloatSoftwareBinary algorithm,[FloatingBinding (FloatBits _ first);FloatingBinding (FloatBits _ second)]=>
      floating_raw_outcome Binary32 (floating_software_binary_compute algorithm first second)
  | FloatGuardedSoftwareUnary algorithm,[ScalarBinding (Bits _ condition);FloatingBinding (FloatBits format raw)]=>
      if condition =? 0 then Returned (FloatingBinding (FloatBits format raw))
      else floating_raw_outcome Binary32 (floating_software_compute algorithm raw)
  | FloatGuardedSoftwareUnary _,[ScalarBinding (Poison _);_]=>Undefined "poison branch condition"
  | FloatHardwareUnary _,_ | FloatHardwareBinary _,_=>Unsupported "declared hardware arithmetic needs a hardware model"
  | _,_ => Returned (floating_operation_poison operation)
  end.
Definition eval_floating iw operation args : execution_outcome runtime_binding :=
  if floating_operation_check operation && runtime_arguments_check iw (floating_operation_operands operation) args then
    bind_execution (eval_floating_payload iw operation args) (fun value =>
      if runtime_binding_check iw (floating_operation_result operation) value then Returned value
      else Unsupported "floating result type or representation")
  else Unsupported "floating operation schema or operand binding".

(** Evaluation with the hardware model [hw] (#370): the declared hardware
    operations compute with [hw]; every other operation is [eval_floating]. *)
Definition floating_operation_hardware operation : bool :=
  match operation with FloatHardwareUnary _ | FloatHardwareBinary _=>true | _=>false end.
Definition eval_floating_hardware_payload hw operation (args : list runtime_binding)
    : execution_outcome runtime_binding :=
  match operation,args with
  | FloatHardwareUnary algorithm,[FloatingBinding (FloatBits _ raw)]=>
      floating_raw_outcome Binary32 (floating_hardware_compute hw algorithm raw)
  | FloatHardwareBinary algorithm,[FloatingBinding (FloatBits _ first);FloatingBinding (FloatBits _ second)]=>
      floating_raw_outcome Binary32 (floating_hardware_binary_compute hw algorithm first second)
  | _,_ => Returned (floating_operation_poison operation)
  end.
Definition eval_floating_hardware hw iw operation args : execution_outcome runtime_binding :=
  if floating_operation_check operation && runtime_arguments_check iw (floating_operation_operands operation) args then
    bind_execution (eval_floating_hardware_payload hw operation args) (fun value =>
      if runtime_binding_check iw (floating_operation_result operation) value then Returned value
      else Unsupported "floating result type or representation")
  else Unsupported "floating operation schema or operand binding".
Definition eval_floating_in hw iw operation args : execution_outcome runtime_binding :=
  match operation with
  | FloatHardwareUnary _ | FloatHardwareBinary _=>eval_floating_hardware hw iw operation args
  | _=>eval_floating iw operation args
  end.

Theorem eval_floating_checked_payload : forall iw operation args value,
  floating_operation_check operation=true ->
  runtime_arguments_check iw (floating_operation_operands operation) args=true ->
  eval_floating_payload iw operation args=Returned value ->
  runtime_binding_check iw (floating_operation_result operation) value=true ->
  eval_floating iw operation args=Returned value.
Proof. intros;unfold eval_floating;rewrite H,H0,H1;cbn [bind_execution];rewrite H2;reflexivity. Qed.
Theorem eval_floating_fma_bits : forall iw format mode x y z result,
  floating_raw_valid format x -> floating_raw_valid format y -> floating_raw_valid format z ->
  floating_compute_fma format mode x y z=Some result ->
  eval_floating iw (FloatFMA format mode)
    [FloatingBinding (FloatBits format x);FloatingBinding (FloatBits format y);FloatingBinding (FloatBits format z)] =
    Returned (FloatingBinding (FloatBits format result)).
Proof.
  intros iw format mode x y z result Hx Hy Hz Hr.
  pose proof (proj2 (floating_format_eqb_spec format format) eq_refl) as Hformat.
  pose proof (floating_compute_fma_valid _ _ _ _ _ _ Hr) as Hresult.
  apply floating_raw_validb_spec in Hx;apply floating_raw_validb_spec in Hy;
    apply floating_raw_validb_spec in Hz;apply floating_raw_validb_spec in Hresult.
  apply eval_floating_checked_payload.
  - reflexivity.
  - cbn [floating_operation_operands repeat runtime_arguments_check runtime_binding_check
      floating_value_format floating_value_validb];rewrite Hformat,Hx,Hy,Hz;reflexivity.
  - cbn [eval_floating_payload];unfold floating_raw_outcome;rewrite Hr;reflexivity.
  - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb];
      rewrite Hformat,Hresult;reflexivity.
Qed.

Theorem eval_floating_convert_bits : forall iw source destination mode saturate raw result,
  floating_raw_valid source raw ->
  floating_compute_format_sat source destination mode saturate raw=Some result ->
  eval_floating iw (FloatConvert source destination mode saturate)
    [FloatingBinding (FloatBits source raw)] = Returned (FloatingBinding (FloatBits destination result)).
Proof.
  intros iw source destination mode saturate raw result Hraw Hcompute.
  pose proof (proj2 (floating_format_eqb_spec source source) eq_refl) as Hsource.
  pose proof (proj2 (floating_format_eqb_spec destination destination) eq_refl) as Hdestination.
  pose proof (floating_compute_format_sat_valid _ _ _ _ _ _ Hcompute) as Hresult.
  apply floating_raw_validb_spec in Hraw;apply floating_raw_validb_spec in Hresult.
  apply eval_floating_checked_payload.
  - reflexivity.
  - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
      floating_value_format floating_value_validb];rewrite Hsource,Hraw;reflexivity.
  - cbn [eval_floating_payload floating_raw_outcome];rewrite Hcompute;reflexivity.
  - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb];
      rewrite Hdestination,Hresult;reflexivity.
Qed.

Theorem eval_floating_convert_congruent : forall iw source destination mode saturate x y,
  floating_result_equiv source x y ->
  eval_floating iw (FloatConvert source destination mode saturate) [FloatingBinding (FloatBits source x)] =
  eval_floating iw (FloatConvert source destination mode saturate) [FloatingBinding (FloatBits source y)].
Proof.
  intros iw source destination mode saturate x y Hequiv.
  destruct (floating_result_equiv_valid _ _ _ Hequiv) as [Hx Hy].
  destruct (floating_compute_format_sat_total source destination mode saturate x Hx) as [result Hcompute].
  pose proof (floating_compute_format_sat_congruent source destination mode saturate x y Hequiv) as Hequal.
  rewrite (eval_floating_convert_bits _ _ _ _ _ _ _ Hx Hcompute).
  rewrite Hequal in Hcompute.
  rewrite (eval_floating_convert_bits _ _ _ _ _ _ _ Hy Hcompute);reflexivity.
Qed.

Theorem eval_floating_return_typed : forall iw operation args value,
  eval_floating iw operation args=Returned value ->
  runtime_binding_check iw (floating_operation_result operation) value=true.
Proof.
  intros; unfold eval_floating in H.
  destruct (floating_operation_check operation && runtime_arguments_check iw _ args);[|discriminate].
  destruct (eval_floating_payload _ _ _) as [result|reason| |reason|reason];cbn in H;try discriminate.
  destruct (runtime_binding_check _ _ _) eqn:E;[|discriminate]; inversion H;subst;exact E.
Qed.
Theorem eval_floating_requires_checked_inputs : forall iw operation args value,
  eval_floating iw operation args=Returned value ->
  floating_operation_valid operation /\ runtime_arguments_valid iw (floating_operation_operands operation) args.
Proof.
  intros;unfold eval_floating in H.
  destruct (floating_operation_check operation && runtime_arguments_check iw _ args) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [Ho Ha];split;[exact Ho|apply runtime_arguments_check_spec;exact Ha].
Qed.
Theorem eval_floating_no_memref : forall iw operation args value descriptor,
  eval_floating iw operation args=Returned value -> value<>MemrefBinding descriptor.
Proof.
  intros iw operation args value descriptor H E;subst value.
  pose proof (eval_floating_return_typed _ _ _ _ H) as Htyped.
  destruct operation;try destruct to_floating;discriminate.
Qed.

Theorem eval_floating_no_floating_memref : forall iw operation args value format descriptor,
  eval_floating iw operation args=Returned value -> value<>FloatingMemrefBinding format descriptor.
Proof.
  intros iw operation args value format descriptor H E;subst value.
  pose proof (eval_floating_return_typed _ _ _ _ H) as Htyped.
  destruct operation;try destruct to_floating;discriminate.
Qed.

Theorem eval_floating_in_non_hardware : forall hw iw operation args,
  floating_operation_hardware operation=false -> eval_floating_in hw iw operation args=eval_floating iw operation args.
Proof. intros hw iw [] args Hardware;try discriminate;reflexivity. Qed.
Theorem eval_floating_hardware_refused : forall iw operation args,
  floating_operation_hardware operation=true -> forall value,eval_floating iw operation args<>Returned value.
Proof.
  intros iw [] args Hardware value;try discriminate;unfold eval_floating;
    destruct (_ && _);cbn [eval_floating_payload bind_execution];discriminate.
Qed.
Theorem eval_floating_in_hardware_checked_payload : forall hw iw operation args value,
  floating_operation_hardware operation=true -> floating_operation_check operation=true ->
  runtime_arguments_check iw (floating_operation_operands operation) args=true ->
  eval_floating_hardware_payload hw operation args=Returned value ->
  runtime_binding_check iw (floating_operation_result operation) value=true ->
  eval_floating_in hw iw operation args=Returned value.
Proof.
  intros hw iw [] args value Hardware Ho Ha Hp Hr;try discriminate;cbn [eval_floating_in];
    unfold eval_floating_hardware;rewrite Ho,Ha;cbn [andb bind_execution];rewrite Hp;cbn [bind_execution];rewrite Hr;reflexivity.
Qed.
(** Rewrite [eval_floating_in] to [eval_floating] for operations that are
    syntactically not declared hardware arithmetic. *)
Ltac floating_in_reduce :=
  repeat match goal with
  | |- context [eval_floating_in ?hw ?iw ?op]=>change (eval_floating_in hw iw op) with (eval_floating iw op)
  end.
Ltac floating_in_reduce_in H :=
  repeat match type of H with
  | context [eval_floating_in ?hw ?iw ?op]=>change (eval_floating_in hw iw op) with (eval_floating iw op) in H
  end.
(** A result of the model-free evaluator is the result for every model. *)
Theorem eval_floating_in_reference : forall hw iw operation args value,
  eval_floating iw operation args=Returned value -> eval_floating_in hw iw operation args=Returned value.
Proof.
  intros hw iw operation args value H;destruct (floating_operation_hardware operation) eqn:Hardware.
  - exfalso;exact (eval_floating_hardware_refused iw operation args Hardware value H).
  - rewrite eval_floating_in_non_hardware by exact Hardware;exact H.
Qed.
Theorem eval_floating_in_checked : forall hw iw operation args value,
  eval_floating_in hw iw operation args=Returned value ->
  floating_operation_valid operation /\ runtime_arguments_valid iw (floating_operation_operands operation) args /\
  runtime_binding_check iw (floating_operation_result operation) value=true.
Proof.
  intros hw iw operation args value H;destruct (floating_operation_hardware operation) eqn:Hardware.
  - destruct operation;try discriminate;cbn [eval_floating_in] in H;unfold eval_floating_hardware in H;
      (destruct (floating_operation_check _ && runtime_arguments_check iw _ args) eqn:E;[|discriminate]);
      apply Bool.andb_true_iff in E as [Ho Ha];
      (destruct (eval_floating_hardware_payload _ _ _) as [result|reason| |reason|reason];cbn [bind_execution] in H;try discriminate);
      (destruct (runtime_binding_check _ _ _) eqn:Typed;[|discriminate]);injection H as <-;
      (split;[exact Ho|split;[apply runtime_arguments_check_spec;exact Ha|exact Typed]]).
  - rewrite eval_floating_in_non_hardware in H by exact Hardware.
    destruct (eval_floating_requires_checked_inputs _ _ _ _ H) as [Ho Ha].
    split;[exact Ho|split;[exact Ha|exact (eval_floating_return_typed _ _ _ _ H)]].
Qed.
Theorem eval_floating_in_return_typed : forall hw iw operation args value,
  eval_floating_in hw iw operation args=Returned value ->
  runtime_binding_check iw (floating_operation_result operation) value=true.
Proof. intros;eapply eval_floating_in_checked;eassumption. Qed.
Theorem eval_floating_in_requires_checked_inputs : forall hw iw operation args value,
  eval_floating_in hw iw operation args=Returned value ->
  floating_operation_valid operation /\ runtime_arguments_valid iw (floating_operation_operands operation) args.
Proof. intros hw iw operation args value H;destruct (eval_floating_in_checked _ _ _ _ _ H) as [A [B _]];split;assumption. Qed.
Theorem eval_floating_in_no_memref : forall hw iw operation args value descriptor,
  eval_floating_in hw iw operation args=Returned value -> value<>MemrefBinding descriptor.
Proof.
  intros hw iw operation args value descriptor H E;subst value.
  pose proof (eval_floating_in_return_typed _ _ _ _ _ H) as Htyped.
  destruct operation;try destruct to_floating;discriminate.
Qed.
Theorem eval_floating_in_no_floating_memref : forall hw iw operation args value format descriptor,
  eval_floating_in hw iw operation args=Returned value -> value<>FloatingMemrefBinding format descriptor.
Proof.
  intros hw iw operation args value format descriptor H E;subst value.
  pose proof (eval_floating_in_return_typed _ _ _ _ _ H) as Htyped.
  destruct operation;try destruct to_floating;discriminate.
Qed.

(** Arithmetic result variation is separate from exact value transport. *)
Definition floating_operation_arithmetic operation : bool :=
  match operation with FloatBinary _ _ _ | FloatUnary _ _ _ | FloatFMA _ _ | FloatExtend
  | FloatTruncate _ | FloatConvert _ _ _ _ | FloatFromInteger _ _ _ _
  | FloatSoftwareUnary _ | FloatSoftwareBinary _
  | FloatHardwareUnary _ | FloatHardwareBinary _=>true
  (* Exact: a false condition transports the operand, including NaN payload
     bits, and a true condition returns the declared engine's exact result. *)
  | FloatGuardedSoftwareUnary _=>false | _ => false end.
Definition floating_binding_result reference actual : Prop :=
  match reference,actual with
  | FloatingBinding (FloatBits f x),FloatingBinding (FloatBits g y) =>
      f=g /\ floating_result_equiv f x y
  | _,_ => reference=actual
  end.
Definition floating_operation_outcome iw operation args actual : Prop :=
  exists reference, eval_floating iw operation args=Returned reference /\
    if floating_operation_arithmetic operation then floating_binding_result reference actual else reference=actual.

(** The numerical outcomes with the hardware model [hw]. *)
Definition floating_operation_outcome_in hw iw operation args actual : Prop :=
  exists reference, eval_floating_in hw iw operation args=Returned reference /\
    if floating_operation_arithmetic operation then floating_binding_result reference actual else reference=actual.

Theorem floating_binding_result_refl : forall binding,
  (forall format raw,binding=FloatingBinding (FloatBits format raw) -> floating_raw_valid format raw) ->
  floating_binding_result binding binding.
Proof.
  intros [integer|descriptor|[format raw|format]|view_format view] H;cbn;try reflexivity.
  split;[reflexivity|apply floating_result_equiv_refl;apply H;reflexivity].
Qed.
Theorem floating_binding_result_typed : forall iw ty reference actual,
  runtime_binding_check iw ty reference=true -> floating_binding_result reference actual ->
  runtime_binding_check iw ty actual=true.
Proof.
  intros iw ty [integer|descriptor|[format raw|format]|view_format view] actual Htyped Hresult;
    try (cbn in Hresult;subst;exact Htyped).
  destruct actual as [integer'|descriptor'|[format' raw'|format']|view_format' view'];
    cbn in Hresult;try discriminate.
  destruct Hresult as [E Hraw];subst format'.
  destruct ty;cbn in Htyped|-*;try discriminate.
  apply Bool.andb_true_iff in Htyped as [Hformat _].
  destruct (floating_result_equiv_valid _ _ _ Hraw) as [_ Hvalid].
  rewrite Hformat,(proj2 (floating_raw_validb_spec _ _) Hvalid);reflexivity.
Qed.
Theorem floating_binding_result_symmetric : forall reference actual,
  floating_binding_result reference actual -> floating_binding_result actual reference.
Proof.
  intros [integer|descriptor|[format raw|format]|view_format view] actual H;
    try (cbn in H;subst;cbn;reflexivity).
  destruct actual as [integer'|descriptor'|[format' raw'|format']|view_format' view'];cbn in H;try discriminate.
  destruct H as [E H];subst;cbn;split;[reflexivity|apply floating_result_equiv_sym;exact H].
Qed.
Theorem floating_binding_result_transitive : forall first middle last,
  floating_binding_result first middle -> floating_binding_result middle last ->
  floating_binding_result first last.
Proof.
  intros [integer|descriptor|[format raw|format]|view_format view] middle last Hfirst Hlast;
    try (cbn in Hfirst;subst;exact Hlast).
  destruct middle as [integer'|descriptor'|[format' raw'|format']|view_format' view'];cbn in Hfirst;try discriminate.
  destruct Hfirst as [E Hfirst];subst format'.
  destruct last as [integer''|descriptor''|[format'' raw''|format'']|view_format'' view''];cbn in Hlast;try discriminate.
  destruct Hlast as [E Hlast];subst format'';cbn;split;[reflexivity|].
  eapply floating_result_equiv_trans;eassumption.
Qed.
Theorem floating_operation_reference_outcome : forall iw operation args value,
  eval_floating iw operation args=Returned value -> floating_operation_outcome iw operation args value.
Proof.
  intros iw operation args value H;exists value;split;[exact H|].
  destruct (floating_operation_arithmetic operation);[|reflexivity].
  apply floating_binding_result_refl;intros format raw E;subst value.
  pose proof (eval_floating_return_typed _ _ _ _ H) as Hv.
  destruct (floating_operation_result operation);cbn in Hv;try discriminate.
  apply Bool.andb_true_iff in Hv as [_ Hv];apply floating_raw_validb_spec;exact Hv.
Qed.
Theorem floating_operation_outcome_typed : forall iw operation args actual,
  floating_operation_outcome iw operation args actual ->
  runtime_binding_check iw (floating_operation_result operation) actual=true.
Proof.
  intros iw operation args actual [reference [He Hr]].
  pose proof (eval_floating_return_typed _ _ _ _ He) as Htyped.
  destruct (floating_operation_arithmetic operation).
  - eapply floating_binding_result_typed;eassumption.
  - subst;exact Htyped.
Qed.
Theorem floating_operation_transport_exact : forall iw operation args reference actual,
  floating_operation_arithmetic operation=false -> eval_floating iw operation args=Returned reference ->
  floating_operation_outcome iw operation args actual -> actual=reference.
Proof.
  intros iw operation args reference actual Htransport He [value [Hv Hr]].
  rewrite Htransport in Hr;rewrite He in Hv;inversion Hv;subst;congruence.
Qed.
Theorem floating_select_exact : forall iw format condition yes no,
  runtime_arguments_check iw (floating_operation_operands (FloatSelect format))
    [ScalarBinding (Bits (Integer W1) condition);yes;no]=true ->
  runtime_binding_check iw (FloatingType format) (if condition =? 0 then no else yes)=true ->
  eval_floating iw (FloatSelect format) [ScalarBinding (Bits (Integer W1) condition);yes;no]=
    Returned (if condition =? 0 then no else yes).
Proof. intros;unfold eval_floating;rewrite H;cbn [floating_operation_check bind_execution eval_floating_payload floating_operation_result];rewrite H0;reflexivity. Qed.
Theorem floating_operation_outcome_in_reference : forall hw iw operation args actual,
  floating_operation_outcome iw operation args actual -> floating_operation_outcome_in hw iw operation args actual.
Proof. intros hw iw operation args actual [reference [H R]];exists reference;split;[apply eval_floating_in_reference;exact H|exact R]. Qed.
Theorem floating_operation_outcome_in_non_hardware : forall hw iw operation args actual,
  floating_operation_hardware operation=false ->
  floating_operation_outcome_in hw iw operation args actual <-> floating_operation_outcome iw operation args actual.
Proof.
  intros hw iw operation args actual Hardware;unfold floating_operation_outcome_in,floating_operation_outcome.
  rewrite eval_floating_in_non_hardware by exact Hardware;reflexivity.
Qed.
Theorem floating_operation_in_reference_outcome : forall hw iw operation args value,
  eval_floating_in hw iw operation args=Returned value -> floating_operation_outcome_in hw iw operation args value.
Proof.
  intros hw iw operation args value H;exists value;split;[exact H|].
  destruct (floating_operation_arithmetic operation);[|reflexivity].
  apply floating_binding_result_refl;intros format raw E;subst value.
  pose proof (eval_floating_in_return_typed _ _ _ _ _ H) as Hv.
  destruct (floating_operation_result operation);cbn in Hv;try discriminate.
  apply Bool.andb_true_iff in Hv as [_ Hv];apply floating_raw_validb_spec;exact Hv.
Qed.
Theorem floating_operation_outcome_in_typed : forall hw iw operation args actual,
  floating_operation_outcome_in hw iw operation args actual ->
  runtime_binding_check iw (floating_operation_result operation) actual=true.
Proof.
  intros hw iw operation args actual [reference [He Hr]].
  pose proof (eval_floating_in_return_typed _ _ _ _ _ He) as Htyped.
  destruct (floating_operation_arithmetic operation).
  - eapply floating_binding_result_typed;eassumption.
  - subst;exact Htyped.
Qed.
Theorem floating_operation_in_transport_exact : forall hw iw operation args reference actual,
  floating_operation_arithmetic operation=false -> eval_floating_in hw iw operation args=Returned reference ->
  floating_operation_outcome_in hw iw operation args actual -> actual=reference.
Proof.
  intros hw iw operation args reference actual Htransport He [value [Hv Hr]].
  rewrite Htransport in Hr;rewrite He in Hv;inversion Hv;subst;congruence.
Qed.
