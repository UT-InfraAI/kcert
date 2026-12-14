(** * Exact single steps for index arithmetic, comparisons, conjunctions, launch
    identities and FP32 operations. Values stay inside the representable range,
    so no wrapping occurs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
Import ListNotations.
Open Scope Z_scope.

Definition index_constant value := {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition index_binary opcode := {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition index_below := {|scalar_instruction:=Compare ULt;scalar_operands:=[Index;Index];scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition flag_both := {|scalar_instruction:=Binary And;scalar_operands:=[Integer W1;Integer W1];scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition index_select := {|scalar_instruction:=Select;scalar_operands:=[Integer W1;Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition flag_value (condition:bool) := if condition then 1 else 0.

Section Steps.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation modulus:=(scalar_modulus Index64 Index).

Lemma segment_scalar : forall expected types result operation operands rest env memory arguments value local,
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 operation arguments=Returned value ->
  bind_fresh env result (ScalarBinding value)=Returned local ->
  segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction result operation operands) rest) env memory
    [None] rest local memory.
Proof.
  intros expected types result operation operands rest env memory arguments value local Lookup Eval Bind.
  apply segment_primitive;[reflexivity|exact checked| |intros;reflexivity].
  unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution];rewrite Lookup;cbn [bind_execution];rewrite Eval;
    cbn [bind_execution];rewrite Bind;reflexivity.
Qed.

Lemma modulus_value : modulus=2^64. Proof. reflexivity. Qed.

Lemma eval_index_constant : forall value,0<=value<modulus ->
  eval_scalar Index64 (index_constant value) []=Returned (Bits Index value).
Proof.
  intros value Range;unfold eval_scalar,validate_scalar_operation,literal_check,index_constant;cbn [scalar_instruction scalar_operands scalar_result scalar_properties].
  replace (value_wfb Index64 (Bits Index value)) with true by (symmetry;unfold value_wfb;apply Bool.andb_true_iff;
    split;[apply Z.leb_le|apply Z.ltb_lt];lia).
  cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by lia;reflexivity.
Qed.

Lemma value_wfb_index : forall value,0<=value<modulus -> value_wfb Index64 (Bits Index value)=true.
Proof. intros value Range;unfold value_wfb;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia. Qed.
Lemma value_wfb_flag : forall condition,value_wfb Index64 (Bits (Integer W1) (flag_value condition))=true.
Proof. intros [|];reflexivity. Qed.

Lemma eval_index_add : forall left right,0<=left -> 0<=right -> left+right<modulus ->
  eval_scalar Index64 (index_binary Add) [Bits Index left;Bits Index right]=Returned (Bits Index (left+right)).
Proof.
  intros left right Left Right Sum;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma eval_index_multiply : forall left right,0<=left<modulus -> 0<=right<modulus -> left*right<modulus ->
  eval_scalar Index64 (index_binary Mul) [Bits Index left;Bits Index right]=Returned (Bits Index (left*right)).
Proof.
  intros left right Left Right Product;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by nia;reflexivity.
Qed.
Lemma eval_index_below : forall left right,0<=left<modulus -> 0<=right<modulus ->
  eval_scalar Index64 index_below [Bits Index left;Bits Index right]=Returned (Bits (Integer W1) (flag_value (left<?right))).
Proof.
  intros left right Left Right;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_below
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left),(value_wfb_index right) by lia.
  cbn;destruct (left<?right);reflexivity.
Qed.
Lemma eval_flag_both : forall first second,
  eval_scalar Index64 flag_both [Bits (Integer W1) (flag_value first);Bits (Integer W1) (flag_value second)]=
    Returned (Bits (Integer W1) (flag_value (first&&second))).
Proof. intros [|] [|];reflexivity. Qed.
Lemma eval_index_select : forall (condition:bool) yes no,0<=yes<modulus -> 0<=no<modulus ->
  eval_scalar Index64 index_select [Bits (Integer W1) (flag_value condition);Bits Index yes;Bits Index no]=
    Returned (Bits Index (if condition then yes else no)).
Proof.
  intros condition yes no Yes No;unfold eval_scalar;cbn [validate_scalar_operation scalar_arguments_check index_select
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index yes),(value_wfb_index no),value_wfb_flag by lia.
  destruct condition;cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by lia;reflexivity.
Qed.
End Steps.

Lemma lookup_scalars_two : forall env first second left right,
  env first=Some (ScalarBinding left) -> env second=Some (ScalarBinding right) ->
  lookup_scalars env [first;second]=Returned [left;right].
Proof. intros env first second left right First Second;cbn;rewrite First,Second;reflexivity. Qed.

(** A conditional on a flag selects its branch from the Boolean. *)
Lemma flag_branch_check : forall condition,
  scalar_arguments_check Index64 [Integer W1] [Bits (Integer W1) (flag_value condition)]=true.
Proof. intros [|];reflexivity. Qed.
Lemma flag_branch_select : forall (condition:bool) (yes no:structured_region),
  (if flag_value condition=?0 then no else yes)=if condition then yes else no.
Proof. intros [|] yes no;reflexivity. Qed.
