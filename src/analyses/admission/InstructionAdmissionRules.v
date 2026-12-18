(** * Shared context-independent instruction rule registry.
    Serial, contextual, and legacy mapped admission use the same proved leaf
    rules. Scoped generated-index rules precede this registry. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.IndexBranchRange admission.ScalarShiftAdmission admission.ConstantDivRemAdmission admission.IntegerToFloatAdmission admission.FloatingFormatAdmission admission.IntegerRangeAdmission affine.UnsignedIntegerRanges.
Import ListNotations.

Record admission_rule := {
  admission_rule_name:string;
  admission_rule_version:nat;
  admission_rule_capability:string;
  admission_rule_check:index_width->admission_facts->structured_instruction->option admission_facts;
  admission_rule_sound:forall iw cfg context fuel run facts instruction next base env memory,
    check_execution_context iw context=Returned tt ->
    admission_rule_check iw facts instruction=Some next ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory ->
    exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
      admission_environment_models iw cfg (execution_access_context context) base next local /\
      memory_initialized_extension base final;
}.
Definition primitive_admission_rule : admission_rule :=
  {|admission_rule_name:="instruction.total";admission_rule_version:=1;
    admission_rule_capability:="Typed scalar and FP16/FP32 operations including strict FP32 sqrt; initialized rank-one memory access";
    admission_rule_check:=check_admission_instruction;admission_rule_sound:=admission_instruction_total|}.
Definition canonical_index_instruction instruction := match instruction with
  | ScalarInstruction result
      {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;
        scalar_properties:=[OverflowFlags false false]|} operands=>
    ScalarInstruction result {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];
      scalar_result:=Index;scalar_properties:=[]|} operands
  | ScalarInstruction result
      {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];scalar_result:=Index;
        scalar_properties:=[OverflowFlags false false]|} operands=>
    ScalarInstruction result {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];
      scalar_result:=Index;scalar_properties:=[]|} operands
  | _=>instruction end.
Theorem canonical_index_instruction_execution : forall instruction iw cfg context fuel run env memory,
  eval_instruction_in_context iw cfg context fuel run (canonical_index_instruction instruction) env memory=
    eval_instruction_in_context iw cfg context fuel run instruction env memory.
Proof.
  intros [result [opcode inputs output properties] operands| | | | | | | | | | |] iw cfg context fuel run env memory;
    try reflexivity.
  destruct opcode as [literal|code| | | |];try reflexivity.
  destruct code;try reflexivity.
  all:destruct inputs as [|[width|] [|[other_width|] [|extra tail]]];try reflexivity;
    destruct output as [width|];try reflexivity;
    destruct properties as [|property [|extra tail]];try reflexivity;
    destruct property as [nsw nuw| |name];try reflexivity;destruct nsw,nuw;reflexivity.
Qed.
Definition constant_shift_admission_rule : admission_rule :=
  {|admission_rule_name:="integer.constant-shift";admission_rule_version:=1;
    admission_rule_capability:="Integer shifts with a source-derived constant amount below the bit width";
    admission_rule_check:=check_constant_shift_instruction;admission_rule_sound:=constant_shift_instruction_total|}.
Definition constant_divrem_admission_rule : admission_rule :=
  {|admission_rule_name:="integer.constant-divrem";admission_rule_version:=1;
    admission_rule_capability:="Signed and unsigned integer division and remainder with a checked nonzero non-overflow constant divisor";
    admission_rule_check:=check_constant_divrem_instruction;admission_rule_sound:=constant_divrem_instruction_total|}.
Definition integer_to_float_admission_rule : admission_rule :=
  {|admission_rule_name:="integer.to-float";admission_rule_version:=1;
    admission_rule_capability:="Signed and unsigned integer-to-floating conversion from defined typed operands";
    admission_rule_check:=check_integer_to_float_instruction;admission_rule_sound:=integer_to_float_instruction_total|}.
Definition floating_format_admission_rule : admission_rule :=
   {|admission_rule_name:="floating.format-conversion";admission_rule_version:=1;
     admission_rule_capability:="FP16/FP32 extension and truncation from defined typed operands";
     admission_rule_check:=check_floating_format_instruction;admission_rule_sound:=floating_format_instruction_total|}.
Definition integer_range_admission_rule : admission_rule :=
  {|admission_rule_name:="integer.index-cast-range";admission_rule_version:=1;
    admission_rule_capability:="Nonnegative integer ranges retained through unsigned nonwrapping index casts";
    admission_rule_check:=check_integer_range_instruction;admission_rule_sound:=integer_range_instruction_total|}.
Definition bounded_shift_admission_rule : admission_rule :=
  {|admission_rule_name:="integer.bounded-shift";admission_rule_version:=1;
    admission_rule_capability:="Integer shifts with a source-derived amount range below the bit width";
    admission_rule_check:=check_bounded_shift_instruction;admission_rule_sound:=bounded_shift_instruction_total|}.
Definition unsigned_integer_binary_admission_rule : admission_rule :=
  {|admission_rule_name:="integer.bounded-unsigned";admission_rule_version:=1;
    admission_rule_capability:="Nonwrapping unsigned add/multiply and positive-constant quotient/remainder with exact source-derived ranges";
    admission_rule_check:=check_canonical_unsigned_integer_binary;admission_rule_sound:=canonical_unsigned_integer_binary_instruction_total|}.
Definition unsigned_index_widen_admission_rule : admission_rule :=
  {|admission_rule_name:="index.unsigned-widen-range";admission_rule_version:=1;
    admission_rule_capability:="Unsigned integer-to-index widening with retained portable nonnegative bounds";
    admission_rule_check:=check_unsigned_index_widen;admission_rule_sound:=unsigned_index_widen_instruction_total|}.
Definition index_branch_admission_rule : admission_rule :=
  {|admission_rule_name:="index.subtract-select-range";admission_rule_version:=1;
    admission_rule_capability:="Nonwrapping index subtraction and interval bounds for a selected index";
    admission_rule_check:=check_index_branch_instruction;admission_rule_sound:=index_branch_instruction_total|}.
Definition common_instruction_rules :=
  [index_branch_admission_rule;constant_shift_admission_rule;constant_divrem_admission_rule;bounded_shift_admission_rule;integer_range_admission_rule;
   unsigned_integer_binary_admission_rule;unsigned_index_widen_admission_rule;
   integer_to_float_admission_rule;floating_format_admission_rule;primitive_admission_rule].
Fixpoint check_instruction_rules (rules:list admission_rule) iw facts instruction : option admission_facts :=
  match rules with
  | []=>None
  | rule::rest=>match admission_rule_check rule iw facts instruction with
      | Some next=>Some next | None=>check_instruction_rules rest iw facts instruction end
  end.
Theorem checked_instruction_rules_total : forall rules iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt -> check_instruction_rules rules iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  induction rules as [|rule rest IH];intros iw cfg context fuel run facts instruction next base env memory Hcontext E Henv Hmemory;
    cbn [check_instruction_rules] in E;[discriminate|].
  destruct (admission_rule_check rule iw facts instruction) as [middle|] eqn:Erule.
  - inversion E;subst middle;eapply admission_rule_sound;eassumption.
  - eapply IH;eassumption.
Qed.
