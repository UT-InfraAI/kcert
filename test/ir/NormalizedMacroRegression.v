(** Packed arithmetic keeps typed scalar decoding and target refusal. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedVector NormalizedPackedHalf NormalizedMacro.
From Kcert.Emit Require Import NormalizedPrinter TargetMacroPrinter.
Import ListNotations.
Open Scope nat_scope.
Definition half2_example:normalized_half_pair:={|
 half_pair_kind:=NormalizedHalfPairMultiply;
 half_pair_first_low:=0;half_pair_first_high:=2;
 half_pair_second_low:=1;half_pair_second_high:=3;
 half_pair_result_low:=4;half_pair_result_high:=5;half_pair_fresh_base:=6|}.
Definition half2_example_env:type_environment:=fun id=>
 if Nat.ltb id 4 then Some(FloatingType Binary16)else None.
Example half2_typed_expansion:decode_normalized_macro Index64 half2_example_env(NormalizedHalfPairMacro half2_example)=
 decode_normalized_primitive_sequence Index64 half2_example_env(half_pair_expansion half2_example).
Proof. reflexivity. Qed.
Example half2_typed_results:match decode_normalized_macro Index64 half2_example_env(NormalizedHalfPairMacro half2_example)with
 |Some([FloatingInstruction 4 _ [0;1];FloatingInstruction 5 _ [2;3]],_)=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example half2_missing_operand:decode_normalized_macro Index64(fun _=>None)(NormalizedHalfPairMacro half2_example)=None.
Proof. vm_compute;reflexivity. Qed.
Definition half2_dependent:normalized_half_pair:={|
 half_pair_kind:=NormalizedHalfPairMultiply;
 half_pair_first_low:=0;half_pair_first_high:=4;
 half_pair_second_low:=1;half_pair_second_high:=3;
 half_pair_result_low:=4;half_pair_result_high:=5;half_pair_fresh_base:=6|}.
Example half2_dependent_refused:decode_normalized_macro Index64 half2_example_env(NormalizedHalfPairMacro half2_dependent)=None.
Proof. vm_compute;reflexivity. Qed.
Definition half2_duplicate:normalized_half_pair:={|
 half_pair_kind:=NormalizedHalfPairMultiply;
 half_pair_first_low:=0;half_pair_first_high:=2;
 half_pair_second_low:=1;half_pair_second_high:=3;
 half_pair_result_low:=4;half_pair_result_high:=4;half_pair_fresh_base:=6|}.
Example half2_duplicate_refused:decode_normalized_macro Index64 half2_example_env(NormalizedHalfPairMacro half2_duplicate)=None.
Proof. vm_compute;reflexivity. Qed.
Example half2_disabled_refused:normalized_print_macro false(NormalizedHalfPairMacro half2_example)=None.
Proof. reflexivity. Qed.
Example half2_integer_target_refused:selected_macro_arithmetic None=false.
Proof. reflexivity. Qed.
Example half2_enabled_emits:match normalized_print_macro true(NormalizedHalfPairMacro half2_example)with
 |Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.

Definition bfloat2_example : normalized_half_pair := {|
  half_pair_kind:=NormalizedBFloatPairMultiply;
  half_pair_first_low:=0;half_pair_first_high:=2;half_pair_second_low:=1;half_pair_second_high:=3;
  half_pair_result_low:=4;half_pair_result_high:=5;half_pair_fresh_base:=6|}.
Definition bfloat2_example_env : type_environment := fun id=>
  if Nat.ltb id 4 then Some (FloatingType BFloat16) else None.
Example bfloat2_requires_bfloat_arguments :
  decode_normalized_macro Index64 half2_example_env (NormalizedHalfPairMacro bfloat2_example)=None.
Proof. vm_compute; reflexivity. Qed.
Example bfloat2_decodes_and_prints :
  match decode_normalized_macro Index64 bfloat2_example_env (NormalizedHalfPairMacro bfloat2_example),
    normalized_print_macro true (NormalizedHalfPairMacro bfloat2_example) with
  | Some ([FloatingInstruction 4 _ [0;1];FloatingInstruction 5 _ [2;3]],_),Some _=>true
  | _,_=>false end=true.
Proof. vm_compute; reflexivity. Qed.
