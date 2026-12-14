(** Two raw unsigned nibbles converted directly to FP32.
    The scalar expansion retains the original two signed i32 conversions.
    Source-position checks establish that their operands lie in [0,15]. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding StaticTypes NormalizedTypes NormalizedPrimitive.
Import ListNotations.
Open Scope string_scope.
Record normalized_int4_raw_pair := {
 raw_int4_low_source : nat; raw_int4_high_source : nat;
 raw_int4_low_result : nat; raw_int4_high_result : nat;
 raw_int4_word : nat; raw_int4_shift : nat; raw_int4_fresh_base : nat
}.
Definition raw_int4_cast source result : normalized_primitive := {|
 primitive_name := "arith.sitofp";
 primitive_operands := [(source,NormalizedInteger 32 Signless)];
 primitive_results := [(result,NormalizedFloating Binary32)];
 primitive_attributes := []; primitive_region_count := 0; primitive_static_site := 0%N |}.
Definition raw_int4_expansion pair :=
 [raw_int4_cast (raw_int4_low_source pair) (raw_int4_low_result pair);
  raw_int4_cast (raw_int4_high_source pair) (raw_int4_high_result pair)].
Definition raw_int4_shapeb pair :=
 negb (Nat.eqb (raw_int4_low_result pair) (raw_int4_high_source pair)) &&
 negb (Nat.eqb (raw_int4_low_result pair) (raw_int4_high_result pair)).
Definition raw_int4_native_inputs pair := [raw_int4_word pair;raw_int4_shift pair].
Definition raw_int4_inputs_typedb (env:type_environment) pair :=
 forallb (fun id => match env id with
 | Some (ScalarType (Integer W32)) => true | _ => false end) (raw_int4_native_inputs pair).
Definition fresh_raw_int4_pair base pair : normalized_int4_raw_pair := {|
 raw_int4_low_source:=raw_int4_low_source pair;raw_int4_high_source:=raw_int4_high_source pair;
 raw_int4_low_result:=raw_int4_low_result pair;raw_int4_high_result:=raw_int4_high_result pair;
 raw_int4_word:=raw_int4_word pair;raw_int4_shift:=raw_int4_shift pair;raw_int4_fresh_base:=base |}.
Theorem fresh_raw_int4_expansion : forall base pair,
 raw_int4_expansion (fresh_raw_int4_pair base pair) = raw_int4_expansion pair.
Proof. reflexivity. Qed.
Theorem fresh_raw_int4_shape : forall base pair,
 raw_int4_shapeb (fresh_raw_int4_pair base pair) = raw_int4_shapeb pair.
Proof. reflexivity. Qed.
