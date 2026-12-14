(** Shape checks for FP16 load runs on finite fixtures. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import FloatingValue NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedFp16LoadRun.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Forms.fp16_vector_load Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.

Definition fixture_view_type := NormalizedFloatingMemref Binary16 GlobalSpace [Some 32%Z] NormalizedIdentity.
Definition fixture_load result index : normalized_primitive :=
 {|primitive_name:="memref.load";primitive_operands:=[(100,fixture_view_type);(index,NormalizedIndex)];
   primitive_results:=[(result,NormalizedFloating Binary16)];primitive_attributes:=[];
   primitive_region_count:=0;primitive_static_site:=N.of_nat result|}.
Definition fixture_constant result (value:Z) : normalized_primitive :=
 {|primitive_name:="arith.constant";primitive_operands:=[];primitive_results:=[(result,NormalizedIndex)];
   primitive_attributes:=[("value",IntegerLiteral value NormalizedIndex)];
   primitive_region_count:=0;primitive_static_site:=N.of_nat result|}.
Definition fixture_add result first second : normalized_primitive :=
 {|primitive_name:="arith.addi";primitive_operands:=[(first,NormalizedIndex);(second,NormalizedIndex)];
   primitive_results:=[(result,NormalizedIndex)];primitive_attributes:=[("overflowFlags",IntegerOverflowFlags false false)];
   primitive_region_count:=0;primitive_static_site:=N.of_nat result|}.
Definition fixture_store value index : normalized_primitive :=
 {|primitive_name:="memref.store";primitive_operands:=[(value,NormalizedFloating Binary16);(100,fixture_view_type);(index,NormalizedIndex)];
   primitive_results:=[];primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0%N|}.
(** Lane [k] reads [50 + offset k]; the constant and addition precede its load. *)
Definition fixture_lane (offset:nat->Z) lane :=
 [fixture_constant (10+lane) (offset lane);fixture_add (20+lane) 50 (10+lane);fixture_load (30+lane) (20+lane)].
Definition fixture_body offset := fixture_load 30 50::flat_map (fixture_lane offset) (seq 1 7).
Definition fixture_run body := {|load_run_view:=100;load_run_index:=50;load_run_body:=body;load_run_fresh_base:=200|}.
Definition consecutive (lane:nat) := Z.of_nat lane.

Example consecutive_lanes_form_a_run : load_run_shapeb (fixture_run (fixture_body consecutive))=true.
Proof. vm_compute;reflexivity. Qed.
Example a_skipped_lane_is_refused :
 load_run_shapeb (fixture_run (fixture_body (fun lane=>if Nat.eqb lane 7 then 8%Z else Z.of_nat lane)))=false.
Proof. vm_compute;reflexivity. Qed.
Example a_store_inside_the_run_is_refused :
 load_run_shapeb (fixture_run (fixture_body consecutive++[fixture_store 30 50]))=false.
Proof. vm_compute;reflexivity. Qed.
Example an_index_defined_inside_the_run_is_refused :
 load_run_shapeb (fixture_run (fixture_constant 50 0::fixture_body consecutive))=false.
Proof. vm_compute;reflexivity. Qed.
Example seven_lanes_are_refused :
 load_run_shapeb (fixture_run (fixture_load 30 50::flat_map (fixture_lane consecutive) (seq 1 6)))=false.
Proof. vm_compute;reflexivity. Qed.

(** Discovery collects exactly the run and keeps the following instruction. *)
Definition fixture_tail := NormalizedEnd {|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];
 primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition fixture_normalized body := fold_right (fun operation rest=>NormalizedDo (NormalizedPrimitiveInstruction operation) rest)
 fixture_tail body.
Example discovery_collects_the_run :
 match propose_load_run 200 (fixture_normalized (fixture_body consecutive)) with
 | Some (run,rest)=>andb (Nat.eqb (List.length (load_run_body run)) 22) (match rest with NormalizedEnd _=>true | _=>false end)
 | None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
