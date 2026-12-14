(** Eight FP16 lanes read from consecutive indices of one view inside a run
    of readonly primitives. The scalar expansion is the run itself, so the
    decoded body is unchanged. Lane [k] reads [index + k]; the run defines
    each lane offset and addition itself and writes no memory. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import FloatingValue NormalizedTypes NormalizedPrimitive NormalizedPacket.
Import ListNotations.
Open Scope string_scope.

Record normalized_fp16_load_run := {
 load_run_view:nat;
 load_run_index:nat;
 load_run_body:list normalized_primitive;
 load_run_fresh_base:nat
}.
Definition load_run_expansion run := load_run_body run.

(** A load of one FP16 element from the run's view: its view type, index and result. *)
Definition load_run_lane view (operation:normalized_primitive) : option (normalized_type*nat*nat) :=
 if String.eqb (primitive_name operation) "memref.load" && Nat.eqb (primitive_region_count operation) 0 then
 match primitive_operands operation,primitive_results operation,primitive_attributes operation with
 | [(source,ty);(index,NormalizedIndex)],[(result,NormalizedFloating format)],[] =>
   if Nat.eqb source view && (fp16_packet_viewb ty && floating_format_eqb format (fp16_packet_format ty)) then Some (ty,index,result) else None
 | _,_,_ => None end else None.
Definition load_run_lanes run :=
 flat_map (fun operation=>match load_run_lane (load_run_view run) operation with Some lane=>[lane] | None=>[] end)
  (load_run_body run).
Definition load_run_view_type run :=
 match load_run_lanes run with (ty,_,_)::_=>Some ty | []=>None end.
Definition load_run_format run :=
 match load_run_view_type run with Some ty=>fp16_packet_format ty | None=>Binary16 end.
Definition load_run_results run := map (fun lane=>let '(_,_,result):=lane in result) (load_run_lanes run).

Definition load_run_defines id (operation:normalized_primitive) :=
 existsb (fun result=>Nat.eqb (fst result) id) (primitive_results operation).
Definition load_run_definition body id := find (load_run_defines id) body.
Definition load_run_constant_operationb (offset:nat) (operation:normalized_primitive) :=
 String.eqb (primitive_name operation) "arith.constant" && Nat.eqb (primitive_region_count operation) 0 &&
 match primitive_operands operation,primitive_results operation,primitive_attributes operation with
 | [],[(_,NormalizedIndex)],[(key,IntegerLiteral value NormalizedIndex)]=>String.eqb key "value" && Z.eqb value (Z.of_nat offset)
 | _,_,_=>false end.
Definition load_run_constantb body id offset :=
 match load_run_definition body id with Some operation=>load_run_constant_operationb offset operation | None=>false end.
Definition load_run_overflow_flagsb (attributes:list (string*normalized_attribute)) :=
 match attributes with
 | []=>true
 | [(key,IntegerOverflowFlags false false)]=>String.eqb key "overflowFlags"
 | _=>false end.
(** Lane [offset] reads [arith.addi index c] with [c = arith.constant offset : index]. *)
Definition load_run_addition_operationb body base offset (operation:normalized_primitive) :=
 String.eqb (primitive_name operation) "arith.addi" && Nat.eqb (primitive_region_count operation) 0 &&
 load_run_overflow_flagsb (primitive_attributes operation) &&
 match primitive_operands operation,primitive_results operation with
 | [(first,NormalizedIndex);(constant,NormalizedIndex)],[(_,NormalizedIndex)]=>
   Nat.eqb first base && load_run_constantb body constant offset
 | _,_=>false end.
Definition load_run_offsetb body base id offset :=
 match load_run_definition body id with Some operation=>load_run_addition_operationb body base offset operation | None=>false end.
(** Only scalar arithmetic and loads: the run writes no memory and has no regions. *)
Definition load_run_readonlyb (operation:normalized_primitive) :=
 Nat.eqb (primitive_region_count operation) 0 &&
 (String.prefix "arith." (primitive_name operation) || String.prefix "math." (primitive_name operation) ||
  String.eqb (primitive_name operation) "memref.load").
Definition load_run_shapeb run :=
 let body:=load_run_body run in
 forallb load_run_readonlyb body &&
 negb (existsb (load_run_defines (load_run_index run)) body) &&
 negb (existsb (load_run_defines (load_run_view run)) body) &&
 match load_run_lanes run with
 | (_,first,_)::rest=>Nat.eqb first (load_run_index run) && Nat.eqb (List.length rest) 7 &&
   forallb (fun pair=>let '((_,index,_),offset):=pair in load_run_offsetb body (load_run_index run) index offset)
    (combine rest (seq 1 7))
 | []=>false end.
Definition fresh_fp16_load_run base run : normalized_fp16_load_run :=
 {|load_run_view:=load_run_view run;load_run_index:=load_run_index run;load_run_body:=load_run_body run;
   load_run_fresh_base:=base|}.
Theorem fresh_fp16_load_run_expansion : forall base run,
 load_run_expansion (fresh_fp16_load_run base run)=load_run_expansion run.
Proof. reflexivity. Qed.
Theorem fresh_fp16_load_run_shape : forall base run,
 load_run_shapeb (fresh_fp16_load_run base run)=load_run_shapeb run.
Proof. reflexivity. Qed.
Theorem load_run_shape_lanes : forall run,
 load_run_shapeb run=true -> List.length (load_run_lanes run)=8%nat.
Proof.
 intros run Shape;unfold load_run_shapeb in Shape.
 destruct (load_run_lanes run) as [|[[ty first] result] rest];[rewrite !Bool.andb_false_r in Shape;discriminate|].
 rewrite !Bool.andb_true_iff in Shape;destruct Shape as [_ [[_ Length] _]].
 apply Nat.eqb_eq in Length;cbn;rewrite Length;reflexivity.
Qed.
