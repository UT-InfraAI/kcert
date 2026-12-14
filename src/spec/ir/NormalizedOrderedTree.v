(** Actual-decoder recipes for an ordered FP32 tree. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingCompute FloatingOps StructuredIR
 NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import OrderedSubgroup.
Import ListNotations.
Record ordered_float_node := {
 ordered_node_result:nat;ordered_node_left:nat;ordered_node_right:nat
}.
Definition ordered_node_instruction node:=FloatingInstruction (ordered_node_result node)
 (FloatBinary Binary32 NearestEven ComputeAdd) [ordered_node_left node;ordered_node_right node].
Definition ordered_node_of_instruction instruction := match instruction with
 |FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [first;second]=>
 Some {|ordered_node_result:=result;ordered_node_left:=first;ordered_node_right:=second|}
 |_=>None end.
Definition ordered_primitive_instruction operation :=
 if Nat.eqb (primitive_region_count operation) 0 then
 match lookup_named (primitive_name operation) primitive_codes,
 decode_annotations Index64 (primitive_operands operation),decode_annotations Index64 (primitive_results operation) with
 |Some code,Some inputs,Some outputs=>construct_code Index64 code (primitive_attributes operation)
  (primitive_static_site operation) (map fst(primitive_operands operation)) inputs
  (map fst(primitive_results operation)) outputs
 |_,_,_=>None end else None.
Definition ordered_node_of_primitive operation:=match ordered_primitive_instruction operation with
 |Some instruction=>ordered_node_of_instruction instruction|None=>None end.
Fixpoint ordered_nodes_of_primitives body :=match body with
 |[]=>Some[]
 |head::rest=>match ordered_node_of_primitive head,ordered_nodes_of_primitives rest with
  |Some node,Some nodes=>Some(node::nodes)|_,_=>None end end.
Definition ordered_tree_bindings:=list(nat*ordered_word_tree).
Fixpoint ordered_tree_lookup id (facts:ordered_tree_bindings) :=match facts with
 |[]=>None|(name,tree)::rest=>if Nat.eqb id name then Some tree else ordered_tree_lookup id rest end.
Fixpoint ordered_tree_build (facts:ordered_tree_bindings) nodes :=match nodes with
 |[]=>Some facts
 |node::rest=>match ordered_tree_lookup (ordered_node_left node) facts,
   ordered_tree_lookup (ordered_node_right node) facts with
  |Some first,Some second=>ordered_tree_build
   ((ordered_node_result node,OrderedWordNode first second)::facts)rest
  |_,_=>None end end.
Definition ordered_tree_leaves (ids:list nat):=combine ids(map(OrderedWordLeaf 0)(seq 0 32)).
Definition ordered_tree_rootb ids nodes root :=
 Nat.eqb(length ids)32 && Nat.eqb(length nodes)31 &&
 match ordered_tree_build(ordered_tree_leaves ids)nodes with
 |Some facts=>match ordered_tree_lookup root facts with
  |Some tree=>ordered_word_tree_eqb tree (ordered_source_tree 5 0 0)|None=>false end
 |None=>false end.
(** The 64-leaf tree of a wide join: 64 shared reads and 63 FP32 additions. *)
Definition ordered_wide_tree_leaves (ids:list nat):=combine ids(map(OrderedWordLeaf 0)(seq 0 64)).
Definition ordered_wide_tree_rootb ids nodes root :=
 Nat.eqb(length ids)64 && Nat.eqb(length nodes)63 &&
 match ordered_tree_build(ordered_wide_tree_leaves ids)nodes with
 |Some facts=>match ordered_tree_lookup root facts with
  |Some tree=>ordered_word_tree_eqb tree (ordered_wide_source_tree 6 0 0)|None=>false end
 |None=>false end.
