(** Plan proposal for a decoded warp-fold kernel. The plan is data: every
    fact the refinement uses is rechecked by [WarpFoldCheck]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR StaticStructured NormalizedOrderedTree.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent WarpFoldSyntax WarpFoldFold.
Import ListNotations.

Definition wf_inb(id:nat)(ids:list nat):=existsb(Nat.eqb id)ids.
Lemma wf_inb_spec:forall id ids,wf_inb id ids=true<->In id ids.
Proof.
 intros id ids;unfold wf_inb;rewrite existsb_exists;split.
 - intros[other[Member Same]];apply Nat.eqb_eq in Same;subst;exact Member.
 - intros Member;exists id;split;[exact Member|apply Nat.eqb_refl].
Qed.
Lemma wf_inb_false:forall id ids,wf_inb id ids=false<->~In id ids.
Proof.
 intros id ids;split;intros H.
 - intro Member;apply wf_inb_spec in Member;congruence.
 - destruct(wf_inb id ids)eqn:Found;[apply wf_inb_spec in Found;contradiction|reflexivity].
Qed.

(** The literal of a root index constant, if any. *)
Fixpoint wf_root_index_value(root:list structured_instruction)id:option Z:=match root with
 | []=>None
 | ScalarInstruction result operation[]::rest=>
   if Nat.eqb result id then match scalar_instruction operation with Constant value=>Some value|_=>None end
   else wf_root_index_value rest id
 | _::rest=>wf_root_index_value rest id end.

Fixpoint wf_dedup_captures(seen:list nat)(items:list(nat*Z)):list(nat*Z):=match items with
 | []=>[]
 | (name,scale)::rest=>if wf_inb name seen then wf_dedup_captures seen rest
   else(name,scale)::wf_dedup_captures(name::seen)rest end.
(** Lane-varying literals proposed from the second component's renaming. *)
Definition wf_make_captures syntax shared size:list(nat*Z):=
 let rename:=wf_rename syntax shared size 1 in
 wf_dedup_captures[](flat_map(fun id=>
  if negb(wf_inb id(runtime_prefix_result_ids(wf_segment_at syntax shared size 1)))&&
     negb(wf_inb id(wf_arguments syntax))&&negb(Nat.eqb(rename id)id)then
  match wf_root_index_value(wf_root syntax)id,wf_root_index_value(wf_root syntax)(rename id)with
  | Some value,Some base=>[(rename id,(value-base)%Z)]|_,_=>[]end else[])(wf_support syntax shared size 1)).

Definition wf_tree_size families:=(31*families)%nat.
Definition wf_trees syntax families:=firstn(wf_tree_size families)(wf_tail syntax).
Definition wf_epilogue syntax families:=skipn(wf_tree_size families)(wf_tail syntax).
Definition wf_family_block(trees:list structured_instruction)family:=firstn 31(skipn(31*family)trees).
Fixpoint wf_decode_nodes(instructions:list structured_instruction):option(list ordered_float_node):=match instructions with
 | []=>Some[]
 | instruction::rest=>match ordered_node_of_instruction instruction,wf_decode_nodes rest with
   | Some node,Some nodes=>Some(node::nodes)|_,_=>None end end.
Definition wf_family_root trees family:=match wf_decode_nodes(wf_family_block trees family)with
 | Some nodes=>match rev nodes with last::_=>Some(ordered_node_result last)|[]=>None end
 | None=>None end.
Fixpoint wf_collect(items:list(option nat)):option(list nat):=match items with
 | []=>Some[]
 | Some item::rest=>match wf_collect rest with Some tail=>Some(item::tail)|None=>None end
 | None::_=>None end.
Definition wf_make_roots trees families:=wf_collect(map(wf_family_root trees)(seq 0 families)).
Fixpoint wf_index_base(epilogue:list structured_instruction)index column:option nat:=match epilogue with
 | []=>None
 | ScalarInstruction result operation[base;actual]::rest=>
   if Nat.eqb result index&&Nat.eqb actual column then Some base else wf_index_base rest index column
 | _::rest=>wf_index_base rest index column end.

Record wf_plan:={
 wfp_families:nat;wfp_shared:nat;wfp_size:nat;
 wfp_captures:list(nat*Z);wfp_trees:list structured_instruction;wfp_epilogue:list structured_instruction;
 wfp_roots:list nat;wfp_out_base:nat}.
Definition wf_make_plan syntax:option wf_plan:=
 let families:=wf_families syntax in
 match wf_split syntax with
 | Some(shared,size)=>
   let trees:=wf_trees syntax families in
   let epilogue:=wf_epilogue syntax families in
   match wf_make_roots trees families,wf_index_base epilogue(wf_index syntax)(wf_column syntax)with
   | Some roots,Some base=>Some{|wfp_families:=families;wfp_shared:=shared;wfp_size:=size;
     wfp_captures:=wf_make_captures syntax shared size;wfp_trees:=trees;wfp_epilogue:=epilogue;
     wfp_roots:=roots;wfp_out_base:=base|}
   | _,_=>None end
 | None=>None end.
