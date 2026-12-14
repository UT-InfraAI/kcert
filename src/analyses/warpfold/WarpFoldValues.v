(** Machine words for FP32 SSA values. A raw FP32 value is its bit pattern
    and FP32 poison is -1, so every typed FP32 binding round-trips exactly.
    The machine operation is the source's own rounded FP32 addition. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingValue FloatingCompute FloatingOps RuntimeBinding RuntimeTypes StructuredIR
 ExecutionOutcome NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedSubgroup.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts OrderedSubgroupTree.
Import ListNotations.
Open Scope Z_scope.

Definition warp_fold_f32:=FloatingType Binary32.
Definition warp_fold_encode(binding:runtime_binding):Z:=match binding with
 | FloatingBinding(FloatBits Binary32 raw)=>raw
 | FloatingBinding(FloatPoison Binary32)=> -1
 | _=> -2 end.
Definition warp_fold_decode(word:Z):runtime_binding:=
 if 0<=?word then FloatingBinding(FloatBits Binary32 word)else FloatingBinding(FloatPoison Binary32).
Definition warp_fold_encodes(bindings:list runtime_binding):=map warp_fold_encode bindings.
Definition warp_fold_decodes(words:list Z):=map warp_fold_decode words.
Definition warp_fold_add_operation:=FloatBinary Binary32 NearestEven ComputeAdd.
Definition warp_fold_add x y:=warp_fold_encode(match eval_floating Index64 warp_fold_add_operation
 [warp_fold_decode x;warp_fold_decode y]with Returned value=>value|_=>FloatingBinding(FloatPoison Binary32)end).

Lemma warp_fold_decode_encode:forall iw binding,runtime_binding_check iw warp_fold_f32 binding=true->
 warp_fold_decode(warp_fold_encode binding)=binding.
Proof.
 intros iw binding Checked;destruct binding as[scalar|view|[format raw|format]|format view];cbn in Checked;try discriminate;
 apply Bool.andb_true_iff in Checked as[Format Valid];destruct format;try discriminate;cbn.
 - apply floating_raw_validb_spec in Valid;unfold floating_raw_valid in Valid.
   unfold warp_fold_decode;rewrite(proj2(Z.leb_le _ _)(proj1 Valid));reflexivity.
 - reflexivity.
Qed.
Lemma warp_fold_decodes_encodes:forall iw bindings,runtime_arguments_check iw(repeat warp_fold_f32(List.length bindings))bindings=true->
 warp_fold_decodes(warp_fold_encodes bindings)=bindings.
Proof.
 intros iw bindings;induction bindings as[|binding rest IH];intros Checked;[reflexivity|].
 cbn in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
 change(warp_fold_decode(warp_fold_encode binding)::warp_fold_decodes(warp_fold_encodes rest)=binding::rest).
 rewrite(warp_fold_decode_encode iw binding Head),(IH Tail);reflexivity.
Qed.
Lemma warp_fold_encodes_length:forall bindings,List.length(warp_fold_encodes bindings)=List.length bindings.
Proof. intros;apply length_map. Qed.
Lemma warp_fold_decodes_length:forall words,List.length(warp_fold_decodes words)=List.length words.
Proof. intros;apply length_map. Qed.

Lemma warp_fold_add_eval:forall x y value,
 eval_floating Index64 warp_fold_add_operation[warp_fold_decode x;warp_fold_decode y]=Returned value->
 warp_fold_add x y=warp_fold_encode value.
Proof. intros x y value Eval;unfold warp_fold_add;rewrite Eval;reflexivity. Qed.
(** A tree fact relates an SSA identity to the decoded tree word. *)
Definition warp_fold_tree_binding env input(fact:nat*ordered_word_tree):Prop:=
 env(fst fact)=Some(warp_fold_decode(ordered_word_tree_eval warp_fold_add input(snd fact))).
Lemma warp_fold_tree_lookup_binding:forall facts env input id tree,
 Forall(warp_fold_tree_binding env input)facts->ordered_tree_lookup id facts=Some tree->
 env id=Some(warp_fold_decode(ordered_word_tree_eval warp_fold_add input tree)).
Proof.
 induction facts as[|[name current]rest IH];intros env input id tree Facts Lookup;cbn in Lookup;[discriminate|].
 inversion Facts as[|? ? Head Tail];subst.
 destruct(Nat.eqb id name)eqn:Same.
 - apply Nat.eqb_eq in Same;subst;injection Lookup as <-;exact Head.
 - eapply IH;eassumption.
Qed.
Definition warp_fold_node_fact env node:=floating_instruction_fact Index64 env(ordered_node_instruction node).
Lemma warp_fold_node_binds_tree:forall env input facts node first second,
 Forall(warp_fold_tree_binding env input)facts->warp_fold_node_fact env node->
 ordered_tree_lookup(ordered_node_left node)facts=Some first->
 ordered_tree_lookup(ordered_node_right node)facts=Some second->
 warp_fold_tree_binding env input(ordered_node_result node,OrderedWordNode first second).
Proof.
 intros env input facts node first second Facts Node First Second.
 pose proof(warp_fold_tree_lookup_binding _ _ _ _ _ Facts First)as Left.
 pose proof(warp_fold_tree_lookup_binding _ _ _ _ _ Facts Second)as Right.
 unfold warp_fold_node_fact,floating_instruction_fact,ordered_node_instruction in Node.
 destruct Node as[args[value[Args[Eval Bound]]]].
 cbn[lookup_bindings]in Args;rewrite Left,Right in Args;cbn[bind_execution]in Args;injection Args as <-.
 unfold warp_fold_tree_binding;cbn[fst snd ordered_word_tree_eval];rewrite Bound.
 change(FloatBinary Binary32 NearestEven ComputeAdd)with warp_fold_add_operation in Eval.
 rewrite(warp_fold_add_eval _ _ _ Eval).
 f_equal;symmetry;eapply warp_fold_decode_encode.
 unfold eval_floating in Eval;destruct(_&&_);[|discriminate].
 destruct(eval_floating_payload _ _ _)as[result| | | |];cbn[bind_execution]in Eval;try discriminate.
 destruct(runtime_binding_check _ _ result)eqn:Typed;[injection Eval as <-;exact Typed|discriminate].
Qed.
Theorem warp_fold_tree_build_bindings:forall nodes env input facts final,
 Forall(warp_fold_tree_binding env input)facts->Forall(warp_fold_node_fact env)nodes->
 ordered_tree_build facts nodes=Some final->Forall(warp_fold_tree_binding env input)final.
Proof.
 induction nodes as[|node rest IH];intros env input facts final Facts Nodes Build;cbn[ordered_tree_build]in Build.
 - injection Build as <-;exact Facts.
 - inversion Nodes as[|? ? Head Tail];subst.
   destruct(ordered_tree_lookup(ordered_node_left node)facts)as[first|]eqn:First;[|discriminate].
   destruct(ordered_tree_lookup(ordered_node_right node)facts)as[second|]eqn:Second;[|discriminate].
   eapply IH;[constructor;[eapply warp_fold_node_binds_tree;eassumption|exact Facts]|exact Tail|exact Build].
Qed.
(** The checked root binding is the decoded source-ordered tree over the
    leaf words, including NaN payloads and poison. *)
Theorem warp_fold_checked_root_binding:forall ids nodes root env input,
 Forall(warp_fold_tree_binding env input)(ordered_tree_leaves ids)->
 Forall(warp_fold_node_fact env)nodes->ordered_tree_rootb ids nodes root=true->
 env root=Some(warp_fold_decode(ordered_word_tree_eval warp_fold_add input(ordered_source_tree 5 0 0))).
Proof.
 intros ids nodes root env input Leaves Nodes Checked;unfold ordered_tree_rootb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[_ _]Checked].
 destruct(ordered_tree_build(ordered_tree_leaves ids)nodes)as[facts|]eqn:Build;[|discriminate].
 destruct(ordered_tree_lookup root facts)as[tree|]eqn:Root;[|discriminate].
 apply ordered_word_tree_eqb_exact in Checked;subst tree.
 eapply warp_fold_tree_lookup_binding;[eapply warp_fold_tree_build_bindings;eassumption|exact Root].
Qed.
Lemma warp_fold_nth_error_combine:forall A B(first:list A)(second:list B)position,
 nth_error(combine first second)position=
 match nth_error first position,nth_error second position with Some a,Some b=>Some(a,b)|_,_=>None end.
Proof.
 induction first as[|a rest IH];intros[|b tail][|position];cbn;try reflexivity.
 - destruct(nth_error rest position);reflexivity.
 - apply IH.
Qed.
(** Leaf facts from typed loop results at the family's 32 identities. *)
Theorem warp_fold_leaf_bindings:forall env ids(values:list runtime_binding),
 List.length ids=32%nat->List.length values=32%nat->
 (forall position id value,nth_error ids position=Some id->nth_error values position=Some value->env id=Some value)->
 (forall value,In value values->warp_fold_decode(warp_fold_encode value)=value)->
 Forall(warp_fold_tree_binding env(fun _ lane=>nth lane(warp_fold_encodes values)0))(ordered_tree_leaves ids).
Proof.
 intros env ids values IdLength ValueLength Bound Round.
 unfold ordered_tree_leaves;apply Forall_forall;intros[id tree]Member.
 apply In_nth_error in Member as[position At].
 rewrite warp_fold_nth_error_combine in At.
 destruct(nth_error ids position)as[actual|]eqn:Id;[|discriminate].
 destruct(nth_error(map(OrderedWordLeaf 0)(seq 0 32))position)as[leaf|]eqn:Leaf;[|discriminate].
 injection At as <- <-.
 rewrite nth_error_map in Leaf.
 assert(Position:(position<32)%nat)by(rewrite <-IdLength;apply nth_error_Some;rewrite Id;discriminate).
 assert(SeqAt:nth_error(seq 0 32)position=Some position).
 { rewrite(nth_error_nth'(seq 0 32)0%nat)by(rewrite length_seq;exact Position);rewrite seq_nth by exact Position;reflexivity. }
 rewrite SeqAt in Leaf;cbn in Leaf;injection Leaf as <-.
 assert(Value:exists value,nth_error values position=Some value).
 { destruct(nth_error values position)as[value|]eqn:Found;[eauto|apply nth_error_None in Found;lia]. }
 destruct Value as[value Value].
 unfold warp_fold_tree_binding;cbn[fst snd ordered_word_tree_eval].
 rewrite(Bound _ _ _ Id Value).
 unfold warp_fold_encodes;rewrite nth_indep with(d':=warp_fold_encode(FloatingBinding(FloatPoison Binary32)))
  by(rewrite length_map;lia).
 rewrite map_nth,(nth_error_nth _ _ _ Value),Round;[reflexivity|eapply nth_error_In;exact Value].
Qed.
