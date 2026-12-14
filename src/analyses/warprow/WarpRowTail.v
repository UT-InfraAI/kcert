(** The row statistics after the source fold: an explicit power-of-two
    maximum tree over the first family's components, the component-wise term
    map [u_j = s_j * exp(m_j - M)], and an explicit power-of-two sum tree over
    the terms. Each tree is checked by symbolic construction against the
    source order [node[j] = op(node[j], node[j+h])], so the checked root
    binding is the decoded source tree of the leaf words for every binary
    operation, including NaN payloads, signed zeros and poison. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingValue FloatingCompute FloatingOps FloatingConversions RuntimeBinding
 RuntimeTypes StructuredIR ExecutionOutcome NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedSubgroup OrderedWarpRow.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.reduction Require Import ReadonlyFloatingFacts OrderedSubgroupTree.
From Kcert.Analyses.warpfold Require Import WarpFoldValues.
From Kcert.Analyses.warprow Require Import WarpRowTree.
Import ListNotations.
Open Scope Z_scope.

Definition wr_add_operation:=FloatBinary Binary32 NearestEven ComputeAdd.
Definition wr_subtract_operation:=FloatBinary Binary32 NearestEven ComputeSubtract.
Definition wr_multiply_operation:=FloatBinary Binary32 NearestEven ComputeMultiply.
Definition wr_greater_operation:=FloatCompare Binary32 FloatOrderedGreater.
Definition wr_unordered_operation:=FloatCompare Binary32 FloatUnordered.
Definition wr_select_operation:=FloatSelect Binary32.
Definition wr_eval operation(args:list runtime_binding):runtime_binding:=
 match eval_floating Index64 operation args with Returned value=>value|_=>FloatingBinding(FloatPoison Binary32)end.
(** The machine words of the two tree operations and of the term map. *)
Definition wr_add_word x y:=warp_fold_encode(wr_eval wr_add_operation[warp_fold_decode x;warp_fold_decode y]).
(** The ordered maximum step [maxstep(acc, v)]: the later NaN, else the first
    strictly greater value: [gt = v > acc; un = v != v; or = gt ? v : acc;
    out = un ? v : or]. *)
Definition wr_max_word acc value:=
 let a:=warp_fold_decode acc in let v:=warp_fold_decode value in
 warp_fold_encode(wr_eval wr_select_operation[wr_eval wr_unordered_operation[v;v];v;
  wr_eval wr_select_operation[wr_eval wr_greater_operation[v;a];v;a]]).
Definition wr_term_word exponential maximum partial_max partial_sum:=
 warp_fold_encode(wr_eval wr_multiply_operation[warp_fold_decode partial_sum;
  wr_eval exponential[wr_eval wr_subtract_operation[warp_fold_decode partial_max;warp_fold_decode maximum]]]).

Lemma wr_eval_returned:forall operation args value,eval_floating Index64 operation args=Returned value->wr_eval operation args=value.
Proof. intros operation args value Eval;unfold wr_eval;rewrite Eval;reflexivity. Qed.
Lemma wr_f32_round:forall operation args value,floating_operation_result operation=FloatingType Binary32->
 eval_floating Index64 operation args=Returned value->warp_fold_decode(warp_fold_encode value)=value.
Proof.
 intros operation args value Result Eval;pose proof(eval_floating_return_typed _ _ _ _ Eval)as Typed.
 rewrite Result in Typed;eapply warp_fold_decode_encode;exact Typed.
Qed.

(** Source trees over [2^levels] leaves in the declared order. *)
Fixpoint wr_source_tree(levels level j:nat):=match level with
 | O=>OrderedWordLeaf 0 j
 | S earlier=>OrderedWordNode(wr_source_tree levels earlier j)(wr_source_tree levels earlier(j+warp_row_offset levels earlier)%nat) end.
Theorem wr_source_tree_eval:forall levels(operation:Z->Z->Z)leaves level j,
 ordered_word_tree_eval operation(fun _ lane=>leaves lane)(wr_source_tree levels level j)=
 warp_row_node_value levels operation leaves level j.
Proof. intros levels operation leaves level;induction level as[|level IH];intros j;cbn;[reflexivity|rewrite !IH;reflexivity]. Qed.
Definition wr_tree_leaves levels(ids:list nat):=combine ids(map(OrderedWordLeaf 0)(seq 0(warp_row_width levels))).
Definition wr_tree_rootb levels ids nodes root:=
 Nat.eqb(List.length ids)(warp_row_width levels)&&
 match ordered_tree_build(wr_tree_leaves levels ids)nodes with
 | Some facts=>match ordered_tree_lookup root facts with
   | Some tree=>ordered_word_tree_eqb tree(wr_source_tree levels levels 0)|None=>false end
 | None=>false end.

Section Tree.
Variable operation:Z->Z->Z.
Variable node_fact:runtime_environment->ordered_float_node->Prop.
Hypothesis node_sound:forall env node x y,node_fact env node->
 env(ordered_node_left node)=Some(warp_fold_decode x)->env(ordered_node_right node)=Some(warp_fold_decode y)->
 env(ordered_node_result node)=Some(warp_fold_decode(operation x y)).
Definition wr_tree_binding env input(fact:nat*ordered_word_tree):Prop:=
 env(fst fact)=Some(warp_fold_decode(ordered_word_tree_eval operation input(snd fact))).
Lemma wr_tree_lookup_binding:forall facts env input id tree,
 Forall(wr_tree_binding env input)facts->ordered_tree_lookup id facts=Some tree->
 env id=Some(warp_fold_decode(ordered_word_tree_eval operation input tree)).
Proof.
 induction facts as[|[name current]rest IH];intros env input id tree Facts Lookup;cbn in Lookup;[discriminate|].
 inversion Facts as[|? ? Head Tail];subst.
 destruct(Nat.eqb id name)eqn:Same.
 - apply Nat.eqb_eq in Same;subst;injection Lookup as <-;exact Head.
 - eapply IH;eassumption.
Qed.
Theorem wr_tree_build_bindings:forall nodes env input facts final,
 Forall(wr_tree_binding env input)facts->Forall(node_fact env)nodes->
 ordered_tree_build facts nodes=Some final->Forall(wr_tree_binding env input)final.
Proof.
 induction nodes as[|node rest IH];intros env input facts final Facts Nodes Build;cbn[ordered_tree_build]in Build.
 - injection Build as <-;exact Facts.
 - inversion Nodes as[|? ? Head Tail];subst.
   destruct(ordered_tree_lookup(ordered_node_left node)facts)as[first|]eqn:First;[|discriminate].
   destruct(ordered_tree_lookup(ordered_node_right node)facts)as[second|]eqn:Second;[|discriminate].
   eapply IH;[constructor;[|exact Facts]|exact Tail|exact Build].
   unfold wr_tree_binding;cbn[fst snd ordered_word_tree_eval].
   apply node_sound;[exact Head|eapply wr_tree_lookup_binding;eassumption|eapply wr_tree_lookup_binding;eassumption].
Qed.
(** The checked root binding is every lane's machine root. *)
Theorem wr_checked_root_binding:forall levels ids nodes root env leaves,
 (forall lane,(lane<warp_row_width levels)%nat->env(nth lane ids 0%nat)=Some(warp_fold_decode(leaves lane)))->
 Forall(node_fact env)nodes->wr_tree_rootb levels ids nodes root=true->
 env root=Some(warp_fold_decode(warp_row_root levels operation leaves)).
Proof.
 intros levels ids nodes root env leaves Leaves Nodes Checked;unfold wr_tree_rootb in Checked.
 apply Bool.andb_true_iff in Checked as[Length Checked];apply Nat.eqb_eq in Length.
 destruct(ordered_tree_build(wr_tree_leaves levels ids)nodes)as[facts|]eqn:Build;[|discriminate].
 destruct(ordered_tree_lookup root facts)as[tree|]eqn:Root;[|discriminate].
 apply ordered_word_tree_eqb_exact in Checked;subst tree.
 unfold warp_row_root;rewrite <-wr_source_tree_eval with(levels:=levels).
 eapply wr_tree_lookup_binding;[eapply wr_tree_build_bindings;[| |exact Build]|exact Root];[|exact Nodes].
 unfold wr_tree_leaves;apply Forall_forall;intros[id tree]Member.
 apply In_nth_error in Member as[position At].
 rewrite warp_fold_nth_error_combine in At.
 destruct(nth_error ids position)as[actual|]eqn:Id;[|discriminate].
 destruct(nth_error(map(OrderedWordLeaf 0)(seq 0(warp_row_width levels)))position)as[leaf|]eqn:Leaf;[|discriminate].
 injection At as <- <-.
 rewrite nth_error_map in Leaf.
 assert(Position:(position<warp_row_width levels)%nat)by(rewrite <-Length;apply nth_error_Some;rewrite Id;discriminate).
 assert(SeqAt:nth_error(seq 0(warp_row_width levels))position=Some position).
 { rewrite(nth_error_nth'(seq 0 _)0%nat)by(rewrite length_seq;exact Position);rewrite seq_nth by exact Position;reflexivity. }
 rewrite SeqAt in Leaf;cbn in Leaf;injection Leaf as <-.
 unfold wr_tree_binding;cbn[fst snd ordered_word_tree_eval].
 rewrite <-(nth_error_nth _ _ 0%nat Id);exact(Leaves position Position).
Qed.
End Tree.

(** Addition nodes: one strict FP32 addition [result = left + right]. *)
Definition wr_add_fact env node:=floating_instruction_fact Index64 env(ordered_node_instruction node).
Lemma wr_add_sound:forall env node x y,wr_add_fact env node->
 env(ordered_node_left node)=Some(warp_fold_decode x)->env(ordered_node_right node)=Some(warp_fold_decode y)->
 env(ordered_node_result node)=Some(warp_fold_decode(wr_add_word x y)).
Proof.
 intros env node x y Fact Left Right;unfold wr_add_fact,floating_instruction_fact,ordered_node_instruction in Fact.
 cbn[floating_operation_hardware]in Fact;destruct Fact as[args[value[Args[Eval Bound]]]].
 cbn[lookup_bindings]in Args;rewrite Left,Right in Args;cbn[bind_execution]in Args;injection Args as <-.
 rewrite Bound;unfold wr_add_word,wr_add_operation;rewrite(wr_eval_returned _ _ _ Eval).
 f_equal;symmetry;eapply wr_f32_round;[|exact Eval];reflexivity.
Qed.

(** Maximum nodes: four instructions in Level 1's [max_step] order. *)
Record wr_max_node:={wmn_greater:nat;wmn_unordered:nat;wmn_ordered:nat;wmn_result:nat;wmn_left:nat;wmn_right:nat}.
Definition wr_max_code node:=
 [FloatingInstruction(wmn_greater node)wr_greater_operation[wmn_right node;wmn_left node];
  FloatingInstruction(wmn_unordered node)wr_unordered_operation[wmn_right node;wmn_right node];
  FloatingInstruction(wmn_ordered node)wr_select_operation[wmn_greater node;wmn_right node;wmn_left node];
  FloatingInstruction(wmn_result node)wr_select_operation[wmn_unordered node;wmn_right node;wmn_ordered node]].
Definition wr_max_triple node:ordered_float_node:=
 {|ordered_node_result:=wmn_result node;ordered_node_left:=wmn_left node;ordered_node_right:=wmn_right node|}.
Definition wr_instructions_eqb(first second:list structured_instruction):=
 if list_eq_dec structured_instruction_eq_dec first second then true else false.
Definition wr_max_propose(instructions:list structured_instruction):option wr_max_node:=match instructions with
 | FloatingInstruction greater _[second;first]::FloatingInstruction unordered _ _::FloatingInstruction ordered _ _::
   FloatingInstruction result _ _::_=>
   Some{|wmn_greater:=greater;wmn_unordered:=unordered;wmn_ordered:=ordered;wmn_result:=result;wmn_left:=first;wmn_right:=second|}
 | _=>None end.
Fixpoint wr_decode_max(fuel:nat)(instructions:list structured_instruction):option(list wr_max_node):=
 match instructions with
 | []=>Some[]
 | _=>match fuel with
   | O=>None
   | S rest=>match wr_max_propose instructions with
     | Some node=>if wr_instructions_eqb(firstn 4 instructions)(wr_max_code node)then
       match wr_decode_max rest(skipn 4 instructions)with Some nodes=>Some(node::nodes)|None=>None end else None
     | None=>None end end end.
Lemma wr_instructions_eqb_spec:forall first second,wr_instructions_eqb first second=true->first=second.
Proof. intros first second;unfold wr_instructions_eqb;destruct(list_eq_dec _ _ _);congruence. Qed.
Lemma wr_decode_max_step:forall fuel first rest,wr_decode_max(S fuel)(first::rest)=
 match wr_max_propose(first::rest)with
 | Some node=>if wr_instructions_eqb(firstn 4(first::rest))(wr_max_code node)then
   match wr_decode_max fuel(skipn 4(first::rest))with Some nodes=>Some(node::nodes)|None=>None end else None
 | None=>None end.
Proof. reflexivity. Qed.
Theorem wr_decode_max_members:forall fuel instructions nodes,wr_decode_max fuel instructions=Some nodes->
 Forall(fun node=>forall instruction,In instruction(wr_max_code node)->In instruction instructions)nodes.
Proof.
 induction fuel as[|fuel IH];intros instructions nodes Decoded;destruct instructions as[|first rest];
 try(cbn in Decoded;injection Decoded as <-;constructor);try(cbn in Decoded;discriminate).
 rewrite wr_decode_max_step in Decoded.
 destruct(wr_max_propose(first::rest))as[node|];[|discriminate].
 destruct(wr_instructions_eqb(firstn 4(first::rest))(wr_max_code node))eqn:Same;[|discriminate].
 apply wr_instructions_eqb_spec in Same.
 destruct(wr_decode_max fuel(skipn 4(first::rest)))as[tail|]eqn:Tail;[|discriminate];injection Decoded as <-.
 constructor.
 - intros instruction Member;rewrite <-Same in Member;rewrite <-(firstn_skipn 4(first::rest));apply in_or_app;left;exact Member.
 - eapply Forall_impl;[|exact(IH _ _ Tail)];intros other Inside instruction Member.
   rewrite <-(firstn_skipn 4(first::rest));apply in_or_app;right;exact(Inside instruction Member).
Qed.
Definition wr_max_fact env node:=Forall(floating_instruction_fact Index64 env)(wr_max_code node).
Lemma wr_max_sound:forall env node x y,wr_max_fact env node->
 env(wmn_left node)=Some(warp_fold_decode x)->env(wmn_right node)=Some(warp_fold_decode y)->
 env(wmn_result node)=Some(warp_fold_decode(wr_max_word x y)).
Proof.
 intros env node x y Facts Left Right;unfold wr_max_fact,wr_max_code in Facts.
 inversion Facts as[|? ? Greater Facts1];subst;inversion Facts1 as[|? ? Unordered Facts2];subst.
 inversion Facts2 as[|? ? Ordered Facts3];subst;inversion Facts3 as[|? ? Result _];subst.
 unfold floating_instruction_fact in Greater,Unordered,Ordered,Result;cbn[floating_operation_hardware wr_greater_operation
  wr_unordered_operation wr_select_operation]in Greater,Unordered,Ordered,Result.
 destruct Greater as[ga[gv[GA[GE GB]]]];cbn[lookup_bindings]in GA;rewrite Left,Right in GA;cbn[bind_execution]in GA;injection GA as <-.
 destruct Unordered as[ua[uv[UA[UE UB]]]];cbn[lookup_bindings]in UA;rewrite Right in UA;cbn[bind_execution]in UA;injection UA as <-.
 destruct Ordered as[oa[ov[OA[OE OB]]]];cbn[lookup_bindings]in OA;rewrite GB,Left,Right in OA;cbn[bind_execution]in OA;injection OA as <-.
 destruct Result as[ra[rv[RA[RE RB]]]];cbn[lookup_bindings]in RA;rewrite UB,OB,Right in RA;cbn[bind_execution]in RA;injection RA as <-.
 rewrite RB;unfold wr_max_word.
 rewrite(wr_eval_returned _ _ _ GE),(wr_eval_returned _ _ _ UE),(wr_eval_returned _ _ _ OE),(wr_eval_returned _ _ _ RE).
 f_equal;symmetry;eapply wr_f32_round;[|exact RE];reflexivity.
Qed.
Lemma wr_max_triple_sound:forall nodes env,Forall(wr_max_fact env)nodes->
 Forall(fun triple=>exists node,triple=wr_max_triple node /\wr_max_fact env node)(map wr_max_triple nodes).
Proof.
 intros nodes env Facts;apply Forall_map;eapply Forall_impl;[|exact Facts];intros node Fact;exists node;split;[reflexivity|exact Fact].
Qed.
Definition wr_max_triple_fact env triple:=exists node,triple=wr_max_triple node /\wr_max_fact env node.
Lemma wr_max_triple_fact_sound:forall env triple x y,wr_max_triple_fact env triple->
 env(ordered_node_left triple)=Some(warp_fold_decode x)->env(ordered_node_right triple)=Some(warp_fold_decode y)->
 env(ordered_node_result triple)=Some(warp_fold_decode(wr_max_word x y)).
Proof. intros env triple x y[node[-> Fact]]Left Right;cbn in *;apply wr_max_sound;assumption. Qed.

(** Term segments: [d = m_j - M; e = exp d; u_j = s_j * e]. *)
Record wr_term:={wrt_difference:nat;wrt_exponential:nat;wrt_term:nat;wrt_max:nat;wrt_sum:nat}.
Definition wr_term_code exponential root term:=
 [FloatingInstruction(wrt_difference term)wr_subtract_operation[wrt_max term;root];
  FloatingInstruction(wrt_exponential term)exponential[wrt_difference term];
  FloatingInstruction(wrt_term term)wr_multiply_operation[wrt_sum term;wrt_exponential term]].
Definition wr_term_fact env exponential root term:=Forall(floating_instruction_fact Index64 env)(wr_term_code exponential root term).
Lemma wr_term_sound:forall env exponential root term maximum partial_max partial_sum,
 floating_operation_hardware exponential=false->
 wr_term_fact env exponential root term->
 env root=Some(warp_fold_decode maximum)->env(wrt_max term)=Some(warp_fold_decode partial_max)->
 env(wrt_sum term)=Some(warp_fold_decode partial_sum)->
 env(wrt_term term)=Some(warp_fold_decode(wr_term_word exponential maximum partial_max partial_sum)).
Proof.
 intros env exponential root term maximum partial_max partial_sum Software Facts Root Max Sum.
 unfold wr_term_fact,wr_term_code in Facts.
 inversion Facts as[|? ? Difference Facts1];subst;inversion Facts1 as[|? ? Exponential Facts2];subst.
 inversion Facts2 as[|? ? Product _];subst.
 unfold floating_instruction_fact in Difference,Exponential,Product;rewrite Software in Exponential;
 cbn[floating_operation_hardware wr_subtract_operation wr_multiply_operation]in Difference,Product.
 destruct Difference as[da[dv[DA[DE DB]]]];cbn[lookup_bindings]in DA;rewrite Max,Root in DA;cbn[bind_execution]in DA;injection DA as <-.
 destruct Exponential as[ea[ev[EA[EE EB]]]];cbn[lookup_bindings]in EA;rewrite DB in EA;cbn[bind_execution]in EA;injection EA as <-.
 destruct Product as[pa[pv[PA[PE PB]]]];cbn[lookup_bindings]in PA;rewrite Sum,EB in PA;cbn[bind_execution]in PA;injection PA as <-.
 rewrite PB;unfold wr_term_word.
 rewrite(wr_eval_returned _ _ _ DE),(wr_eval_returned _ _ _ EE),(wr_eval_returned _ _ _ PE).
 f_equal;symmetry;eapply wr_f32_round;[|exact PE];reflexivity.
Qed.
