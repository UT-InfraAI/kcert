(** The native tree is inferred from actual decoded FP32 operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingCompute FloatingOps StructuredIR
 RuntimeBinding ExecutionOutcome StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedOrderedTree.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.reduction Require Import OrderedSubgroupTree OrderedSubgroupExecution OrderedFp32 ReadonlyFloatingFacts.
Import ListNotations.
Open Scope nat_scope.
Lemma ordered_node_instruction_exact : forall instruction node,
 ordered_node_of_instruction instruction=Some node ->instruction=ordered_node_instruction node.
Proof.
 intros instruction node Decode;destruct instruction;cbn in Decode;try discriminate.
 destruct operation as[fmt raw|fmt rounding opcode|fmt rounding unary|fmt rounding|fmt predicate| |rounding|
  signed width fmt rounding|fmt signed width|fmt|direction fmt|algorithm|algorithm|algorithm|algorithm|algorithm| ];cbn in Decode;try discriminate.
 destruct fmt;try discriminate;destruct rounding;try discriminate;destruct opcode;try discriminate.
 destruct operands as[|first[|second[|extra rest]]];try discriminate.
 injection Decode as <-;reflexivity.
Qed.
Lemma ordered_construct_actual : forall types source instruction final,
 decode_normalized_primitive Index64 types source=Some(instruction,final) ->
 ordered_primitive_instruction source=Some instruction.
Proof.
 intros types source instruction final Decode;unfold decode_normalized_primitive in Decode;
 unfold ordered_primitive_instruction.
 destruct(Nat.eqb(primitive_region_count source)0);[|discriminate].
 destruct(lookup_named(primitive_name source)primitive_codes)as[code|];[|discriminate].
 destruct(decode_annotations Index64(primitive_operands source))as[inputs|];[|discriminate].
 destruct(decode_annotations Index64(primitive_results source))as[outputs|];[|discriminate].
 destruct(operand_typesb types(map fst(primitive_operands source))inputs);[|discriminate].
 destruct(construct_code Index64 code(primitive_attributes source)(primitive_static_site source)
  (map fst(primitive_operands source))inputs(map fst(primitive_results source))outputs)as[built|];[|discriminate].
 destruct(check_instruction Index64 types built)as[next|];[|discriminate].
 destruct(operand_typesb next(map fst(primitive_results source))outputs);[|discriminate].
 injection Decode as <- _;reflexivity.
Qed.
Theorem ordered_decoded_node_exact : forall types source instruction final node,
 decode_normalized_primitive Index64 types source=Some(instruction,final) ->
 ordered_node_of_primitive source=Some node ->instruction=ordered_node_instruction node.
Proof.
 intros;unfold ordered_node_of_primitive in H0;rewrite(ordered_construct_actual _ _ _ _ H)in H0.
 apply ordered_node_instruction_exact;exact H0.
Qed.
Theorem ordered_decoded_nodes_exact : forall body types instructions final nodes,
 decode_normalized_primitive_sequence Index64 types body=Some(instructions,final) ->
 ordered_nodes_of_primitives body=Some nodes ->
 Forall2(fun instruction node=>instruction=ordered_node_instruction node)instructions nodes.
Proof.
 induction body as[|head rest IH];intros types instructions final nodes Decode Nodes;
 cbn[decode_normalized_primitive_sequence]in Decode;cbn[ordered_nodes_of_primitives]in Nodes.
 - injection Decode as <- _;injection Nodes as <-;constructor.
 - destruct(decode_normalized_primitive Index64 types head)as[[instruction middle]|]eqn:Head;[|discriminate].
   destruct(decode_normalized_primitive_sequence Index64 middle rest)as[[following last]|]eqn:Rest;[|discriminate].
   destruct(ordered_node_of_primitive head)as[node|]eqn:Node;[|discriminate].
   destruct(ordered_nodes_of_primitives rest)as[tail|]eqn:Tail;[|discriminate].
   injection Decode as <- _;injection Nodes as <-;constructor.
   + eapply ordered_decoded_node_exact;eassumption.
   + eapply IH;[exact Rest|reflexivity].
Qed.
Definition ordered_tree_binding env input (fact:nat*ordered_word_tree):Prop:=
 env(fst fact)=Some(FloatingBinding(FloatBits Binary32(ordered_word_tree_eval ordered_fp32_add input(snd fact)))).
Lemma ordered_tree_lookup_binding : forall facts env input id tree,
 Forall(ordered_tree_binding env input)facts ->ordered_tree_lookup id facts=Some tree ->
 env id=Some(FloatingBinding(FloatBits Binary32(ordered_word_tree_eval ordered_fp32_add input tree))).
Proof.
 induction facts as[|[name current]rest IH];intros env input id tree Facts Lookup;cbn in Lookup;[discriminate|].
 inversion Facts as[|? ? Head Tail];subst.
 destruct(Nat.eqb id name)eqn:Same.
 - apply Nat.eqb_eq in Same;subst;injection Lookup as <-;exact Head.
 - eapply IH;eassumption.
Qed.
Definition ordered_node_fact env node:=floating_instruction_fact Index64 env(ordered_node_instruction node).
Lemma ordered_node_binds_tree : forall env input facts node first second,
 (forall row lane,floating_raw_valid Binary32(input row lane)) ->
 Forall(ordered_tree_binding env input)facts ->ordered_node_fact env node ->
 ordered_tree_lookup(ordered_node_left node)facts=Some first ->
 ordered_tree_lookup(ordered_node_right node)facts=Some second ->
 ordered_tree_binding env input(ordered_node_result node,OrderedWordNode first second).
Proof.
 intros env input facts node first second Inputs Facts Node First Second.
 pose proof(ordered_tree_lookup_binding _ _ _ _ _ Facts First)as Left.
 pose proof(ordered_tree_lookup_binding _ _ _ _ _ Facts Second)as Right.
 unfold ordered_node_fact,floating_instruction_fact,ordered_node_instruction in Node.
 destruct Node as[args[value[Args[Eval Bound]]]].
 assert(Known:lookup_bindings env[ordered_node_left node;ordered_node_right node]=Returned
  [FloatingBinding(FloatBits Binary32(ordered_word_tree_eval ordered_fp32_add input first));
   FloatingBinding(FloatBits Binary32(ordered_word_tree_eval ordered_fp32_add input second))]).
 { cbn;rewrite Left,Right;reflexivity. }
 rewrite Known in Args;injection Args as <-.
 rewrite(ordered_fp32_add_actual_operation Index64 _ _
   (ordered_fp32_tree_valid _ _ Inputs)(ordered_fp32_tree_valid _ _ Inputs))in Eval.
 injection Eval as <-;exact Bound.
Qed.
Theorem ordered_tree_build_bindings : forall nodes env input facts final,
 (forall row lane,floating_raw_valid Binary32(input row lane)) ->
 Forall(ordered_tree_binding env input)facts ->Forall(ordered_node_fact env)nodes ->
 ordered_tree_build facts nodes=Some final ->Forall(ordered_tree_binding env input)final.
Proof.
 induction nodes as[|node rest IH];intros env input facts final Inputs Facts Nodes Build;
 cbn[ordered_tree_build]in Build.
 - injection Build as <-;exact Facts.
 - inversion Nodes as[|? ? Head Tail];subst.
   destruct(ordered_tree_lookup(ordered_node_left node)facts)as[first|]eqn:First;[|discriminate].
   destruct(ordered_tree_lookup(ordered_node_right node)facts)as[second|]eqn:Second;[|discriminate].
   eapply IH;[exact Inputs|constructor;[eapply ordered_node_binds_tree;eassumption|exact Facts]|exact Tail|exact Build].
Qed.
Theorem ordered_checked_root_binding : forall ids nodes root env input,
 (forall row lane,floating_raw_valid Binary32(input row lane)) ->
 Forall(ordered_tree_binding env input)(ordered_tree_leaves ids) ->
 Forall(ordered_node_fact env)nodes ->ordered_tree_rootb ids nodes root=true ->
 env root=Some(FloatingBinding(FloatBits Binary32
  (ordered_word_tree_eval ordered_fp32_add input(ordered_source_tree 5 0 0)))).
Proof.
 intros ids nodes root env input Inputs Leaves Nodes Checked;unfold ordered_tree_rootb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[_ _]Checked].
 destruct(ordered_tree_build(ordered_tree_leaves ids)nodes)as[facts|]eqn:Build;[|discriminate].
 destruct(ordered_tree_lookup root facts)as[tree|]eqn:Root;[|discriminate].
 apply ordered_word_tree_eqb_exact in Checked;subst tree.
 eapply ordered_tree_lookup_binding;[eapply ordered_tree_build_bindings;eassumption|exact Root].
Qed.
Theorem ordered_actual_node_run_facts : forall cfg context body types instructions decoded nodes env memory final last,
 decode_normalized_primitive_sequence Index64 types body=Some(instructions,decoded) ->
 ordered_nodes_of_primitives body=Some nodes ->
 run_executes Index64 cfg context instructions env memory final last ->
 last=memory /\ existing_bindings_preserved env final /\Forall(ordered_node_fact final)nodes.
Proof.
 intros cfg context body types instructions decoded nodes env memory final last Decode Nodes Run.
 pose proof(ordered_decoded_nodes_exact _ _ _ _ _ Decode Nodes)as Exact.
 assert(Readonly:Forall readonly_instruction instructions).
 { clear-Exact;induction Exact;[constructor|];constructor;[subst;exact I|exact IHExact]. }
 destruct(actual_readonly_floating_run_facts _ _ _ _ _ _ _ _ Readonly Run)as[Memory[Preserved Facts]].
 split;[exact Memory|split;[exact Preserved|]].
 clear-Exact Facts;induction Exact;[constructor|].
 inversion Facts;subst;constructor;[unfold ordered_node_fact,complete_readonly_fact in *;tauto|apply IHExact;assumption].
Qed.
Print Assumptions ordered_actual_node_run_facts.
Print Assumptions ordered_checked_root_binding.
Lemma ordered_tree_binding_kept : forall before after input fact,
 existing_bindings_preserved before after ->ordered_tree_binding before input fact ->
 ordered_tree_binding after input fact.
Proof. intros;unfold ordered_tree_binding in *;apply H;exact H0. Qed.
Lemma ordered_tree_row_relabel : forall A (operation:A->A->A) input selected stage row lane,
 ordered_word_tree_eval operation (fun _ index=>input selected index)(ordered_source_tree stage row lane)=
 ordered_word_tree_eval operation input(ordered_source_tree stage selected lane).
Proof.
 intros A operation input selected stage;induction stage;intros row lane;
 cbn[ordered_source_tree ordered_word_tree_eval];[reflexivity|rewrite !IHstage;reflexivity].
Qed.
Theorem ordered_actual_source_matches_publication : forall cfg context body types instructions decoded nodes
 ids root env memory final last layout input leader config state value,
 In layout ordered_layouts ->leader<ordered_output_groups layout ->
 (forall row lane,floating_raw_valid Binary32(input row lane)) ->
 Forall(ordered_tree_binding env (fun _ lane=>input leader lane))(ordered_tree_leaves ids) ->
 decode_normalized_primitive_sequence Index64 types body=Some(instructions,decoded) ->
 ordered_nodes_of_primitives body=Some nodes ->ordered_tree_rootb ids nodes root=true ->
 run_executes Index64 cfg context instructions env memory final last ->
 ordered_reachable (ordered_shuffle_levels layout) ordered_fp32_add leader config
 (ordered_initial (ordered_shuffle_levels layout)
  (fun physical=>ordered_word_tree_eval ordered_fp32_add input(ordered_native_tree layout 0 physical))) state ->
 subgroup_published state=Some value ->
 last=memory /\final root=Some(FloatingBinding(FloatBits Binary32 value)).
Proof.
 intros cfg context body types instructions decoded nodes ids root env memory final last layout input leader config state value
 Layout Leader Inputs Leaves Decode Nodes Checked Run Reach Published.
 destruct(ordered_actual_node_run_facts _ _ _ _ _ _ _ _ _ _ _ Decode Nodes Run)as[Memory[Preserved Facts]].
 split;[exact Memory|].
 pose proof(ordered_actual_publication_matches_source_tree _ _ _ _ _ _ _ Layout Leader Reach Published)as Native.
 rewrite Native.
 rewrite<-(ordered_tree_row_relabel Z ordered_fp32_add input leader 5 0 0).
 eapply ordered_checked_root_binding;[intros;apply Inputs| |exact Facts|exact Checked].
 eapply Forall_impl;[|exact Leaves];intros fact Fact;eapply ordered_tree_binding_kept;eassumption.
Qed.
Print Assumptions ordered_actual_source_matches_publication.
