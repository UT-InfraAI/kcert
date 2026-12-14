(** The native collective is selected from the actual enclosing source. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome FloatingValue
 StructuredIR NormalizedTypes NormalizedPrimitive NormalizedMacro NormalizedVector NormalizedPacket NormalizedOrderedJoin
 NormalizedOrderedTree NormalizedReadonlyCache NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup LaunchContext ByteMemory Memref.
From Kcert.Analyses.reduction Require Import OrderedUniformity.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition ordered_expression_environment:=list(nat*ordered_root_expr).
Fixpoint ordered_expression_lookup id (env:ordered_expression_environment):=match env with
 |[]=>None|(name,expression)::rest=>if Nat.eqb id name then Some expression else ordered_expression_lookup id rest end.
Definition ordered_scalar_expression env operation args:=match args with
 |[]=>Some(OrderedRootApply0 operation)
 |[a]=>option_map(OrderedRootApply1 operation)(ordered_expression_lookup a env)
 |[a;b]=>match ordered_expression_lookup a env,ordered_expression_lookup b env with
  |Some first,Some second=>Some(OrderedRootApply2 operation first second)|_,_=>None end
 |[a;b;c]=>match ordered_expression_lookup a env,ordered_expression_lookup b env,ordered_expression_lookup c env with
  |Some first,Some second,Some third=>Some(OrderedRootApply3 operation first second third)|_,_,_=>None end
 |_=>None end.
Definition ordered_expression_step env primitive:=match ordered_primitive_instruction primitive with
 |Some(ScalarInstruction result operation args)=>match ordered_scalar_expression env operation args with
  |Some expression=>(result,expression)::env|None=>env end
 |Some(GpuIdentityInstruction result operation [])=>match identity_kind operation,identity_axis operation with
  |GpuThreadId,AxisX=>(result,OrderedPhysicalThread)::env
  |GpuThreadId,_=>(result,OrderedRootLiteral(make_bits Index64 Index 0))::env
  |_,_=>(result,OrderedUniformValue result)::env end
 |_=>env end.
Definition ordered_expression_steps:=fold_left ordered_expression_step.
Definition ordered_expression_check checker env id:=match ordered_expression_lookup id env with
 |Some expression=>checker expression|None=>false end.
(** The published stride is one literal, identical on every lane of warp zero. *)
Definition ordered_uniform_literalb (value:Z) expression:=forallb(fun physical=>ordered_root_expr_eqb
 (ordered_root_normalize physical expression)(OrderedRootLiteral(make_bits Index64 Index value)))subgroup_members.
Definition ordered_group_constantb (stride:nat) env id:=
 ordered_expression_check(ordered_uniform_literalb(Z.of_nat stride))env id.
Definition ordered_index_constantb operation value:=match scalar_instruction operation,scalar_result operation,scalar_operands operation with
 |Constant raw,Index,[]=>Z.eqb raw value|_,_,_=>false end.
Definition ordered_index_binaryb operation opcode:=match scalar_instruction operation,scalar_result operation,scalar_operands operation with
 |Binary actual,Index,[Index;Index]=>match opcode,actual with Mul,Mul|Add,Add=>true|_,_=>false end
 |_,_,_=>false end.
Definition ordered_boolean_andb operation:=match scalar_instruction operation,scalar_result operation,scalar_operands operation with
 |Binary And,Integer W1,[Integer W1;Integer W1]=>true|_,_,_=>false end.
(** A join publishes [words] tree lanes per output, [stride] words apart. *)
Definition ordered_shared_type (words stride:nat):=NormalizedFloatingMemref Binary32 WorkgroupSpace
 [Some(Z.of_nat(words*stride))]NormalizedIdentity.
Definition ordered_leaf_check (words stride:nat) view row group lane operations:=match operations with
 |[a;b;c;d]=>match ordered_primitive_instruction a,ordered_primitive_instruction b,
 ordered_primitive_instruction c,ordered_primitive_instruction d with
 |Some(ScalarInstruction constant cop []),Some(ScalarInstruction product mop [multiplicand;multiplier]),
  Some(ScalarInstruction index aop [first;second]),Some(LoadInstruction result actual_view [actual_index])=>
 if ordered_index_constantb cop(Z.of_nat lane)&&ordered_index_binaryb mop Mul&&ordered_index_binaryb aop Add&&
 Nat.eqb multiplicand constant&&Nat.eqb multiplier group&&Nat.eqb first product&&Nat.eqb second row&&
 Nat.eqb actual_view view&&Nat.eqb actual_index index then
 match primitive_operands d with
 |[(_,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some extent]NormalizedIdentity);(_,NormalizedIndex)]=>
 if Z.eqb extent(Z.of_nat(words*stride))then Some result else None
 |_=>None end else None
 |_,_,_,_=>None end|_=>None end.
Definition ordered_leaf_inputs operations:=match nth_error operations 1,nth_error operations 2,nth_error operations 3 with
 |Some b,Some c,Some d=>match primitive_operands b,primitive_operands c,primitive_operands d with
 |[_;(group,_)],[_;(row,_)],(view,_)::_=>Some(view,row,group)|_,_,_=>None end
 |_,_,_=>None end.
(** The stride is read from the first published read's workspace extent. *)
Definition ordered_leaf_stride (words:nat) operations:=match nth_error operations 3 with
 |Some d=>match primitive_operands d with
  |[(_,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some extent]NormalizedIdentity);(_,NormalizedIndex)]=>
   if Z.ltb 0 extent then Some(Z.to_nat extent/words)%nat else None
  |_=>None end
 |None=>None end.
Fixpoint ordered_leaf_checks count words stride view row group lane operations:=match count with
 |O=>match operations with []=>Some[]|_=>None end
 |S rest=>match ordered_leaf_check words stride view row group lane(firstn 4 operations),
 ordered_leaf_checks rest words stride view row group(S lane)(skipn 4 operations)with
 |Some id,Some ids=>Some(id::ids)|_,_=>None end end.
Fixpoint ordered_take_primitives count body:=match count with
 |O=>Some([],body)
 |S rest=>match body with
 |NormalizedDo(NormalizedPrimitiveInstruction primitive)following=>match ordered_take_primitives rest following with
 |Some(operations,last)=>Some(primitive::operations,last)|None=>None end
 |_=>None end end.
Definition ordered_empty_yield region:=match region with NormalizedRegion _ (NormalizedEnd operation)=>
 String.eqb(primitive_name operation)"scf.yield"&&Nat.eqb(List.length(primitive_operands operation))0|_=>false end.
Definition ordered_kernel_end body:=match body with NormalizedEnd operation=>
 String.eqb(primitive_name operation)"gpu.return"&&Nat.eqb(List.length(primitive_operands operation))0|_=>false end.
Definition ordered_yield_end body:=match body with NormalizedEnd operation=>
 String.eqb(primitive_name operation)"scf.yield"&&Nat.eqb(List.length(primitive_operands operation))0|_=>false end.
Definition ordered_leader_tail root body:=match body with
 |NormalizedDo(NormalizedPrimitiveInstruction index)
 (NormalizedDo(NormalizedPrimitiveInstruction store)(NormalizedEnd finish))=>
 match ordered_primitive_instruction index,ordered_primitive_instruction store,primitive_operands store with
 |Some(ScalarInstruction id operation [_;_]),Some(StoreInstruction _ value [actual]),
 [(_,NormalizedFloating Binary32);(_,NormalizedFloatingMemref Binary32 GlobalSpace _ _);(_,NormalizedIndex)]=>
 Nat.eqb value root&&Nat.eqb actual id&&ordered_index_binaryb operation Add&&
 String.eqb(primitive_name finish)"scf.yield"&&Nat.eqb(List.length(primitive_operands finish))0
 |_,_,_=>false end|_=>false end.
Definition ordered_guard_plan layout block env operations:=match operations with
 |[a;b;c;d;e]=>match ordered_primitive_instruction a,ordered_primitive_instruction b,ordered_primitive_instruction c,
 ordered_primitive_instruction d,ordered_primitive_instruction e with
 |Some(ScalarInstruction leader _ _),Some(ScalarInstruction first _ _),Some(ScalarInstruction second _ _),
 Some(ScalarInstruction combined cop [one;two]),Some(ScalarInstruction condition dop [three;four])=>
 let final:=ordered_expression_steps operations env in
 if ordered_boolean_andb cop&&ordered_boolean_andb dop&&Nat.eqb one leader&&Nat.eqb two first&&
 Nat.eqb three combined&&Nat.eqb four second&&
 ordered_expression_check(ordered_root_block_leaderb layout block)final leader&&
 ordered_expression_check(ordered_root_uniformb layout)final first&&
 ordered_expression_check(ordered_root_uniformb layout)final second
 then Some(first,second,condition)else None
 |_,_,_,_,_=>None end|_=>None end.
Definition ordered_tree_root_wordsb words ids nodes root:=
 if Nat.eqb words 64 then ordered_wide_tree_rootb ids nodes root else ordered_tree_rootb ids nodes root.
(** Five guards, the leader conditional and its tree, then [final]. The row
    and both payload guards are uniform within each tree group of warp zero,
    and exactly the first [groups] physical threads of the block lead. *)
Definition ordered_join_after_barrier words layout block base env (final:normalized_body->bool) body:=
 match ordered_take_primitives 5 body with
 |Some(guards,NormalizedDo(NormalizedIfInstruction ifop(NormalizedRegion header yes)no)following)=>
 match ordered_guard_plan layout block env guards,ordered_take_primitives(4*words)yes with
 |Some(first_guard,second_guard,condition),Some(reads,after_reads)=>
 match primitive_operands ifop,ordered_leaf_inputs reads,ordered_leaf_stride words reads,ordered_take_primitives(pred words)after_reads with
 |[(actual_condition,NormalizedInteger 1 Signless)],Some(view,row,group),Some stride,Some(adds,after_adds)=>
 match ordered_leaf_checks words words stride view row group 0 reads,ordered_nodes_of_primitives adds,rev adds with
 |Some ids,Some nodes,last::_=>match ordered_node_of_primitive last,rev guards with
 |Some node,anchor::_=>
 let after_guards:=ordered_expression_steps guards env in
 if Nat.eqb actual_condition condition&&ordered_empty_yield no&&final following&&
 ordered_leader_tail(ordered_node_result node)after_adds&&
 ordered_group_constantb stride after_guards group&&ordered_expression_check(ordered_root_uniformb layout)after_guards row&&
 ordered_tree_root_wordsb words ids nodes(ordered_node_result node)then
 Some {|ordered_join_groups:=ordered_output_groups layout;ordered_join_shared_levels:=ordered_shared_levels layout;
 ordered_join_shuffle_levels:=ordered_shuffle_levels layout;ordered_join_view:=view;ordered_join_row:=row;
 ordered_join_first_guard:=first_guard;ordered_join_second_guard:=second_guard;ordered_join_condition:=condition;
 ordered_join_producer_base:=base;ordered_join_consumer_base:=S base;ordered_join_anchor:=anchor;ordered_join_root:=last;
 ordered_join_words:=words;ordered_join_stride:=stride;ordered_join_block:=block|}
 else None|_,_=>None end|_,_,_=>None end|_,_,_,_=>None end|_,_=>None end|_=>None end.
(** Straight-line steps between the barrier and the guards may only compute
    integer or floating values or query GPU identities; they never touch memory. *)
Definition ordered_pure_primitiveb primitive:=match ordered_primitive_instruction primitive with
 |Some(ScalarInstruction _ _ _)|Some(FloatingInstruction _ _ _)|Some(GpuIdentityInstruction _ _ [])=>true|_=>false end.
(** A coarsened participant wrapper: a result-free conditional whose
    condition is the literal true on every thread of the block. *)
Definition ordered_true_wrapperb block env ifop header no:=
 match primitive_operands ifop,primitive_results ifop with
 |[(condition,NormalizedInteger 1 Signless)],[]=>
 Nat.eqb(List.length(normalized_block_arguments header))0&&ordered_empty_yield no&&
 ordered_expression_check(fun expression=>forallb(fun physical=>ordered_root_expr_eqb
  (ordered_root_normalize physical expression)(OrderedRootLiteral(make_bits Index64(Integer W1)1)))(seq 0 block))env condition
 |_,_=>false end.
Fixpoint ordered_region_plan words layout block base env final body{struct body}:=
 match ordered_join_after_barrier words layout block base env final body with
 |Some plan=>Some plan
 |None=>match body with
 |NormalizedDo(NormalizedPrimitiveInstruction primitive)following=>
 if ordered_pure_primitiveb primitive then
 ordered_region_plan words layout block base(ordered_expression_step env primitive)final following else None
 |NormalizedDo(NormalizedIfInstruction ifop(NormalizedRegion header yes)no)following=>
 if ordered_true_wrapperb block env ifop header no&&final following then
 ordered_region_plan words layout block base env ordered_yield_end yes else None
 |_=>None end end.
(** Coarsened participants run one wrapped copy of the post-barrier phase each. *)
Fixpoint ordered_copy_plans words layout block base env body{struct body}:=match body with
 |NormalizedEnd _=>if ordered_kernel_end body then Some[]else None
 |NormalizedDo(NormalizedIfInstruction ifop(NormalizedRegion header yes)no)following=>
 if ordered_true_wrapperb block env ifop header no then
 match ordered_region_plan words layout block base env ordered_yield_end yes,
 ordered_copy_plans words layout block base env following with
 |Some plan,Some plans=>Some(plan::plans)|_,_=>None end else None
 |_=>None end.
Definition ordered_join_eq_dec:forall a b:normalized_ordered_join,{a=b}+{a<>b}.
Proof. kdec. Defined.
Definition ordered_join_eqb a b:=if ordered_join_eq_dec a b then true else false.
Definition ordered_after_barrier_plan words layout block base env body:=
 match ordered_region_plan words layout block base env ordered_kernel_end body with
 |Some plan=>Some plan
 |None=>match ordered_copy_plans words layout block base env body with
 |Some(plan::plans)=>if forallb(ordered_join_eqb plan)plans then Some plan else None
 |_=>None end end.
Fixpoint ordered_find_plan words layout block base env body:=match body with
 |NormalizedEnd _=>None
 |NormalizedDo(NormalizedPrimitiveInstruction primitive)following=>
 if String.eqb(primitive_name primitive)"gpu.barrier"then ordered_after_barrier_plan words layout block base env following
 else ordered_find_plan words layout block base(ordered_expression_step env primitive)following
 |NormalizedDo _ following|NormalizedVectorDo _ following|NormalizedPacketDo _ following=>ordered_find_plan words layout block base env following
 |NormalizedMacroDo macro following=>match macro with
 |NormalizedOrderedJoinMacro _ _=>None
 |_=>ordered_find_plan words layout block base(ordered_expression_steps(normalized_macro_expansion macro)env)following end end.
Definition ordered_parameter_expressions bindings:ordered_expression_environment:=
 fold_right(fun binding rest=>match snd binding with
 |NormalizedIndex|NormalizedInteger _ Signless=>(fst binding,OrderedUniformValue(fst binding))::rest
 |_=>rest end)[]bindings.
(** One-dimensional blocks of whole warps, at most 1024 threads. *)
Definition ordered_block_sizeb x:=
 Z.ltb 0 x&&Z.leb x 1024&&Z.eqb(Z.modulo x 32)0.
Definition ordered_function_layout_plan words layout function:=
 match lookup_declaration(function_attributes function)"known_block_size"with
 |Some(I32DimensionsDeclaration[x;1;1])=>if ordered_block_sizeb x then
 match function_body function with NormalizedRegion header body=>
 ordered_find_plan words layout(Z.to_nat x)(normalized_rewrite_fresh_base function)
 (ordered_parameter_expressions(normalized_block_arguments header))body end
 else None|_=>None end.
Fixpoint ordered_function_plans words layouts function:=match layouts with
 |[]=>None|layout::rest=>match ordered_function_layout_plan words layout function with
 |Some plan=>Some plan|None=>ordered_function_plans words rest function end end.
Definition ordered_function_plan function:=match ordered_function_plans 32 ordered_layouts function with
 |Some plan=>Some plan|None=>ordered_function_plans 64 ordered_wide_layouts function end.

From Kcert.Spec.ir Require Import NormalizedTernaryDot.
Fixpoint ordered_erase_region(region:normalized_region){struct region}:normalized_region:=match region with
 |NormalizedRegion header body=>NormalizedRegion header(ordered_erase_body body)end
with ordered_erase_body(body:normalized_body){struct body}:normalized_body:=match body with
 |NormalizedEnd operation=>NormalizedEnd operation
 |NormalizedDo instruction tail=>NormalizedDo(ordered_erase_instruction instruction)(ordered_erase_body tail)
 |NormalizedVectorDo transport tail=>NormalizedVectorDo transport(ordered_erase_body tail)
 |NormalizedPacketDo packet tail=>NormalizedPacketDo packet(ordered_erase_body tail)
 |NormalizedMacroDo(NormalizedOrderedJoinMacro side join)tail=>
 NormalizedDo(NormalizedPrimitiveInstruction(match side with OrderedJoinProducer=>ordered_join_anchor join|OrderedJoinConsumer=>ordered_join_root join end))(ordered_erase_body tail)
 |NormalizedMacroDo(NormalizedReadonlyCacheMacro cache)tail=>
 NormalizedDo(NormalizedPrimitiveInstruction(readonly_cache_load cache))(ordered_erase_body tail)
 |NormalizedMacroDo macro tail=>NormalizedMacroDo macro(ordered_erase_body tail)end
with ordered_erase_instruction(instruction:normalized_instruction){struct instruction}:normalized_instruction:=match instruction with
 |NormalizedForInstruction operation region=>NormalizedForInstruction operation(ordered_erase_region region)
 |NormalizedIfInstruction operation yes no=>NormalizedIfInstruction operation(ordered_erase_region yes)(ordered_erase_region no)
 |_=>instruction end.
(** Participant copy [index] carries the plan with fresh bases
    [base + 2 * index] and its successor, so every native macro base is
    distinct. Copy zero is the plan itself. *)
Definition ordered_join_pair plan index:=
 let base:=(ordered_join_producer_base plan+2*index)%nat in
 fresh_ordered_join OrderedJoinConsumer(S base)(fresh_ordered_join OrderedJoinProducer base plan).
Fixpoint ordered_annotate_region plan count(region:normalized_region){struct region}:normalized_region*nat:=match region with
 |NormalizedRegion header body=>let '(next,final):=ordered_annotate_body plan count body in(NormalizedRegion header next,final)end
with ordered_annotate_body plan count(body:normalized_body){struct body}:normalized_body*nat:=match body with
 |NormalizedEnd operation=>(NormalizedEnd operation,count)
 |NormalizedDo(NormalizedPrimitiveInstruction operation)tail=>
 if dot_primitive_eqb operation(ordered_join_anchor plan)then
 let '(next,final):=ordered_annotate_body plan(S count)tail in
 (NormalizedMacroDo(NormalizedOrderedJoinMacro OrderedJoinProducer(ordered_join_pair plan count))next,final)
 else if dot_primitive_eqb operation(ordered_join_root plan)then
 let '(next,final):=ordered_annotate_body plan count tail in
 (NormalizedMacroDo(NormalizedOrderedJoinMacro OrderedJoinConsumer(ordered_join_pair plan(pred count)))next,final)
 else let '(next,final):=ordered_annotate_body plan count tail in(NormalizedDo(NormalizedPrimitiveInstruction operation)next,final)
 |NormalizedDo instruction tail=>let '(changed,middle):=ordered_annotate_instruction plan count instruction in
 let '(next,final):=ordered_annotate_body plan middle tail in(NormalizedDo changed next,final)
 |NormalizedVectorDo transport tail=>let '(next,final):=ordered_annotate_body plan count tail in(NormalizedVectorDo transport next,final)
 |NormalizedPacketDo packet tail=>let '(next,final):=ordered_annotate_body plan count tail in(NormalizedPacketDo packet next,final)
 |NormalizedMacroDo macro tail=>let '(next,final):=ordered_annotate_body plan count tail in(NormalizedMacroDo macro next,final)end
with ordered_annotate_instruction plan count(instruction:normalized_instruction){struct instruction}:normalized_instruction*nat:=match instruction with
 |NormalizedForInstruction operation region=>let '(next,final):=ordered_annotate_region plan count region in(NormalizedForInstruction operation next,final)
 |NormalizedIfInstruction operation yes no=>let '(first,middle):=ordered_annotate_region plan count yes in
 let '(second,final):=ordered_annotate_region plan middle no in(NormalizedIfInstruction operation first second,final)
 |_=>(instruction,count)end.
Fixpoint ordered_annotation_region(region:normalized_region){struct region}:list(ordered_join_side*normalized_ordered_join):=match region with
 |NormalizedRegion _ body=>ordered_annotation_body body end
with ordered_annotation_body(body:normalized_body){struct body}:list(ordered_join_side*normalized_ordered_join):=match body with
 |NormalizedEnd _=>[]
 |NormalizedDo instruction tail=>ordered_annotation_instruction instruction++ordered_annotation_body tail
 |NormalizedVectorDo _ tail|NormalizedPacketDo _ tail=>ordered_annotation_body tail
 |NormalizedMacroDo macro tail=>match macro with
 |NormalizedOrderedJoinMacro side plan=>(side,plan)::ordered_annotation_body tail
 |_=>ordered_annotation_body tail end end
with ordered_annotation_instruction(instruction:normalized_instruction){struct instruction}:list(ordered_join_side*normalized_ordered_join):=match instruction with
 |NormalizedForInstruction _ region=>ordered_annotation_region region
 |NormalizedIfInstruction _ yes no=>ordered_annotation_region yes++ordered_annotation_region no|_=>[]end.
Definition ordered_annotation_function function plan:=
 {|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_workgroup:=function_workgroup function;function_private:=function_private function;
 function_attributes:=function_attributes function;function_region_count:=function_region_count function;
 function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
 function_results:=function_results function;function_body:=fst(ordered_annotate_region plan 0(function_body function))|}.
Definition ordered_erased_function function:=
 {|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_workgroup:=function_workgroup function;function_private:=function_private function;
 function_attributes:=function_attributes function;function_region_count:=function_region_count function;
 function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
 function_results:=function_results function;function_body:=ordered_erase_region(function_body function)|}.
Definition ordered_bare_primitiveb plan operation:=
 negb(dot_primitive_eqb operation(ordered_join_anchor plan)||dot_primitive_eqb operation(ordered_join_root plan)).
Fixpoint ordered_no_bare_region plan(region:normalized_region){struct region}:bool:=match region with
 |NormalizedRegion _ body=>ordered_no_bare_body plan body end
with ordered_no_bare_body plan(body:normalized_body){struct body}:bool:=match body with
 |NormalizedEnd operation=>ordered_bare_primitiveb plan operation
 |NormalizedDo instruction tail=>ordered_no_bare_instruction plan instruction&&ordered_no_bare_body plan tail
 |NormalizedVectorDo transport tail=>forallb(ordered_bare_primitiveb plan)(normalized_vector_expansion transport)&&ordered_no_bare_body plan tail
 |NormalizedPacketDo packet tail=>forallb(ordered_bare_primitiveb plan)(fp16_packet_expansion packet)&&ordered_no_bare_body plan tail
 |NormalizedMacroDo macro tail=>match macro with
 |NormalizedOrderedJoinMacro _ _=>ordered_no_bare_body plan tail
 |_=>forallb(ordered_bare_primitiveb plan)(normalized_macro_expansion macro)&&ordered_no_bare_body plan tail end end
with ordered_no_bare_instruction plan(instruction:normalized_instruction){struct instruction}:bool:=match instruction with
 |NormalizedPrimitiveInstruction operation=>ordered_bare_primitiveb plan operation
 |NormalizedForInstruction operation region=>ordered_bare_primitiveb plan operation&&ordered_no_bare_region plan region
 |NormalizedIfInstruction operation yes no=>ordered_bare_primitiveb plan operation&&ordered_no_bare_region plan yes&&ordered_no_bare_region plan no
 |_=>false end.
(** Each participant copy carries one producer and one consumer of its
    rebased plan, in order. *)
Fixpoint ordered_pairs_ofb plan index annotations:=match annotations with
 |[]=>true
 |(OrderedJoinProducer,producer)::(OrderedJoinConsumer,consumer)::rest=>
 ordered_join_eqb producer(ordered_join_pair plan index)&&ordered_join_eqb consumer(ordered_join_pair plan index)&&
 ordered_pairs_ofb plan(S index)rest
 |_=>false end.
Definition ordered_function_checkedb function:=match ordered_annotation_region(function_body function)with
 |[]=>true
 |annotations=>
 match ordered_function_plan(ordered_erased_function function)with
 |Some plan=>ordered_pairs_ofb plan 0 annotations&&ordered_no_bare_region plan(function_body function)|None=>false end end.
Lemma ordered_join_eqb_exact : forall a b,ordered_join_eqb a b=true <->a=b.
Proof. intros;unfold ordered_join_eqb;destruct(ordered_join_eq_dec a b);split;congruence. Qed.
Theorem ordered_checked_pair_comes_from_actual_source : forall function producer consumer,
 ordered_annotation_region(function_body function)=[(OrderedJoinProducer,producer);(OrderedJoinConsumer,consumer)] ->
 ordered_function_checkedb function=true ->producer=consumer /\exists plan,
 ordered_function_plan(ordered_erased_function function)=Some plan/\producer=ordered_join_pair plan 0.
Proof.
 intros function producer consumer Pair Checked;unfold ordered_function_checkedb in Checked;rewrite Pair in Checked.
 destruct(ordered_function_plan(ordered_erased_function function))as[plan|]eqn:Plan;[|discriminate].
 apply Bool.andb_true_iff in Checked as[Checked _];cbn[ordered_pairs_ofb]in Checked.
 rewrite Bool.andb_true_r in Checked.
 apply Bool.andb_true_iff in Checked as[Producer Consumer].
 apply ordered_join_eqb_exact in Producer,Consumer;subst;split;[reflexivity|exists plan;auto].
Qed.
From Stdlib Require Import Lia.
Lemma ordered_pairs_of_sound : forall plan annotations index side join,
 ordered_pairs_ofb plan index annotations=true ->In(side,join)annotations ->exists copy,join=ordered_join_pair plan copy.
Proof.
 intros plan annotations;induction annotations as[annotations IH]
  using(well_founded_induction(Wf_nat.well_founded_ltof _(@List.length(ordered_join_side*normalized_ordered_join)))).
 intros index side join Checked Inside.
 destruct annotations as[|[s0 first][|[s1 second]rest]];[contradiction|destruct s0;discriminate|].
 destruct s0,s1;cbn[ordered_pairs_ofb]in Checked;try discriminate.
 apply Bool.andb_true_iff in Checked as[Checked Rest];apply Bool.andb_true_iff in Checked as[Producer Consumer].
 apply ordered_join_eqb_exact in Producer,Consumer.
 destruct Inside as[Same|[Same|Later]];[inversion Same;subst;eauto|inversion Same;subst;eauto|].
 exact(IH rest ltac:(unfold Wf_nat.ltof;cbn;lia)(S index)side join Rest Later).
Qed.
(** Every annotation, one pair per coarsened participant copy, is the plan
    recomputed from the erased actual source, with fresh native bases. *)
Theorem ordered_checked_annotations_come_from_actual_source : forall function side join,
 In(side,join)(ordered_annotation_region(function_body function)) ->
 ordered_function_checkedb function=true ->exists plan copy,
 ordered_function_plan(ordered_erased_function function)=Some plan/\join=ordered_join_pair plan copy.
Proof.
 intros function side join;unfold ordered_function_checkedb.
 destruct(ordered_annotation_region(function_body function))as[|first rest];intros Inside Checked;[contradiction|].
 destruct(ordered_function_plan(ordered_erased_function function))as[plan|];[|discriminate].
 apply Bool.andb_true_iff in Checked as[Pairs _].
 destruct(ordered_pairs_of_sound _ _ _ _ _ Pairs Inside)as[copy Same];exists plan,copy;auto.
Qed.
Print Assumptions ordered_checked_annotations_come_from_actual_source.
Print Assumptions ordered_checked_pair_comes_from_actual_source.
