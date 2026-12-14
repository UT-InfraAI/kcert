(** * Exact coalescing of a carry-free perfect loop nest (issue #1640).
    [loop.reindex] mode [coalesce] rewrites
    [for i0 = 0 to A step 1 { for i1 = 0 to B step 1 { body } }] into
    [for _ = 0 to 1 step 1 { t = A*B; for i = 0 to t step 1 { i0 = i / B; i1 = i mod B; body } }].
    The flat loop visits [(i0, i1)] in the source order, so both runs return the
    same environment and the same memory (Leibniz equality). The one-trip wrapper
    scopes the generated product, as in [loop.tile_ordered]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR
 StridedLaneChunks TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission
 base.BoundedEnvironment execution.TerminalValueLoopExecution execution.OrdinaryLoopResults execution.StructuredBindingFrame
 execution.StructuredFuelTransport execution.StructuredBodyCorrespondence execution.IterationFootprints memory.RankOneAccess prefix.PurePrefix prefix.PurePrefixCorrespondence
 tiling.OrderedTileAffinePrefix.
Import ListNotations.
Open Scope Z_scope.

(** The coalesced candidate. Identities [base], [base+1] and [base+2] are the
    product, the flat counter and the wrapper counter. *)
Definition coalesce_nest_prefix counter inner_upper outer inner :=
 [ScalarInstruction outer index_quotient_operation[counter;inner_upper];
  ScalarInstruction inner index_remainder_operation[counter;inner_upper]].
Definition coalesce_nest_candidate (base:nat) lower upper step outer inner_upper inner body : structured_instruction :=
 ForInstruction lower step step(base+2)%nat[][][][]
  (RegionDo(ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper])
   (RegionDo(ForInstruction lower base step(base+1)%nat[][][][]
     (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner)))
    (RegionEnd YieldExit[]))).
Definition coalesce_runtime_instruction base instruction : option structured_instruction :=
 match instruction with
 |ForInstruction lower upper step outer[][][][]
   (RegionDo(ForInstruction _ inner_upper _ inner[][][][]body)(RegionEnd YieldExit[]))=>
  Some(coalesce_nest_candidate base lower upper step outer inner_upper inner body)
 |_=>None end.

Lemma index_quotient_pure_binding : forall iw context result lhs rhs n d env after,
 check_execution_context iw context=Returned tt->env lhs=Some(ScalarBinding(Bits Index n))->env rhs=Some(ScalarBinding(Bits Index d))->
 value_well_formed iw(Bits Index n)->value_well_formed iw(Bits Index d)->0<d->value_well_formed iw(Bits Index(n/d))->
 eval_pure_instruction iw context(ScalarInstruction result index_quotient_operation[lhs;rhs])env=Returned after->
 bind_fresh env result(ScalarBinding(Bits Index(n/d)))=Returned after.
Proof.
 intros iw context result lhs rhs n d env after Context Left Right N D Positive Value Run.
 unfold eval_pure_instruction in Run;rewrite Context in Run;cbn[bind_execution]in Run.
 cbn[lookup_scalars]in Run;rewrite Left,Right in Run;cbn[bind_execution]in Run.
 rewrite(index_quotient_eval iw n d N D Positive)in Run.
 unfold make_bits in Run;rewrite(normalize_bits_small _ _ _ Value)in Run;exact Run.
Qed.
Lemma index_remainder_pure_binding : forall iw context result lhs rhs n d env after,
 check_execution_context iw context=Returned tt->env lhs=Some(ScalarBinding(Bits Index n))->env rhs=Some(ScalarBinding(Bits Index d))->
 value_well_formed iw(Bits Index n)->value_well_formed iw(Bits Index d)->0<d->value_well_formed iw(Bits Index(n mod d))->
 eval_pure_instruction iw context(ScalarInstruction result index_remainder_operation[lhs;rhs])env=Returned after->
 bind_fresh env result(ScalarBinding(Bits Index(n mod d)))=Returned after.
Proof.
 intros iw context result lhs rhs n d env after Context Left Right N D Positive Value Run.
 unfold eval_pure_instruction in Run;rewrite Context in Run;cbn[bind_execution]in Run.
 cbn[lookup_scalars]in Run;rewrite Left,Right in Run;cbn[bind_execution]in Run.
 rewrite(index_remainder_eval iw n d N D Positive)in Run.
 unfold make_bits in Run;rewrite(normalize_bits_small _ _ _ Value)in Run;exact Run.
Qed.
Lemma coalesce_index_well_formed : forall iw z,0<=z<scalar_half iw Index->value_well_formed iw(Bits Index z).
Proof. intros iw z Range;unfold value_well_formed;pose proof(index_half_modulus iw);lia. Qed.
Lemma coalesce_single_binding : forall env id value values local,
 bind_runtime_values env[id](value::values)=Returned local->values=[] /\bind_fresh env id value=Returned local.
Proof.
 intros env id value[|other values]local Bind;cbn[bind_runtime_values]in Bind.
 - destruct(bind_fresh env id value)as[next|reason| |reason|reason];cbn[bind_execution]in Bind;try discriminate.
   inversion Bind;subst;auto.
 - destruct(bind_fresh env id value)as[next|reason| |reason|reason];cbn[bind_execution]in Bind;discriminate.
Qed.
Lemma coalesce_empty_binding : forall env values local,bind_runtime_values env[]values=Returned local->values=[] /\local=env.
Proof. intros env[|value values]local Bind;cbn in Bind;[inversion Bind;auto|discriminate]. Qed.

(** One flat iteration [i = width*group + offset] runs the body in an
    environment that agrees below [bound] with the nested source iteration. *)
Theorem coalesce_callback_joint_completion : forall iw cfg context bound source_fuel target_fuel body outer inner counter inner_upper
 group offset width n first outer_env source_local second memory source_out source_memory target_out target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb bound body=true->
 (outer<bound)%nat->(inner<bound)%nat->environments_agree_below bound first second->
 bind_fresh first outer(ScalarBinding(Bits Index group))=Returned outer_env->
 bind_fresh outer_env inner(ScalarBinding(Bits Index offset))=Returned source_local->
 second counter=Some(ScalarBinding(Bits Index n))->second inner_upper=Some(ScalarBinding(Bits Index width))->
 n=width*group+offset->0<=group->0<=offset<width->width<scalar_half iw Index->width*group+offset<scalar_half iw Index->
 eval_region_in_context source_fuel iw cfg context YieldExit[]body source_local memory=Returned(source_out,source_memory)->
 eval_region_in_context target_fuel iw cfg context YieldExit[]
  (fold_right RegionDo body(coalesce_nest_prefix counter inner_upper outer inner))second memory=Returned(target_out,target_memory)->
 source_out=target_out /\source_memory=target_memory.
Proof.
 intros iw cfg context bound source_fuel target_fuel body outer inner counter inner_upper group offset width n first outer_env source_local second memory
 source_out source_memory target_out target_memory Context Body Outer Inner Agreement OuterBind InnerBind Counter Upper Index Group Offset WidthHalf Range SourceRun TargetRun.
 subst n.
 destruct(successful_pure_prefix_entry(coalesce_nest_prefix counter inner_upper outer inner)target_fuel iw cfg context YieldExit[]body second memory
 target_out target_memory Context ltac:(reflexivity)TargetRun)as[remaining[after[Prefix Following]]].
 unfold coalesce_nest_prefix in Prefix;cbn[eval_pure_prefix]in Prefix.
 destruct(eval_pure_instruction iw context(ScalarInstruction outer index_quotient_operation[counter;inner_upper])second)
 as[quotient_env|reason| |reason|reason]eqn:Quotient;cbn[bind_execution]in Prefix;try discriminate.
 destruct(eval_pure_instruction iw context(ScalarInstruction inner index_remainder_operation[counter;inner_upper])quotient_env)
 as[remainder_env|reason| |reason|reason]eqn:Remainder;cbn[bind_execution]in Prefix;try discriminate.
 inversion Prefix;subst after.
 assert(Width:value_well_formed iw(Bits Index width))by(apply coalesce_index_well_formed;nia).
 assert(Flat:value_well_formed iw(Bits Index(width*group+offset)))by(apply coalesce_index_well_formed;nia).
 assert(Div:(width*group+offset)/width=group).
 { rewrite Z.add_comm,Z.mul_comm,Z.div_add by lia;rewrite Z.div_small by lia;lia. }
 assert(Mod:(width*group+offset)mod width=offset).
 { rewrite Z.add_comm,Z.mul_comm,Z.mod_add by lia;apply Z.mod_small;lia. }
 pose proof(index_quotient_pure_binding iw context outer counter inner_upper(width*group+offset)width second quotient_env
 Context Counter Upper Flat Width ltac:(lia)ltac:(rewrite Div;apply coalesce_index_well_formed;nia)Quotient)as QuotientBind.
 rewrite Div in QuotientBind.
 assert(QuotientPreserve:forall id value,second id=Some value->quotient_env id=Some value)
 by(intros;eapply bind_fresh_preserves_existing;eassumption).
 pose proof(index_remainder_pure_binding iw context inner counter inner_upper(width*group+offset)width quotient_env remainder_env
 Context(QuotientPreserve _ _ Counter)(QuotientPreserve _ _ Upper)Flat Width ltac:(lia)ltac:(rewrite Mod;apply coalesce_index_well_formed;nia)Remainder)
 as RemainderBind.
 rewrite Mod in RemainderBind.
 destruct(bounded_bind_fresh bound first second outer _ outer_env Agreement Outer OuterBind)as[outer_target[OuterTarget OuterAgreement]].
 rewrite QuotientBind in OuterTarget;injection OuterTarget as Same;subst outer_target.
 destruct(bounded_bind_fresh bound outer_env quotient_env inner _ source_local OuterAgreement Inner InnerBind)as[inner_target[InnerTarget InnerAgreement]].
 rewrite RemainderBind in InnerTarget;injection InnerTarget as Same;subst inner_target.
 eapply(bounded_structured_region_joint_completion bound source_fuel remaining iw cfg context YieldExit[]body source_local remainder_env memory
 source_out source_memory target_out target_memory Context InnerAgreement Body SourceRun Following).
Qed.

Theorem coalesce_instruction_joint_completion : forall iw cfg context base source_fuel target_fuel
 lower upper step outer inner_lower inner_upper inner_step inner body env memory rows width
 source_local source_memory target_local target_memory,
 check_execution_context iw context=Returned tt->bounded_structured_regionb base body=true->
 (outer<base)%nat->(inner<base)%nat->
 env lower=Some(ScalarBinding(Bits Index 0))->env step=Some(ScalarBinding(Bits Index 1))->
 env inner_lower=Some(ScalarBinding(Bits Index 0))->env inner_step=Some(ScalarBinding(Bits Index 1))->
 env upper=Some(ScalarBinding(Bits Index rows))->env inner_upper=Some(ScalarBinding(Bits Index width))->
 0<=rows<scalar_half iw Index->0<width<scalar_half iw Index->rows*width<scalar_half iw Index->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
  (ForInstruction lower upper step outer[][][][]
   (RegionDo(ForInstruction inner_lower inner_upper inner_step inner[][][][]body)(RegionEnd YieldExit[])))env memory=
  Returned(source_local,source_memory)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
  (coalesce_nest_candidate base lower upper step outer inner_upper inner body)env memory=Returned(target_local,target_memory)->
 source_local=target_local /\source_memory=target_memory.
Proof.
 intros iw cfg context base source_fuel target_fuel lower upper step outer inner_lower inner_upper inner_step inner body env memory rows width
 source_local source_memory target_local target_memory Context Body Outer Inner Lower Step InnerLower InnerStep Upper InnerUpper Rows Width Product
 Source Target.
 assert(Half:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 assert(ProductRange:0<=rows*width<scalar_half iw Index)by nia.
 destruct(actual_loop_runtime_result source_fuel iw cfg context lower upper step outer[][][][]
 (RegionDo(ForInstruction inner_lower inner_upper inner_step inner[][][][]body)(RegionEnd YieldExit[]))env memory source_local source_memory
 0 rows 1[]Context Lower Upper Step eq_refl Source)as[source_out[SourceLoop SourceBind]].
 unfold coalesce_nest_candidate in Target.
 destruct(actual_loop_runtime_result target_fuel iw cfg context lower step step(base+2)%nat[][][][]
 (RegionDo(ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper])
  (RegionDo(ForInstruction lower base step(base+1)%nat[][][][]
   (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner)))(RegionEnd YieldExit[])))
 env memory target_local target_memory 0 1 1[]Context Lower Step Step eq_refl Target)as[target_out[TargetLoop TargetBind]].
 apply coalesce_empty_binding in SourceBind,TargetBind.
 destruct SourceBind as[SourceOut SourceLocal];destruct TargetBind as[TargetOut TargetLocal];subst source_out target_out source_local target_local.
 split;[reflexivity|].
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw rows Rows),(signed_nonnegative_index iw 1 ltac:(lia))in SourceLoop.
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw 1 ltac:(lia))in TargetLoop.
 pose proof(typed_for_single_iteration_result runtime_binding target_fuel iw(runtime_arguments_check iw[])
 (ordinary_terminal_loop_body target_fuel iw cfg context env(base+2)%nat[][]
  (RegionDo(ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper])
   (RegionDo(ForInstruction lower base step(base+1)%nat[][][][]
    (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner)))(RegionEnd YieldExit[]))))
 0 1 1[]memory[]target_memory ltac:(lia)ltac:(lia)TargetLoop)as Wrapper.
 unfold ordinary_terminal_loop_body in Wrapper;unfold make_bits in Wrapper.
 rewrite(normalize_bits_small iw Index 0 ltac:(apply coalesce_index_well_formed;lia))in Wrapper;cbn[bind_runtime_values]in Wrapper.
 destruct(bind_fresh env(base+2)%nat(ScalarBinding(Bits Index 0)))as[root|reason| |reason|reason]eqn:Root;
 cbn[bind_execution]in Wrapper;try discriminate.
 change(RegionDo(ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper])
  (RegionDo(ForInstruction lower base step(base+1)%nat[][][][]
   (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner)))(RegionEnd YieldExit[])))
 with(fold_right RegionDo(RegionDo(ForInstruction lower base step(base+1)%nat[][][][]
   (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner)))(RegionEnd YieldExit[]))
  [ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper]])in Wrapper.
 destruct(successful_pure_prefix_entry[ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper]]target_fuel iw cfg context
 YieldExit[]_ root memory[]target_memory Context ltac:(reflexivity)Wrapper)as[remaining[controls[ControlRun Following]]].
 cbn[eval_pure_prefix]in ControlRun.
 destruct(eval_pure_instruction iw context(ScalarInstruction base(index_arithmetic_operation IndexProduct)[upper;inner_upper])root)
 as[product_env|reason| |reason|reason]eqn:ProductRun;cbn[bind_execution]in ControlRun;try discriminate.
 inversion ControlRun;subst controls.
 assert(RootPreserve:forall id value,env id=Some value->root id=Some value)by(intros;eapply bind_fresh_preserves_existing;eassumption).
 pose proof(index_arithmetic_pure_binding iw context IndexProduct base upper inner_upper rows width root product_env Context
 (RootPreserve _ _ Upper)(RootPreserve _ _ InnerUpper)(coalesce_index_well_formed iw rows Rows)
 (coalesce_index_well_formed iw width ltac:(lia))(coalesce_index_well_formed iw(rows*width)ProductRange)ProductRun)as ProductBind.
 cbn[index_arithmetic_value]in ProductBind.
 assert(Preserve:forall id value,env id=Some value->product_env id=Some value)
 by(intros;eapply bind_fresh_preserves_existing;[exact ProductBind|apply RootPreserve;assumption]).
 assert(Agreement:environments_agree_below base env product_env).
 { eapply environments_agree_below_trans;[eapply fresh_binding_preserves_below with(id:=(base+2)%nat);[lia|exact Root]|].
   eapply fresh_binding_preserves_below with(id:=base);[lia|exact ProductBind]. }
 destruct(actual_loop_yield_runtime_result remaining iw cfg context lower base step(base+1)%nat[][][][]
 (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner))product_env memory[]target_memory
 0(rows*width)1[]Context(Preserve _ _ Lower)(bind_fresh_lookup _ _ _ _ ProductBind)(Preserve _ _ Step)eq_refl Following)as[flat_fuel Flat].
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw(rows*width)ProductRange),
 (signed_nonnegative_index iw 1 ltac:(lia))in Flat.
 pose proof(lane_counter_tiling_preserves_complete_execution runtime_binding(Z.to_nat width)flat_fuel iw(runtime_arguments_check iw[])
 (ordinary_terminal_loop_body flat_fuel iw cfg context product_env(base+1)%nat[][]
  (fold_right RegionDo body(coalesce_nest_prefix(base+1)%nat inner_upper outer inner)))0(rows*width)1[]memory[]target_memory
 ltac:(lia)ltac:(rewrite Z2Nat.id by lia;lia)ltac:(lia)ltac:(lia)ProductRange eq_refl Flat)as Tiled.
 unfold run_lane_counter_tiled_for,strided_counter_group_body in Tiled;rewrite Z2Nat.id in Tiled by lia.
 replace(rows*width/(width*1))with rows in Tiled by(rewrite Z.mul_1_r,Z.div_mul by lia;reflexivity).
 destruct(run_typed_for(Z.to_nat rows)iw(runtime_arguments_check iw[])_ 0 rows 1[]memory)as[[carried middle]|reason| |reason|reason]eqn:Groups;
 cbn[bind_execution]in Tiled;try discriminate.
 rewrite run_typed_for_zero_iterations in Tiled by nia;injection Tiled as SameCarried SameMemory;subst carried middle.
 assert(Joint:[]=([]:list runtime_binding) /\source_memory=target_memory);[|exact(proj2 Joint)].
 eapply typed_for_invariant_joint_completion with(invariant:=fun group=>0<=group)(index:=0)(upper:=rows)(step:=1);
 [lia|intros;lia| |exact SourceLoop|exact Groups].
 intros group carried current first_out first_memory second_out second_memory Nonnegative Active SourceGroup TargetGroup.
 unfold ordinary_terminal_loop_body in SourceGroup;unfold make_bits in SourceGroup.
 rewrite(normalize_bits_small iw Index group ltac:(apply coalesce_index_well_formed;lia))in SourceGroup.
 destruct(bind_runtime_values env[outer](ScalarBinding(Bits Index group)::carried))as[outer_env|reason| |reason|reason]eqn:OuterBind;
 cbn[bind_execution]in SourceGroup;try discriminate.
 apply coalesce_single_binding in OuterBind;destruct OuterBind as[Carried OuterBind];subst carried.
 assert(OuterPreserve:forall id value,env id=Some value->outer_env id=Some value)by(intros;eapply bind_fresh_preserves_existing;eassumption).
 destruct(actual_loop_yield_runtime_result source_fuel iw cfg context inner_lower inner_upper inner_step inner[][][][]body outer_env current
 first_out first_memory 0 width 1[]Context(OuterPreserve _ _ InnerLower)(OuterPreserve _ _ InnerUpper)(OuterPreserve _ _ InnerStep)eq_refl SourceGroup)
 as[inner_fuel InnerLoop].
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw width ltac:(lia)),(signed_nonnegative_index iw 1 ltac:(lia))in InnerLoop.
 eapply typed_for_invariant_joint_completion with(invariant:=fun offset=>0<=offset)(index:=0)(upper:=width)(step:=1);
 [lia|intros;lia| |exact InnerLoop|exact TargetGroup].
 intros offset values state left left_memory right right_memory OffsetNonnegative OffsetActive SourceIteration TargetIteration.
 unfold ordinary_terminal_loop_body in SourceIteration,TargetIteration;unfold make_bits in SourceIteration,TargetIteration.
 rewrite(normalize_bits_small iw Index offset ltac:(apply coalesce_index_well_formed;lia))in SourceIteration.
 rewrite(normalize_bits_small iw Index(0+width*1*group+1*offset)ltac:(apply coalesce_index_well_formed;nia))in TargetIteration.
 destruct(bind_runtime_values outer_env[inner](ScalarBinding(Bits Index offset)::values))as[source_env|reason| |reason|reason]eqn:InnerBind;
 cbn[bind_execution]in SourceIteration;try discriminate.
 destruct(bind_runtime_values product_env[(base+1)%nat](ScalarBinding(Bits Index(0+width*1*group+1*offset))::values))
 as[counter_env|reason| |reason|reason]eqn:CounterBind;cbn[bind_execution]in TargetIteration;try discriminate.
 apply coalesce_single_binding in InnerBind,CounterBind.
 destruct InnerBind as[Values InnerBind];destruct CounterBind as[_ CounterBind];subst values.
 eapply(coalesce_callback_joint_completion iw cfg context base inner_fuel flat_fuel body outer inner(base+1)%nat inner_upper group offset width
 (0+width*1*group+1*offset)env outer_env source_env counter_env state left left_memory right right_memory Context Body Outer Inner);try eassumption.
 - eapply environments_agree_below_trans;[exact Agreement|eapply fresh_binding_preserves_below with(id:=(base+1)%nat);[lia|exact CounterBind]].
 - eapply bind_fresh_lookup;exact CounterBind.
 - eapply bind_fresh_preserves_existing;[exact CounterBind|apply Preserve;exact InnerUpper].
 - ring.
 - lia.
 - lia.
 - nia.
Qed.
