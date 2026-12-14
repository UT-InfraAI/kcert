(** * Both orders of a carry-free perfect nest as runs of one iteration step (issue #1640).
    [for i < A { for j < B { body } }] runs [interchange_step] over the
    row-major pairs; the interchanged [for j < B { for i < A { body } }] runs the
    same step over the column-major pairs. The step evaluates the straight-line
    body in the environment that binds the two inductions to [(i, j)]; the two
    nests bind them in opposite orders, which agree at every identity. Given the
    per-iteration footprint law and pairwise independence, the final memories
    are [byte_memory_equiv] ([run_iterations_permutation]) and both nests return
    the unchanged environment. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding Structured RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedSameContext execution.TerminalValueLoopExecution execution.OrdinaryLoopResults
 execution.StructuredBodyCorrespondence execution.IterationFootprints memory.RankOneAccess mapping.NestedOwnership
 reindex.IterationPermutation reindex.InterchangeNest reindex.CoalesceNest.
Import ListNotations.
Open Scope Z_scope.

(** The environment of iteration [(i, j)]. *)
Definition interchange_env(env:runtime_environment)(outer inner:nat)(p:nat*nat):runtime_environment:=
 fun x=>if Nat.eqb x inner then Some(ScalarBinding(Bits Index(Z.of_nat(snd p))))
  else if Nat.eqb x outer then Some(ScalarBinding(Bits Index(Z.of_nat(fst p)))) else env x.
Definition interchange_guard(env:runtime_environment)(outer inner rows width:nat)(p:nat*nat):bool:=
 Nat.ltb(fst p)rows&&Nat.ltb(snd p)width&&negb(Nat.eqb outer inner)&&
 match env outer,env inner with None,None=>true|_,_=>false end.
Definition interchange_step iw cfg context body env outer inner rows width(p:nat*nat)(m:byte_memory):execution_outcome byte_memory:=
 if interchange_guard env outer inner rows width p then
  bind_execution(eval_region_in_context(S(region_length body))iw cfg context YieldExit[]body(interchange_env env outer inner p)m)
   (fun '(_,next)=>Returned next)
 else Unsupported "iteration outside the checked nest"%string.

Lemma interchange_guard_spec : forall env outer inner rows width i j,
 interchange_guard env outer inner rows width(i,j)=true<->
 (i<rows)%nat /\(j<width)%nat /\outer<>inner /\env outer=None /\env inner=None.
Proof.
 intros env outer inner rows width i j;unfold interchange_guard;cbn[fst snd].
 destruct(Nat.ltb_spec i rows),(Nat.ltb_spec j width),(Nat.eqb_spec outer inner),(env outer),(env inner);cbn;
 split;intros Hyp;try discriminate;try tauto;destruct Hyp as(?&?&?&?&?);try discriminate;try lia;congruence.
Qed.

Lemma nested_leaf_primitive_region : forall body,nested_leaf_regionb body=true->primitive_regionb body=true.
Proof.
 induction body as[kind ids|instruction following IH];intros Leaf;[reflexivity|].
 cbn in Leaf|-*;apply andb_true_iff in Leaf;destruct Leaf as[Head Tail].
 rewrite(nested_leaf_primitive _ Head),(IH Tail);reflexivity.
Qed.
Lemma nested_leaf_region_void : forall body fuel iw cfg context env memory out final,
 nested_leaf_regionb body=true->
 eval_region_in_context fuel iw cfg context YieldExit[]body env memory=Returned(out,final)->out=[].
Proof.
 induction body as[kind ids|instruction following IH];intros[|fuel]iw cfg context env memory out final Leaf Run;
 cbn[eval_region_in_context]in Run;destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 - apply nested_leaf_end in Leaf;destruct Leaf;subst;cbn[exit_eqb lookup_bindings bind_execution]in Run.
   unfold check_runtime_region_result,check_typed_region_result in Run;cbn in Run;inversion Run;reflexivity.
 - cbn in Leaf;apply andb_true_iff in Leaf;destruct Leaf as[_ Tail].
   destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[local middle]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
   eapply IH;eassumption.
Qed.

(** A body run in an environment agreeing with [interchange_env] is the step. *)
Theorem interchange_body_step : forall iw cfg context bound body env outer inner rows width i j env' fuel memory out final,
 check_execution_context iw context=Returned tt->nested_leaf_regionb body=true->bounded_structured_regionb bound body=true->
 interchange_guard env outer inner rows width(i,j)=true->(forall x,env' x=interchange_env env outer inner(i,j)x)->
 eval_region_in_context fuel iw cfg context YieldExit[]body env' memory=Returned(out,final)->
 out=[] /\interchange_step iw cfg context body env outer inner rows width(i,j)memory=Returned final.
Proof.
 intros iw cfg context bound body env outer inner rows width i j env' fuel memory out final Context Leaf Bounded Guard Agree Run.
 split;[eapply nested_leaf_region_void;eassumption|].
 unfold interchange_step;rewrite Guard.
 pose proof(bounded_region_same_context fuel bound iw cfg context YieldExit[]body env'(interchange_env env outer inner(i,j))memory out final
  Context(fun x _=>Agree x)Bounded Run)as Moved.
 rewrite(primitive_region_fixed_fuel body fuel iw cfg context YieldExit[]_ memory(out,final)(nested_leaf_primitive_region _ Leaf)Moved).
 reflexivity.
Qed.

Lemma interchange_index_bits : forall iw(k:nat)bound,Z.of_nat k<bound->bound<=scalar_half iw Index->
 make_bits iw Index(Z.of_nat k)=Bits Index(Z.of_nat k).
Proof. intros iw k bound K B;unfold make_bits;rewrite normalize_bits_small;[reflexivity|pose proof(index_half_modulus iw);lia]. Qed.

Lemma run_iterations_map : forall(I J:Type)(step:J->byte_memory->execution_outcome byte_memory)(f:I->J)order memory,
 run_iterations step(map f order)memory=run_iterations(fun x=>step(f x))order memory.
Proof.
 intros I J step f order;induction order as[|x rest IH];intros memory;[reflexivity|].
 cbn[map run_iterations];destruct(step(f x)memory);cbn[bind_execution];auto.
Qed.
Lemma row_major_swap : forall A B,row_major_pairs B A=map(fun p:nat*nat=>(snd p,fst p))(column_major_pairs A B).
Proof.
 intros A B;unfold row_major_pairs,column_major_pairs.
 rewrite flat_map_concat_map,flat_map_concat_map,concat_map,map_map.
 f_equal;apply map_ext;intros j;rewrite map_map;reflexivity.
Qed.

(** One loop of the nest, whose callback for iteration [k] is checked by [Bodies]. *)
Lemma nest_loop_core : forall iw cfg context remaining env induction region memory out final(n:Z)
 (run:nat->byte_memory->execution_outcome byte_memory),
 0<=n<scalar_half iw Index->
 (forall k f current next written local,(k<Z.to_nat n)%nat->
  bind_fresh env induction(ScalarBinding(Bits Index(Z.of_nat k)))=Returned local->
  eval_region_in_context f iw cfg context YieldExit[]region local current=Returned(next,written)->
  next=[] /\run k current=Returned written)->
 run_runtime_for remaining iw[](ordinary_terminal_loop_body remaining iw cfg context env induction[][]region)
  (signed_bits iw Index 0)(signed_bits iw Index n)(signed_bits iw Index 1)[]memory=Returned(out,final)->
 run_iterations run(seq 0(Z.to_nat n))memory=Returned final.
Proof.
 intros iw cfg context remaining env induction region memory out final n run Range Bodies Loop.
 assert(Half:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 rewrite(signed_nonnegative_index iw 0 ltac:(lia)),(signed_nonnegative_index iw n Range),(signed_nonnegative_index iw 1 ltac:(lia))in Loop.
 replace n with(Z.of_nat(0+Z.to_nat n))in Loop by lia.
 change 0 with(Z.of_nat 0)in Loop at 1.
 destruct(run_typed_for_iterations runtime_binding(runtime_arguments_check iw[])
  (ordinary_terminal_loop_body remaining iw cfg context env induction[][]region)run(Z.to_nat n)remaining iw 0 memory out final
  eq_refl)as[_ Done];[| |exact Loop|exact Done].
 2:{ cbn;lia. }
 intros k values current next written K Body Values;subst values.
 unfold ordinary_terminal_loop_body in Body.
 rewrite(interchange_index_bits iw k(scalar_half iw Index)ltac:(lia)ltac:(lia))in Body.
 destruct(bind_runtime_values env[induction][ScalarBinding(Bits Index(Z.of_nat k))])as[local|r| |r|r]eqn:Bind;cbn[bind_execution]in Body;try discriminate.
 apply coalesce_single_binding in Bind;destruct Bind as[_ Bind].
 exact(Bodies k remaining current next written local ltac:(lia)Bind Body).
Qed.
Lemma nest_loop_iterations : forall iw cfg context fuel env induction lower upper step region memory out final(n:Z)
 (run:nat->byte_memory->execution_outcome byte_memory),
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index 0))->env step=Some(ScalarBinding(Bits Index 1))->
 env upper=Some(ScalarBinding(Bits Index n))->0<=n<scalar_half iw Index->
 (forall k f current next written local,(k<Z.to_nat n)%nat->
  bind_fresh env induction(ScalarBinding(Bits Index(Z.of_nat k)))=Returned local->
  eval_region_in_context f iw cfg context YieldExit[]region local current=Returned(next,written)->
  next=[] /\run k current=Returned written)->
 eval_region_in_context fuel iw cfg context YieldExit[]
  (RegionDo(ForInstruction lower upper step induction[][][][]region)(RegionEnd YieldExit[]))env memory=Returned(out,final)->
 run_iterations run(seq 0(Z.to_nat n))memory=Returned final.
Proof.
 intros iw cfg context fuel env induction lower upper step region memory out final n run Context Lower Step Upper Range Bodies Run.
 destruct(actual_loop_yield_runtime_result fuel iw cfg context lower upper step induction[][][][]region env memory out final 0 n 1[]
  Context Lower Upper Step eq_refl Run)as[remaining Loop].
 exact(nest_loop_core iw cfg context remaining env induction region memory out final n run Range Bodies Loop).
Qed.
Lemma nest_instruction_iterations : forall iw cfg context fuel env induction lower upper step region memory local final(n:Z)
 (run:nat->byte_memory->execution_outcome byte_memory),
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index 0))->env step=Some(ScalarBinding(Bits Index 1))->
 env upper=Some(ScalarBinding(Bits Index n))->0<=n<scalar_half iw Index->
 (forall k f current next written local,(k<Z.to_nat n)%nat->
  bind_fresh env induction(ScalarBinding(Bits Index(Z.of_nat k)))=Returned local->
  eval_region_in_context f iw cfg context YieldExit[]region local current=Returned(next,written)->
  next=[] /\run k current=Returned written)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (ForInstruction lower upper step induction[][][][]region)env memory=Returned(local,final)->
 local=env /\run_iterations run(seq 0(Z.to_nat n))memory=Returned final.
Proof.
 intros iw cfg context fuel env induction lower upper step region memory local final n run Context Lower Step Upper Range Bodies Run.
 destruct(actual_loop_runtime_result fuel iw cfg context lower upper step induction[][][][]region env memory local final 0 n 1[]
  Context Lower Upper Step eq_refl Run)as[returned[Loop Bind]].
 apply coalesce_empty_binding in Bind;destruct Bind as[-> ->].
 split;[reflexivity|].
 exact(nest_loop_core iw cfg context fuel env induction region memory[]final n run Range Bodies Loop).
Qed.
Lemma yield_only_region_void : forall iw cfg context f instruction env memory next written,
 check_execution_context iw context=Returned tt->
 eval_region_in_context f iw cfg context YieldExit[](RegionDo instruction(RegionEnd YieldExit[]))env memory=Returned(next,written)->next=[].
Proof.
 intros iw cfg context f instruction env memory next written Context Run.
 destruct f as[|f];cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate.
 destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[l m]|r| |r|r];cbn[bind_execution]in Run;try discriminate.
 destruct f as[|f];cbn[eval_region_in_context]in Run;rewrite Context in Run;cbn[bind_execution]in Run;try discriminate.
 cbn[exit_eqb lookup_bindings bind_execution]in Run;unfold check_runtime_region_result,check_typed_region_result in Run;
 cbn in Run;inversion Run;reflexivity.
Qed.

(** Iteration [(i, j)] of either nest: two fresh bindings in either order. *)
Lemma interchange_two_bindings : forall env first second v w local after,
 bind_fresh env first v=Returned local->bind_fresh local second w=Returned after->
 first<>second /\env first=None /\env second=None /\
 forall x,after x=if Nat.eqb x second then Some w else if Nat.eqb x first then Some v else env x.
Proof.
 intros env first second v w local after First Second.
 assert(SecondFresh:local second=None)by(unfold bind_fresh in Second;destruct(local second);[discriminate|reflexivity]).
 assert(Distinct:first<>second).
 { intros Same;subst second;rewrite(bind_fresh_lookup _ _ _ _ First)in SecondFresh;discriminate. }
 split;[exact Distinct|split;[unfold bind_fresh in First;destruct(env first);[discriminate|reflexivity]|split]].
 - rewrite<-(bind_fresh_frame _ _ _ _ second First ltac:(congruence));exact SecondFresh.
 - intros x;destruct(Nat.eqb x second)eqn:X;[apply Nat.eqb_eq in X;subst x;exact(bind_fresh_lookup _ _ _ _ Second)|].
   apply Nat.eqb_neq in X;rewrite(bind_fresh_frame _ _ _ _ x Second X).
   destruct(Nat.eqb x first)eqn:Y;[apply Nat.eqb_eq in Y;subst x;exact(bind_fresh_lookup _ _ _ _ First)|].
   apply Nat.eqb_neq in Y;exact(bind_fresh_frame _ _ _ _ x First Y).
Qed.

(** A nest whose iteration [(k, l)] runs [run (k, l)], for loops over [n] and [p]. *)
Theorem nest_instruction_pairs : forall iw cfg context fuel env first second lower upper step inner_lower inner_upper inner_step body memory local final n p
 (run:nat*nat->byte_memory->execution_outcome byte_memory),
 check_execution_context iw context=Returned tt->
 env lower=Some(ScalarBinding(Bits Index 0))->env step=Some(ScalarBinding(Bits Index 1))->
 env inner_lower=Some(ScalarBinding(Bits Index 0))->env inner_step=Some(ScalarBinding(Bits Index 1))->
 env upper=Some(ScalarBinding(Bits Index n))->env inner_upper=Some(ScalarBinding(Bits Index p))->
 0<=n<scalar_half iw Index->0<=p<scalar_half iw Index->
 (forall k l f current next written after,(k<Z.to_nat n)%nat->(l<Z.to_nat p)%nat->
  first<>second->env first=None->env second=None->
  (forall x,after x=if Nat.eqb x second then Some(ScalarBinding(Bits Index(Z.of_nat l)))
   else if Nat.eqb x first then Some(ScalarBinding(Bits Index(Z.of_nat k))) else env x)->
  eval_region_in_context f iw cfg context YieldExit[]body after current=Returned(next,written)->
  next=[] /\run(k,l)current=Returned written)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (ForInstruction lower upper step first[][][][]
   (RegionDo(ForInstruction inner_lower inner_upper inner_step second[][][][]body)(RegionEnd YieldExit[])))env memory=Returned(local,final)->
 local=env /\run_iterations run(row_major_pairs(Z.to_nat n)(Z.to_nat p))memory=Returned final.
Proof.
 intros iw cfg context fuel env first second lower upper step inner_lower inner_upper inner_step body memory local final n p run
 Context Lower Step InnerLower InnerStep Upper InnerUpper N P Bodies Run.
 pose(row:=fun(k:nat)(current:byte_memory)=>run_iterations run(map(fun l=>(k,l))(seq 0(Z.to_nat p)))current).
 destruct(nest_instruction_iterations iw cfg context fuel env first lower upper step
  (RegionDo(ForInstruction inner_lower inner_upper inner_step second[][][][]body)(RegionEnd YieldExit[]))memory local final n row Context Lower Step Upper N)
 as[Local Rows];[|exact Run|].
 { intros k f current next written outer_env K OuterBind OuterRun.
   assert(Preserve:forall x v,env x=Some v->outer_env x=Some v)by(intros;eapply bind_fresh_preserves_existing;eassumption).
   split;[eapply yield_only_region_void;eassumption|].
   unfold row;rewrite run_iterations_map.
   eapply nest_loop_iterations;[exact Context|apply Preserve;exact InnerLower|apply Preserve;exact InnerStep|apply Preserve;exact InnerUpper|exact P| |exact OuterRun].
   intros l g state after changed inner_env L InnerBind InnerRun.
   destruct(interchange_two_bindings _ _ _ _ _ _ _ OuterBind InnerBind)as[Distinct[FirstFresh[SecondFresh Agree]]].
   exact(Bodies k l g state after changed inner_env K L Distinct FirstFresh SecondFresh Agree InnerRun). }
 split;[exact Local|].
 clear Run.
 unfold row_major_pairs;revert memory Rows;generalize(seq 0(Z.to_nat n))as order;induction order as[|k order IH];intros memory Iterations;
 cbn[flat_map run_iterations]in Iterations|-*;[exact Iterations|].
 rewrite run_iterations_app.
 destruct(row k memory)as[middle|r| |r|r]eqn:Row;cbn[bind_execution]in Iterations;try discriminate.
 unfold row in Row;rewrite Row;cbn[bind_execution];exact(IH middle Iterations).
Qed.

Lemma run_iterations_ext : forall(I:Type)(f g:I->byte_memory->execution_outcome byte_memory)order memory,
 (forall x m,f x m=g x m)->run_iterations f order memory=run_iterations g order memory.
Proof.
 intros I f g order;induction order as[|x rest IH];intros memory Same;[reflexivity|].
 cbn[run_iterations];rewrite Same;destruct(g x memory);cbn[bind_execution];auto.
Qed.

(** ** Main theorem: interchange of a carry-free perfect nest. *)
Theorem interchange_instruction_joint : forall iw cfg context bound source_fuel target_fuel lower upper step outer inner_lower inner_upper inner_step inner body
 env memory rows width reads writes source_local source_memory target_local target_memory,
 check_execution_context iw context=Returned tt->nested_leaf_regionb body=true->bounded_structured_regionb bound body=true->
 env lower=Some(ScalarBinding(Bits Index 0))->env step=Some(ScalarBinding(Bits Index 1))->
 env inner_lower=Some(ScalarBinding(Bits Index 0))->env inner_step=Some(ScalarBinding(Bits Index 1))->
 env upper=Some(ScalarBinding(Bits Index rows))->env inner_upper=Some(ScalarBinding(Bits Index width))->
 0<=rows<scalar_half iw Index->0<=width<scalar_half iw Index->
 iteration_footprint_law(interchange_step iw cfg context body env outer inner(Z.to_nat rows)(Z.to_nat width))reads writes->
 iterations_independent reads writes(row_major_pairs(Z.to_nat rows)(Z.to_nat width))->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
  (ForInstruction lower upper step outer[][][][]
   (RegionDo(ForInstruction inner_lower inner_upper inner_step inner[][][][]body)(RegionEnd YieldExit[])))env memory=Returned(source_local,source_memory)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
  (ForInstruction inner_lower inner_upper inner_step inner[][][][]
   (RegionDo(ForInstruction lower upper step outer[][][][]body)(RegionEnd YieldExit[])))env memory=Returned(target_local,target_memory)->
 source_local=target_local /\byte_memory_equiv source_memory target_memory.
Proof.
 intros iw cfg context bound source_fuel target_fuel lower upper step outer inner_lower inner_upper inner_step inner body env memory rows width
 reads writes source_local source_memory target_local target_memory Context Leaf Bounded Lower Step InnerLower InnerStep Upper InnerUpper Rows Width
 Law Independent Source Target.
 set(run:=interchange_step iw cfg context body env outer inner(Z.to_nat rows)(Z.to_nat width)).
 destruct(nest_instruction_pairs iw cfg context source_fuel env outer inner lower upper step inner_lower inner_upper inner_step body memory
  source_local source_memory rows width run Context Lower Step InnerLower InnerStep Upper InnerUpper Rows Width)as[SourceLocal SourceRun];[|exact Source|].
 { intros k l f current next written after K L Distinct OuterFresh InnerFresh Agree Body.
   eapply(interchange_body_step iw cfg context bound body env outer inner _ _ k l after f current next written Context Leaf Bounded);[|exact Agree|exact Body].
   apply interchange_guard_spec;repeat split;auto. }
 destruct(nest_instruction_pairs iw cfg context target_fuel env inner outer inner_lower inner_upper inner_step lower upper step body memory
  target_local target_memory width rows(fun q=>run(snd q,fst q))Context InnerLower InnerStep Lower Step InnerUpper Upper Width Rows)
 as[TargetLocal TargetRun];[|exact Target|].
 { intros k l f current next written after K L Distinct InnerFresh OuterFresh Agree Body.
   eapply(interchange_body_step iw cfg context bound body env outer inner _ _ l k after f current next written Context Leaf Bounded);[|intros x|exact Body].
   - apply interchange_guard_spec;repeat split;auto.
   - rewrite Agree;unfold interchange_env;cbn[fst snd].
     destruct(Nat.eqb x outer)eqn:X,(Nat.eqb x inner)eqn:Y;auto.
     apply Nat.eqb_eq in X,Y;subst;contradiction. }
 rewrite row_major_swap,run_iterations_map in TargetRun.
 rewrite(run_iterations_ext _ _ run)in TargetRun by(intros[i j]m;reflexivity).
 destruct(run_iterations_permutation run reads writes Law _ _(row_column_permutation(Z.to_nat rows)(Z.to_nat width))
  (row_major_nodup _ _)Independent memory source_memory SourceRun)as[other[Other Equiv]].
 rewrite TargetRun in Other;injection Other as Same;subst other.
 split;[congruence|exact Equiv].
Qed.
