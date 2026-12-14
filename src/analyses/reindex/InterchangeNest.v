(** * Interchange of a carry-free perfect nest up to memory equivalence (issue #1640).
    [for i < A { for j < B { body } }] becomes [for j < B { for i < A { body } }].
    Both runs are [run_iterations] of one per-iteration step, in row-major and in
    column-major order. If the step satisfies [iteration_footprint_law] and distinct
    iterations are independent, [run_iterations_permutation] gives equivalent final
    memories. The body is straight-line, so each iteration needs a fixed fuel. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding Structured RuntimeStructured StructuredIR TypedLoopResultComparison.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.TerminalValueLoopExecution execution.OrdinaryLoopResults
 execution.StructuredFuelTransport execution.StructuredBodyCorrespondence memory.RankOneAccess rewrite.AdmittedReplacement
 reindex.IterationPermutation.
Import ListNotations.
Open Scope Z_scope.

Definition interchange_runtime_instruction instruction : option structured_instruction :=
 match instruction with
 |ForInstruction lower upper step outer[][][][]
   (RegionDo(ForInstruction inner_lower inner_upper inner_step inner[][][][]body)(RegionEnd YieldExit[]))=>
  Some(ForInstruction inner_lower inner_upper inner_step inner[][][][]
   (RegionDo(ForInstruction lower upper step outer[][][][]body)(RegionEnd YieldExit[])))
 |_=>None end.

(** ** Straight-line bodies need a fixed fuel. *)
Fixpoint primitive_regionb region := match region with
 |RegionEnd _ _=>true
 |RegionDo instruction following=>primitive_instruction instruction&&primitive_regionb following end.
Fixpoint region_length region:nat := match region with RegionEnd _ _=>0|RegionDo _ following=>S(region_length following)end.
Lemma primitive_instruction_fuel_free : forall iw cfg context first_fuel second_fuel first_run second_run instruction env memory,
 primitive_instruction instruction=true->
 eval_instruction_in_context iw cfg context first_fuel first_run instruction env memory=
 eval_instruction_in_context iw cfg context second_fuel second_run instruction env memory.
Proof. intros iw cfg context first_fuel second_fuel first_run second_run instruction env memory Primitive;destruct instruction;cbn in Primitive;try discriminate;reflexivity. Qed.
Theorem primitive_region_fixed_fuel : forall region fuel iw cfg context expected types env memory result,
 primitive_regionb region=true->
 eval_region_in_context fuel iw cfg context expected types region env memory=Returned result->
 eval_region_in_context(S(region_length region))iw cfg context expected types region env memory=Returned result.
Proof.
 induction region as[kind ids|instruction following IH];intros[|fuel]iw cfg context expected types env memory result Primitive Run.
 - cbn[eval_region_in_context]in Run;destruct(check_execution_context iw context)as[[]|r| |r|r];discriminate.
 - cbn[region_length eval_region_in_context]in Run|-*;exact Run.
 - cbn[eval_region_in_context]in Run;destruct(check_execution_context iw context)as[[]|r| |r|r];discriminate.
 - cbn[primitive_regionb]in Primitive;apply andb_true_iff in Primitive;destruct Primitive as[Head Tail].
   cbn[region_length];remember(S(region_length following))as n eqn:N.
   cbn[eval_region_in_context]in Run|-*.
   destruct(check_execution_context iw context)as[[]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   erewrite(primitive_instruction_fuel_free iw cfg context _ fuel _(eval_region_in_context fuel iw cfg context)instruction env memory Head).
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local middle]|r| |r|r];cbn[bind_execution]in Run|-*;try discriminate.
   subst n;exact(IH fuel iw cfg context expected types local middle result Tail Run).
Qed.

(** ** Runs of carry-free loops as [run_iterations]. *)
Lemma run_iterations_app : forall I(step:I->byte_memory->execution_outcome byte_memory)first second memory,
 run_iterations step(first++second)memory=bind_execution(run_iterations step first memory)(fun middle=>run_iterations step second middle).
Proof.
 intros I step first;induction first as[|x rest IH];intros second memory;cbn[app run_iterations];[reflexivity|].
 destruct(step x memory)as[next|r| |r|r];cbn[bind_execution];auto.
Qed.

(** A carry-free counted loop over [k, k+n) whose callback agrees with [step] is a [run_iterations]. *)
Theorem run_typed_for_iterations : forall A(check:list A->bool)(body:typed_loop_body A)(step:nat->byte_memory->execution_outcome byte_memory)
 n fuel iw k memory out final,
 check []=true->
 (forall j values current next written,(k<=j<k+n)%nat->body(Z.of_nat j)values current=Returned(next,written)->values=[]->
  next=[] /\step j current=Returned written)->
 Z.of_nat(k+n)<scalar_half iw Index->
 run_typed_for fuel iw check body(Z.of_nat k)(Z.of_nat(k+n))1[]memory=Returned(out,final)->
 out=[] /\run_iterations step(seq k n)memory=Returned final.
Proof.
 intros A check body step n;induction n as[|n IH];intros fuel iw k memory out final Empty Bodies Half Run.
 - rewrite Nat.add_0_r in Run;rewrite run_typed_for_zero_iterations in Run by lia;inversion Run;subst;split;reflexivity.
 - destruct fuel as[|fuel];cbn[run_typed_for]in Run;rewrite(proj2(Z.ltb_lt(Z.of_nat k)(Z.of_nat(k+S n)))ltac:(lia))in Run;[discriminate|].
   destruct(signed_index_rangeb iw(Z.of_nat k+1));[|discriminate].
   unfold check_typed_region_result in Run.
   destruct(body(Z.of_nat k)[]memory)as[[next middle]|r| |r|r]eqn:Head;cbn[bind_execution]in Run;try discriminate.
   destruct(Bodies k[]memory next middle ltac:(lia)Head eq_refl)as[Next Step];subst next.
   rewrite Empty in Run;cbn[bind_execution]in Run.
   replace(Z.of_nat k+1)with(Z.of_nat(S k))in Run by lia;replace(k+S n)%nat with(S k+n)%nat in Run by lia.
   destruct(IH fuel iw(S k)middle out final Empty ltac:(intros j values current next written Range Body Values;exact(Bodies j values current next written ltac:(lia)Body Values))ltac:(lia)Run)as[Out Rest].
   split;[exact Out|];cbn[seq run_iterations];rewrite Step;cbn[bind_execution];exact Rest.
Qed.

Definition row_major_pairs(A B:nat):list(nat*nat):=flat_map(fun i=>map(fun j=>(i,j))(seq 0 B))(seq 0 A).
Definition column_major_pairs(A B:nat):list(nat*nat):=flat_map(fun j=>map(fun i=>(i,j))(seq 0 A))(seq 0 B).
Lemma row_major_in : forall A B i j,In(i,j)(row_major_pairs A B)<->(i<A /\j<B)%nat.
Proof.
 intros A B i j;unfold row_major_pairs;rewrite in_flat_map;split.
 - intros[x[X Y]];apply in_map_iff in Y;destruct Y as[y[Same Y]];inversion Same;subst;apply in_seq in X,Y;lia.
 - intros[I J];exists i;split;[apply in_seq;lia|apply in_map_iff;exists j;split;[reflexivity|apply in_seq;lia]].
Qed.
Lemma column_major_in : forall A B i j,In(i,j)(column_major_pairs A B)<->(i<A /\j<B)%nat.
Proof.
 intros A B i j;unfold column_major_pairs;rewrite in_flat_map;split.
 - intros[x[X Y]];apply in_map_iff in Y;destruct Y as[y[Same Y]];inversion Same;subst;apply in_seq in X,Y;lia.
 - intros[I J];exists j;split;[apply in_seq;lia|apply in_map_iff;exists i;split;[reflexivity|apply in_seq;lia]].
Qed.
Lemma flat_map_pairs_nodup : forall(outer inner:list nat)(pair:nat->nat->nat*nat),NoDup outer->NoDup inner->
 (forall a b c d,pair a b=pair c d->a=c /\b=d)->NoDup(flat_map(fun x=>map(pair x)inner)outer).
Proof.
 intros outer inner pair Outer Inner Injective;induction Outer as[|x rest NotIn Rest IH];cbn[flat_map];[constructor|].
 apply NoDup_app;[|exact IH|].
 - clear IH Rest NotIn;induction Inner as[|y ys Out Ys IHys];cbn[map];constructor;[|exact IHys].
   intros In';apply in_map_iff in In';destruct In' as[z[Same Z]];apply Injective in Same;destruct Same as[_ ->];contradiction.
 - intros p Left Right;apply in_map_iff in Left;destruct Left as[y[Same _]];subst p.
   apply in_flat_map in Right;destruct Right as[z[Z Y]];apply in_map_iff in Y;destruct Y as[w[Same _]].
   apply Injective in Same;destruct Same;subst;contradiction.
Qed.
Theorem row_column_permutation : forall A B,Permutation(row_major_pairs A B)(column_major_pairs A B).
Proof.
 intros A B;apply NoDup_Permutation.
 - apply flat_map_pairs_nodup;[apply seq_NoDup|apply seq_NoDup|intros a b c d Same;inversion Same;auto].
 - apply flat_map_pairs_nodup;[apply seq_NoDup|apply seq_NoDup|intros a b c d Same;inversion Same;auto].
 - intros[i j];rewrite row_major_in,column_major_in;reflexivity.
Qed.
Lemma row_major_nodup : forall A B,NoDup(row_major_pairs A B).
Proof. intros;apply flat_map_pairs_nodup;[apply seq_NoDup|apply seq_NoDup|intros a b c d Same;inversion Same;auto]. Qed.

(** Nested carry-free loops: the outer callback runs the inner loop for each row. *)
Theorem nested_run_iterations : forall A(check:list A->bool)(outer:typed_loop_body A)(step:nat*nat->byte_memory->execution_outcome byte_memory)
 rows width fuel iw memory out final,
 check []=true->
 (forall i values current next written,(i<rows)%nat->outer(Z.of_nat i)values current=Returned(next,written)->values=[]->
  next=[] /\run_iterations step(map(fun j=>(i,j))(seq 0 width))current=Returned written)->
 Z.of_nat rows<scalar_half iw Index->
 run_typed_for fuel iw check outer 0(Z.of_nat rows)1[]memory=Returned(out,final)->
 out=[] /\run_iterations step(row_major_pairs rows width)memory=Returned final.
Proof.
 intros A check outer step rows width fuel iw memory out final Empty Rows Half Run.
 pose(row:=fun(i:nat)(current:byte_memory)=>run_iterations step(map(fun j=>(i,j))(seq 0 width))current).
 destruct(run_typed_for_iterations A check outer row rows fuel iw 0 memory out final Empty
  ltac:(intros j values current next written Range Body Values;exact(Rows j values current next written ltac:(lia)Body Values))ltac:(cbn;lia)Run)as[Out Iterations].
 split;[exact Out|].
 unfold row_major_pairs;clear Run Rows.
 revert memory Iterations;generalize(seq 0 rows)as order;induction order as[|k order IH];intros memory Iterations;
 cbn[flat_map run_iterations]in Iterations|-*;[exact Iterations|].
 rewrite run_iterations_app.
 destruct(row k memory)as[middle|r| |r|r]eqn:Row;cbn[bind_execution]in Iterations;try discriminate.
 unfold row in Row;rewrite Row;cbn[bind_execution];exact(IH middle Iterations).
Qed.
