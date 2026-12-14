(** * The producer's trailing stores of one group (#1639).
    The producer of [fuse.same_group] ends each group body with stores of several intermediates
    ([mean], [denom]) at the group's own index [o]. [stores_run] reads these stores as a chain of
    memory states. With distinct allocations, each intermediate is touched by exactly its own store. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameGroupEffect.
Import ListNotations.
Open Scope Z_scope.

Definition list_region (l:list structured_instruction) := fold_right RegionDo (RegionEnd YieldExit []) l.
Definition store_instrs (ps:list (nat*nat)) o := map (fun p=>StoreInstruction (fst p) (snd p) [o]) ps.

Theorem list_region_returned : forall l fuel iw cfg context env memory values final,
  check_execution_context iw context=Returned tt ->
  eval_region_in_context fuel iw cfg context YieldExit [] (list_region l) env memory=Returned (values,final) ->
  exists remaining local,eval_instruction_prefix fuel iw cfg context l env memory=Returned (remaining,(local,final)).
Proof.
  intros l fuel iw cfg context env memory values final Context Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [remaining [local [state [Prefix Tail]]]].
  destruct remaining as [|rest];cbn [eval_region_in_context] in Tail;rewrite Context in Tail;cbn [bind_execution] in Tail;
  [discriminate|].
  cbn [exit_eqb lookup_bindings bind_execution] in Tail.
  unfold check_runtime_region_result,check_typed_region_result in Tail;cbn in Tail.
  injection Tail as _ <-;exists (S rest),local;exact Prefix.
Qed.

Fixpoint stores_run iw cfg ctx (env:runtime_environment) (ps:list (nat*nat)) (k:Z) (m m':byte_memory) : Prop :=
  match ps with
  | []=>m'=m
  | p::rest=>exists b val mid,env (fst p)=Some b /\ lookup_binding env (snd p)=Returned val /\
      eval_runtime_memref_store iw cfg ctx m b [make_bits iw Index k] val=Returned mid /\
      stores_run iw cfg ctx env rest k mid m'
  end.

Theorem store_instrs_run : forall ps o k fuel iw cfg context env memory remaining local final,
  check_execution_context iw context=Returned tt ->
  env o=Some (ScalarBinding (make_bits iw Index k)) ->
  eval_instruction_prefix fuel iw cfg context (store_instrs ps o) env memory=Returned (remaining,(local,final)) ->
  local=env /\ stores_run iw cfg (execution_access_context context) env ps k memory final.
Proof.
  induction ps as [|p rest IH];intros o k fuel iw cfg context env memory remaining local final Context Index Run.
  - cbn in Run;injection Run as _ <- <-;split;reflexivity.
  - cbn [store_instrs map eval_instruction_prefix] in Run;rewrite Context in Run;cbn [bind_execution] in Run.
    destruct fuel as [|f];[discriminate|].
    unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
    destruct (lookup_runtime_view env (fst p)) as [b|r| |r|r] eqn:Lb;cbn [bind_execution] in Run;try discriminate.
    destruct (lookup_binding env (snd p)) as [val|r| |r|r] eqn:Lv;cbn [bind_execution] in Run;try discriminate.
    cbn [lookup_scalars] in Run;rewrite Index in Run;cbn [bind_execution] in Run.
    destruct (eval_runtime_memref_store _ _ _ memory b _ val) as [mid|r| |r|r] eqn:St;cbn [bind_execution] in Run;
    try discriminate.
    change (fold_right _ _ _) with (store_instrs rest o) in Run.
    destruct (IH o k f iw cfg context env mid remaining local final Context Index Run) as [-> Rest].
    split;[reflexivity|].
    assert (Eb:env (fst p)=Some b).
    { unfold lookup_runtime_view in Lb;destruct (env (fst p)) as [[]|];try discriminate;injection Lb as <-;reflexivity. }
    exists b,val,mid;auto.
Qed.

Section Stores.
Variables (iw:index_width) (cfg:byte_memory_config) (ctx:access_context) (env:runtime_environment) (k:Z).

Definition stores_views (ps:list (nat*nat)) (Tl:list (runtime_binding*memref_descriptor)) :=
  Forall2 (fun p bd=>env (fst p)=Some (fst bd) /\ runtime_view_layout (fst bd)=Some (snd bd)) ps Tl.
Definition t_allocs (Tl:list (runtime_binding*memref_descriptor)) := map (fun bd=>view_allocation (snd bd)) Tl.

Theorem stores_frame : forall ps Tl m m',stores_views ps Tl -> stores_run iw cfg ctx env ps k m m' ->
  forall id,~In id (t_allocs Tl) -> m' id=m id.
Proof.
  induction ps as [|p rest IH];intros Tl m m' Views Run id NotIn;cbn in Run;[subst;reflexivity|].
  inversion Views as [|p' bd rest' Tl' [Eb Layout] Views'];subst.
  destruct Run as [b [val [mid [Eb' [_ [Store Rest]]]]]].
  rewrite Eb in Eb';injection Eb' as <-.
  rewrite (IH _ _ _ Views' Rest id ltac:(intro H;apply NotIn;right;exact H)).
  eapply runtime_store_other;[exact Layout|exact Store|intro E;apply NotIn;left;symmetry;exact E].
Qed.

Theorem stores_hdr : forall ps Tl m m',stores_views ps Tl -> stores_run iw cfg ctx env ps k m m' ->
  forall id,mem_hdr m' id=mem_hdr m id.
Proof.
  induction ps as [|p rest IH];intros Tl m m' Views Run id;cbn in Run;[subst;reflexivity|].
  inversion Views as [|p' bd rest' Tl' [Eb Layout] Views'];subst.
  destruct Run as [b [val [mid [Eb' [_ [Store Rest]]]]]].
  rewrite Eb in Eb';injection Eb' as <-.
  rewrite (IH _ _ _ Views' Rest id).
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store) as [o [a [t [bits [_ [A [_ [_ [_ ->]]]]]]]]].
  apply store_hdr;exact A.
Qed.

(** Each intermediate's allocation sees exactly its own store. *)
Theorem stores_slot : forall ps Tl m m',stores_views ps Tl -> NoDup (t_allocs Tl) ->
  stores_run iw cfg ctx env ps k m m' ->
  forall n p bd,nth_error ps n=Some p -> nth_error Tl n=Some bd ->
  exists val mid1 mid2,lookup_binding env (snd p)=Returned val /\
    mid1 (view_allocation (snd bd))=m (view_allocation (snd bd)) /\
    eval_runtime_memref_store iw cfg ctx mid1 (fst bd) [make_bits iw Index k] val=Returned mid2 /\
    m' (view_allocation (snd bd))=mid2 (view_allocation (snd bd)).
Proof.
  induction ps as [|q rest IH];intros Tl m m' Views Distinct Run n p bd Np Nt;[destruct n;discriminate|].
  inversion Views as [|q' bd0 rest' Tl' [Eb Layout] Views'];subst.
  cbn [t_allocs map] in Distinct;inversion Distinct as [|a0 l0 NotIn Distinct'];subst.
  destruct Run as [b [val [mid [Eb' [Lv [Store Rest]]]]]].
  rewrite Eb in Eb';injection Eb' as <-.
  destruct n as [|n].
  - injection Np as <-;injection Nt as <-.
    exists val,m,mid;split;[exact Lv|split;[reflexivity|split;[exact Store|]]].
    exact (stores_frame _ _ _ _ Views' Rest _ NotIn).
  - cbn in Np,Nt.
    destruct (IH Tl' mid m' Views' Distinct' Rest n p bd Np Nt) as [v [mid1 [mid2 [L [Same [St After]]]]]].
    exists v,mid1,mid2;split;[exact L|split;[|split;[exact St|exact After]]].
    rewrite Same;eapply runtime_store_other;[exact Layout|exact Store|].
    intro E;apply NotIn;rewrite <-E;apply in_map_iff;exists bd;split;[reflexivity|eapply nth_error_In;exact Nt].
Qed.
End Stores.
