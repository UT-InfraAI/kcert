(** * Steps of the scratch-free RNN source (M11, B3): the two-way load [st_choose]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun RnnSourceTemplate RnnSerialTemplate.
Import ListNotations.
Open Scope Z_scope.

Section Steps.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

(** One branch: a load and its yield. *)
Lemma st_branch_run : forall fuel env memory vals final x v i descriptor extent position w,
  eval_region_in_context fuel Index64 cfg context YieldExit [rt_float]
    (RegionDo (LoadInstruction x v [i]) (RegionEnd YieldExit [x])) env memory=Returned (vals,final) ->
  rs_view cfg context ReadAccess memory descriptor extent -> 0<=position<extent ->
  env v=Some (FloatingMemrefBinding Binary32 descriptor) -> env i=Some (ScalarBinding (Bits Index position)) ->
  word_at memory (view_allocation descriptor) position (flat_store_bytes cfg w) -> rs_valid w ->
  vals=[rs_word_binding w] /\ final=memory.
Proof.
  intros fuel env memory vals final x v i descriptor extent position w Run R Range Hv Hi At Valid.
  rs_head Run.
  destruct (rs_load _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ _ I R Range Hv Hi At Valid) as [B ->];clear I.
  exact (rs_yield _ _ _ _ _ _ _ _ _ _ Context Run (tc_fresh _ _ _ _ B)).
Qed.

(** The two-way load: the branch the condition word selects. *)
Lemma st_choose_run : forall fuel env memory local next result c z x0 v0 i0 x1 v1 i1
  (D0 D1:memref_descriptor) e0 e1 p0 p1 w0 w1,
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (st_choose result c x0 v0 i0 x1 v1 i1) env memory=Returned (local,next) ->
  env c=Some (ScalarBinding (Bits (Integer W1) z)) ->
  scalar_arguments_check Index64 [Integer W1] [Bits (Integer W1) z]=true ->
  (z<>0 -> rs_view cfg context ReadAccess memory D0 e0 /\ 0<=p0<e0 /\ env v0=Some (FloatingMemrefBinding Binary32 D0) /\
    env i0=Some (ScalarBinding (Bits Index p0)) /\ word_at memory (view_allocation D0) p0 (flat_store_bytes cfg w0) /\ rs_valid w0) ->
  (z=0 -> rs_view cfg context ReadAccess memory D1 e1 /\ 0<=p1<e1 /\ env v1=Some (FloatingMemrefBinding Binary32 D1) /\
    env i1=Some (ScalarBinding (Bits Index p1)) /\ word_at memory (view_allocation D1) p1 (flat_store_bytes cfg w1) /\ rs_valid w1) ->
  bind_fresh env result (rs_word_binding (if z=?0 then w1 else w0))=Returned local /\ next=memory.
Proof.
  intros fuel env memory local next result c z x0 v0 i0 x1 v1 i1 D0 D1 e0 e1 p0 p1 w0 w1 I Hc Check Yes No.
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution st_choose] in I.
  unfold lookup_scalar in I;rewrite Hc in I;cbn [bind_execution] in I.
  unfold bind_instruction_results,eval_runtime_if,eval_typed_if in I;rewrite Check in I.
  unfold check_typed_region_result in I.
  destruct (z=?0) eqn:Z.
  - apply Z.eqb_eq in Z;destruct (No Z) as [R [Range [Hv [Hi [At Valid]]]]].
    destruct (eval_region_in_context _ _ _ _ _ _ _ env memory) as [[vals m]|r| |r|r] eqn:Run;cbn [bind_execution] in I;try discriminate.
    destruct (st_branch_run _ _ _ _ _ _ _ _ _ _ _ _ Run R Range Hv Hi At Valid) as [-> ->].
    destruct (runtime_arguments_check _ _ _);cbn [bind_execution bind_runtime_values] in I;[|discriminate].
    destruct (bind_fresh env result _) as [l| | | |] eqn:B;cbn [bind_execution] in I;try discriminate.
    injection I as <- <-;split;reflexivity.
  - assert (NZ:z<>0) by (intro E;subst;discriminate).
    destruct (Yes NZ) as [R [Range [Hv [Hi [At Valid]]]]].
    destruct (eval_region_in_context _ _ _ _ _ _ _ env memory) as [[vals m]|r| |r|r] eqn:Run;cbn [bind_execution] in I;try discriminate.
    destruct (st_branch_run _ _ _ _ _ _ _ _ _ _ _ _ Run R Range Hv Hi At Valid) as [-> ->].
    destruct (runtime_arguments_check _ _ _);cbn [bind_execution bind_runtime_values] in I;[|discriminate].
    destruct (bind_fresh env result _) as [l| | | |] eqn:B;cbn [bind_execution] in I;try discriminate.
    injection I as <- <-;split;reflexivity.
Qed.
End Steps.
