(** * Phase B's source iterations moved to the kernel's thread context and memory headers (#1639 step 4, srcB part 2).
    The source iterations of one group ([states k] to [states (S k)], PlanSrcB1) run on caller memory (all allocations
    global) in the source context. GroupContext.global_region_context moves each run to the kernel thread's context
    (identity-free body). Frame.region_frame then moves it to [gp_sigB k]: the memory whose allocations present in
    [states 0] (the caller allocations [Sa]) are the source's and whose other allocations are [fz]'s. [gp_sigB] is
    defined by the kernel-context runs themselves, so no extensionality is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
From Kcert.Analyses.groupmap Require Import GroupContext.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Frame.
Import ListNotations.
Open Scope Z_scope.

Section SigB.
Variables (cfg:byte_memory_config) (sctx kctx:thread_execution_context).
Hypothesis Sctx : check_execution_context Index64 sctx = Returned tt.
Hypothesis Kctx : check_execution_context Index64 kctx = Returned tt.
Variables (sfuel:nat) (body:structured_region) (ind:nat) (local:runtime_environment) (k0:Z) (n:nat).
Variables (states:nat -> byte_memory) (fz:byte_memory).
Local Notation Ls k := (gp_extend local ind (ScalarBinding (Bits Index (k0 + Z.of_nat k)))).
Hypothesis Free : gp_identity_freeb body = true.
Hypothesis Runs : forall k, (k < n)%nat ->
  eval_region_in_context sfuel Index64 cfg sctx YieldExit [] body (Ls k) (states k) = Returned ([], states (S k)).
Hypothesis Pres : forall k, (k < n)%nat -> existing_bindings_preserved local (Ls k).
Hypothesis G0 : memory_global_domains (states 0%nat).
(** The caller allocations: those of the source memory. *)
Definition gp_Sa (id:nat) : Prop := states 0%nat id <> None.
Hypothesis Views : frame_views local gp_Sa body.

Definition gp_sig0 : byte_memory := fun id => match states 0%nat id with Some a => Some a | None => fz id end.
Fixpoint gp_sigB (k:nat) : byte_memory :=
  match k with
  | O => gp_sig0
  | S j => match eval_region_in_context sfuel Index64 cfg kctx YieldExit [] body (Ls j) (gp_sigB j) with
           | Returned (_, m') => m' | _ => gp_sigB j end
  end.

Theorem gp_sigB_spec : forall k, (k <= n)%nat ->
  frame_agree gp_Sa (states k) (gp_sigB k) /\ (forall id, ~ gp_Sa id -> gp_sigB k id = fz id) /\
  (forall id, ~ gp_Sa id -> states k id = states 0%nat id) /\ memory_global_domains (states k) /\
  (forall j, (j < k)%nat ->
     eval_region_in_context sfuel Index64 cfg kctx YieldExit [] body (Ls j) (gp_sigB j) = Returned ([], gp_sigB (S j))).
Proof.
  induction k as [|k IH]; intros Hk.
  - split; [intros id S; unfold allocation_agree; cbn [gp_sigB]; unfold gp_sig0; destruct (states 0%nat id) as [a|] eqn:E0; [apply allocation_equiv_refl|exfalso; apply S; exact E0]|].
    split; [intros id NS; cbn [gp_sigB]; unfold gp_sig0; destruct (states 0%nat id) as [a|] eqn:E; [exfalso; apply NS; unfold gp_Sa; rewrite E; discriminate|reflexivity]|].
    split; [reflexivity|split; [exact G0|intros j Hj; lia]].
  - destruct (IH ltac:(lia)) as [A [Off [OffS [G R]]]].
    destruct (global_region_context sfuel Index64 cfg sctx kctx YieldExit [] body (Ls k) (states k) [] (states (S k))
      Sctx Kctx Free G (Runs k ltac:(lia))) as [KRun G'].
    destruct (region_frame Index64 cfg kctx local gp_Sa Kctx sfuel YieldExit [] body (Ls k) (states k) (gp_sigB k) []
      (states (S k)) Views (Pres k ltac:(lia)) A KRun) as [n' [E [A' O']]].
    assert (Sig : gp_sigB (S k) = n') by (cbn [gp_sigB]; rewrite E; reflexivity).
    split; [rewrite Sig; exact A'|].
    split; [intros id NS; rewrite Sig; destruct (O' id NS) as [_ ->]; exact (Off id NS)|].
    split; [intros id NS; destruct (O' id NS) as [-> _]; exact (OffS id NS)|].
    split; [exact G'|].
    intros j Hj; destruct (Nat.eq_dec j k) as [->|Ne]; [rewrite Sig; exact E|exact (R j ltac:(lia))].
Qed.
End SigB.
