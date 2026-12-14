(** * Generic [mem_agree] of the transported source states (#1639 step 4, srcA / srcB).
    [gp_sig_mem_agree]: in PlanSrcB2's setting (any phase body), [gp_sigB .. k] agrees with every kernel memory [m]
    that has the kernel's headers and [fz]'s cells on [Reads] ([GroupRedirect.rmem]'s [mem_agree Reads]), given
    - the source states have the caller memory [M0]'s headers ([Hdr0]; PlanSrcB4) and [M0] is a sub-memory of the
      kernel memory ([Sub]; StageFinal.prepared_memory: kernel memory = listed_memory (entries ++ rest));
    - [fz] has the kernel memory's headers;
    - on the caller allocations in [Reads], every source state has [fz]'s cells ([RCells]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext MemoryEquivalence AddressBinding.
From Kcert.Analyses.memory Require Import GlobalMemoryContext ElementwiseMemoryHeaders.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect.
From Kcert.Analyses.groupmap Require Import GroupContext.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Frame PlanSrcB2 PlanSrcB4.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_loc_of_cell : forall x y id z, mem_hdr x id = mem_hdr y id -> phase_cell x id z = phase_cell y id z ->
  mem_loc x id z = mem_loc y id z.
Proof.
  intros x y id z H C; unfold mem_hdr, mem_loc, phase_cell in *.
  destruct (x id), (y id); cbn in *; try discriminate; [rewrite C; reflexivity|reflexivity].
Qed.

(** PlanSrcB2's [Views] for any body: its views are bound in [E0] (so in [local]) to caller allocations. *)
Lemma gp_frame_views_of : forall (E0 local:runtime_environment) (states:nat -> byte_memory) (M0:byte_memory) body,
  existing_bindings_preserved E0 local -> memory_headers_equal M0 (states 0%nat) ->
  (forall v, In v (gp_load_views body) \/ In v (gp_store_views body) ->
     exists b d, E0 v = Some b /\ runtime_view_layout b = Some d /\ M0 (view_allocation d) <> None) ->
  frame_views local (gp_Sa states) body.
Proof.
  intros E0 local states M0 body P H V.
  assert (One : forall v, In v (gp_load_views body) \/ In v (gp_store_views body) ->
            exists b d, local v = Some b /\ runtime_view_layout b = Some d /\ gp_Sa states (view_allocation d)).
  { intros v I; destruct (V v I) as [b [d [B [L M]]]]; exists b, d; split; [exact (P v b B)|split; [exact L|]].
    unfold gp_Sa; intro N; apply M; specialize (H (view_allocation d)); rewrite N in H.
    destruct (M0 (view_allocation d)); [discriminate|reflexivity]. }
  split; intros v I; [exact (One v (or_introl I))|exact (One v (or_intror I))].
Qed.

Section MemAgree.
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
Hypothesis Views : frame_views local (gp_Sa states) body.
Variables (memory M0:byte_memory) (Reads:nat -> Prop).
Hypothesis Hdr0 : memory_headers_equal M0 (states 0%nat).
Hypothesis Sub : forall id, M0 id <> None -> M0 id = memory id.
Hypothesis Hfz : memory_headers_equal memory fz.
Hypothesis RCells : forall k id z, (k <= n)%nat -> Reads id -> gp_Sa states id ->
  phase_cell (states k) id z = phase_cell fz id z.
Local Notation sig := (gp_sigB cfg kctx sfuel body ind local k0 states fz).

Theorem gp_sig_hdr : forall k, (k <= n)%nat -> forall id, mem_hdr (sig k) id = mem_hdr memory id.
Proof.
  intros k Hk id.
  destruct (gp_sigB_spec cfg sctx kctx Sctx Kctx sfuel body ind local k0 n states fz Free Runs Pres G0 Views k Hk)
    as [A [Off _]].
  assert (SH : memory_headers_equal (states 0%nat) (states k)).
  { apply (gp_states_headers cfg sctx body states n); [|exact Hk].
    intros j Hj; exists sfuel, (Ls j); exact (Runs j Hj). }
  destruct (states 0%nat id) as [a0|] eqn:S0.
  - assert (Sa : gp_Sa states id) by (unfold gp_Sa; rewrite S0; discriminate).
    pose proof (A id Sa) as Ag; unfold allocation_agree in Ag.
    assert (E1 : mem_hdr (sig k) id = mem_hdr (states k) id).
    { unfold mem_hdr; destruct (states k id), (sig k id); try contradiction; [|reflexivity].
      destruct Ag as [Hh _]; cbn; rewrite Hh; reflexivity. }
    rewrite E1; unfold mem_hdr; rewrite <- (SH id), <- (Hdr0 id).
    assert (M : M0 id <> None) by (intro N; specialize (Hdr0 id); rewrite N, S0 in Hdr0; discriminate).
    rewrite (Sub id M); reflexivity.
  - assert (NS : ~ gp_Sa states id) by (unfold gp_Sa; rewrite S0; tauto).
    unfold mem_hdr; rewrite (Off id NS); symmetry; exact (Hfz id).
Qed.

Theorem gp_sig_mem_agree : forall k m, (k <= n)%nat -> memory_headers_equal memory m ->
  (forall id z, Reads id -> phase_cell m id z = phase_cell fz id z) -> mem_agree Reads (sig k) m.
Proof.
  intros k m Hk Hm MC.
  assert (H : forall id, mem_hdr (sig k) id = mem_hdr m id)
    by (intros id; rewrite (gp_sig_hdr k Hk id); exact (Hm id)).
  split; [exact H|].
  intros id z R; apply gp_loc_of_cell; [exact (H id)|]; rewrite (MC id z R).
  destruct (gp_sigB_spec cfg sctx kctx Sctx Kctx sfuel body ind local k0 n states fz Free Runs Pres G0 Views k Hk)
    as [A [Off _]].
  destruct (states 0%nat id) as [a0|] eqn:S0.
  - assert (Sa : gp_Sa states id) by (unfold gp_Sa; rewrite S0; discriminate).
    rewrite <- (RCells k id z Hk R Sa).
    pose proof (A id Sa) as Ag; unfold allocation_agree in Ag; unfold phase_cell.
    destruct (states k id), (sig k id); try contradiction; [|reflexivity].
    destruct Ag as [_ Hc]; symmetry; exact (Hc z).
  - assert (NS : ~ gp_Sa states id) by (unfold gp_Sa; rewrite S0; tauto).
    unfold phase_cell; rewrite (Off id NS); reflexivity.
Qed.
End MemAgree.
