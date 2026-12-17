(** * Derived Theory for Hopper Dynamic TMA Descriptor Mutation ([tensormap.replace])

    Zero-axiom proofs ([Closed under the global context]) over
    [Kcert.Spec.target.TmaTensormapReplace]:
    1. 64B/128B slot alignment and descriptor field-update validity preservation;
    2. Trace composition ([tensormap_exec_app]), slot preservation, and race monotonicity;
    3. Main race-freedom & delivery theorem ([tensormap_drain_replace_fence_delivers]):
       updating a TMA descriptor via [tensormap.replace] + 2-stage uni-directional
       cross-proxy fence ([OpFenceProxyRelease] or [OpCpFenceproxy] on 128B-aligned slot,
       followed by [OpFenceProxyAcquire]) AFTER all prior TMA loads using that descriptor
       have drained ([OpMbarrierDrain]) is race-free and delivers the updated descriptor's
       tensor box on subsequent TMA loads;
    4. Concrete two-buffer switch theorem ([tensormap_switch_buffer_a_to_b_delivers]);
    5. Non-vacuous satisfiability witness with totality
       ([h100_tensormap_replace_conformance_satisfiable]);
    6. Concrete negative controls rejecting:
       (a) mutating a descriptor while an earlier TMA load is still in flight;
       (b) issuing a TMA load after [tensormap.replace] without any proxy fence;
       (c) issuing a TMA load after [OpCpFenceproxy] ALONE without [OpFenceProxyAcquire];
       (d) using [OpCpFenceproxy] on a 64B-only (non-128B-aligned) slot;
       (e) issuing a TMA load against an invalid intermediate descriptor. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat Lists.List Lia.
From Kcert.Spec.target Require Import TmaTensormapReplace.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Slot Alignment and Descriptor Update Validity *)

Theorem tma_tensormap_slot_128b_implies_valid : forall s,
  tma_tensormap_slot_128b_alignedb s = true ->
  tma_tensormap_slot_validb s = true.
Proof.
  intros s H. unfold tma_tensormap_slot_128b_alignedb in H.
  apply Bool.andb_true_iff in H as [Hv _]. exact Hv.
Qed.

Theorem tensormap_update_global_addr_valid : forall d addr,
  tma_tensormap_desc_validb d = true ->
  0 <= addr -> addr mod 16 = 0 ->
  tma_tensormap_desc_validb (tensormap_update_desc d TmGlobalAddress addr) = true.
Proof.
  intros d addr Hd Ha Halign.
  unfold tma_tensormap_desc_validb in *.
  cbn [tensormap_update_desc tm_global_addr tm_global_dim tm_global_stride
       tm_box_dim tm_elem_stride tm_swizzle_mode] in *.
  rewrite !Bool.andb_true_iff in *.
  destruct Hd as [[[[[[[[_ _] Hsw0] Hsw1] Ha0] Ha1] Ha2] Ha3] Ha4].
  repeat split; try assumption;
    [apply Z.leb_le; lia | apply Z.eqb_eq; exact Halign | ..];
    unfold tma_axis_validb in *; exact Ha0 || exact Ha1 || exact Ha2 || exact Ha3 || exact Ha4.
Qed.

Theorem tensormap_update_swizzle_valid : forall d sw,
  tma_tensormap_desc_validb d = true ->
  0 <= sw < 4 ->
  tma_tensormap_desc_validb (tensormap_update_desc d TmSwizzleMode sw) = true.
Proof.
  intros d sw Hd Hsw.
  unfold tma_tensormap_desc_validb in *.
  cbn [tensormap_update_desc tm_global_addr tm_global_dim tm_global_stride
       tm_box_dim tm_elem_stride tm_swizzle_mode] in *.
  rewrite !Bool.andb_true_iff in *.
  destruct Hd as [[[[[[[[Hga0 Hga1] _] _] Ha0] Ha1] Ha2] Ha3] Ha4].
  repeat split; try assumption;
    [apply Z.leb_le; lia | apply Z.ltb_lt; lia | ..];
    unfold tma_axis_validb in *; exact Ha0 || exact Ha1 || exact Ha2 || exact Ha3 || exact Ha4.
Qed.

(** ** 2. Trace Composition, Slot Invariance, and Race Monotonicity *)

Theorem tensormap_exec_app : forall st ops1 ops2,
  tensormap_exec st (ops1 ++ ops2) = tensormap_exec (tensormap_exec st ops1) ops2.
Proof.
  intros st ops1. revert st.
  induction ops1 as [|op rest IH]; intros st ops2; [reflexivity|].
  cbn [app tensormap_exec]. apply IH.
Qed.

Lemma tensormap_step_slot : forall st op,
  tms_slot (tensormap_step st op) = tms_slot st.
Proof. intros st []; reflexivity. Qed.

Theorem tensormap_exec_slot : forall ops st,
  tms_slot (tensormap_exec st ops) = tms_slot st.
Proof.
  induction ops as [|op rest IH]; intro st; [reflexivity|].
  cbn [tensormap_exec]. rewrite IH, tensormap_step_slot. reflexivity.
Qed.

Lemma tensormap_step_raced_mono : forall st op,
  tms_raced st = true -> tms_raced (tensormap_step st op) = true.
Proof.
  intros st op Hr. destruct op; cbn [tensormap_step tms_raced]; rewrite ?Hr; reflexivity.
Qed.

Theorem tensormap_raced_monotonic : forall ops st,
  tms_raced st = true -> tms_raced (tensormap_exec st ops) = true.
Proof.
  induction ops as [|op rest IH]; intros st Hr; [exact Hr|].
  cbn [tensormap_exec]. apply IH, tensormap_step_raced_mono, Hr.
Qed.

(** ** 3. Batch [tensormap.replace] + 2-Stage Proxy Fence (Release + Acquire) After Drain *)

Definition tensormap_apply_updates (d : tma_tensormap_desc) (updates : list (tensormap_field * Z))
    : tma_tensormap_desc :=
  fold_left (fun acc p => tensormap_update_desc acc (fst p) (snd p)) updates d.

Definition tensormap_replace_ops (updates : list (tensormap_field * Z)) : list tensormap_op :=
  map (fun p => OpTensormapReplace (fst p) (snd p)) updates.

Lemma tensormap_replace_batch_state : forall updates st,
  tms_inflight st = 0%nat ->
  tms_raced st = false ->
  let st' := tensormap_exec st (tensormap_replace_ops updates) in
  tms_slot st' = tms_slot st /\
  tms_generic_desc st' = tensormap_apply_updates (tms_generic_desc st) updates /\
  tms_released_desc st' = tms_released_desc st /\
  tms_tma_desc st' = tms_tma_desc st /\
  tms_generic_epoch st' = (tms_generic_epoch st + length updates)%nat /\
  tms_released_epoch st' = tms_released_epoch st /\
  tms_tma_epoch st' = tms_tma_epoch st /\
  tms_inflight st' = 0%nat /\
  tms_raced st' = false /\
  tms_observed_loads st' = tms_observed_loads st.
Proof.
  induction updates as [|[f v] rest IH]; intros st Hinf Hr.
  - cbn. repeat split; try reflexivity; try assumption; lia.
  - cbv zeta.
    change (tensormap_replace_ops ((f, v) :: rest))
      with (OpTensormapReplace f v :: tensormap_replace_ops rest).
    change (tensormap_apply_updates (tms_generic_desc st) ((f, v) :: rest))
      with (tensormap_apply_updates (tensormap_update_desc (tms_generic_desc st) f v) rest).
    cbn [tensormap_exec length].
    set (st1 := tensormap_step st (OpTensormapReplace f v)).
    assert (Hinf1 : tms_inflight st1 = 0%nat) by (unfold st1; cbn; exact Hinf).
    assert (Hr1 : tms_raced st1 = false) by (unfold st1; cbn; rewrite Hinf, Hr; reflexivity).
    destruct (IH st1 Hinf1 Hr1) as [Hs [Hg [Hrel [Ht [Hge [Hre [Hte [Hi [Hra Hobs]]]]]]]]].
    fold st1.
    repeat split; [exact Hs | exact Hg | exact Hrel | exact Ht
                  | rewrite Hge; cbn [st1 tensormap_step tms_generic_epoch]; lia
                  | exact Hre | exact Hte | exact Hi | exact Hra | exact Hobs].
Qed.

Definition is_tensormap_proxy_release (op : tensormap_op) : Prop :=
  op = OpFenceProxyRelease \/ op = OpCpFenceproxy.

Theorem tensormap_drain_replace_fence_state :
  forall st updates release_op,
    tms_raced st = false ->
    is_tensormap_proxy_release release_op ->
    (release_op = OpCpFenceproxy -> tma_tensormap_slot_128b_alignedb (tms_slot st) = true) ->
    let st' := tensormap_exec st
                 (OpMbarrierDrain :: tensormap_replace_ops updates ++ [release_op; OpFenceProxyAcquire]) in
    let d_new := tensormap_apply_updates (tms_generic_desc st) updates in
    tms_generic_desc st' = d_new /\
    tms_released_desc st' = d_new /\
    tms_tma_desc st' = d_new /\
    tms_released_epoch st' = tms_generic_epoch st' /\
    tms_tma_epoch st' = tms_generic_epoch st' /\
    tms_inflight st' = 0%nat /\
    tms_raced st' = false /\
    tms_observed_loads st' = tms_observed_loads st.
Proof.
  intros st updates release_op Hr Hrel Halign.
  cbn [tensormap_exec].
  rewrite tensormap_exec_app.
  set (st_drained := tensormap_step st OpMbarrierDrain).
  assert (Hd_inf : tms_inflight st_drained = 0%nat) by reflexivity.
  assert (Hd_r : tms_raced st_drained = false) by exact Hr.
  pose proof (tensormap_replace_batch_state updates st_drained Hd_inf Hd_r)
    as [Hs [Hg [_ [_ [_ [_ [_ [Hi [Hra Hobs]]]]]]]]].
  set (st_rep := tensormap_exec st_drained (tensormap_replace_ops updates)) in *.
  destruct Hrel as [-> | ->]; cbn [tensormap_exec tensormap_step].
  - cbn [tms_generic_desc tms_released_desc tms_tma_desc tms_generic_epoch
         tms_released_epoch tms_tma_epoch tms_inflight tms_raced tms_observed_loads].
    rewrite Hi, Hra. cbn [Nat.eqb negb orb].
    repeat split; assumption.
  - cbn [tms_generic_desc tms_released_desc tms_tma_desc tms_generic_epoch
         tms_released_epoch tms_tma_epoch tms_inflight tms_raced tms_observed_loads].
    rewrite Hs. change (tms_slot st_drained) with (tms_slot st).
    rewrite (Halign eq_refl), Hi, Hra. cbn [Nat.eqb negb orb].
    repeat split; assumption.
Qed.

(** ** 4. Main Delivery Theorem Under [h100_tensormap_replace_conformance] *)

Theorem tensormap_drain_replace_fence_delivers :
  forall device slot d0 prefix updates release_op gmem smem_tiles,
    h100_tensormap_replace_conformance device ->
    tma_tensormap_slot_validb slot = true ->
    tma_tensormap_desc_validb d0 = true ->
    let st_pre := tensormap_exec (tensormap_init slot d0) prefix in
    tms_raced st_pre = false ->
    is_tensormap_proxy_release release_op ->
    (release_op = OpCpFenceproxy -> tma_tensormap_slot_128b_alignedb slot = true) ->
    let d_new := tensormap_apply_updates (tms_generic_desc st_pre) updates in
    tma_tensormap_desc_validb d_new = true ->
    let full_ops := prefix ++ (OpMbarrierDrain :: tensormap_replace_ops updates ++
                               [release_op; OpFenceProxyAcquire; OpTmaLoadIssue; OpMbarrierDrain]) in
    tensormap_trace_validb slot d0 full_ops = true /\
    (device slot d0 full_ops gmem smem_tiles ->
     let load_idx := length (tms_observed_loads st_pre) in
     forall off, 0 <= off < tm_box_dim d_new 0%nat ->
       smem_tiles load_idx off = tma_box_payload gmem d_new off).
Proof.
  intros device slot d0 prefix updates release_op gmem smem_tiles
         Hconf Hslot Hd0 st_pre Hpre_race Hrel Halign d_new Hd_new full_ops.
  assert (Hslot_pre : tms_slot st_pre = slot) by (unfold st_pre; rewrite tensormap_exec_slot; reflexivity).
  assert (Htail_eq :
    OpMbarrierDrain :: tensormap_replace_ops updates ++ [release_op; OpFenceProxyAcquire; OpTmaLoadIssue; OpMbarrierDrain] =
    (OpMbarrierDrain :: tensormap_replace_ops updates ++ [release_op; OpFenceProxyAcquire]) ++ [OpTmaLoadIssue; OpMbarrierDrain]).
  { cbn [app]. f_equal. rewrite <- app_assoc. reflexivity. }
  pose proof (tensormap_drain_replace_fence_state st_pre updates release_op Hpre_race Hrel
                (fun Hcp => eq_ind_r (fun s => tma_tensormap_slot_128b_alignedb s = true) (Halign Hcp) Hslot_pre))
    as [Hg [Hrd [Ht [Hrep [Hep [Hi [Hr Hobs]]]]]]].
  set (st_fenced := tensormap_exec st_pre (OpMbarrierDrain :: tensormap_replace_ops updates ++ [release_op; OpFenceProxyAcquire])) in *.
  assert (Hfinal : tensormap_exec (tensormap_init slot d0) full_ops =
                   tensormap_exec st_fenced [OpTmaLoadIssue; OpMbarrierDrain]).
  { unfold full_ops. rewrite tensormap_exec_app. fold st_pre.
    rewrite Htail_eq, tensormap_exec_app. reflexivity. }
  assert (Hfinal_raced : tms_raced (tensormap_exec (tensormap_init slot d0) full_ops) = false).
  { rewrite Hfinal. cbn [tensormap_exec tensormap_step tms_raced].
    rewrite Hep, Nat.eqb_refl, Ht. fold d_new. rewrite Hd_new, Hr. reflexivity. }
  assert (Hfinal_desc : tms_tma_desc (tensormap_exec (tensormap_init slot d0) full_ops) = d_new).
  { rewrite Hfinal. cbn [tensormap_exec tensormap_step tms_tma_desc]. exact Ht. }
  assert (Hvalid : tensormap_trace_validb slot d0 full_ops = true).
  { unfold tensormap_trace_validb.
    rewrite Hslot, Hd0, Hfinal_raced, Hfinal_desc, Hd_new. reflexivity. }
  split; [exact Hvalid|].
  intros Hdev load_idx off Hoff.
  eapply (Hconf slot d0 full_ops gmem smem_tiles Hvalid Hdev load_idx d_new); [|exact Hoff].
  rewrite Hfinal. cbn [tensormap_exec tensormap_step tms_observed_loads].
  rewrite Ht, Hobs. unfold load_idx.
  rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

(** Concrete two-buffer switch: load buffer A, drain, replace [global_address] to B,
    2-stage proxy fence ([OpFenceProxyRelease] or [OpCpFenceproxy] + [OpFenceProxyAcquire]),
    then load buffer B. *)
Theorem tensormap_switch_buffer_a_to_b_delivers :
  forall device slot d_a addr_b release_op gmem smem_tiles,
    h100_tensormap_replace_conformance device ->
    tma_tensormap_slot_validb slot = true ->
    tma_tensormap_desc_validb d_a = true ->
    0 <= addr_b -> addr_b mod 16 = 0 ->
    is_tensormap_proxy_release release_op ->
    (release_op = OpCpFenceproxy -> tma_tensormap_slot_128b_alignedb slot = true) ->
    let d_b := tensormap_update_desc d_a TmGlobalAddress addr_b in
    let ops := [OpTmaLoadIssue; OpMbarrierDrain;
                OpTensormapReplace TmGlobalAddress addr_b; release_op; OpFenceProxyAcquire;
                OpTmaLoadIssue; OpMbarrierDrain] in
    tensormap_trace_validb slot d_a ops = true /\
    (device slot d_a ops gmem smem_tiles ->
     (forall off, 0 <= off < tm_box_dim d_a 0%nat ->
        smem_tiles 0%nat off = gmem (tm_global_addr d_a + off)) /\
     (forall off, 0 <= off < tm_box_dim d_b 0%nat ->
        smem_tiles 1%nat off = gmem (addr_b + off))).
Proof.
  intros device slot d_a addr_b release_op gmem smem_tiles
         Hconf Hslot Hda Haddr_nn Haddr_al Hrel Halign d_b ops.
  assert (Hdb : tma_tensormap_desc_validb d_b = true)
    by (apply tensormap_update_global_addr_valid; assumption).
  assert (Hvalid : tensormap_trace_validb slot d_a ops = true).
  { destruct Hrel as [-> | ->]; unfold tensormap_trace_validb, ops;
    cbn [tensormap_exec tensormap_step tensormap_init tms_slot tms_raced tms_tma_desc
         tms_released_desc tms_generic_desc tms_generic_epoch tms_released_epoch
         tms_tma_epoch tms_inflight];
    rewrite Hslot, Hda; fold d_b; rewrite Hdb; try rewrite (Halign eq_refl); reflexivity. }
  split; [exact Hvalid|].
  intros Hdev. split.
  - intros off Hoff.
    eapply (Hconf slot d_a ops gmem smem_tiles Hvalid Hdev 0%nat d_a); [|exact Hoff].
    destruct Hrel as [-> | ->]; reflexivity.
  - intros off Hoff.
    change (gmem (addr_b + off)) with (tma_box_payload gmem d_b off).
    eapply (Hconf slot d_a ops gmem smem_tiles Hvalid Hdev 1%nat d_b); [|exact Hoff].
    destruct Hrel as [-> | ->]; reflexivity.
Qed.

(** ** 5. Non-Vacuous Satisfiability Witness (with Totality) *)

Definition tma_tensormap_ref_device : tma_tensormap_device :=
  fun slot d0 ops gmem smem_tiles =>
    let final := tensormap_exec (tensormap_init slot d0) ops in
    forall load_idx off,
      smem_tiles load_idx off =
      match nth_error (tms_observed_loads final) load_idx with
      | Some d_used => tma_box_payload gmem d_used off
      | None => 0
      end.

Theorem h100_tensormap_replace_conformance_satisfiable :
  exists dev : tma_tensormap_device,
    (forall slot d0 ops gmem,
       tensormap_trace_validb slot d0 ops = true ->
       exists smem_tiles, dev slot d0 ops gmem smem_tiles) /\
    h100_tensormap_replace_conformance dev.
Proof.
  exists tma_tensormap_ref_device. split.
  - intros slot d0 ops gmem _.
    set (final := tensormap_exec (tensormap_init slot d0) ops).
    exists (fun load_idx off =>
              match nth_error (tms_observed_loads final) load_idx with
              | Some d_used => tma_box_payload gmem d_used off
              | None => 0
              end).
    intros load_idx off. reflexivity.
  - intros slot d0 ops gmem smem_tiles _ Hdev final load_idx d_used Hnth off _.
    rewrite Hdev. unfold final in Hnth. rewrite Hnth. reflexivity.
Qed.

(** ** 6. Concrete Negative Controls *)

Definition neg_sample_slot : tma_tensormap_slot := mk_tma_tensormap_slot 128 128.
Definition neg_sample_slot_64b_only : tma_tensormap_slot := mk_tma_tensormap_slot 64 128.
Definition neg_sample_desc_a : tma_tensormap_desc :=
  mk_tma_tensormap_desc 4096 (fun _ => 64) (fun _ => 128) (fun _ => 16) (fun _ => 1) 3.

(** Negative Control (a): Mutating a descriptor while an earlier TMA load is
    still in flight ([OpMbarrierDrain] omitted) triggers a race and fails
    trace validity. *)
Theorem neg_mutate_while_tma_inflight_rejected :
  let ops := [OpTmaLoadIssue; OpTensormapReplace TmGlobalAddress 8192;
              OpFenceProxyRelease; OpFenceProxyAcquire; OpMbarrierDrain] in
  tma_tensormap_slot_128b_alignedb neg_sample_slot = true /\
  tma_tensormap_desc_validb neg_sample_desc_a = true /\
  tms_raced (tensormap_exec (tensormap_init neg_sample_slot neg_sample_desc_a) ops) = true /\
  tensormap_trace_validb neg_sample_slot neg_sample_desc_a ops = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Negative Control (a'): Issuing [tensormap.cp_fenceproxy] while an earlier
    TMA load is still in flight also triggers a race and fails trace validity. *)
Theorem neg_cp_fenceproxy_while_tma_inflight_rejected :
  let ops := [OpTmaLoadIssue; OpCpFenceproxy; OpFenceProxyAcquire; OpMbarrierDrain] in
  tms_raced (tensormap_exec (tensormap_init neg_sample_slot neg_sample_desc_a) ops) = true /\
  tensormap_trace_validb neg_sample_slot neg_sample_desc_a ops = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Negative Control (b): Issuing a TMA load after [tensormap.replace] without
    any proxy fence triggers a proxy race, fails trace validity, and observes
    the stale descriptor (4096) instead of the updated address (8192). *)
Theorem neg_tma_load_without_proxy_fence_rejected :
  let ops := [OpTensormapReplace TmGlobalAddress 8192; OpTmaLoadIssue; OpMbarrierDrain] in
  let final := tensormap_exec (tensormap_init neg_sample_slot neg_sample_desc_a) ops in
  tms_raced final = true /\
  tensormap_trace_validb neg_sample_slot neg_sample_desc_a ops = false /\
  match nth_error (tms_observed_loads final) 0%nat with
  | Some d_obs => tm_global_addr d_obs = 4096 /\ tm_global_addr d_obs <> 8192
  | None => False
  end.
Proof.
  repeat split; try (vm_compute; reflexivity).
  vm_compute. discriminate.
Qed.

(** Negative Control (c): Issuing [tensormap.cp_fenceproxy] ALONE without
    [fence.proxy.tensormap::generic.acquire.gpu] leaves the TMA proxy
    unsynchronized: the subsequent TMA load triggers a race, fails trace
    validity, and observes the stale descriptor (4096). *)
Theorem neg_tma_load_after_cp_fenceproxy_without_acquire_rejected :
  let ops := [OpTensormapReplace TmGlobalAddress 8192; OpCpFenceproxy;
              OpTmaLoadIssue; OpMbarrierDrain] in
  let final := tensormap_exec (tensormap_init neg_sample_slot neg_sample_desc_a) ops in
  tms_raced final = true /\
  tensormap_trace_validb neg_sample_slot neg_sample_desc_a ops = false /\
  match nth_error (tms_observed_loads final) 0%nat with
  | Some d_obs => tm_global_addr d_obs = 4096 /\ tm_global_addr d_obs <> 8192
  | None => False
  end.
Proof.
  repeat split; try (vm_compute; reflexivity).
  vm_compute. discriminate.
Qed.

(** Negative Control (d): Using [tensormap.cp_fenceproxy] on a 64B-aligned
    (non-128B-aligned) slot is rejected even when properly fenced. *)
Theorem neg_cp_fenceproxy_64b_only_slot_rejected :
  let ops := [OpTensormapReplace TmGlobalAddress 8192; OpCpFenceproxy;
              OpFenceProxyAcquire; OpTmaLoadIssue; OpMbarrierDrain] in
  tma_tensormap_slot_validb neg_sample_slot_64b_only = true /\
  tma_tensormap_slot_128b_alignedb neg_sample_slot_64b_only = false /\
  tms_raced (tensormap_exec (tensormap_init neg_sample_slot_64b_only neg_sample_desc_a) ops) = true /\
  tensormap_trace_validb neg_sample_slot_64b_only neg_sample_desc_a ops = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Negative Control (e): Issuing a TMA load against an invalid intermediate
    descriptor (unaligned global_address 4097) is rejected even if later
    repaired to a valid final descriptor (8192). *)
Theorem neg_invalid_intermediate_desc_rejected :
  let ops := [OpTensormapReplace TmGlobalAddress 4097; OpFenceProxyRelease; OpFenceProxyAcquire;
              OpTmaLoadIssue; OpMbarrierDrain;
              OpTensormapReplace TmGlobalAddress 8192; OpFenceProxyRelease; OpFenceProxyAcquire] in
  let final := tensormap_exec (tensormap_init neg_sample_slot neg_sample_desc_a) ops in
  tma_tensormap_desc_validb (tms_tma_desc final) = true /\
  tms_raced final = true /\
  tensormap_trace_validb neg_sample_slot neg_sample_desc_a ops = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
