(** * Verified Scratchpad Allocators for AWS Trainium (SBUF/PSUM) and Google TPU (VMEM/DMA).

    Implements executable, zero-TCB scratchpad allocators over the target-neutral
    2D tile IR ([ScratchpadTileIR]):
    1. **Trainium 2D SBUF & 8-Bank PSUM Linear-Strip Allocator** ([allocate_trn_tile_ops]):
       - First-fit free-byte interval placement across partitions [[0, p_len)]
         ([p_len <= 128]) with immediate reuse on [ToFreeTile].
       - Lowers [tile_op] programs into [list trn_lifecycle_op] and gates acceptance
         on [trn_lifecycle_checkb] and per-op port legality.
       - Proves [allocate_trn_tile_ops_sound] (SBUF disjointness, valid bounds,
         all 8 PSUM banks [PsumEmpty] at exit, and all ports legal on [gen]),
         [allocate_trn_tile_ops_trn1_to_trn2] (forward compatibility from [TrnNCv2]
         to [TrnNCv3]), and [allocate_trn_sbuf_unpin_feasible] (existence of a
         zero-spill 2D SBUF placement within [trn_sbuf_part_bytes gen]).
    2. **TPU 1D 4,096B-Aligned VMEM & 8-Semaphore DMA Allocator** ([allocate_tpu_tile_ops]):
       - Rounds buffer lengths up to multiples of [4096] ([tpu_vreg_bytes]),
         places non-overlapping 1D [tpu_vmem_buf]s within [tpu_vmem_bytes_limit gen]
         with reuse on [ToFreeTile], rotates DMA semaphores across [0..7],
         enforces [OpVmemZero] before [zero_pad = true] loads and [OpVmemUse _ true]
         on MXU contractions, and gates acceptance on [tpu_dma_checkb].
       - Proves [allocate_tpu_tile_ops_sound] and [allocate_tpu_v5e_to_v6e].
    3. **Executable Positive Schedule & Negative-Control Theorems** ([vm_compute]).

    All theorems in this module are proved without axioms or admitted proofs
    (100% [Closed under the global context]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory Trn2ExtensionsTheory.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses.
Import ListNotations.
Open Scope Z_scope.

(** ** 0. Generic Monotonicity of First-Fit Minimum Selection *)

Section GenericFirstFit.

Variable fits : Z -> Z -> bool.

Definition first_fit_step (lim : Z) (best : option Z) (c : Z) : option Z :=
  if fits lim c then
    match best with
    | None => Some c
    | Some b => Some (Z.min b c)
    end
  else best.

Definition first_fit_fold (lim : Z) (cands : list Z) : option Z :=
  fold_left (first_fit_step lim) cands None.

Local Lemma first_fit_fold_some_acc : forall lim xs b r,
  fold_left (first_fit_step lim) xs (Some b) = Some r ->
  r <= b /\ (r = b \/ (In r xs /\ fits lim r = true)).
Proof.
  intros lim xs.
  induction xs as [|c rest IH]; intros b r H; cbn in H.
  - injection H as <-. split; [lia | left; reflexivity].
  - unfold first_fit_step in H.
    destruct (fits lim c) eqn:Hc.
    + apply IH in H as [Hle [Heq | [Hin Hfit]]].
      * split; [lia|].
        destruct (Z.le_gt_cases b c).
        -- left. lia.
        -- right. split; [left; lia | replace r with c by lia; exact Hc].
      * split; [lia | right; split; [right; exact Hin | exact Hfit]].
    + apply IH in H as [Hle [Heq | [Hin Hfit]]].
      * split; [exact Hle | left; exact Heq].
      * split; [exact Hle | right; split; [right; exact Hin | exact Hfit]].
Qed.

Local Lemma first_fit_fold_none_some : forall lim xs r,
  fold_left (first_fit_step lim) xs None = Some r ->
  In r xs /\ fits lim r = true.
Proof.
  intros lim xs.
  induction xs as [|c rest IH]; intros r H; cbn in H; [discriminate|].
  unfold first_fit_step in H.
  destruct (fits lim c) eqn:Hc.
  - apply first_fit_fold_some_acc in H as [_ [Heq | [Hin Hfit]]].
    + subst r. split; [left; reflexivity | exact Hc].
    + split; [right; exact Hin | exact Hfit].
  - apply IH in H as [Hin Hfit].
    split; [right; exact Hin | exact Hfit].
Qed.

Local Lemma first_fit_fold_le_some : forall lim xs b c,
  In c xs ->
  fits lim c = true ->
  exists r, fold_left (first_fit_step lim) xs (Some b) = Some r /\ r <= b /\ r <= c.
Proof.
  intros lim xs.
  induction xs as [|a rest IH]; intros b c Hin Hfit; cbn in *; [contradiction|].
  destruct Hin as [-> | Hin].
  - unfold first_fit_step. rewrite Hfit.
    assert (Hex : exists r, fold_left (first_fit_step lim) rest (Some (Z.min b c)) = Some r).
    { clear. generalize (Z.min b c).
      induction rest as [|x xs IH']; intro z; cbn.
      - exists z. reflexivity.
      - unfold first_fit_step. destruct (fits lim x); apply IH'. }
    destruct Hex as [r Hr].
    pose proof (first_fit_fold_some_acc lim rest (Z.min b c) r Hr) as [Hle _].
    exists r. repeat split; [exact Hr | lia | lia].
  - unfold first_fit_step.
    destruct (fits lim a).
    + destruct (IH (Z.min b a) c Hin Hfit) as [r [Hr [Hle1 Hle2]]].
      exists r. repeat split; [exact Hr | lia | exact Hle2].
    + exact (IH b c Hin Hfit).
Qed.

Local Lemma first_fit_fold_le_none : forall lim xs c,
  In c xs ->
  fits lim c = true ->
  exists r, fold_left (first_fit_step lim) xs None = Some r /\ r <= c.
Proof.
  intros lim xs.
  induction xs as [|a rest IH]; intros c Hin Hfit; cbn in *; [contradiction|].
  destruct Hin as [-> | Hin].
  - unfold first_fit_step. rewrite Hfit.
    assert (Hex : exists r, fold_left (first_fit_step lim) rest (Some c) = Some r).
    { clear. generalize c.
      induction rest as [|x xs IH']; intro z; cbn.
      - exists z. reflexivity.
      - unfold first_fit_step. destruct (fits lim x); apply IH'. }
    destruct Hex as [r Hr].
    pose proof (first_fit_fold_some_acc lim rest c r Hr) as [Hle _].
    exists r. split; [exact Hr | exact Hle].
  - unfold first_fit_step.
    destruct (fits lim a) eqn:Ha.
    + destruct (first_fit_fold_le_some lim rest a c Hin Hfit) as [r [Hr [_ Hle]]].
      exists r. split; [exact Hr | exact Hle].
    + exact (IH c Hin Hfit).
Qed.

Lemma first_fit_fold_mono : forall l1 l2 cands x,
  (forall c, fits l1 c = true -> fits l2 c = true) ->
  (forall c y, fits l2 c = true -> fits l1 y = true -> c < y -> fits l1 c = true) ->
  first_fit_fold l1 cands = Some x ->
  first_fit_fold l2 cands = Some x.
Proof.
  intros l1 l2 cands x Hup Hdown H1.
  unfold first_fit_fold in *.
  pose proof (first_fit_fold_none_some l1 cands x H1) as [Hinx Hfit1x].
  pose proof (Hup x Hfit1x) as Hfit2x.
  destruct (first_fit_fold_le_none l2 cands x Hinx Hfit2x) as [y [Hy Hyle]].
  pose proof (first_fit_fold_none_some l2 cands y Hy) as [Hiny Hfit2y].
  destruct (Z.lt_ge_cases y x) as [Hlt | Hge].
  - pose proof (Hdown y x Hfit2y Hfit1x Hlt) as Hfit1y.
    destruct (first_fit_fold_le_none l1 cands y Hiny Hfit1y) as [x' [Hx' Hxle]].
    rewrite H1 in Hx'. injection Hx' as <-. lia.
  - replace x with y by lia. exact Hy.
Qed.

End GenericFirstFit.

(** ** 1. Verified Trainium 2D SBUF & 8-Bank PSUM Linear-Strip Allocator *)

Definition trn_sbuf_part_bytes (gen : trn_nc_gen) : Z :=
  match gen with
  | TrnNCv2 => trn1_sbuf_partition_bytes
  | TrnNCv3 => trn2_sbuf_partition_bytes
  end.

Fixpoint trn_tile_op_port_legalb (gen : trn_nc_gen) (op : tile_op) : bool :=
  match op with
  | ToAccumDrain _ _ _ _ use_se =>
      let '(eng, pop) := trn_drain_port_of_flag use_se in
      trn_port_legalb gen eng pop && trn_op_reads_psumb pop
  | ToElemScalar _ _ _ _ _ _ _ _ use_se =>
      let '(eng, pop) := trn_elem_scalar_port use_se in
      trn_port_legalb gen eng pop
  | ToElemUnaryExact _ _ uop _ _ use_se =>
      let '(eng, pop) := trn_elem_unary_port uop use_se in
      trn_port_legalb gen eng pop
  | ToTranspose _ _ _ _ _ _ bit_exact =>
      trn_port_legalb gen TrnVector (TrnOpTranspose bit_exact)
  | ToFor _ body => forallb (trn_tile_op_port_legalb gen) body
  | _ => true
  end.

Definition trn_tile_ops_ports_legalb (gen : trn_nc_gen) (ops : list tile_op) : bool :=
  forallb (trn_tile_op_port_legalb gen) ops.

Definition trn_lifecycle_op_port_legalb (gen : trn_nc_gen) (op : trn_lifecycle_op) : bool :=
  match op with
  | OpPsumDrain _ eng pop => trn_port_legalb gen eng pop && trn_op_reads_psumb pop
  | _ => true
  end.

Definition trn_trace_ports_legalb (gen : trn_nc_gen) (trace : list trn_lifecycle_op) : bool :=
  forallb (trn_lifecycle_op_port_legalb gen) trace.

Local Fixpoint trn_tile_op_port_legalb_ncv2_to_ncv3 (op : tile_op) {struct op} :
  trn_tile_op_port_legalb TrnNCv2 op = true ->
  trn_tile_op_port_legalb TrnNCv3 op = true.
Proof.
  destruct op; cbn; intro H; try exact H.
  - destruct use_scalar_engine; exact H.
  - destruct use_scalar_engine; exact H.
  - destruct uop, use_scalar_engine; cbn in *; try exact H; try reflexivity.
  - induction body as [|hd tl IH]; cbn in *; [reflexivity|].
    rewrite Bool.andb_true_iff in H |- *.
    destruct H as [H1 H2]. split.
    + apply trn_tile_op_port_legalb_ncv2_to_ncv3. exact H1.
    + apply IH. exact H2.
Qed.

Lemma trn_tile_ops_ports_legalb_ncv2_to_ncv3 : forall ops,
  trn_tile_ops_ports_legalb TrnNCv2 ops = true ->
  trn_tile_ops_ports_legalb TrnNCv3 ops = true.
Proof.
  intro ops. unfold trn_tile_ops_ports_legalb.
  induction ops as [|op rest IH]; cbn; intro H; [reflexivity|].
  rewrite Bool.andb_true_iff in H |- *.
  destruct H as [H1 H2]. split.
  - apply trn_tile_op_port_legalb_ncv2_to_ncv3. exact H1.
  - apply IH. exact H2.
Qed.

Lemma trn_lifecycle_run_ports_legal : forall gen limit trace st st',
  trn_lifecycle_run gen limit st trace = Some st' ->
  trn_trace_ports_legalb gen trace = true.
Proof.
  intros gen limit trace.
  unfold trn_trace_ports_legalb.
  induction trace as [|op rest IH]; intros st st' Hrun; cbn in *; [reflexivity|].
  destruct (trn_lifecycle_stepb gen limit st op) as [st1|] eqn:Hstep; [|discriminate].
  rewrite Bool.andb_true_iff. split; [|eapply IH; exact Hrun].
  destruct op as [id r z | id | id | b | b | b eng pop]; cbn in *; try reflexivity.
  destruct (trn_psum_bank_validb b) eqn:Hb;
  destruct (trn_op_reads_psumb pop) eqn:Hr;
  destruct (trn_port_legalb gen eng pop) eqn:Hp;
    cbn in Hstep; try discriminate.
  reflexivity.
Qed.

Definition trn_candidate_fits (p_len f_len : Z)
    (live : list (nat * trn_sbuf_rect)) (limit f_start : Z) : bool :=
  let cand := {| sbuf_p_start := 0;
                 sbuf_p_len := p_len;
                 sbuf_f_byte_start := f_start;
                 sbuf_f_byte_len := f_len |} in
  trn_sbuf_rect_validb limit cand &&
  forallb (fun entry => match entry with (_, r) => sbuf_rect_disjointb cand r end) live.

Definition trn_first_fit_f_start (limit p_len f_len : Z)
    (live : list (nat * trn_sbuf_rect)) : option Z :=
  let cands :=
    0 :: map (fun entry =>
                match entry with
                | (_, r) => sbuf_f_byte_start r + sbuf_f_byte_len r
                end) live in
  first_fit_fold (trn_candidate_fits p_len f_len live) limit cands.

Lemma trn_first_fit_f_start_spec : forall limit p_len f_len live f_start,
  trn_first_fit_f_start limit p_len f_len live = Some f_start ->
  trn_sbuf_rect_validb limit
    {| sbuf_p_start := 0; sbuf_p_len := p_len;
       sbuf_f_byte_start := f_start; sbuf_f_byte_len := f_len |} = true /\
  f_start + f_len <= limit.
Proof.
  intros limit p_len f_len live f_start H.
  unfold trn_first_fit_f_start in H.
  apply first_fit_fold_none_some in H as [_ Hfit].
  unfold trn_candidate_fits in Hfit.
  rewrite Bool.andb_true_iff in Hfit. destruct Hfit as [Hval _].
  split; [exact Hval|].
  unfold trn_sbuf_rect_validb in Hval. cbn in Hval.
  repeat rewrite Bool.andb_true_iff in Hval.
  destruct Hval as [_ Hle]. apply Z.leb_le. exact Hle.
Qed.

Lemma trn_first_fit_f_start_mono : forall l1 l2 p_len f_len live x,
  l1 <= l2 ->
  trn_first_fit_f_start l1 p_len f_len live = Some x ->
  trn_first_fit_f_start l2 p_len f_len live = Some x.
Proof.
  intros l1 l2 p_len f_len live x Hle H1.
  unfold trn_first_fit_f_start in *.
  eapply first_fit_fold_mono; [| |exact H1].
  - intros c Hc. unfold trn_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc |- *. destruct Hc as [Hv Hd].
    split; [eapply trn_sbuf_rect_validb_mono; eassumption | exact Hd].
  - intros c y Hc Hy Hlt. unfold trn_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc, Hy |- *.
    destruct Hc as [Hvc Hdc], Hy as [Hvy _].
    split; [|exact Hdc].
    unfold trn_sbuf_rect_validb in *. cbn in *.
    repeat rewrite Bool.andb_true_iff in *.
    repeat rewrite Z.leb_le in *.
    repeat rewrite Z.ltb_lt in *.
    lia.
Qed.

Record trn_alloc_state : Type := {
  tas_live : list (nat * trn_sbuf_rect);
  tas_placements_rev : list (nat * trn_sbuf_rect);
  tas_trace_rev : list trn_lifecycle_op;
  tas_peak_part_bytes : Z
}.

Definition trn_alloc_state_init : trn_alloc_state := {|
  tas_live := [];
  tas_placements_rev := [];
  tas_trace_rev := [];
  tas_peak_part_bytes := 0
|}.

Definition trn_alloc_remove_live (tid : nat) (live : list (nat * trn_sbuf_rect))
    : list (nat * trn_sbuf_rect) :=
  filter (fun entry => match entry with (i, _) => negb (Nat.eqb i tid) end) live.

Fixpoint trn_lower_op (limit : Z) (op : tile_op) (st : trn_alloc_state)
    {struct op} : option trn_alloc_state :=
  match op with
  | ToAllocTile tid sh zeroed =>
      let p_len := Z.of_nat (ts_p sh) in
      let f_len := tile_shape_f_bytes sh in
      match trn_first_fit_f_start limit p_len f_len (tas_live st) with
      | None => None
      | Some f_start =>
          let r := {| sbuf_p_start := 0;
                      sbuf_p_len := p_len;
                      sbuf_f_byte_start := f_start;
                      sbuf_f_byte_len := f_len |} in
          Some {| tas_live := (tid, r) :: tas_live st;
                  tas_placements_rev := (tid, r) :: tas_placements_rev st;
                  tas_trace_rev := OpSbufAlloc tid r zeroed :: tas_trace_rev st;
                  tas_peak_part_bytes := Z.max (tas_peak_part_bytes st) (f_start + f_len) |}
      end
  | ToFreeTile tid =>
      Some {| tas_live := trn_alloc_remove_live tid (tas_live st);
              tas_placements_rev := tas_placements_rev st;
              tas_trace_rev := OpSbufFree tid :: tas_trace_rev st;
              tas_peak_part_bytes := tas_peak_part_bytes st |}
  | ToHbmLoad dst_tid _ _ zero_pad =>
      if zero_pad then
        Some {| tas_live := tas_live st;
                tas_placements_rev := tas_placements_rev st;
                tas_trace_rev := OpSbufZero dst_tid :: tas_trace_rev st;
                tas_peak_part_bytes := tas_peak_part_bytes st |}
      else Some st
  | ToContraction bank _ _ _ _ _ _ accumulate =>
      let lop := if accumulate then OpPsumAccum bank else OpPsumOverwrite bank in
      Some {| tas_live := tas_live st;
              tas_placements_rev := tas_placements_rev st;
              tas_trace_rev := lop :: tas_trace_rev st;
              tas_peak_part_bytes := tas_peak_part_bytes st |}
  | ToAccumDrain _ bank _ _ use_se =>
      let '(eng, pop) := trn_drain_port_of_flag use_se in
      Some {| tas_live := tas_live st;
              tas_placements_rev := tas_placements_rev st;
              tas_trace_rev := OpPsumDrain bank eng pop :: tas_trace_rev st;
              tas_peak_part_bytes := tas_peak_part_bytes st |}
  | ToTranspose _ tbank _ _ _ _ _ =>
      Some {| tas_live := tas_live st;
              tas_placements_rev := tas_placements_rev st;
              tas_trace_rev :=
                OpPsumDrain tbank TrnVector TrnOpTensorCopy
                  :: OpPsumOverwrite tbank :: tas_trace_rev st;
              tas_peak_part_bytes := tas_peak_part_bytes st |}
  | ToFor trip body =>
      (fix go_rep (n : nat) (s : trn_alloc_state) : option trn_alloc_state :=
         match n with
         | O => Some s
         | S n' =>
             match (fix go_list (l : list tile_op) (s0 : trn_alloc_state)
                        : option trn_alloc_state :=
                      match l with
                      | [] => Some s0
                      | o :: os =>
                          match trn_lower_op limit o s0 with
                          | Some s1 => go_list os s1
                          | None => None
                          end
                      end) body s with
             | Some s1 => go_rep n' s1
             | None => None
             end
         end) trip st
  | _ => Some st
  end.

Fixpoint trn_lower_ops (limit : Z) (ops : list tile_op) (st : trn_alloc_state)
    : option trn_alloc_state :=
  match ops with
  | [] => Some st
  | op :: rest =>
      match trn_lower_op limit op st with
      | Some st' => trn_lower_ops limit rest st'
      | None => None
      end
  end.

Record trn_alloc_result : Type := {
  tar_placements : list (nat * trn_sbuf_rect);
  tar_trace : list trn_lifecycle_op;
  tar_peak_part_bytes : Z
}.

Definition allocate_trn_tile_ops (gen : trn_nc_gen) (ops : list tile_op)
    : option trn_alloc_result :=
  let limit := trn_sbuf_part_bytes gen in
  if trn_tile_ops_ports_legalb gen ops then
    match trn_lower_ops limit ops trn_alloc_state_init with
    | None => None
    | Some st =>
        let trace := rev (tas_trace_rev st) in
        if trn_lifecycle_checkb gen limit trn_lifecycle_init trace then
          Some {| tar_placements := rev (tas_placements_rev st);
                  tar_trace := trace;
                  tar_peak_part_bytes := tas_peak_part_bytes st |}
        else None
    end
  else None.

(** Invariant: all recorded placements in [trn_lower_op] fit within [limit]
    and [tas_peak_part_bytes <= limit]. *)
Definition trn_alloc_state_bounded (limit : Z) (st : trn_alloc_state) : Prop :=
  Forall (fun entry => match entry with (_, r) => trn_sbuf_rect_validb limit r = true end)
         (tas_placements_rev st) /\
  tas_peak_part_bytes st <= limit.

Local Fixpoint trn_lower_op_bounded (limit : Z) (op : tile_op) {struct op} :
  forall st st',
    trn_alloc_state_bounded limit st ->
    trn_lower_op limit op st = Some st' ->
    trn_alloc_state_bounded limit st'.
Proof.
  destruct op; intros st st' [Hpl Hpk] Hstep; cbn [trn_lower_op] in Hstep.
  - destruct (trn_first_fit_f_start limit (Z.of_nat (ts_p sh)) (tile_shape_f_bytes sh) (tas_live st))
      as [f_start|] eqn:Hff; [|discriminate].
    injection Hstep as <-.
    pose proof (trn_first_fit_f_start_spec limit _ _ _ _ Hff) as [Hval Hle].
    split; cbn; [constructor; assumption | lia].
  - injection Hstep as <-. split; assumption.
  - destruct zero_pad; injection Hstep as <-; split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - destruct (trn_drain_port_of_flag use_scalar_engine).
    injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - revert st st' Hpl Hpk Hstep.
    induction trip_count as [|n IHn]; intros st st' Hpl Hpk Hstep.
    + injection Hstep as <-. split; assumption.
    + set (go_list :=
        fix go_list (l : list tile_op) (s0 : trn_alloc_state) : option trn_alloc_state :=
          match l with
          | [] => Some s0
          | o :: os =>
              match trn_lower_op limit o s0 with
              | Some s1 => go_list os s1
              | None => None
              end
          end) in *.
      assert (Hbody : forall s0 s1,
                trn_alloc_state_bounded limit s0 ->
                go_list body s0 = Some s1 ->
                trn_alloc_state_bounded limit s1).
      { clear IHn Hstep Hpl Hpk st st' n.
        induction body as [|hd tl IHl]; intros s0 s1 Hb0 Hgl; cbn in Hgl.
        - injection Hgl as <-. exact Hb0.
        - destruct (trn_lower_op limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
          eapply IHl; [|exact Hgl].
          eapply trn_lower_op_bounded; eassumption. }
      destruct (go_list body st) as [s1|] eqn:Hb; [|discriminate].
      destruct (Hbody st s1 (conj Hpl Hpk) Hb) as [Hpl1 Hpk1].
      eapply IHn; eassumption.
Qed.

Local Lemma trn_lower_ops_bounded : forall limit ops st st',
  trn_alloc_state_bounded limit st ->
  trn_lower_ops limit ops st = Some st' ->
  trn_alloc_state_bounded limit st'.
Proof.
  intros limit ops.
  induction ops as [|op rest IH]; intros st st' Hb Hrun; cbn in Hrun.
  - injection Hrun as <-. exact Hb.
  - destruct (trn_lower_op limit op st) as [st1|] eqn:Hstep; [|discriminate].
    eapply IH; [eapply trn_lower_op_bounded; eassumption | exact Hrun].
Qed.

Local Fixpoint trn_lower_op_mono (l1 l2 : Z) (op : tile_op) {struct op} :
  l1 <= l2 ->
  forall st st',
    trn_lower_op l1 op st = Some st' ->
    trn_lower_op l2 op st = Some st'.
Proof.
  destruct op; intros Hle st st' Hstep; cbn [trn_lower_op] in *; try exact Hstep.
  - destruct (trn_first_fit_f_start l1 (Z.of_nat (ts_p sh)) (tile_shape_f_bytes sh) (tas_live st))
      as [f_start|] eqn:Hff; [|discriminate].
    rewrite (trn_first_fit_f_start_mono l1 l2 _ _ _ _ Hle Hff). exact Hstep.
  - revert st st' Hstep.
    induction trip_count as [|n IHn]; intros st st' Hstep; [exact Hstep|].
    set (go1 :=
      fix go_list (l : list tile_op) (s0 : trn_alloc_state) : option trn_alloc_state :=
        match l with
        | [] => Some s0
        | o :: os =>
            match trn_lower_op l1 o s0 with
            | Some s1 => go_list os s1
            | None => None
            end
        end) in *.
    set (go2 :=
      fix go_list (l : list tile_op) (s0 : trn_alloc_state) : option trn_alloc_state :=
        match l with
        | [] => Some s0
        | o :: os =>
            match trn_lower_op l2 o s0 with
            | Some s1 => go_list os s1
            | None => None
            end
        end) in *.
    assert (Hgo : forall s0 s1, go1 body s0 = Some s1 -> go2 body s0 = Some s1).
    { clear IHn Hstep st st' n.
      induction body as [|hd tl IHl]; intros s0 s1 H1; cbn in *; [exact H1|].
      destruct (trn_lower_op l1 hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (trn_lower_op_mono l1 l2 hd Hle s0 sm Hhd).
      apply IHl. exact H1. }
    destruct (go1 body st) as [s1|] eqn:Hb; [|discriminate].
    rewrite (Hgo st s1 Hb).
    apply IHn. exact Hstep.
Qed.

Local Lemma trn_lower_ops_mono : forall l1 l2 ops st st',
  l1 <= l2 ->
  trn_lower_ops l1 ops st = Some st' ->
  trn_lower_ops l2 ops st = Some st'.
Proof.
  intros l1 l2 ops.
  induction ops as [|op rest IH]; intros st st' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (trn_lower_op l1 op st) as [st1|] eqn:Hstep; [|discriminate].
  rewrite (trn_lower_op_mono l1 l2 op Hle st st1 Hstep).
  eapply IH; eassumption.
Qed.

(** Main soundness theorem for the Trainium 2D SBUF & 8-bank PSUM allocator. *)
Theorem allocate_trn_tile_ops_sound : forall gen ops res,
  allocate_trn_tile_ops gen ops = Some res ->
  exists st',
    trn_lifecycle_run gen (trn_sbuf_part_bytes gen) trn_lifecycle_init (tar_trace res) = Some st' /\
    trn_lifecycle_inv (trn_sbuf_part_bytes gen) st' /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty) /\
    trn_trace_ports_legalb gen (tar_trace res) = true /\
    trn_tile_ops_ports_legalb gen ops = true.
Proof.
  intros gen ops res Halloc.
  unfold allocate_trn_tile_ops in Halloc.
  destruct (trn_tile_ops_ports_legalb gen ops) eqn:Hports; [|discriminate].
  destruct (trn_lower_ops (trn_sbuf_part_bytes gen) ops trn_alloc_state_init) as [st|] eqn:Hlow;
    [|discriminate].
  destruct (trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen) trn_lifecycle_init
              (rev (tas_trace_rev st))) eqn:Hchk; [|discriminate].
  injection Halloc as <-. cbn [tar_trace].
  destruct (trn_lifecycle_checkb_sound gen (trn_sbuf_part_bytes gen)
              (rev (tas_trace_rev st)) Hchk) as [st' [Hrun [Hinv Hempty]]].
  exists st'.
  split; [exact Hrun|].
  split; [exact Hinv|].
  split; [exact Hempty|].
  split; [eapply trn_lifecycle_run_ports_legal; exact Hrun | reflexivity].
Qed.

(** Forward compatibility: any [tile_op] program allocated on [TrnNCv2] ([trn1@v0], 24 MiB)
    allocates identically and passes lifecycle checking on [TrnNCv3] ([trn2@v0], 28 MiB). *)
Theorem allocate_trn_tile_ops_trn1_to_trn2 : forall ops res,
  allocate_trn_tile_ops TrnNCv2 ops = Some res ->
  allocate_trn_tile_ops TrnNCv3 ops = Some res /\
  trn_lifecycle_checkb TrnNCv3 (trn_sbuf_part_bytes TrnNCv3)
    trn_lifecycle_init (tar_trace res) = true.
Proof.
  intros ops res Halloc.
  unfold allocate_trn_tile_ops in *.
  destruct (trn_tile_ops_ports_legalb TrnNCv2 ops) eqn:Hports; [|discriminate].
  destruct (trn_lower_ops (trn_sbuf_part_bytes TrnNCv2) ops trn_alloc_state_init)
    as [st|] eqn:Hlow; [|discriminate].
  destruct (trn_lifecycle_checkb TrnNCv2 (trn_sbuf_part_bytes TrnNCv2)
              trn_lifecycle_init (rev (tas_trace_rev st))) eqn:Hchk; [|discriminate].
  injection Halloc as <-.
  pose proof (trn_tile_ops_ports_legalb_ncv2_to_ncv3 ops Hports) as Hports3.
  pose proof (trn_lower_ops_mono
                (trn_sbuf_part_bytes TrnNCv2) (trn_sbuf_part_bytes TrnNCv3)
                ops trn_alloc_state_init st
                ltac:(cbn; unfold trn1_sbuf_partition_bytes, trn2_sbuf_partition_bytes; lia)
                Hlow) as Hlow3.
  pose proof (trn1_valid_lifecycle_valid_on_trn2 (rev (tas_trace_rev st)) Hchk) as Hchk3.
  rewrite Hports3, Hlow3.
  unfold trn_sbuf_part_bytes, trn2_sbuf_partition_bytes in *.
  cbn [tar_trace]. rewrite Hchk3. split; reflexivity.
Qed.

(** SBUF SSA unpinning feasibility: acceptance proves existence of a zero-spill
    2D SBUF placement strictly within [trn_sbuf_part_bytes gen], even when concrete
    SBUF byte offsets are erased at print time. *)
Theorem allocate_trn_sbuf_unpin_feasible : forall gen ops res,
  allocate_trn_tile_ops gen ops = Some res ->
  exists trace,
    trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen) trn_lifecycle_init trace = true /\
    Forall (fun entry => match entry with (_, r) => trn_sbuf_rect_validb (trn_sbuf_part_bytes gen) r = true end)
           (tar_placements res) /\
    tar_peak_part_bytes res <= trn_sbuf_part_bytes gen.
Proof.
  intros gen ops res Halloc.
  unfold allocate_trn_tile_ops in Halloc.
  destruct (trn_tile_ops_ports_legalb gen ops); [|discriminate].
  destruct (trn_lower_ops (trn_sbuf_part_bytes gen) ops trn_alloc_state_init)
    as [st|] eqn:Hlow; [|discriminate].
  destruct (trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen)
              trn_lifecycle_init (rev (tas_trace_rev st))) eqn:Hchk; [|discriminate].
  injection Halloc as <-. cbn [tar_placements tar_peak_part_bytes].
  assert (Hinit : trn_alloc_state_bounded (trn_sbuf_part_bytes gen) trn_alloc_state_init).
  { split; [constructor | destruct gen; cbn; unfold trn1_sbuf_partition_bytes, trn2_sbuf_partition_bytes; lia]. }
  pose proof (trn_lower_ops_bounded (trn_sbuf_part_bytes gen) ops trn_alloc_state_init st Hinit Hlow)
    as [Hpl Hpk].
  exists (rev (tas_trace_rev st)). repeat split; try assumption.
  apply Forall_rev. exact Hpl.
Qed.

(** ** 2. Verified TPU 1D 4,096B-Aligned VMEM & 8-Semaphore DMA Allocator *)

Definition tpu_align_vreg_bytes (bytes : Z) : Z :=
  if bytes <=? 0 then tpu_vreg_bytes
  else ((bytes + tpu_vreg_bytes - 1) / tpu_vreg_bytes) * tpu_vreg_bytes.

Theorem tpu_align_vreg_bytes_spec : forall bytes,
  0 < tpu_align_vreg_bytes bytes /\
  bytes <= tpu_align_vreg_bytes bytes /\
  Z.modulo (tpu_align_vreg_bytes bytes) tpu_vreg_bytes = 0.
Proof.
  intro bytes. unfold tpu_align_vreg_bytes, tpu_vreg_bytes.
  destruct (bytes <=? 0) eqn:Hle.
  - apply Z.leb_le in Hle. split; [lia | split; [lia | reflexivity]].
  - apply Z.leb_gt in Hle.
    pose proof (Z.div_mod (bytes + 4096 - 1) 4096 ltac:(lia)) as Hdm.
    pose proof (Z.mod_pos_bound (bytes + 4096 - 1) 4096 ltac:(lia)) as Hmb.
    pose proof (Z.div_pos (bytes + 4096 - 1) 4096 ltac:(lia) ltac:(lia)) as Hpos.
    split; [nia | split; [nia | apply Z.mod_mul; lia]].
Qed.

Definition tpu_candidate_fits (aligned_len : Z)
    (live : list (nat * tpu_vmem_buf)) (limit start : Z) : bool :=
  let cand := {| tvb_byte_start := start; tvb_byte_len := aligned_len |} in
  tpu_vmem_buf_validb limit cand &&
  forallb (fun entry => match entry with (_, b) => tpu_vmem_disjointb cand b end) live.

Definition tpu_first_fit_start (limit aligned_len : Z)
    (live : list (nat * tpu_vmem_buf)) : option Z :=
  let cands :=
    0 :: map (fun entry =>
                match entry with
                | (_, b) => tvb_byte_start b + tvb_byte_len b
                end) live in
  first_fit_fold (tpu_candidate_fits aligned_len live) limit cands.

Lemma tpu_first_fit_start_spec : forall limit aligned_len live start,
  tpu_first_fit_start limit aligned_len live = Some start ->
  tpu_vmem_buf_valid_prop limit {| tvb_byte_start := start; tvb_byte_len := aligned_len |} /\
  start + aligned_len <= limit.
Proof.
  intros limit aligned_len live start H.
  unfold tpu_first_fit_start in H.
  apply first_fit_fold_none_some in H as [_ Hfit].
  unfold tpu_candidate_fits in Hfit.
  rewrite Bool.andb_true_iff in Hfit. destruct Hfit as [Hv _].
  apply tpu_vmem_buf_validb_spec in Hv.
  split; [exact Hv | destruct Hv as [_ [_ [_ [_ Hle]]]]; exact Hle].
Qed.

Lemma tpu_first_fit_start_mono : forall l1 l2 aligned_len live x,
  l1 <= l2 ->
  tpu_first_fit_start l1 aligned_len live = Some x ->
  tpu_first_fit_start l2 aligned_len live = Some x.
Proof.
  intros l1 l2 aligned_len live x Hle H1.
  unfold tpu_first_fit_start in *.
  eapply first_fit_fold_mono; [| |exact H1].
  - intros c Hc. unfold tpu_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc |- *. destruct Hc as [Hv Hd].
    split; [eapply tpu_vmem_buf_validb_mono; eassumption | exact Hd].
  - intros c y Hc Hy Hlt. unfold tpu_candidate_fits in *.
    rewrite Bool.andb_true_iff in Hc, Hy |- *.
    destruct Hc as [Hvc Hdc], Hy as [Hvy _].
    split; [|exact Hdc].
    apply tpu_vmem_buf_validb_spec in Hvc, Hvy.
    apply tpu_vmem_buf_validb_spec.
    unfold tpu_vmem_buf_valid_prop in *. cbn in *.
    lia.
Qed.

Record tpu_alloc_state : Type := {
  tpu_as_live : list (nat * tpu_vmem_buf);
  tpu_as_placements_rev : list (nat * tpu_vmem_buf);
  tpu_as_trace_rev : list tpu_dma_op;
  tpu_as_next_sem : Z;
  tpu_as_peak_bytes : Z
}.

Definition tpu_alloc_state_init : tpu_alloc_state := {|
  tpu_as_live := [];
  tpu_as_placements_rev := [];
  tpu_as_trace_rev := [];
  tpu_as_next_sem := 0;
  tpu_as_peak_bytes := 0
|}.

Definition tpu_alloc_remove_live (tid : nat) (live : list (nat * tpu_vmem_buf))
    : list (nat * tpu_vmem_buf) :=
  filter (fun entry => match entry with (i, _) => negb (Nat.eqb i tid) end) live.

Fixpoint tpu_lower_op (limit : Z) (op : tile_op) (st : tpu_alloc_state)
    {struct op} : option tpu_alloc_state :=
  match op with
  | ToAllocTile tid sh zeroed =>
      let raw_bytes := tile_shape_total_bytes sh in
      if 0 <? raw_bytes then
        let aligned_len := tpu_align_vreg_bytes raw_bytes in
        match tpu_first_fit_start limit aligned_len (tpu_as_live st) with
        | None => None
        | Some start =>
            let buf := {| tvb_byte_start := start; tvb_byte_len := aligned_len |} in
            Some {| tpu_as_live := (tid, buf) :: tpu_as_live st;
                    tpu_as_placements_rev := (tid, buf) :: tpu_as_placements_rev st;
                    tpu_as_trace_rev := OpVmemAlloc tid buf zeroed :: tpu_as_trace_rev st;
                    tpu_as_next_sem := tpu_as_next_sem st;
                    tpu_as_peak_bytes := Z.max (tpu_as_peak_bytes st) (start + aligned_len) |}
        end
      else None
  | ToFreeTile tid =>
      Some {| tpu_as_live := tpu_alloc_remove_live tid (tpu_as_live st);
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev := OpVmemFree tid :: tpu_as_trace_rev st;
              tpu_as_next_sem := tpu_as_next_sem st;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToHbmLoad dst_tid _ sh zero_pad =>
      let sem := tpu_as_next_sem st in
      let next_sem := Z.modulo (sem + 1) tpu_dma_sems in
      let xfer := Z.max 1 (tile_shape_total_bytes sh) in
      let tr' :=
        if zero_pad then
          OpDmaWait sem :: OpDmaStart sem dst_tid xfer :: OpVmemZero dst_tid :: tpu_as_trace_rev st
        else
          OpDmaWait sem :: OpDmaStart sem dst_tid xfer :: tpu_as_trace_rev st in
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev := tr';
              tpu_as_next_sem := next_sem;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToHbmStore _ src_tid sh =>
      let sem := tpu_as_next_sem st in
      let next_sem := Z.modulo (sem + 1) tpu_dma_sems in
      let xfer := Z.max 1 (tile_shape_total_bytes sh) in
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev :=
                OpDmaWait sem :: OpDmaStart sem src_tid xfer :: tpu_as_trace_rev st;
              tpu_as_next_sem := next_sem;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToContraction _ lhs_tid rhs_tid _ _ _ _ _ =>
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev :=
                OpVmemUse rhs_tid true :: OpVmemUse lhs_tid true :: tpu_as_trace_rev st;
              tpu_as_next_sem := tpu_as_next_sem st;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToAccumDrain dst_tid _ _ _ _ =>
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev := OpVmemUse dst_tid false :: tpu_as_trace_rev st;
              tpu_as_next_sem := tpu_as_next_sem st;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToTranspose dst_tid _ src_tid _ _ _ _
  | ToRowReduce dst_tid src_tid _ _ _
  | ToBroadcastRow dst_tid src_tid _ _ _
  | ToElemScalar dst_tid src_tid _ _ _ _ _ _ _
  | ToElemLut dst_tid src_tid _ _ _ _ _
  | ToElemUnaryExact dst_tid src_tid _ _ _ _ =>
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev :=
                OpVmemUse dst_tid false :: OpVmemUse src_tid false :: tpu_as_trace_rev st;
              tpu_as_next_sem := tpu_as_next_sem st;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToElemBinary dst_tid lhs_tid rhs_tid _ _ _ _ =>
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev :=
                OpVmemUse dst_tid false :: OpVmemUse rhs_tid false ::
                OpVmemUse lhs_tid false :: tpu_as_trace_rev st;
              tpu_as_next_sem := tpu_as_next_sem st;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToAffineScan dst_tid a_tid b_tid init_tid _ _ =>
      Some {| tpu_as_live := tpu_as_live st;
              tpu_as_placements_rev := tpu_as_placements_rev st;
              tpu_as_trace_rev :=
                OpVmemUse dst_tid false :: OpVmemUse init_tid false ::
                OpVmemUse b_tid false :: OpVmemUse a_tid false :: tpu_as_trace_rev st;
              tpu_as_next_sem := tpu_as_next_sem st;
              tpu_as_peak_bytes := tpu_as_peak_bytes st |}
  | ToCoreBarrier => Some st
  | ToFor trip body =>
      (fix go_rep (n : nat) (s : tpu_alloc_state) : option tpu_alloc_state :=
         match n with
         | O => Some s
         | S n' =>
             match (fix go_list (l : list tile_op) (s0 : tpu_alloc_state)
                        : option tpu_alloc_state :=
                      match l with
                      | [] => Some s0
                      | o :: os =>
                          match tpu_lower_op limit o s0 with
                          | Some s1 => go_list os s1
                          | None => None
                          end
                      end) body s with
             | Some s1 => go_rep n' s1
             | None => None
             end
         end) trip st
  end.

Fixpoint tpu_lower_ops (limit : Z) (ops : list tile_op) (st : tpu_alloc_state)
    : option tpu_alloc_state :=
  match ops with
  | [] => Some st
  | op :: rest =>
      match tpu_lower_op limit op st with
      | Some st' => tpu_lower_ops limit rest st'
      | None => None
      end
  end.

Record tpu_alloc_result : Type := {
  tpu_ar_placements : list (nat * tpu_vmem_buf);
  tpu_ar_trace : list tpu_dma_op;
  tpu_ar_peak_bytes : Z
}.

Definition allocate_tpu_tile_ops (gen : tpu_gen) (ops : list tile_op)
    : option tpu_alloc_result :=
  let limit := tpu_vmem_bytes_limit gen in
  match tpu_lower_ops limit ops tpu_alloc_state_init with
  | None => None
  | Some st =>
      let trace := rev (tpu_as_trace_rev st) in
      if tpu_dma_checkb limit tpu_dma_init trace then
        Some {| tpu_ar_placements := rev (tpu_as_placements_rev st);
                tpu_ar_trace := trace;
                tpu_ar_peak_bytes := tpu_as_peak_bytes st |}
      else None
  end.

Definition tpu_alloc_state_bounded (limit : Z) (st : tpu_alloc_state) : Prop :=
  Forall (fun entry => match entry with (_, b) => tpu_vmem_buf_valid_prop limit b end)
         (tpu_as_placements_rev st) /\
  tpu_as_peak_bytes st <= limit.

Local Fixpoint tpu_lower_op_bounded (limit : Z) (op : tile_op) {struct op} :
  forall st st',
    tpu_alloc_state_bounded limit st ->
    tpu_lower_op limit op st = Some st' ->
    tpu_alloc_state_bounded limit st'.
Proof.
  destruct op; intros st st' [Hpl Hpk] Hstep; cbn [tpu_lower_op] in Hstep.
  - destruct (0 <? tile_shape_total_bytes sh); [|discriminate].
    destruct (tpu_first_fit_start limit (tpu_align_vreg_bytes (tile_shape_total_bytes sh))
                (tpu_as_live st)) as [start|] eqn:Hff; [|discriminate].
    injection Hstep as <-.
    pose proof (tpu_first_fit_start_spec limit _ _ _ Hff) as [Hval Hle].
    split; cbn; [constructor; assumption | lia].
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - injection Hstep as <-. split; assumption.
  - revert st st' Hpl Hpk Hstep.
    induction trip_count as [|n IHn]; intros st st' Hpl Hpk Hstep.
    + injection Hstep as <-. split; assumption.
    + set (go_list :=
        fix go_list (l : list tile_op) (s0 : tpu_alloc_state) : option tpu_alloc_state :=
          match l with
          | [] => Some s0
          | o :: os =>
              match tpu_lower_op limit o s0 with
              | Some s1 => go_list os s1
              | None => None
              end
          end) in *.
      assert (Hbody : forall s0 s1,
                tpu_alloc_state_bounded limit s0 ->
                go_list body s0 = Some s1 ->
                tpu_alloc_state_bounded limit s1).
      { clear IHn Hstep Hpl Hpk st st' n.
        induction body as [|hd tl IHl]; intros s0 s1 Hb0 Hgl; cbn in Hgl.
        - injection Hgl as <-. exact Hb0.
        - destruct (tpu_lower_op limit hd s0) as [sm|] eqn:Hhd; [|discriminate].
          eapply IHl; [|exact Hgl].
          eapply tpu_lower_op_bounded; eassumption. }
      destruct (go_list body st) as [s1|] eqn:Hb; [|discriminate].
      destruct (Hbody st s1 (conj Hpl Hpk) Hb) as [Hpl1 Hpk1].
      eapply IHn; eassumption.
Qed.

Local Lemma tpu_lower_ops_bounded : forall limit ops st st',
  tpu_alloc_state_bounded limit st ->
  tpu_lower_ops limit ops st = Some st' ->
  tpu_alloc_state_bounded limit st'.
Proof.
  intros limit ops.
  induction ops as [|op rest IH]; intros st st' Hb Hrun; cbn in Hrun.
  - injection Hrun as <-. exact Hb.
  - destruct (tpu_lower_op limit op st) as [st1|] eqn:Hstep; [|discriminate].
    eapply IH; [eapply tpu_lower_op_bounded; eassumption | exact Hrun].
Qed.

Local Fixpoint tpu_lower_op_mono (l1 l2 : Z) (op : tile_op) {struct op} :
  l1 <= l2 ->
  forall st st',
    tpu_lower_op l1 op st = Some st' ->
    tpu_lower_op l2 op st = Some st'.
Proof.
  destruct op; intros Hle st st' Hstep; cbn [tpu_lower_op] in *; try exact Hstep.
  - destruct (0 <? tile_shape_total_bytes sh); [|discriminate].
    destruct (tpu_first_fit_start l1 (tpu_align_vreg_bytes (tile_shape_total_bytes sh))
                (tpu_as_live st)) as [start|] eqn:Hff; [|discriminate].
    rewrite (tpu_first_fit_start_mono l1 l2 _ _ _ Hle Hff). exact Hstep.
  - revert st st' Hstep.
    induction trip_count as [|n IHn]; intros st st' Hstep; [exact Hstep|].
    set (go1 :=
      fix go_list (l : list tile_op) (s0 : tpu_alloc_state) : option tpu_alloc_state :=
        match l with
        | [] => Some s0
        | o :: os =>
            match tpu_lower_op l1 o s0 with
            | Some s1 => go_list os s1
            | None => None
            end
        end) in *.
    set (go2 :=
      fix go_list (l : list tile_op) (s0 : tpu_alloc_state) : option tpu_alloc_state :=
        match l with
        | [] => Some s0
        | o :: os =>
            match tpu_lower_op l2 o s0 with
            | Some s1 => go_list os s1
            | None => None
            end
        end) in *.
    assert (Hgo : forall s0 s1, go1 body s0 = Some s1 -> go2 body s0 = Some s1).
    { clear IHn Hstep st st' n.
      induction body as [|hd tl IHl]; intros s0 s1 H1; cbn in *; [exact H1|].
      destruct (tpu_lower_op l1 hd s0) as [sm|] eqn:Hhd; [|discriminate].
      rewrite (tpu_lower_op_mono l1 l2 hd Hle s0 sm Hhd).
      apply IHl. exact H1. }
    destruct (go1 body st) as [s1|] eqn:Hb; [|discriminate].
    rewrite (Hgo st s1 Hb).
    apply IHn. exact Hstep.
Qed.

Local Lemma tpu_lower_ops_mono : forall l1 l2 ops st st',
  l1 <= l2 ->
  tpu_lower_ops l1 ops st = Some st' ->
  tpu_lower_ops l2 ops st = Some st'.
Proof.
  intros l1 l2 ops.
  induction ops as [|op rest IH]; intros st st' Hle Hrun; cbn in *; [exact Hrun|].
  destruct (tpu_lower_op l1 op st) as [st1|] eqn:Hstep; [|discriminate].
  rewrite (tpu_lower_op_mono l1 l2 op Hle st st1 Hstep).
  eapply IH; eassumption.
Qed.

(** Main soundness theorem for the TPU 1D 4,096B-aligned VMEM & 8-semaphore DMA allocator. *)
Theorem allocate_tpu_tile_ops_sound : forall gen ops res,
  allocate_tpu_tile_ops gen ops = Some res ->
  exists st',
    tpu_dma_run (tpu_vmem_bytes_limit gen) tpu_dma_init (tpu_ar_trace res) = Some st' /\
    tpu_dma_inv (tpu_vmem_bytes_limit gen) st' /\
    (forall sem, tpu_dma_sem_validb sem = true -> tds_sems st' sem = DmaIdle) /\
    Forall (fun entry => match entry with (_, b) => tpu_vmem_buf_valid_prop (tpu_vmem_bytes_limit gen) b end)
           (tpu_ar_placements res) /\
    tpu_ar_peak_bytes res <= tpu_vmem_bytes_limit gen.
Proof.
  intros gen ops res Halloc.
  unfold allocate_tpu_tile_ops in Halloc.
  destruct (tpu_lower_ops (tpu_vmem_bytes_limit gen) ops tpu_alloc_state_init)
    as [st|] eqn:Hlow; [|discriminate].
  destruct (tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init
              (rev (tpu_as_trace_rev st))) eqn:Hchk; [|discriminate].
  injection Halloc as <-. cbn [tpu_ar_trace tpu_ar_placements tpu_ar_peak_bytes].
  destruct (tpu_dma_checkb_sound (tpu_vmem_bytes_limit gen)
              (rev (tpu_as_trace_rev st)) Hchk) as [st' [Hrun [Hinv Hidle]]].
  assert (Hinit : tpu_alloc_state_bounded (tpu_vmem_bytes_limit gen) tpu_alloc_state_init).
  { split; [constructor | destruct gen; cbn; lia]. }
  pose proof (tpu_lower_ops_bounded (tpu_vmem_bytes_limit gen) ops tpu_alloc_state_init st Hinit Hlow)
    as [Hpl Hpk].
  exists st'.
  split; [exact Hrun|].
  split; [exact Hinv|].
  split; [exact Hidle|].
  split; [apply Forall_rev; exact Hpl | exact Hpk].
Qed.

(** Forward compatibility: any [tile_op] program accepted on [TpuV5e] (16 MiB VMEM)
    allocates identically and passes DMA/VMEM checking on [TpuV6e] (32 MiB VMEM). *)
Theorem allocate_tpu_v5e_to_v6e : forall ops res,
  allocate_tpu_tile_ops TpuV5e ops = Some res ->
  allocate_tpu_tile_ops TpuV6e ops = Some res /\
  tpu_dma_checkb (tpu_vmem_bytes_limit TpuV6e) tpu_dma_init (tpu_ar_trace res) = true.
Proof.
  intros ops res Halloc.
  unfold allocate_tpu_tile_ops in *.
  destruct (tpu_lower_ops (tpu_vmem_bytes_limit TpuV5e) ops tpu_alloc_state_init)
    as [st|] eqn:Hlow; [|discriminate].
  destruct (tpu_dma_checkb (tpu_vmem_bytes_limit TpuV5e) tpu_dma_init
              (rev (tpu_as_trace_rev st))) eqn:Hchk; [|discriminate].
  injection Halloc as <-.
  pose proof (tpu_lower_ops_mono
                (tpu_vmem_bytes_limit TpuV5e) (tpu_vmem_bytes_limit TpuV6e)
                ops tpu_alloc_state_init st
                ltac:(cbn; lia) Hlow) as Hlow6.
  pose proof (tpu_v5e_valid_lifecycle_valid_on_v6e (rev (tpu_as_trace_rev st)) Hchk) as Hchk6.
  cbn [tpu_ar_trace]. rewrite Hlow6, Hchk6. split; reflexivity.
Qed.

(** ** 3. Executable Positive Schedule & Negative-Control Theorems *)

Definition is_some {A : Type} (o : option A) : bool :=
  match o with Some _ => true | None => false end.

(** *** Positive Schedule 1: 2-stage double-buffered 8-bank GEMM *)
Definition sh_128x128_bf16 : tile_shape :=
  {| ts_p := 128%nat; ts_f := 128%nat; ts_dtype := TileBF16 |}.
Definition sh_128x512_bf16 : tile_shape :=
  {| ts_p := 128%nat; ts_f := 512%nat; ts_dtype := TileBF16 |}.
Definition sh_128x512_f32 : tile_shape :=
  {| ts_p := 128%nat; ts_f := 512%nat; ts_dtype := TileF32 |}.

Definition sample_gemm_8bank_ops : list tile_op :=
  [ ToAllocTile 0%nat sh_128x128_bf16 true;
    ToAllocTile 1%nat sh_128x512_bf16 true;
    ToAllocTile 2%nat sh_128x128_bf16 true;
    ToAllocTile 3%nat sh_128x512_bf16 true;
    ToAllocTile 4%nat sh_128x512_f32  false;
    ToHbmLoad 0%nat 0%nat sh_128x128_bf16 true;
    ToHbmLoad 1%nat 1%nat sh_128x512_bf16 true;
    ToContraction 0 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 1 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 2 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 3 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 4 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 5 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 6 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToContraction 7 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
    ToHbmLoad 2%nat 0%nat sh_128x128_bf16 true;
    ToHbmLoad 3%nat 1%nat sh_128x512_bf16 true;
    ToContraction 0 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 1 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 2 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 3 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 4 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 5 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 6 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToContraction 7 2%nat 3%nat 128%nat 128%nat 512%nat TileBF16 true;
    ToAccumDrain 4%nat 0 128%nat 512%nat false;
    ToAccumDrain 4%nat 1 128%nat 512%nat false;
    ToAccumDrain 4%nat 2 128%nat 512%nat false;
    ToAccumDrain 4%nat 3 128%nat 512%nat false;
    ToAccumDrain 4%nat 4 128%nat 512%nat false;
    ToAccumDrain 4%nat 5 128%nat 512%nat false;
    ToAccumDrain 4%nat 6 128%nat 512%nat false;
    ToAccumDrain 4%nat 7 128%nat 512%nat false;
    ToHbmStore 2%nat 4%nat sh_128x512_f32;
    ToFreeTile 4%nat; ToFreeTile 3%nat; ToFreeTile 2%nat;
    ToFreeTile 1%nat; ToFreeTile 0%nat ].

Theorem pos_gemm_double_buf_trn1_and_trn2_ok :
  is_some (allocate_trn_tile_ops TrnNCv2 sample_gemm_8bank_ops) = true /\
  is_some (allocate_trn_tile_ops TrnNCv3 sample_gemm_8bank_ops) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** *** Positive Schedule 2: Dual-engine PSUM drain GEMM (4 VE + 4 SE) *)
Definition sample_dual_engine_gemm_ops : list tile_op :=
  pass_dual_engine_drain 4 sample_gemm_8bank_ops.

Theorem pos_dual_engine_gemm_trn1_and_trn2_ok :
  is_some (allocate_trn_tile_ops TrnNCv2 sample_dual_engine_gemm_ops) = true /\
  is_some (allocate_trn_tile_ops TrnNCv3 sample_dual_engine_gemm_ops) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** *** Positive Schedule 3: 5-buffer live-range-reuse elementwise update (in-place AdamW style) *)
Definition sample_5buf_reuse_elemwise_ops : list tile_op :=
  pass_offload_ve_to_se
    [ ToAllocTile 0%nat sh_128x512_f32 true;   (* p *)
      ToAllocTile 1%nat sh_128x512_f32 true;   (* g *)
      ToAllocTile 2%nat sh_128x512_f32 true;   (* m *)
      ToAllocTile 3%nat sh_128x512_f32 true;   (* v *)
      ToAllocTile 4%nat sh_128x512_f32 false;  (* tmp0 *)
      ToElemBinary 4%nat 1%nat 1%nat TileBinMul 128%nat 512%nat TileF32;
      ToElemScalar 4%nat 4%nat TileBinMul 1 100 None 128%nat 512%nat false;
      ToElemBinary 3%nat 3%nat 4%nat TileBinAdd 128%nat 512%nat TileF32;
      ToFreeTile 4%nat;                        (* release tmp0 strip *)
      ToAllocTile 5%nat sh_128x512_f32 false;  (* tmp1 reuses tmp0 strip! *)
      ToElemUnaryExact 5%nat 3%nat TileUnarySqrt 128%nat 512%nat false;
      ToElemBinary 0%nat 0%nat 5%nat TileBinSub 128%nat 512%nat TileF32;
      ToFreeTile 5%nat; ToFreeTile 3%nat; ToFreeTile 2%nat;
      ToFreeTile 1%nat; ToFreeTile 0%nat ].

Theorem pos_5buf_reuse_elemwise_trn1_and_trn2_ok :
  (match allocate_trn_tile_ops TrnNCv2 sample_5buf_reuse_elemwise_ops with
   | Some res => Z.eqb (tar_peak_part_bytes res) (5 * 2048)
   | None => false
   end) = true /\
  is_some (allocate_trn_tile_ops TrnNCv3 sample_5buf_reuse_elemwise_ops) = true /\
  tile_ops_policy_okb TilePolicyExact sample_5buf_reuse_elemwise_ops = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** Positive Schedule 4: 18 MiB hoisted dual-GEMM (3 x 6 MiB weights + scratch < 24 MiB) *)
Definition sh_weight_6mib_bf16 : tile_shape :=
  {| ts_p := 128%nat; ts_f := (24 * 1024)%nat; ts_dtype := TileBF16 |}. (* 49152 B/part * 128 = 6 MiB *)

Definition sample_hoisted_18mib_dual_gemm_ops : list tile_op :=
  pass_dual_engine_drain 3
    [ ToAllocTile 0%nat sh_weight_6mib_bf16 true; (* W_gate: 6 MiB *)
      ToAllocTile 1%nat sh_weight_6mib_bf16 true; (* W_up  : 6 MiB *)
      ToAllocTile 2%nat sh_weight_6mib_bf16 true; (* W_down: 6 MiB *)
      ToAllocTile 3%nat sh_128x512_f32 true;      (* x *)
      ToAllocTile 4%nat sh_128x512_f32 false;     (* x_t *)
      ToAllocTile 5%nat sh_128x512_f32 false;     (* gate *)
      ToAllocTile 6%nat sh_128x512_f32 false;     (* up *)
      ToAllocTile 7%nat sh_128x512_f32 false;     (* out *)
      ToFor 2%nat
        [ ToTranspose 4%nat 0 3%nat 128%nat 128%nat TileBF16 false;
          ToContraction 1 4%nat 0%nat 128%nat 128%nat 512%nat TileBF16 false;
          ToContraction 2 4%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false;
          ToAccumDrain 5%nat 1 128%nat 512%nat false;
          ToAccumDrain 6%nat 2 128%nat 512%nat false;
          ToElemLut 5%nat 5%nat TileLutSilu 1 1 128%nat 512%nat;
          ToElemBinary 5%nat 5%nat 6%nat TileBinMul 128%nat 512%nat TileF32;
          ToContraction 3 5%nat 2%nat 128%nat 128%nat 512%nat TileBF16 false;
          ToAccumDrain 7%nat 3 128%nat 512%nat false ];
      ToFreeTile 7%nat; ToFreeTile 6%nat; ToFreeTile 5%nat; ToFreeTile 4%nat;
      ToFreeTile 3%nat; ToFreeTile 2%nat; ToFreeTile 1%nat; ToFreeTile 0%nat ].

Theorem pos_hoisted_18mib_dual_gemm_trn1_and_trn2_ok :
  is_some (allocate_trn_tile_ops TrnNCv2 sample_hoisted_18mib_dual_gemm_ops) = true /\
  is_some (allocate_trn_tile_ops TrnNCv3 sample_hoisted_18mib_dual_gemm_ops) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** *** Positive Schedule 5: TPU 2-stage MXU GEMM (v5e 16 MiB & v6e 32 MiB) *)
Definition sample_tpu_mxu_gemm_ops : list tile_op :=
  [ ToAllocTile 0%nat sh_128x128_bf16 false;
    ToAllocTile 1%nat sh_128x128_bf16 false;
    ToAllocTile 2%nat sh_128x128_bf16 false;
    ToAllocTile 3%nat sh_128x128_bf16 false;
    ToAllocTile 4%nat sh_128x512_f32  true;
    ToHbmLoad 0%nat 0%nat sh_128x128_bf16 true;
    ToHbmLoad 1%nat 1%nat sh_128x128_bf16 true;
    ToContraction 0 0%nat 1%nat 128%nat 128%nat 128%nat TileBF16 false;
    ToHbmLoad 2%nat 0%nat sh_128x128_bf16 true;
    ToHbmLoad 3%nat 1%nat sh_128x128_bf16 true;
    ToContraction 0 2%nat 3%nat 128%nat 128%nat 128%nat TileBF16 true;
    ToAccumDrain 4%nat 0 128%nat 128%nat false;
    ToHbmStore 2%nat 4%nat sh_128x512_f32;
    ToFreeTile 4%nat; ToFreeTile 3%nat; ToFreeTile 2%nat;
    ToFreeTile 1%nat; ToFreeTile 0%nat ].

Theorem pos_tpu_mxu_gemm_v5e_and_v6e_ok :
  is_some (allocate_tpu_tile_ops TpuV5e sample_tpu_mxu_gemm_ops) = true /\
  is_some (allocate_tpu_tile_ops TpuV6e sample_tpu_mxu_gemm_ops) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** *** Negative Controls (Fail-Closed Rejection Proofs) *)

(** (1) >24 MiB SBUF overflow is rejected on [TrnNCv2] (24 MiB), while fitting on [TrnNCv3] (28 MiB). *)
Definition sh_25mib_f32 : tile_shape :=
  {| ts_p := 128%nat; ts_f := (50 * 1024)%nat; ts_dtype := TileF32 |}. (* 204800 B/part = 25 MiB *)

Theorem neg_trn_ncv2_sbuf_overflow_25mib_rejected :
  allocate_trn_tile_ops TrnNCv2
    [ ToAllocTile 0%nat sh_25mib_f32 true; ToFreeTile 0%nat ] = None /\
  is_some (allocate_trn_tile_ops TrnNCv3
    [ ToAllocTile 0%nat sh_25mib_f32 true; ToFreeTile 0%nat ]) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** (2) >16 MiB VMEM overflow is rejected on [TpuV5e] (16 MiB), while fitting on [TpuV6e] (32 MiB). *)
Definition sh_17mib_f32 : tile_shape :=
  {| ts_p := 128%nat; ts_f := (34 * 1024)%nat; ts_dtype := TileF32 |}. (* 17,825,792 B = 17 MiB *)

Theorem neg_tpu_v5e_vmem_overflow_17mib_rejected :
  allocate_tpu_tile_ops TpuV5e
    [ ToAllocTile 0%nat sh_17mib_f32 true; ToFreeTile 0%nat ] = None /\
  is_some (allocate_tpu_tile_ops TpuV6e
    [ ToAllocTile 0%nat sh_17mib_f32 true; ToFreeTile 0%nat ]) = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** (3) Undrained PSUM bank at end of program is rejected on both [TrnNCv2] and [TrnNCv3]. *)
Theorem neg_trn_undrained_psum_bank_rejected :
  allocate_trn_tile_ops TrnNCv2
    [ ToContraction 0 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false ] = None /\
  allocate_trn_tile_ops TrnNCv3
    [ ToContraction 0 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false ] = None.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** (4) CUDA ["sm_80"] and ["sm_90a"] target schedules are rejected. *)
Theorem neg_cuda_sm80_target_schedule_rejected :
  tile_schedule_target_legalb "sm_80"%string default_tile_schedule_spec = false /\
  tile_schedule_target_legalb "sm_90a"%string default_tile_schedule_spec = false.
Proof.
  vm_compute. split; reflexivity.
Qed.

(** (5) Unzeroed MXU operand on TPU is rejected by [OpVmemUse _ true]. *)
Theorem neg_tpu_unzeroed_mxu_operand_rejected :
  allocate_tpu_tile_ops TpuV5e
    [ ToAllocTile 0%nat sh_128x128_bf16 false;
      ToAllocTile 1%nat sh_128x128_bf16 true;
      ToContraction 0 0%nat 1%nat 128%nat 128%nat 128%nat TileBF16 false;
      ToFreeTile 1%nat; ToFreeTile 0%nat ] = None.
Proof.
  vm_compute. reflexivity.
Qed.

(** (6) Exact policy rejects contractions, LUT ops, non-bit-exact transposes,
    and multi-element FP sum reductions. *)
Theorem neg_exact_policy_rejects_approx_ops :
  tile_ops_policy_okb TilePolicyExact
    [ ToContraction 0 0%nat 1%nat 128%nat 128%nat 512%nat TileBF16 false ] = false /\
  tile_ops_policy_okb TilePolicyExact
    [ ToElemLut 1%nat 0%nat TileLutExp 1 1 128%nat 512%nat ] = false /\
  tile_ops_policy_okb TilePolicyExact
    [ ToTranspose 1%nat 0 0%nat 128%nat 128%nat TileBF16 false ] = false /\
  tile_ops_policy_okb TilePolicyExact
    [ ToRowReduce 1%nat 0%nat TileRedAdd 128%nat 64%nat ] = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
