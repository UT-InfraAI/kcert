(** * loop.map_group_pipeline: cell frame of one source body run (#1639 part B, frames).
    A body whose stored views are each stored exactly once, at the top level ([gp_split_store]), through
    dense FP32 views with pairwise distinct allocations, changes a memory cell only inside the word its
    store of some view addresses: [view_offset + i] where [i] is the store's index, read after the
    store's prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence
  AccessEvents Ordering Trace.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import InlineRegion.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun WordCells.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Events StoreEvents.
Import ListNotations.
Open Scope Z_scope.

Section Body.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Lemma gp_write_event_word : forall control memory steps stop final e A off,
  phase_run iw cfg context control memory steps stop final -> In e (run_events steps) ->
  writes_cell e A off = true -> event_width e = Store32 ->
  event_mode e = WriteAccess /\ event_allocation e = A /\ event_offset e <= off < event_offset e + 4.
Proof.
  intros control memory steps stop final e A off Run Member Writes Width.
  unfold writes_cell in Writes; apply andb_true_iff in Writes as [W Cov].
  pose proof (proj1 (access_writes_spec e) W) as Mode.
  pose proof (phase_run_events_valid _ _ _ _ _ _ _ _ _ Run Member) as Valid.
  destruct Valid as [a [_ [_ [_ [_ [_ [_ [_ [Len _]]]]]]]]].
  rewrite Width in Len; cbn in Len.
  unfold covers_cell in Cov; apply andb_true_iff in Cov as [Cov Hi]; apply andb_true_iff in Cov as [Id Lo].
  apply Nat.eqb_eq in Id; apply Z.leb_le in Lo; apply Z.ltb_lt in Hi; rewrite Len in Hi; cbn in Hi.
  split; [exact Mode|split; [exact Id|lia]].
Qed.

Lemma gp_cell_writes_cases : forall A off events,
  cell_writes A off events = [] \/ exists e, In e events /\ writes_cell e A off = true.
Proof.
  intros A off events; destruct (cell_writes A off events) as [|e rest] eqn:C; [left; reflexivity|right].
  assert (I : In e (cell_writes A off events)) by (rewrite C; left; reflexivity).
  unfold cell_writes in I; apply filter_In in I; exists e; exact I.
Qed.

Theorem gp_body_cell_frame : forall Top LV SV body fuel env memory values final,
  views_ok Top LV SV body -> existing_bindings_preserved Top env ->
  (forall w, SV w -> exists pre x idx rest, gp_split_store w body = Some (pre, (x, idx, rest)) /\
     ~ In w (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\ ~ In w (gp_store_views rest)) ->
  (forall w b d, SV w -> Top w = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E) ->
  (forall w w' b b' d d', SV w -> SV w' -> Top w = Some b -> Top w' = Some b' -> runtime_view_layout b = Some d ->
     runtime_view_layout b' = Some d' -> view_allocation d = view_allocation d' -> w = w') ->
  eval_region_in_context fuel iw cfg context YieldExit [] body env memory = Returned (values, final) ->
  forall A off, phase_cell final A off = phase_cell memory A off \/
    exists w pre x idx rest b d remaining L1 m1 i,
      SV w /\ gp_split_store w body = Some (pre, (x, idx, rest)) /\ Top w = Some b /\ runtime_view_layout b = Some d /\
      A = view_allocation d /\ eval_instruction_prefix fuel iw cfg context pre env memory = Returned (remaining, (L1, m1)) /\
      lookup_scalars L1 [idx] = Returned [Bits Index i] /\ 4 * (view_offset d + i) <= off < 4 * (view_offset d + i) + 4.
Proof.
  intros Top LV SV body fuel env memory values final Views Pres Split Dense Distinct Run A off.
  destruct (region_segment iw cfg context Top LV SV Ctx fuel YieldExit [] body env memory values final Views Pres Run)
    as [steps [ids [blocal [Seg [_ [_ Ok]]]]]].
  pose proof (Seg FinishThread) as Run1.
  pose proof (phase_run_memory _ _ _ _ _ _ _ _ Run1) as M1.
  destruct (gp_cell_writes_cases A off (run_events steps)) as [Nil|[e [Member Writes]]].
  { left; rewrite M1; apply apply_writes_untouched; exact Nil. }
  destruct (Ok e Member) as [w [b [d [Tw [Lw [Ae [Md [Wd _]]]]]]]].
  assert (Mode : event_mode e = WriteAccess).
  { unfold writes_cell in Writes; apply andb_true_iff in Writes as [W _]; exact (proj1 (access_writes_spec e) W). }
  destruct Md as [[R _]|[_ Sw]]; [congruence|].
  assert (Ae' : event_allocation e = A).
  { unfold writes_cell, covers_cell in Writes; apply andb_true_iff in Writes as [_ C].
    apply andb_true_iff in C as [C _]; apply andb_true_iff in C as [C _]; apply Nat.eqb_eq in C; exact C. }
  destruct (Split w Sw) as [pre [x [idx [rest [Sp [Npre Nrest]]]]]].
  pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Shape.
  rewrite Shape in Views, Run.
  destruct (store_split_events iw cfg context Ctx Top LV SV pre w x idx rest fuel YieldExit [] env memory values final
    Views Npre Nrest Pres Run) as [steps2 [ids2 [blocal2 [remaining [L1 [m1 [args [Seg2 [_ [_ [Pre [Args Cls]]]]]]]]]]]].
  pose proof (Seg2 FinishThread) as Run2.
  pose proof (phase_run_memory _ _ _ _ _ _ _ _ Run2) as M2.
  destruct (gp_cell_writes_cases A off (run_events steps2)) as [Nil|[e2 [Member2 Writes2]]].
  { left; rewrite M2; apply apply_writes_untouched; exact Nil. }
  right.
  destruct (Cls e2 Member2) as [Ok2|Exact].
  - exfalso.
    destruct Ok2 as [w2 [b2 [d2 [Tw2 [Lw2 [Ae2 [Md2 [Wd2 _]]]]]]]].
    assert (Mode2 : event_mode e2 = WriteAccess).
    { unfold writes_cell in Writes2; apply andb_true_iff in Writes2 as [W _]; exact (proj1 (access_writes_spec e2) W). }
    destruct Md2 as [[R _]|[_ [Sw2 Ne]]]; [congruence|].
    assert (Ae2' : event_allocation e2 = A).
    { unfold writes_cell, covers_cell in Writes2; apply andb_true_iff in Writes2 as [_ C].
      apply andb_true_iff in C as [C _]; apply andb_true_iff in C as [C _]; apply Nat.eqb_eq in C; exact C. }
    apply Ne; symmetry; apply (Distinct w w2 b b2 d d2 Sw Sw2 Tw Tw2 Lw Lw2); congruence.
  - destruct Exact as [Mode2 [b2 [dv [Tw2 [Lw2 [Ae2 [Wd2 Res]]]]]]].
    rewrite Tw in Tw2; injection Tw2 as <-; rewrite Lw in Lw2; injection Lw2 as <-.
    destruct (Dense w b d Sw Tw Lw) as [E DE].
    destruct (gp_dense_cell iw d E args (event_offset e2) DE Res) as [i [Ai [Ri Off]]].
    assert (W32 : event_width e2 = Store32) by (rewrite Wd2; exact (proj1 DE)).
    destruct (gp_write_event_word _ _ _ _ _ e2 A off Run2 Member2 Writes2 W32) as [_ [Al Cov]].
    exists w, pre, x, idx, rest, b, d, remaining, L1, m1, i.
    split; [exact Sw|split; [exact Sp|split; [exact Tw|split; [exact Lw|split; [congruence|split; [exact Pre|]]]]]].
    split; [rewrite Args, Ai; reflexivity|lia].
Qed.
End Body.
