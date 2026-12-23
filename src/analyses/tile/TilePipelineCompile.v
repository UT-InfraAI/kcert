(** * Unified Verified Scratchpad Tile Pipeline Compiler (Lower -> Opt -> Alloc).

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*] and
    [Kcert.Analyses.tile.*]. Zero axioms, zero [Admitted], zero [Reals]
    (100% [Closed under the global context]).

    Composes canonical target-capability-parameterized lowering
    ([TileProgramLowering.lower_bound_slice_to_tile_program]), generic
    target-parameterized optimization ([TileOptPasses.run_tile_opt_pipeline]
    with non-expanding fallback [run_tile_opt_pipeline_safe] and raw fallback),
    numerical policy gating ([TileProgramIR.tile_program_policy_okb]), and
    inductive scratchpad allocation ([TileProgramAlloc.allocate_tile_program])
    into one verified entry point [compile_slice_to_verified_tile_program]. *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileSourceBinders TileStageFusion
  TileProgramIR TileProgramAlloc TileProgramLowering TileOptPasses.
Import ListNotations.

(** ** 1. Always-Non-Expanding Optimization Pipeline Fallback *)

Definition run_tile_opt_pipeline_safe
    (caps : tile_target_caps) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (tp : tile_program) : tile_program :=
  let tp1 := pass_unroll_unit_loops tp in
  let tp2 := pass_specialize_aligned_bounds tp1 in
  let tp3 := pass_copy_slice_and_coalesce caps tp2 in
  let tp4 := pass_peephole_fuse caps pol sched tp3 in
  let tp5 := pass_sink_allocs caps tp4 in
  let tp6 := pass_peel_first_iter caps tp5 in
  let tp7a :=
    if tss_offload_ve_to_se sched && negb (Nat.eqb (ttc_accum_banks caps) 0%nat) then
      pass_tp_offload_ve_to_se tp6
    else tp6 in
  match tss_dual_engine_split sched with
  | Some split =>
      if negb (Nat.eqb (ttc_accum_banks caps) 0%nat) then
        pass_tp_dual_engine_drain split tp7a
      else tp7a
  | None => tp7a
  end.

Theorem run_tile_opt_pipeline_safe_preserves_policy : forall caps pol sched tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (run_tile_opt_pipeline_safe caps pol sched tp) = true.
Proof.
  intros caps pol sched tp H0.
  unfold run_tile_opt_pipeline_safe.
  destruct (tss_dual_engine_split sched) as [split|],
           (tss_offload_ve_to_se sched),
           (negb (Nat.eqb (ttc_accum_banks caps) 0%nat));
    cbn [andb];
    try apply pass_tp_dual_engine_drain_preserves_policy;
    try apply pass_tp_offload_ve_to_se_preserves_policy;
    apply pass_peel_first_iter_preserves_policy;
    apply pass_sink_allocs_preserves_policy;
    apply pass_peephole_fuse_preserves_policy;
    apply pass_copy_slice_and_coalesce_preserves_policy;
    apply pass_specialize_aligned_bounds_preserves_policy;
    apply pass_unroll_unit_loops_preserves_policy;
    exact H0.
Qed.

(** ** 2. Metadata Preservation Across All Optimization Passes *)

Local Lemma pass_unroll_unit_loops_discarded : forall tp,
  tp_discarded_bufs (pass_unroll_unit_loops tp) = tp_discarded_bufs tp.
Proof. reflexivity. Qed.

Local Lemma pass_specialize_aligned_bounds_discarded : forall tp,
  tp_discarded_bufs (pass_specialize_aligned_bounds tp) = tp_discarded_bufs tp.
Proof. reflexivity. Qed.

Local Lemma pass_select_reuse_loop_order_discarded : forall caps tp,
  tp_discarded_bufs (pass_select_reuse_loop_order caps tp) = tp_discarded_bufs tp.
Proof. reflexivity. Qed.

Local Lemma pass_hoist_readonly_and_strips_discarded : forall caps sched tp,
  tp_discarded_bufs (pass_hoist_readonly_and_strips caps sched tp) = tp_discarded_bufs tp.
Proof.
  intros caps sched tp. unfold pass_hoist_readonly_and_strips.
  destruct (hoist_readonly_and_strips_fuel _ _ _ _ _ _) as [[body' _] _].
  reflexivity.
Qed.

Local Lemma pass_unroll_and_jam_discarded : forall caps sched tp,
  tp_discarded_bufs (pass_unroll_and_jam caps sched tp) = tp_discarded_bufs tp.
Proof.
  intros caps sched tp. unfold pass_unroll_and_jam.
  destruct (Nat.eqb (ttc_accum_banks caps) 0%nat); [reflexivity|].
  destruct (unroll_and_jam_stmts_fuel _ _ _ _ _ _) as [body' _].
  reflexivity.
Qed.

Local Lemma pass_copy_slice_and_coalesce_discarded : forall caps tp,
  tp_discarded_bufs (pass_copy_slice_and_coalesce caps tp) = tp_discarded_bufs tp.
Proof. reflexivity. Qed.

Local Lemma pass_peephole_fuse_discarded : forall caps pol sched tp,
  tp_discarded_bufs (pass_peephole_fuse caps pol sched tp) = tp_discarded_bufs tp.
Proof.
  intros caps pol sched tp. unfold pass_peephole_fuse.
  destruct (peephole_fuse_stmts_fuel _ _ _ _ _ _ _) as [body' _].
  reflexivity.
Qed.

Local Lemma pass_sink_allocs_discarded : forall caps tp,
  tp_discarded_bufs (pass_sink_allocs caps tp) = tp_discarded_bufs tp.
Proof.
  intros caps tp. unfold pass_sink_allocs.
  destruct (negb (ttc_allow_scoped_allocs caps)); reflexivity.
Qed.

Local Lemma pass_peel_first_iter_discarded : forall caps tp,
  tp_discarded_bufs (pass_peel_first_iter caps tp) = tp_discarded_bufs tp.
Proof.
  intros caps tp. unfold pass_peel_first_iter.
  destruct (peel_first_iter_stmts_fuel _ _ _ _) as [body' _].
  reflexivity.
Qed.

Local Lemma pass_tp_dual_engine_drain_discarded : forall split tp,
  tp_discarded_bufs (pass_tp_dual_engine_drain split tp) = tp_discarded_bufs tp.
Proof. reflexivity. Qed.

Local Lemma pass_tp_offload_ve_to_se_discarded : forall tp,
  tp_discarded_bufs (pass_tp_offload_ve_to_se tp) = tp_discarded_bufs tp.
Proof. reflexivity. Qed.

Lemma run_tile_opt_pipeline_preserves_discarded : forall caps pol sched tp,
  tp_discarded_bufs (run_tile_opt_pipeline caps pol sched tp) = tp_discarded_bufs tp.
Proof.
  intros caps pol sched tp. unfold run_tile_opt_pipeline.
  destruct (tss_dual_engine_split sched) as [split|],
           (tss_offload_ve_to_se sched),
           (negb (Nat.eqb (ttc_accum_banks caps) 0%nat));
    cbn [andb];
    repeat (rewrite ?pass_tp_dual_engine_drain_discarded,
                    ?pass_tp_offload_ve_to_se_discarded,
                    pass_peel_first_iter_discarded,
                    pass_sink_allocs_discarded,
                    pass_peephole_fuse_discarded,
                    pass_copy_slice_and_coalesce_discarded,
                    pass_unroll_and_jam_discarded,
                    pass_hoist_readonly_and_strips_discarded,
                    pass_select_reuse_loop_order_discarded,
                    pass_specialize_aligned_bounds_discarded,
                    pass_unroll_unit_loops_discarded; reflexivity).
Qed.

Lemma run_tile_opt_pipeline_safe_preserves_discarded : forall caps pol sched tp,
  tp_discarded_bufs (run_tile_opt_pipeline_safe caps pol sched tp) = tp_discarded_bufs tp.
Proof.
  intros caps pol sched tp. unfold run_tile_opt_pipeline_safe.
  destruct (tss_dual_engine_split sched) as [split|],
           (tss_offload_ve_to_se sched),
           (negb (Nat.eqb (ttc_accum_banks caps) 0%nat));
    cbn [andb];
    repeat (rewrite ?pass_tp_dual_engine_drain_discarded,
                    ?pass_tp_offload_ve_to_se_discarded,
                    pass_peel_first_iter_discarded,
                    pass_sink_allocs_discarded,
                    pass_peephole_fuse_discarded,
                    pass_copy_slice_and_coalesce_discarded,
                    pass_specialize_aligned_bounds_discarded,
                    pass_unroll_unit_loops_discarded; reflexivity).
Qed.

(** ** 3. Verified Lower -> Optimize -> Allocate Entrypoint *)

Definition compile_slice_to_verified_tile_program
    (arch : string) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (sym : string)
    (stages : list bound_pipeline_stage) (live_after : list nat)
    : option (fused_slice_plan * tile_program * tile_program_placement * list nat) :=
  if tile_schedule_target_legalb arch sched then
    match tile_target_caps_of_arch arch with
    | None => None
    | Some caps =>
        match lower_bound_slice_to_tile_program caps sched sym stages live_after with
        | None => None
        | Some (plan, tp_raw, disc) =>
            if tile_program_policy_okb pol tp_raw then
              let tp_opt := run_tile_opt_pipeline caps pol sched tp_raw in
              match allocate_tile_program arch tp_opt with
              | Some pl =>
                  if tile_program_policy_okb pol tp_opt then
                    Some (plan, tp_opt, pl, disc)
                  else None
              | None =>
                  let tp_safe := run_tile_opt_pipeline_safe caps pol sched tp_raw in
                  match allocate_tile_program arch tp_safe with
                  | Some pl =>
                      if tile_program_policy_okb pol tp_safe then
                        Some (plan, tp_safe, pl, disc)
                      else None
                  | None =>
                      match allocate_tile_program arch tp_raw with
                      | Some pl => Some (plan, tp_raw, pl, disc)
                      | None => None
                      end
                  end
              end
            else None
        end
    end
  else None.

(** ** 4. Closed Soundness Theorems (Zero Axioms, Zero [Admitted]) *)

Theorem compile_slice_to_verified_tile_program_rejects_cuda :
  forall pol sched sym stages live,
    compile_slice_to_verified_tile_program "sm_80"%string pol sched sym stages live = None /\
    compile_slice_to_verified_tile_program "sm_90a"%string pol sched sym stages live = None.
Proof.
  intros pol sched sym stages live.
  pose proof (tile_schedule_target_legalb_rejects_cuda sched) as [H80 H90].
  unfold compile_slice_to_verified_tile_program.
  rewrite H80, H90. split; reflexivity.
Qed.

Theorem compile_slice_to_verified_tile_program_sound :
  forall arch pol sched sym stages live plan tp pl disc,
    compile_slice_to_verified_tile_program arch pol sched sym stages live =
      Some (plan, tp, pl, disc) ->
    tile_schedule_target_legalb arch sched = true /\
    tile_program_policy_okb pol tp = true /\
    tp_discarded_bufs tp = disc /\
    (forall b, In b disc -> ~ In b live) /\
    allocate_tile_program arch tp = Some pl /\
    tile_program_alloc_sound_prop arch tp pl /\
    (pol = TilePolicyExact ->
       (forall st, tile_stmt_in_stmts st (tp_body tp) -> tile_stmt_exact_safe st) /\
       tile_program_lut_obligations tp = []).
Proof.
  intros arch pol sched sym stages live plan tp pl disc H.
  unfold compile_slice_to_verified_tile_program in H.
  destruct (tile_schedule_target_legalb arch sched) eqn:Hleg; [|discriminate].
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Hcaps; [|discriminate].
  destruct (lower_bound_slice_to_tile_program caps sched sym stages live)
    as [[[plan0 tp_raw] disc0]|] eqn:Hlow; [|discriminate].
  destruct (tile_program_policy_okb pol tp_raw) eqn:Hpol_raw; [|discriminate].
  pose proof (lower_bound_slice_to_tile_program_discarded_dead
                _ _ _ _ _ _ _ _ Hlow) as [Hdisc_raw Hdead].
  set (tp_opt := run_tile_opt_pipeline caps pol sched tp_raw) in *.
  destruct (allocate_tile_program arch tp_opt) as [pl_opt|] eqn:Hal_opt.
  - destruct (tile_program_policy_okb pol tp_opt) eqn:Hpol_opt; [|discriminate].
    injection H as <- <- <- <-.
    split; [reflexivity|].
    split; [exact Hpol_opt|].
    split; [unfold tp_opt; rewrite run_tile_opt_pipeline_preserves_discarded; exact Hdisc_raw|].
    split; [exact Hdead|].
    split; [exact Hal_opt|].
    split; [apply allocate_tile_program_sound; exact Hal_opt|].
    intros ->. split.
    + intros st Hin. eapply tile_stmts_policy_exact_sound; [exact Hpol_opt | exact Hin].
    + apply tile_program_exact_no_lut_obligations. exact Hpol_opt.
  - set (tp_safe := run_tile_opt_pipeline_safe caps pol sched tp_raw) in *.
    destruct (allocate_tile_program arch tp_safe) as [pl_safe|] eqn:Hal_safe.
    + destruct (tile_program_policy_okb pol tp_safe) eqn:Hpol_safe; [|discriminate].
      injection H as <- <- <- <-.
      split; [reflexivity|].
      split; [exact Hpol_safe|].
      split; [unfold tp_safe; rewrite run_tile_opt_pipeline_safe_preserves_discarded; exact Hdisc_raw|].
      split; [exact Hdead|].
      split; [exact Hal_safe|].
      split; [apply allocate_tile_program_sound; exact Hal_safe|].
      intros ->. split.
      * intros st Hin. eapply tile_stmts_policy_exact_sound; [exact Hpol_safe | exact Hin].
      * apply tile_program_exact_no_lut_obligations. exact Hpol_safe.
    + destruct (allocate_tile_program arch tp_raw) as [pl_raw|] eqn:Hal_raw; [|discriminate].
      injection H as <- <- <- <-.
      split; [reflexivity|].
      split; [exact Hpol_raw|].
      split; [exact Hdisc_raw|].
      split; [exact Hdead|].
      split; [exact Hal_raw|].
      split; [apply allocate_tile_program_sound; exact Hal_raw|].
      intros ->. split.
      * intros st Hin. eapply tile_stmts_policy_exact_sound; [exact Hpol_raw | exact Hin].
      * apply tile_program_exact_no_lut_obligations. exact Hpol_raw.
Qed.
