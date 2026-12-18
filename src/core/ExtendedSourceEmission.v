(** * Proved Extended Source IR Emission Certificates

    Certifies [Kcert.Emit.ExtendedSourcePrinter] against
    [Kcert.Analyses.admission.ExtendedSourceAdmission] and
    [Kcert.Analyses.staged.ExtendedSourceIntakeTheory] for all 4
    [ExtendedSourceIR] families:
    1. [emit_ext_f64_proved_sound]
    2. [emit_ext_bounded_while_proved_sound] & [emit_ext_bounded_while_refuses_nonpositive_bound]
    3. [emit_ext_atomic_rmw_proved_sound] & [emit_ext_atomic_rmw_refuses_unseparated]
    4. [emit_ext_varlen_indirect_proved_sound], [emit_ext_varlen_refuses_bad_start],
       [emit_ext_varlen_refuses_oob]
    5. [emit_extended_source_kernel_sound] (unified certificate)

    Zero custom axioms: every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import ExtendedSourceIR IndirectAccess.
From Kcert.Spec.machine Require Import AtomicReduction.
From Kcert.Spec.target Require Import Baseline Capabilities.
From Kcert.Analyses.admission Require Import ExtendedSourceAdmission.
From Kcert.Emit Require Import NormalizedPrinter ExtendedSourcePrinter.
Import ListNotations.
Open Scope Z_scope.

Definition admit_extended_source_kernel (cfg : ext_source_kernel_cfg) : bool :=
  match cfg with
  | ExtCfgF64 c => check_ext_f64_kernelb c
  | ExtCfgBoundedWhile c => check_ext_bounded_whileb c
  | ExtCfgAtomicRmw c => check_ext_atomic_rmwb c
  | ExtCfgVarlenIndirect c => check_ext_varlen_indirectb c
  end.

Definition emit_extended_source_kernel (arch entry : string) (cfg : ext_source_kernel_cfg)
    : option string :=
  if String.eqb arch (ext_source_cfg_arch cfg) then
    print_extended_source_kernel entry cfg
  else None.

Definition emit_extended_source_for_target (target : baseline_target) (entry : string)
    (cfg : ext_source_kernel_cfg) : option string :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  emit_extended_source_kernel arch entry cfg.

(** ** 1. IEEE 754 binary64 ([f64]) emission soundness *)

Theorem emit_ext_f64_proved_sound : forall arch entry cfg mlir,
  emit_extended_source_kernel arch entry (ExtCfgF64 cfg) = Some mlir ->
  arch = efk_arch cfg /\
  (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
  normalized_symbol entry = true /\
  (0 < efk_n cfg)%nat /\
  (0 < efk_block cfg <= 1024)%nat /\
  ext_f64_memrefs_pairwise_disjoint (efk_memrefs cfg) /\
  Forall (fun m =>
    ext_f64_memref_wf (efm_extent m) (efm_base_byte m) /\
    0 < efm_extent m /\
    (forall i j,
      0 <= i < efm_extent m ->
      0 <= j < efm_extent m ->
      ext_f64_elem_addr (efm_base_byte m) i mod 8 = 0 /\
      (i <> j ->
        ext_f64_elem_addr (efm_base_byte m) i + 8 <= ext_f64_elem_addr (efm_base_byte m) j \/
        ext_f64_elem_addr (efm_base_byte m) j + 8 <= ext_f64_elem_addr (efm_base_byte m) i)))
    (efk_memrefs cfg).
Proof.
  intros arch entry cfg mlir Hem.
  unfold emit_extended_source_kernel in Hem; cbn [ext_source_cfg_arch print_extended_source_kernel] in Hem.
  destruct (String.eqb arch (efk_arch cfg)) eqn:Haeq; [|discriminate].
  apply String.eqb_eq in Haeq.
  unfold print_ext_f64_kernel in Hem.
  destruct (normalized_symbol entry && check_ext_f64_kernelb cfg) eqn:Hok; [|discriminate].
  apply Bool.andb_true_iff in Hok as [Hsym Hchk].
  destruct (check_ext_f64_kernelb_sound cfg Hchk) as (Harch & Hn & Hblk & Hdisj & Hfa).
  split; [exact Haeq|].
  split; [rewrite Haeq; exact Harch|].
  split; [exact Hsym|].
  split; [exact Hn|].
  split; [exact Hblk|].
  split; [exact Hdisj | exact Hfa].
Qed.

(** ** 2. Bounded [scf.while] emission soundness & refusal *)

Theorem emit_ext_bounded_while_proved_sound : forall arch entry cfg mlir,
  emit_extended_source_kernel arch entry (ExtCfgBoundedWhile cfg) = Some mlir ->
  let w := mk_ext_bounded_while_loop (Z.to_nat (ebw_step_dec cfg)) in
  let K := Z.to_nat (ebw_max_iters cfg) in
  arch = ebw_arch cfg /\
  (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
  normalized_symbol entry = true /\
  (0 < ebw_n cfg)%nat /\
  (0 < ebw_block cfg <= 1024)%nat /\
  (0 < K)%nat /\
  ext_while_variant_decreases w /\
  (forall s, (s <= K)%nat ->
    (exists s', eval_ext_while (S K) w s = Some s' /\ ew_cond w s' = false) /\
    eval_ext_while (S K) w s = Some (eval_bounded_for K (ew_cond w) (ew_step w) s)).
Proof.
  intros arch entry cfg mlir Hem w K.
  unfold emit_extended_source_kernel in Hem; cbn [ext_source_cfg_arch print_extended_source_kernel] in Hem.
  destruct (String.eqb arch (ebw_arch cfg)) eqn:Haeq; [|discriminate].
  apply String.eqb_eq in Haeq.
  unfold print_ext_bounded_while_kernel in Hem.
  destruct (normalized_symbol entry && check_ext_bounded_whileb cfg) eqn:Hok; [|discriminate].
  apply Bool.andb_true_iff in Hok as [Hsym Hchk].
  destruct (check_ext_bounded_whileb_sound cfg Hchk) as (Harch & Hn & Hblk & HK & Hvdec & Hterm).
  split; [exact Haeq|].
  split; [rewrite Haeq; exact Harch|].
  split; [exact Hsym|].
  split; [exact Hn|].
  split; [exact Hblk|].
  split; [exact HK|].
  split; [exact Hvdec | exact Hterm].
Qed.

Theorem emit_ext_bounded_while_refuses_nonpositive_bound : forall arch entry cfg,
  ebw_max_iters cfg <= 0 ->
  emit_extended_source_kernel arch entry (ExtCfgBoundedWhile cfg) = None.
Proof.
  intros arch entry cfg Hle.
  unfold emit_extended_source_kernel; cbn [ext_source_cfg_arch print_extended_source_kernel].
  destruct (String.eqb arch (ebw_arch cfg)); [|reflexivity].
  unfold print_ext_bounded_while_kernel.
  rewrite (check_ext_bounded_whileb_rejects_nonpositive_bound cfg Hle).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** 3. [memref.atomic_rmw] emission soundness & refusal *)

Theorem emit_ext_atomic_rmw_proved_sound : forall arch entry cfg mlir,
  emit_extended_source_kernel arch entry (ExtCfgAtomicRmw cfg) = Some mlir ->
  arch = ear_arch cfg /\
  (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
  normalized_symbol entry = true /\
  atomic_op_is_reduction (ear_op cfg) = true /\
  (0 < ear_n_elems cfg)%nat /\
  (0 < ear_out_len cfg)%nat /\
  (0 < ear_block cfg <= 1024)%nat /\
  ear_phase_separated cfg = true /\
  (atomic_op_is_int_commutative (ear_op cfg) = true ->
    forall alloc idx ops1 ops2 m0,
      Forall (fun e => ext_atomic_rmw_in_region e (ext_atomic_rmw_region cfg) /\
                       earmw_alloc e = alloc /\ earmw_index e = idx) ops1 ->
      Permutation ops1 ops2 ->
      run_ext_atomic_rmw ops1 m0 alloc (4 * idx) =
        run_ext_atomic_rmw ops2 m0 alloc (4 * idx)).
Proof.
  intros arch entry cfg mlir Hem.
  unfold emit_extended_source_kernel in Hem; cbn [ext_source_cfg_arch print_extended_source_kernel] in Hem.
  destruct (String.eqb arch (ear_arch cfg)) eqn:Haeq; [|discriminate].
  apply String.eqb_eq in Haeq.
  unfold print_ext_atomic_rmw_kernel in Hem.
  destruct (normalized_symbol entry && check_ext_atomic_rmwb cfg) eqn:Hok; [|discriminate].
  apply Bool.andb_true_iff in Hok as [Hsym Hchk].
  destruct (check_ext_atomic_rmwb_sound cfg Hchk)
    as (Harch & Hred & Hne & Hol & Hblk & Hphase & Hbridge).
  split; [exact Haeq|].
  split; [rewrite Haeq; exact Harch|].
  split; [exact Hsym|].
  split; [exact Hred|].
  split; [exact Hne|].
  split; [exact Hol|].
  split; [exact Hblk|].
  split; [exact Hphase | exact Hbridge].
Qed.

Theorem emit_ext_atomic_rmw_refuses_unseparated : forall arch entry cfg,
  ear_phase_separated cfg = false ->
  emit_extended_source_kernel arch entry (ExtCfgAtomicRmw cfg) = None.
Proof.
  intros arch entry cfg Hf.
  unfold emit_extended_source_kernel; cbn [ext_source_cfg_arch print_extended_source_kernel].
  destruct (String.eqb arch (ear_arch cfg)); [|reflexivity].
  unfold print_ext_atomic_rmw_kernel.
  rewrite (check_ext_atomic_rmwb_rejects_unseparated cfg Hf).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** 4. Varlen [cu_seqlens] indirect gather-reduce emission soundness & refusals *)

Theorem emit_ext_varlen_indirect_proved_sound : forall arch entry cfg mlir,
  emit_extended_source_kernel arch entry (ExtCfgVarlenIndirect cfg) = Some mlir ->
  let v := ext_varlen_of_cfg cfg in
  arch = evi_arch cfg /\
  (arch = "sm_80"%string \/ arch = "sm_90a"%string) /\
  normalized_symbol entry = true /\
  (0 < evi_block cfg <= 1024)%nat /\
  (0 < evf_batch_count v)%nat /\
  0 < evi_total_tokens cfg /\
  evf_total_tokens v <= evi_total_tokens cfg /\
  ext_varlen_for_wf v /\
  (forall b seg,
    ext_varlen_for_segment v b = Some seg ->
    varlen_segment_wf (evi_total_tokens cfg) seg) /\
  (forall tok,
    0 <= tok < evf_total_tokens v ->
    exists! b, exists seg,
      ext_varlen_for_segment v b = Some seg /\ token_in_segment tok seg).
Proof.
  intros arch entry cfg mlir Hem v.
  unfold emit_extended_source_kernel in Hem; cbn [ext_source_cfg_arch print_extended_source_kernel] in Hem.
  destruct (String.eqb arch (evi_arch cfg)) eqn:Haeq; [|discriminate].
  apply String.eqb_eq in Haeq.
  unfold print_ext_varlen_gather_reduce_kernel in Hem.
  destruct (normalized_symbol entry && check_ext_varlen_indirectb cfg) eqn:Hok; [|discriminate].
  apply Bool.andb_true_iff in Hok as [Hsym Hchk].
  destruct (check_ext_varlen_indirectb_sound cfg Hchk)
    as (Harch & Hblk & Hbatch & Htot & Hlast & Hvwf & Hsegwf & Hpart).
  split; [exact Haeq|].
  split; [rewrite Haeq; exact Harch|].
  split; [exact Hsym|].
  split; [exact Hblk|].
  split; [exact Hbatch|].
  split; [exact Htot|].
  split; [exact Hlast|].
  split; [exact Hvwf|].
  split; [exact Hsegwf | exact Hpart].
Qed.

Theorem emit_ext_varlen_refuses_bad_start : forall arch entry cfg c0 rest,
  evi_cu_seqlens cfg = c0 :: rest ->
  c0 <> 0 ->
  emit_extended_source_kernel arch entry (ExtCfgVarlenIndirect cfg) = None.
Proof.
  intros arch entry cfg c0 rest Heq Hnz.
  unfold emit_extended_source_kernel; cbn [ext_source_cfg_arch print_extended_source_kernel].
  destruct (String.eqb arch (evi_arch cfg)); [|reflexivity].
  unfold print_ext_varlen_gather_reduce_kernel.
  rewrite (check_ext_varlen_indirectb_rejects_bad_start cfg c0 rest Heq Hnz).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem emit_ext_varlen_refuses_oob : forall arch entry cfg,
  last (evi_cu_seqlens cfg) 0 > evi_total_tokens cfg ->
  emit_extended_source_kernel arch entry (ExtCfgVarlenIndirect cfg) = None.
Proof.
  intros arch entry cfg Hoob.
  unfold emit_extended_source_kernel; cbn [ext_source_cfg_arch print_extended_source_kernel].
  destruct (String.eqb arch (evi_arch cfg)); [|reflexivity].
  unfold print_ext_varlen_gather_reduce_kernel.
  rewrite (check_ext_varlen_indirectb_rejects_oob cfg Hoob).
  rewrite Bool.andb_false_r. reflexivity.
Qed.

(** ** 5. Unified emission soundness theorem *)

Theorem emit_extended_source_kernel_sound : forall arch entry cfg mlir,
  emit_extended_source_kernel arch entry cfg = Some mlir ->
  admit_extended_source_kernel cfg = true /\
  normalized_symbol entry = true /\
  arch = ext_source_cfg_arch cfg /\
  (arch = "sm_80"%string \/ arch = "sm_90a"%string).
Proof.
  intros arch entry cfg mlir Hem.
  destruct cfg as [c | c | c | c].
  - pose proof (emit_ext_f64_proved_sound arch entry c mlir Hem) as (Ha & Harch & Hsym & _).
    unfold emit_extended_source_kernel, print_extended_source_kernel, print_ext_f64_kernel in Hem.
    cbn [ext_source_cfg_arch] in Hem.
    rewrite Ha, String.eqb_refl, Hsym in Hem; cbn in Hem.
    destruct (check_ext_f64_kernelb c) eqn:Hc; [|discriminate].
    repeat split; assumption.
  - pose proof (emit_ext_bounded_while_proved_sound arch entry c mlir Hem) as (Ha & Harch & Hsym & _).
    unfold emit_extended_source_kernel, print_extended_source_kernel, print_ext_bounded_while_kernel in Hem.
    cbn [ext_source_cfg_arch] in Hem.
    rewrite Ha, String.eqb_refl, Hsym in Hem; cbn in Hem.
    destruct (check_ext_bounded_whileb c) eqn:Hc; [|discriminate].
    repeat split; assumption.
  - pose proof (emit_ext_atomic_rmw_proved_sound arch entry c mlir Hem) as (Ha & Harch & Hsym & _).
    unfold emit_extended_source_kernel, print_extended_source_kernel, print_ext_atomic_rmw_kernel in Hem.
    cbn [ext_source_cfg_arch] in Hem.
    rewrite Ha, String.eqb_refl, Hsym in Hem; cbn in Hem.
    destruct (check_ext_atomic_rmwb c) eqn:Hc; [|discriminate].
    repeat split; assumption.
  - pose proof (emit_ext_varlen_indirect_proved_sound arch entry c mlir Hem) as (Ha & Harch & Hsym & _).
    unfold emit_extended_source_kernel, print_extended_source_kernel, print_ext_varlen_gather_reduce_kernel in Hem.
    cbn [ext_source_cfg_arch] in Hem.
    rewrite Ha, String.eqb_refl, Hsym in Hem; cbn in Hem.
    destruct (check_ext_varlen_indirectb c) eqn:Hc; [|discriminate].
    repeat split; assumption.
Qed.
