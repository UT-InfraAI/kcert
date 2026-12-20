(** * Checked Admission for Extended Source IR ([f64], bounded [scf.while],
      [memref.atomic_rmw], and varlen [cu_seqlens] indirect indexing).

    Provides decidable boolean admission checkers and soundness proofs
    bridging parsed extended source descriptors directly to
    [Kcert.Spec.ir.ExtendedSourceIR] and
    [Kcert.Analyses.staged.ExtendedSourceIntakeTheory]:
    1. [check_ext_f64_kernelb] -> [ext_f64_memref_layout_disjoint]
    2. [check_ext_bounded_whileb] -> [ext_while_terminates], [ext_while_equiv_bounded_for]
    3. [check_ext_atomic_rmwb] -> [ext_atomic_rmw_phase_bridge]
    4. [check_ext_varlen_indirectb] -> [ext_indirect_varlen_bridge]

    Zero custom axioms: every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import ExtendedSourceIR IndirectAccess.
From Kcert.Spec.machine Require Import AtomicReduction ByteMemory.
From Kcert.Spec.target Require Import PtxAtomics.
From Kcert.Analyses.staged Require Import ExtendedSourceIntakeTheory.
Import ListNotations.
Open Scope Z_scope.

(** ** 0. Common target architecture check *)

Definition ext_target_arch_okb (arch : string) : bool :=
  String.eqb arch "sm_80"%string || String.eqb arch "sm_90a"%string.

Lemma ext_target_arch_okb_spec : forall arch,
  ext_target_arch_okb arch = true <-> arch = "sm_80"%string \/ arch = "sm_90a"%string.
Proof.
  intro arch; unfold ext_target_arch_okb.
  rewrite Bool.orb_true_iff, !String.eqb_eq. tauto.
Qed.

(** ** 1. IEEE 754 binary64 ([f64]) kernel admission *)

Inductive ext_f64_op : Type :=
| ExtF64Add
| ExtF64Sub
| ExtF64Mul
| ExtF64Div
| ExtF64Sqrt
| ExtF64Cmp
| ExtF64Select.

Definition parse_ext_f64_op (s : string) : option ext_f64_op :=
  if String.eqb s "addf"%string then Some ExtF64Add
  else if String.eqb s "subf"%string then Some ExtF64Sub
  else if String.eqb s "mulf"%string then Some ExtF64Mul
  else if String.eqb s "divf"%string then Some ExtF64Div
  else if String.eqb s "sqrt"%string then Some ExtF64Sqrt
  else if String.eqb s "cmpf"%string then Some ExtF64Cmp
  else if String.eqb s "select"%string then Some ExtF64Select
  else None.

Definition ext_f64_op_name (op : ext_f64_op) : string :=
  match op with
  | ExtF64Add => "addf"%string
  | ExtF64Sub => "subf"%string
  | ExtF64Mul => "mulf"%string
  | ExtF64Div => "divf"%string
  | ExtF64Sqrt => "sqrt"%string
  | ExtF64Cmp => "cmpf"%string
  | ExtF64Select => "select"%string
  end.

Inductive ext_f64_kernel_kind : Type :=
| ExtF64Elementwise
| ExtF64Dot.

Definition parse_ext_f64_kernel_kind (s : string) : option ext_f64_kernel_kind :=
  if String.eqb s "elementwise"%string then Some ExtF64Elementwise
  else if String.eqb s "dot"%string then Some ExtF64Dot
  else None.

Record ext_f64_memref_desc := {
  efm_extent : Z;
  efm_base_byte : Z;
}.

Definition check_ext_f64_memrefb (d : ext_f64_memref_desc) : bool :=
  (0 <? efm_extent d) && (efm_base_byte d mod ext_f64_bytes =? 0).

Definition ext_f64_memrefs_disjoint (a b : ext_f64_memref_desc) : Prop :=
  efm_base_byte a + ext_f64_bytes * efm_extent a <= efm_base_byte b \/
  efm_base_byte b + ext_f64_bytes * efm_extent b <= efm_base_byte a.

Definition ext_f64_memrefs_disjointb (a b : ext_f64_memref_desc) : bool :=
  (efm_base_byte a + ext_f64_bytes * efm_extent a <=? efm_base_byte b) ||
  (efm_base_byte b + ext_f64_bytes * efm_extent b <=? efm_base_byte a).

Fixpoint ext_f64_memrefs_pairwise_disjoint (ms : list ext_f64_memref_desc) : Prop :=
  match ms with
  | [] => True
  | m :: rest =>
      Forall (ext_f64_memrefs_disjoint m) rest /\
      ext_f64_memrefs_pairwise_disjoint rest
  end.

Fixpoint ext_f64_memrefs_pairwise_disjointb (ms : list ext_f64_memref_desc) : bool :=
  match ms with
  | [] => true
  | m :: rest =>
      forallb (ext_f64_memrefs_disjointb m) rest &&
      ext_f64_memrefs_pairwise_disjointb rest
  end.

Record ext_f64_kernel_cfg := {
  efk_arch : string;
  efk_kind : ext_f64_kernel_kind;
  efk_op : ext_f64_op;
  efk_n : nat;
  efk_block : nat;
  efk_memrefs : list ext_f64_memref_desc;
}.

Definition check_ext_f64_memref_extentb (kind : ext_f64_kernel_kind) (n : nat)
    (idx : nat) (m : ext_f64_memref_desc) : bool :=
  match kind with
  | ExtF64Elementwise => Z.of_nat n <=? efm_extent m
  | ExtF64Dot =>
      if Nat.ltb idx 2 then Z.of_nat n <=? efm_extent m else 1 <=? efm_extent m
  end.

Fixpoint check_ext_f64_memrefs_extentsb (kind : ext_f64_kernel_kind) (n : nat)
    (idx : nat) (ms : list ext_f64_memref_desc) : bool :=
  match ms with
  | [] => true
  | m :: rest =>
      check_ext_f64_memrefb m &&
      check_ext_f64_memref_extentb kind n idx m &&
      check_ext_f64_memrefs_extentsb kind n (S idx) rest
  end.

Definition check_ext_f64_kernelb (cfg : ext_f64_kernel_cfg) : bool :=
  ext_target_arch_okb (efk_arch cfg) &&
  Nat.ltb 0 (efk_n cfg) &&
  Nat.ltb 0 (efk_block cfg) &&
  Nat.leb (efk_block cfg) 1024 &&
  Nat.ltb 0 (List.length (efk_memrefs cfg)) &&
  check_ext_f64_memrefs_extentsb (efk_kind cfg) (efk_n cfg) 0%nat (efk_memrefs cfg) &&
  ext_f64_memrefs_pairwise_disjointb (efk_memrefs cfg).

Lemma ext_f64_memrefs_disjointb_sound : forall a b,
  ext_f64_memrefs_disjointb a b = true -> ext_f64_memrefs_disjoint a b.
Proof.
  intros a b H. unfold ext_f64_memrefs_disjointb, ext_f64_memrefs_disjoint in *.
  rewrite Bool.orb_true_iff, !Z.leb_le in H. exact H.
Qed.

Lemma ext_f64_memrefs_pairwise_disjointb_sound : forall ms,
  ext_f64_memrefs_pairwise_disjointb ms = true ->
  ext_f64_memrefs_pairwise_disjoint ms.
Proof.
  induction ms as [|m rest IH]; intro H; [exact I|].
  cbn in H. apply Bool.andb_true_iff in H as [Hfa Hrest].
  split.
  - rewrite forallb_forall in Hfa.
    apply Forall_forall; intros x Hx.
    apply ext_f64_memrefs_disjointb_sound, Hfa, Hx.
  - apply IH, Hrest.
Qed.

Lemma check_ext_f64_memrefs_extentsb_wf : forall kind n idx ms,
  check_ext_f64_memrefs_extentsb kind n idx ms = true ->
  Forall (fun m => check_ext_f64_memrefb m = true) ms.
Proof.
  intros kind n idx ms; revert idx.
  induction ms as [|m rest IH]; intros idx H; [constructor|].
  cbn in H. rewrite !Bool.andb_true_iff in H.
  destruct H as [[Hmwf _] Hrest].
  constructor; [exact Hmwf | eapply IH; exact Hrest].
Qed.

Theorem check_ext_f64_kernelb_sound : forall cfg,
  check_ext_f64_kernelb cfg = true ->
  (efk_arch cfg = "sm_80"%string \/ efk_arch cfg = "sm_90a"%string) /\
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
  intros cfg H.
  unfold check_ext_f64_kernelb in H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[[[[Harch Hn] Hb0] Hb1024] _] Hfa] Hdisj].
  apply ext_target_arch_okb_spec in Harch.
  apply Nat.ltb_lt in Hn.
  apply Nat.ltb_lt in Hb0.
  apply Nat.leb_le in Hb1024.
  repeat split; try assumption.
  - apply ext_f64_memrefs_pairwise_disjointb_sound; exact Hdisj.
  - apply check_ext_f64_memrefs_extentsb_wf in Hfa.
    eapply Forall_impl; [|exact Hfa].
    intros m Hmwf.
    unfold check_ext_f64_memrefb in Hmwf.
    apply Bool.andb_true_iff in Hmwf as [Hpos Hmod].
    apply Z.ltb_lt in Hpos.
    apply Z.eqb_eq in Hmod.
    assert (Hwf : ext_f64_memref_wf (efm_extent m) (efm_base_byte m)).
    { unfold ext_f64_memref_wf; split; [lia | exact Hmod]. }
    split; [exact Hwf | split; [exact Hpos |]].
    intros i j Hi Hj.
    exact (ext_f64_memref_layout_disjoint (efm_extent m) (efm_base_byte m) i j Hwf Hi Hj).
Qed.

(** ** 2. Bounded [scf.while] admission *)

Record ext_bounded_while_cfg := {
  ebw_arch : string;
  ebw_n : nat;
  ebw_block : nat;
  ebw_max_iters : Z;
  ebw_step_dec : Z;
}.

Definition check_ext_bounded_whileb (cfg : ext_bounded_while_cfg) : bool :=
  ext_target_arch_okb (ebw_arch cfg) &&
  Nat.ltb 0 (ebw_n cfg) &&
  Nat.ltb 0 (ebw_block cfg) &&
  Nat.leb (ebw_block cfg) 1024 &&
  (0 <? ebw_max_iters cfg) &&
  (0 <? ebw_step_dec cfg).

Definition mk_ext_bounded_while_loop (dec : nat) : ext_while_loop nat := {|
  ew_cond := fun k => Nat.ltb 0 k;
  ew_step := fun k => Nat.sub k dec;
  ew_variant := fun k => k;
|}.

Lemma mk_ext_bounded_while_decreases : forall dec,
  (0 < dec)%nat ->
  ext_while_variant_decreases (mk_ext_bounded_while_loop dec).
Proof.
  intros dec Hdec s Hcond.
  cbn in *. destruct s; [discriminate | lia].
Qed.

Theorem check_ext_bounded_whileb_sound : forall cfg,
  check_ext_bounded_whileb cfg = true ->
  let w := mk_ext_bounded_while_loop (Z.to_nat (ebw_step_dec cfg)) in
  let K := Z.to_nat (ebw_max_iters cfg) in
  (ebw_arch cfg = "sm_80"%string \/ ebw_arch cfg = "sm_90a"%string) /\
  (0 < ebw_n cfg)%nat /\
  (0 < ebw_block cfg <= 1024)%nat /\
  (0 < K)%nat /\
  ext_while_variant_decreases w /\
  (forall s, (s <= K)%nat ->
    (exists s', eval_ext_while (S K) w s = Some s' /\ ew_cond w s' = false) /\
    eval_ext_while (S K) w s = Some (eval_bounded_for K (ew_cond w) (ew_step w) s)).
Proof.
  intros cfg H w K.
  unfold check_ext_bounded_whileb in H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[[[Harch Hn] Hb0] Hb1024] Hmax] Hdec].
  apply ext_target_arch_okb_spec in Harch.
  apply Nat.ltb_lt in Hn.
  apply Nat.ltb_lt in Hb0.
  apply Nat.leb_le in Hb1024.
  apply Z.ltb_lt in Hmax.
  apply Z.ltb_lt in Hdec.
  assert (HK : (0 < K)%nat) by (unfold K; lia).
  assert (Hdec_nat : (0 < Z.to_nat (ebw_step_dec cfg))%nat) by lia.
  assert (Hvdec : ext_while_variant_decreases w)
    by (apply mk_ext_bounded_while_decreases; exact Hdec_nat).
  split; [exact Harch|].
  split; [exact Hn|].
  split; [split; assumption|].
  split; [exact HK|].
  split; [exact Hvdec|].
  intros s Hs.
  split.
  - eapply ext_while_terminates; [exact Hvdec | cbn; lia].
  - eapply ext_while_equiv_bounded_for; [exact Hvdec | cbn; lia | cbn; exact Hs].
Qed.

Theorem check_ext_bounded_whileb_rejects_nonpositive_bound : forall cfg,
  ebw_max_iters cfg <= 0 ->
  check_ext_bounded_whileb cfg = false.
Proof.
  intros cfg Hle.
  unfold check_ext_bounded_whileb.
  assert (Hf : (0 <? ebw_max_iters cfg) = false) by (apply Z.ltb_ge; lia).
  rewrite Hf, Bool.andb_false_r, Bool.andb_false_l. reflexivity.
Qed.

(** ** 3. [memref.atomic_rmw] admission *)

Definition parse_ext_atomic_rmw_op (s : string) : option atomic_op :=
  if String.eqb s "addf"%string || String.eqb s "add.f32"%string then Some AtomAddF32
  else if String.eqb s "addi"%string || String.eqb s "add.s32"%string then Some AtomAddI32
  else if String.eqb s "maxs"%string || String.eqb s "max.s32"%string then Some AtomMaxI32
  else if String.eqb s "mins"%string || String.eqb s "min.s32"%string then Some AtomMinI32
  else None.

Definition ext_atomic_rmw_op_supportedb (op : atomic_op) : bool :=
  match op with
  | AtomAddF32 | AtomAddI32 | AtomMaxI32 | AtomMinI32 => true
  | _ => false
  end.

Record ext_atomic_rmw_cfg := {
  ear_arch : string;
  ear_op : atomic_op;
  ear_n_elems : nat;
  ear_out_len : nat;
  ear_block : nat;
  ear_phase_separated : bool;
}.

Definition check_ext_atomic_rmwb (cfg : ext_atomic_rmw_cfg) : bool :=
  ptx_atom_arch_supportedb (ear_arch cfg) &&
  ext_atomic_rmw_op_supportedb (ear_op cfg) &&
  Nat.ltb 0 (ear_n_elems cfg) &&
  Nat.ltb 0 (ear_out_len cfg) &&
  Nat.ltb 0 (ear_block cfg) &&
  Nat.leb (ear_block cfg) 1024 &&
  ear_phase_separated cfg.

Definition ext_atomic_rmw_region (cfg : ext_atomic_rmw_cfg) : reduction_region := {|
  rr_alloc := 0%nat;
  rr_offset := 0;
  rr_length := 4 * Z.of_nat (ear_out_len cfg);
  rr_op := ear_op cfg;
  rr_scope := GlobalDomain;
|}.

Theorem check_ext_atomic_rmwb_sound : forall cfg,
  check_ext_atomic_rmwb cfg = true ->
  (ear_arch cfg = "sm_80"%string \/ ear_arch cfg = "sm_90a"%string) /\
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
  intros cfg H.
  unfold check_ext_atomic_rmwb in H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[[[[Harch Hop] Hne] Hol] Hb0] Hb1024] Hphase].
  apply Nat.ltb_lt in Hne.
  apply Nat.ltb_lt in Hol.
  apply Nat.ltb_lt in Hb0.
  apply Nat.leb_le in Hb1024.
  assert (Harch' : ear_arch cfg = "sm_80"%string \/ ear_arch cfg = "sm_90a"%string).
  { unfold ptx_atom_arch_supportedb in Harch.
    rewrite Bool.orb_true_iff, !String.eqb_eq in Harch. exact Harch. }
  assert (Hred : atomic_op_is_reduction (ear_op cfg) = true).
  { destruct (ear_op cfg); cbn in *; congruence. }
  repeat split; try assumption.
  intros Hcomm alloc idx ops1 ops2 m0 Hfa Hperm.
  eapply (ext_atomic_rmw_phase_bridge (ext_atomic_rmw_region cfg));
    [exact Hcomm | exact Hfa | exact Hperm].
Qed.

Theorem check_ext_atomic_rmwb_rejects_unseparated : forall cfg,
  ear_phase_separated cfg = false ->
  check_ext_atomic_rmwb cfg = false.
Proof.
  intros cfg Hf. unfold check_ext_atomic_rmwb.
  rewrite Hf, Bool.andb_false_r. reflexivity.
Qed.

(** ** 4. Varlen [cu_seqlens] indirect indexing admission *)

Fixpoint cu_seqlens_monotoneb (prev : Z) (rest : list Z) : bool :=
  match rest with
  | [] => true
  | x :: xs => (prev <=? x) && cu_seqlens_monotoneb x xs
  end.

Definition check_cu_seqlens_wfb (cu : list Z) (total_tokens : Z) : bool :=
  match cu with
  | [] => false
  | c0 :: rest =>
      (c0 =? 0) &&
      (0 <=? total_tokens) &&
      (last cu 0 <=? total_tokens) &&
      cu_seqlens_monotoneb c0 rest
  end.

Lemma cu_seqlens_monotoneb_nth : forall rest prev i a b,
  cu_seqlens_monotoneb prev rest = true ->
  nth_error (prev :: rest) i = Some a ->
  nth_error (prev :: rest) (S i) = Some b ->
  a <= b.
Proof.
  induction rest as [|x xs IH]; intros prev i a b Hmono Ha Hb.
  - destruct i; cbn in Hb; discriminate.
  - cbn in Hmono. apply Bool.andb_true_iff in Hmono as [Hle Hrest].
    apply Z.leb_le in Hle.
    destruct i as [|i'].
    + cbn in Ha, Hb. inversion Ha; inversion Hb; subst. exact Hle.
    + cbn in Ha, Hb. eapply IH; eassumption.
Qed.

Lemma check_cu_seqlens_wfb_sound : forall cu total_tokens,
  check_cu_seqlens_wfb cu total_tokens = true ->
  cu_seqlens_wf cu (last cu 0) /\ last cu 0 <= total_tokens /\ 0 <= total_tokens.
Proof.
  intros [|c0 rest] total_tokens H; [discriminate|].
  cbn [check_cu_seqlens_wfb] in H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[Hc0 Htot] Hlast] Hmono].
  apply Z.eqb_eq in Hc0.
  apply Z.leb_le in Htot.
  apply Z.leb_le in Hlast.
  repeat split; try assumption.
  intros i a b Ha Hb.
  eapply cu_seqlens_monotoneb_nth; eassumption.
Qed.

Record ext_varlen_indirect_cfg := {
  evi_arch : string;
  evi_cu_seqlens : list Z;
  evi_total_tokens : Z;
  evi_block : nat;
}.

Definition check_ext_varlen_indirectb (cfg : ext_varlen_indirect_cfg) : bool :=
  ext_target_arch_okb (evi_arch cfg) &&
  Nat.ltb 0 (evi_block cfg) &&
  Nat.leb (evi_block cfg) 1024 &&
  Nat.ltb 1 (List.length (evi_cu_seqlens cfg)) &&
  (0 <? evi_total_tokens cfg) &&
  check_cu_seqlens_wfb (evi_cu_seqlens cfg) (evi_total_tokens cfg).

Definition ext_varlen_of_cfg (cfg : ext_varlen_indirect_cfg) : ext_varlen_for := {|
  evf_cu_seqlens := evi_cu_seqlens cfg;
  evf_total_tokens := last (evi_cu_seqlens cfg) 0;
  evf_batch_count := pred (List.length (evi_cu_seqlens cfg));
|}.

Theorem check_ext_varlen_indirectb_sound : forall cfg,
  check_ext_varlen_indirectb cfg = true ->
  let v := ext_varlen_of_cfg cfg in
  (evi_arch cfg = "sm_80"%string \/ evi_arch cfg = "sm_90a"%string) /\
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
  intros cfg H v.
  unfold check_ext_varlen_indirectb in H.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[[[Harch Hb0] Hb1024] Hlen] Htot] Hcu].
  apply ext_target_arch_okb_spec in Harch.
  apply Nat.ltb_lt in Hb0.
  apply Nat.leb_le in Hb1024.
  apply Nat.ltb_lt in Hlen.
  apply Z.ltb_lt in Htot.
  destruct (check_cu_seqlens_wfb_sound _ _ Hcu) as [Hwf [Hlast _]].
  assert (Hbatch : (0 < evf_batch_count v)%nat) by (unfold v; cbn; lia).
  assert (Hvwf : ext_varlen_for_wf v).
  { unfold ext_varlen_for_wf, v; cbn; split; [exact Hwf | lia]. }
  destruct ext_indirect_varlen_bridge as (_ & _ & _ & Hsegwf & Hpart).
  split; [exact Harch|].
  split; [split; assumption|].
  split; [exact Hbatch|].
  split; [exact Htot|].
  split; [exact Hlast|].
  split; [exact Hvwf|].
  split.
  - intros b seg Hseg.
    pose proof (Hsegwf v b seg Hvwf Hseg) as [H1 H2].
    unfold varlen_segment_wf; split; [exact H1 | unfold v in H2; cbn in H2; lia].
  - intros tok Htok.
    exact (Hpart v tok Hvwf Htok).
Qed.

Theorem check_ext_varlen_indirectb_rejects_bad_start : forall cfg c0 rest,
  evi_cu_seqlens cfg = c0 :: rest ->
  c0 <> 0 ->
  check_ext_varlen_indirectb cfg = false.
Proof.
  intros cfg c0 rest Heq Hnz.
  unfold check_ext_varlen_indirectb, check_cu_seqlens_wfb.
  rewrite Heq.
  assert (Hf : (c0 =? 0) = false) by (apply Z.eqb_neq; exact Hnz).
  rewrite Hf. cbn. rewrite Bool.andb_false_r. reflexivity.
Qed.

Theorem check_ext_varlen_indirectb_rejects_oob : forall cfg,
  last (evi_cu_seqlens cfg) 0 > evi_total_tokens cfg ->
  check_ext_varlen_indirectb cfg = false.
Proof.
  intros cfg Hoob.
  unfold check_ext_varlen_indirectb, check_cu_seqlens_wfb.
  destruct (evi_cu_seqlens cfg) as [|c0 rest] eqn:Heq; [rewrite Bool.andb_false_r; reflexivity|].
  assert (Hf : (last (c0 :: rest) 0 <=? evi_total_tokens cfg) = false)
    by (apply Z.leb_gt; lia).
  rewrite Hf, Bool.andb_false_r, Bool.andb_false_l, Bool.andb_false_r. reflexivity.
Qed.
