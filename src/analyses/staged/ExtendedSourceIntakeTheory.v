(** * Derived theory for extended source IR intake (Wave 1B).

    Proves over [Kcert.Spec.ir.ExtendedSourceIR], [Kcert.Spec.ir.ScalarSemantics],
    [Kcert.Analyses.staged.AtomicReductionTheory], and
    [Kcert.Analyses.staged.IndirectAccessTheory]:
    1. Multi-dimensional strided memref rank-N -> rank-1 flattening:
       - [strided_memref_flatten_bounds]
       - [strided_memref_flatten_injective]
       - [strided_memref_load_store_equiv]
    2. Bounded-variant [scf.while] termination and bounded [scf.for] equivalence:
       - [ext_while_terminates]
       - [ext_while_equiv_bounded_for]
    3. IEEE 754 binary64 ([f64]) 8-byte aligned memref layout disjointness:
       - [ext_f64_memref_layout_disjoint]
    4. Source [memref.atomic_rmw] phase-separated reduction bridge:
       - [ext_atomic_rmw_phase_bridge]
    5. Source indirect load/store & [cu_seqlens] varlen [scf.for] bridge:
       - [ext_indirect_varlen_bridge]
    6. Exact non-UB totality for checked signed division and remainder:
       - [checked_divsi_remsi_total]

    Zero custom axioms: every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome
  IndirectAccess ExtendedSourceIR.
From Kcert.Spec.machine Require Import AtomicReduction.
From Kcert.Analyses.staged Require Import AtomicReductionTheory IndirectAccessTheory.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Multi-dimensional strided memref flattening soundness *)

Lemma esm_linear_offset_bounds : forall extents strides indices,
  esm_nonoverlapping_strides extents strides ->
  esm_in_bounds extents indices ->
  0 <= esm_linear_offset indices strides < esm_span extents strides.
Proof.
  induction extents as [|e erest IH]; intros [|s srest] [|i irest] Hstr Hbnd;
    cbn in *; try contradiction; try (inversion Hbnd; fail); [lia|].
  inversion Hbnd as [|? ? ? ? Hi Hrest]; subst.
  destruct Hstr as (He & Hs & Hspan & Hstr_rest).
  destruct (IH srest irest Hstr_rest Hrest) as [Hlo Hhi].
  nia.
Qed.

Theorem strided_memref_flatten_bounds : forall d indices,
  0 <= esm_offset d ->
  esm_nonoverlapping_strides (esm_extents d) (esm_strides d) ->
  esm_in_bounds (esm_extents d) indices ->
  0 <= esm_flatten_index d indices < esm_flat_extent d.
Proof.
  intros d indices Hoff Hstr Hbnd.
  unfold esm_flatten_index, esm_flat_extent.
  pose proof (esm_linear_offset_bounds (esm_extents d) (esm_strides d) indices Hstr Hbnd).
  lia.
Qed.

Lemma esm_linear_offset_injective : forall extents strides i1 i2,
  esm_nonoverlapping_strides extents strides ->
  esm_in_bounds extents i1 ->
  esm_in_bounds extents i2 ->
  esm_linear_offset i1 strides = esm_linear_offset i2 strides ->
  i1 = i2.
Proof.
  induction extents as [|e erest IH]; intros [|s srest] [|a1 r1] [|a2 r2] Hstr H1 H2 Heq;
    cbn in *; try contradiction; try (inversion H1; fail); try (inversion H2; fail); [reflexivity|].
  inversion H1 as [|? ? ? ? Ha1 Hr1]; subst.
  inversion H2 as [|? ? ? ? Ha2 Hr2]; subst.
  destruct Hstr as (He & Hs & Hspan & Hstr_rest).
  pose proof (esm_linear_offset_bounds erest srest r1 Hstr_rest Hr1) as [H1lo H1hi].
  pose proof (esm_linear_offset_bounds erest srest r2 Hstr_rest Hr2) as [H2lo H2hi].
  assert (Ha : a1 = a2) by nia.
  subst a2.
  assert (Htail : esm_linear_offset r1 srest = esm_linear_offset r2 srest) by lia.
  f_equal. eapply IH; eassumption.
Qed.

Theorem strided_memref_flatten_injective : forall d i1 i2,
  esm_nonoverlapping_strides (esm_extents d) (esm_strides d) ->
  esm_in_bounds (esm_extents d) i1 ->
  esm_in_bounds (esm_extents d) i2 ->
  esm_flatten_index d i1 = esm_flatten_index d i2 ->
  i1 = i2.
Proof.
  intros d i1 i2 Hstr H1 H2 Heq.
  unfold esm_flatten_index in Heq.
  eapply esm_linear_offset_injective; [exact Hstr | exact H1 | exact H2 | lia].
Qed.

Theorem strided_memref_load_store_equiv : forall d elem_bytes m indices v,
  0 < elem_bytes ->
  esm_nonoverlapping_strides (esm_extents d) (esm_strides d) ->
  esm_in_bounds (esm_extents d) indices ->
  esm_load d elem_bytes m indices =
    esm_load (esm_flat_descriptor d) elem_bytes m [esm_flatten_index d indices] /\
  (forall a o,
    esm_store d elem_bytes m indices v a o =
    esm_store (esm_flat_descriptor d) elem_bytes m [esm_flatten_index d indices] v a o) /\
  esm_load d elem_bytes (esm_store d elem_bytes m indices v) indices = wrap_u32 v /\
  (forall other,
    esm_in_bounds (esm_extents d) other ->
    other <> indices ->
    esm_load d elem_bytes (esm_store d elem_bytes m indices v) other =
      esm_load d elem_bytes m other).
Proof.
  intros d elem_bytes m indices v Hbytes Hstr Hbnd.
  assert (Hflat : esm_flatten_index (esm_flat_descriptor d) [esm_flatten_index d indices] =
                  esm_flatten_index d indices).
  { unfold esm_flatten_index, esm_flat_descriptor; cbn; lia. }
  repeat split.
  - unfold esm_load; rewrite Hflat; reflexivity.
  - intros a o; unfold esm_store; rewrite Hflat; reflexivity.
  - unfold esm_load, esm_store, word_mem_write.
    rewrite Nat.eqb_refl, Z.eqb_refl; reflexivity.
  - intros other Hother Hneq.
    unfold esm_load, esm_store, word_mem_write.
    rewrite Nat.eqb_refl; cbn [andb].
    assert (Hdiff : elem_bytes * esm_flatten_index d other <> elem_bytes * esm_flatten_index d indices).
    { intro Heq. apply Hneq. eapply strided_memref_flatten_injective; [exact Hstr | exact Hother | exact Hbnd |].
      nia. }
    destruct (Z.eqb_spec (elem_bytes * esm_flatten_index d other) (elem_bytes * esm_flatten_index d indices));
      [contradiction | reflexivity].
Qed.

(** ** 2. Bounded-variant [scf.while] termination and bounded [scf.for] equivalence *)

Lemma ext_while_terminates_aux : forall {St : Type} (v : nat) (w : ext_while_loop St) (fuel : nat) (s : St),
  ext_while_variant_decreases w ->
  (ew_variant w s <= v)%nat ->
  (S v <= fuel)%nat ->
  exists s', eval_ext_while fuel w s = Some s' /\ ew_cond w s' = false.
Proof.
  intros St v. induction v as [|v IH]; intros w [|fuel] s Hdec Hv Hfuel; try lia.
  - cbn [eval_ext_while]. destruct (ew_cond w s) eqn:Hc.
    + specialize (Hdec s Hc). lia.
    + exists s; split; [reflexivity | exact Hc].
  - cbn [eval_ext_while]. destruct (ew_cond w s) eqn:Hc.
    + pose proof (Hdec s Hc).
      eapply IH; [exact Hdec | lia | lia].
    + exists s; split; [reflexivity | exact Hc].
Qed.

Theorem ext_while_terminates : forall {St : Type} (w : ext_while_loop St) (fuel : nat) (s : St),
  ext_while_variant_decreases w ->
  (S (ew_variant w s) <= fuel)%nat ->
  exists s', eval_ext_while fuel w s = Some s' /\ ew_cond w s' = false.
Proof.
  intros St w fuel s Hdec Hfuel.
  eapply ext_while_terminates_aux; [exact Hdec | apply Nat.le_refl | exact Hfuel].
Qed.

Lemma ext_while_equiv_bounded_for_aux : forall {St : Type} (v : nat) (w : ext_while_loop St) (fuel iters : nat) (s : St),
  ext_while_variant_decreases w ->
  (ew_variant w s <= v)%nat ->
  (S v <= fuel)%nat ->
  (v <= iters)%nat ->
  eval_ext_while fuel w s = Some (eval_bounded_for iters (ew_cond w) (ew_step w) s).
Proof.
  intros St v. induction v as [|v IH]; intros w [|fuel] iters s Hdec Hv Hfuel Hiters; try lia.
  - cbn [eval_ext_while]. destruct (ew_cond w s) eqn:Hc.
    + specialize (Hdec s Hc). lia.
    + destruct iters; cbn [eval_bounded_for]; [reflexivity | rewrite Hc; reflexivity].
  - destruct iters as [|iters]; [lia|].
    cbn [eval_ext_while eval_bounded_for].
    destruct (ew_cond w s) eqn:Hc; [|reflexivity].
    pose proof (Hdec s Hc).
    eapply IH; [exact Hdec | lia | lia | lia].
Qed.

Theorem ext_while_equiv_bounded_for : forall {St : Type} (w : ext_while_loop St) (fuel iters : nat) (s : St),
  ext_while_variant_decreases w ->
  (S (ew_variant w s) <= fuel)%nat ->
  (ew_variant w s <= iters)%nat ->
  eval_ext_while fuel w s = Some (eval_bounded_for iters (ew_cond w) (ew_step w) s).
Proof.
  intros St w fuel iters s Hdec Hfuel Hiters.
  eapply ext_while_equiv_bounded_for_aux; [exact Hdec | apply Nat.le_refl | exact Hfuel | exact Hiters].
Qed.

(** ** 3. IEEE 754 binary64 ([f64]) 8-byte aligned memref layout disjointness *)

Theorem ext_f64_memref_layout_disjoint : forall extent base_byte i j,
  ext_f64_memref_wf extent base_byte ->
  0 <= i < extent ->
  0 <= j < extent ->
  ext_f64_elem_addr base_byte i mod 8 = 0 /\
  (i <> j ->
    ext_f64_elem_addr base_byte i + 8 <= ext_f64_elem_addr base_byte j \/
    ext_f64_elem_addr base_byte j + 8 <= ext_f64_elem_addr base_byte i).
Proof.
  intros extent base_byte i j [_ Halign] Hi Hj.
  unfold ext_f64_elem_addr, ext_f64_bytes in *.
  split.
  - rewrite Z.mul_comm, Z.mod_add by lia. exact Halign.
  - intro Hneq. destruct (Z_lt_ge_dec i j); [left | right]; lia.
Qed.

(** ** 4. Source [memref.atomic_rmw] phase-separated reduction bridge *)

Lemma wrap_u32_idem : forall x, wrap_u32 (wrap_u32 x) = wrap_u32 x.
Proof. intro x; unfold wrap_u32; apply Z.mod_mod; unfold u32_modulus; lia. Qed.

Lemma apply_atomic_int_op_wrap_l : forall op a b,
  apply_atomic_int_op op (wrap_u32 a) b = apply_atomic_int_op op a b.
Proof.
  intros op a b; destruct op; cbn [apply_atomic_int_op];
    try (unfold wrap_u32; apply Zplus_mod_idemp_l);
    try (unfold to_s32; rewrite wrap_u32_idem; reflexivity);
    rewrite wrap_u32_idem; reflexivity.
Qed.

Lemma wrap_u32_apply_atomic_int_op : forall op a b,
  wrap_u32 (apply_atomic_int_op op a b) = apply_atomic_int_op op a b.
Proof.
  intros op a b; destruct op; cbn [apply_atomic_int_op];
    try apply wrap_u32_idem.
  - unfold wrap_u32; pose proof (Z.mod_pos_bound a u32_modulus ltac:(unfold u32_modulus; lia));
    pose proof (Z.mod_pos_bound b u32_modulus ltac:(unfold u32_modulus; lia));
    apply Z.mod_small; lia.
  - unfold wrap_u32; pose proof (Z.mod_pos_bound a u32_modulus ltac:(unfold u32_modulus; lia));
    pose proof (Z.mod_pos_bound b u32_modulus ltac:(unfold u32_modulus; lia));
    apply Z.mod_small; lia.
Qed.

Lemma run_ext_atomic_rmw_same_cell : forall alloc idx op ops m0,
  Forall (fun e => earmw_alloc e = alloc /\ earmw_index e = idx /\ earmw_op e = op) ops ->
  run_ext_atomic_rmw ops m0 alloc (4 * idx) =
    match ops with
    | [] => m0 alloc (4 * idx)
    | _ => fold_atomic_int op (m0 alloc (4 * idx)) (map earmw_value ops)
    end.
Proof.
  intros alloc idx op ops.
  unfold run_ext_atomic_rmw.
  induction ops as [|e rest IH]; intros m0 Hfa; [reflexivity|].
  inversion Hfa as [|? ? [Ha [Hi Ho]] Hrest]; subst.
  cbn [fold_left map].
  destruct rest as [|e2 rest2].
  - unfold eval_ext_atomic_rmw, word_mem_atomic, fold_atomic_int; cbn [fold_left map].
    rewrite Nat.eqb_refl, Z.eqb_refl; cbn [andb].
    symmetry; apply apply_atomic_int_op_wrap_l.
  - rewrite IH by exact Hrest.
    unfold eval_ext_atomic_rmw, word_mem_atomic, fold_atomic_int; cbn [fold_left map].
    rewrite Nat.eqb_refl, Z.eqb_refl; cbn [andb].
    rewrite wrap_u32_apply_atomic_int_op, apply_atomic_int_op_wrap_l.
    reflexivity.
Qed.

Theorem ext_atomic_rmw_phase_bridge : forall r alloc idx ops1 ops2 m0,
  atomic_op_is_int_commutative (rr_op r) = true ->
  Forall (fun e => ext_atomic_rmw_in_region e r /\ earmw_alloc e = alloc /\ earmw_index e = idx) ops1 ->
  Permutation ops1 ops2 ->
  run_ext_atomic_rmw ops1 m0 alloc (4 * idx) = run_ext_atomic_rmw ops2 m0 alloc (4 * idx).
Proof.
  intros r alloc idx ops1 ops2 m0 Hcomm Hfa1 Hperm.
  assert (Hfa1' : Forall (fun e => earmw_alloc e = alloc /\ earmw_index e = idx /\ earmw_op e = rr_op r) ops1).
  { eapply Forall_impl; [|exact Hfa1]; intros e [[Hop _] [Ha Hi]]; auto. }
  assert (Hfa2' : Forall (fun e => earmw_alloc e = alloc /\ earmw_index e = idx /\ earmw_op e = rr_op r) ops2).
  { eapply Permutation_Forall; [exact Hperm | exact Hfa1']. }
  rewrite (run_ext_atomic_rmw_same_cell alloc idx (rr_op r) ops1 m0 Hfa1').
  rewrite (run_ext_atomic_rmw_same_cell alloc idx (rr_op r) ops2 m0 Hfa2').
  destruct ops1 as [|e1 r1].
  - apply Permutation_nil in Hperm; subst ops2; reflexivity.
  - destruct ops2 as [|e2 r2].
    + apply Permutation_sym, Permutation_nil in Hperm; discriminate.
    + apply atomic_int_reduction_perm_invariant; [exact Hcomm | apply Permutation_map; exact Hperm].
Qed.

(** ** 5. Source indirect load/store and [cu_seqlens] varlen [scf.for] bridge *)

Theorem ext_indirect_varlen_bridge :
  (forall g ord1 ord2 m0,
    ig_src_alloc g <> ig_out_alloc g ->
    NoDup ord1 -> Permutation ord1 ord2 ->
    forall a o, eval_ext_indirect (ExtIndirectGather g) ord1 m0 a o =
                eval_ext_indirect (ExtIndirectGather g) ord2 m0 a o) /\
  (forall s ord1 ord2 m0,
    indices_injective (is_count s) (is_indices s) ->
    NoDup ord1 -> Forall (fun i => (i < is_count s)%nat) ord1 ->
    Permutation ord1 ord2 ->
    forall a o, eval_ext_indirect (ExtIndirectScatter s) ord1 m0 a o =
                eval_ext_indirect (ExtIndirectScatter s) ord2 m0 a o) /\
  (forall sa ord1 ord2 m0,
    atomic_op_is_int_commutative (isa_op sa) = true ->
    (forall a o, 0 <= m0 a o < u32_modulus) ->
    Permutation ord1 ord2 ->
    forall a o, eval_ext_indirect (ExtIndirectScatterAdd sa) ord1 m0 a o =
                eval_ext_indirect (ExtIndirectScatterAdd sa) ord2 m0 a o) /\
  (forall v b seg,
    ext_varlen_for_wf v ->
    ext_varlen_for_segment v b = Some seg ->
    varlen_segment_wf (evf_total_tokens v) seg) /\
  (forall v tok,
    ext_varlen_for_wf v ->
    0 <= tok < evf_total_tokens v ->
    exists! b, exists seg, ext_varlen_for_segment v b = Some seg /\ token_in_segment tok seg).
Proof.
  split; [|split; [|split; [|split]]].
  - intros; apply indirect_gather_perm_deterministic; assumption.
  - intros; apply indirect_injective_scatter_perm_deterministic; assumption.
  - intros; apply indirect_scatter_add_deterministic; assumption.
  - intros v b seg [Hwf _] Hseg. eapply varlen_segments_wf; eassumption.
  - intros v tok [Hwf _] Htok.
    exact (varlen_segments_partition (evf_cu_seqlens v) (evf_total_tokens v) tok Hwf Htok).
Qed.

(** ** 6. Exact non-UB totality for checked signed division and remainder *)

Theorem checked_divsi_remsi_total : forall iw width code x y,
  (code = DivS \/ code = RemS) ->
  value_well_formed iw (Bits (Integer width) x) ->
  value_well_formed iw (Bits (Integer width) y) ->
  y <> 0 ->
  ~ (signed_bits iw (Integer width) x = - scalar_half iw (Integer width) /\
     signed_bits iw (Integer width) y = -1) ->
  let op := {| scalar_instruction := Binary code;
               scalar_operands := [Integer width; Integer width];
               scalar_result := Integer width;
               scalar_properties := [] |} in
  exists z,
    eval_scalar iw op [Bits (Integer width) x; Bits (Integer width) y] =
      Returned (make_bits iw (Integer width) z) /\
    scalar_defined_check iw op [Bits (Integer width) x; Bits (Integer width) y] = true.
Proof.
  intros iw width code x y Hcode Hx Hy Hnz Hno_ovf op.
  assert (Hval : validate_scalar_operation iw op = true)
    by (destruct Hcode as [->| ->]; destruct width; reflexivity).
  assert (Hargs : scalar_arguments_check iw (scalar_operands op)
    [Bits (Integer width) x; Bits (Integer width) y] = true).
  { cbn [op scalar_operands scalar_arguments_check value_type scalar_type_eqb].
    assert (Hw : integer_width_eqb width width = true) by (destruct width; reflexivity).
    rewrite Hw, (proj2 (value_wfb_spec _ _) Hx), (proj2 (value_wfb_spec _ _) Hy); reflexivity. }
  assert (Hynz : (y =? 0) = false) by (apply Z.eqb_neq; exact Hnz).
  assert (Hovf : ((signed_bits iw (Integer width) x =? - scalar_half iw (Integer width)) &&
                  (signed_bits iw (Integer width) y =? -1)) = false).
  { destruct ((signed_bits iw (Integer width) x =? - scalar_half iw (Integer width)) &&
              (signed_bits iw (Integer width) y =? -1)) eqn:E; [|reflexivity].
    apply Bool.andb_true_iff in E as [E1 E2]. apply Z.eqb_eq in E1, E2.
    exfalso; apply Hno_ovf; split; assumption. }
  destruct Hcode as [->| ->].
  - exists (Z.quot (signed_bits iw (Integer width) x) (signed_bits iw (Integer width) y)).
    assert (Hev : eval_scalar iw op [Bits (Integer width) x; Bits (Integer width) y] =
      Returned (make_bits iw (Integer width)
        (Z.quot (signed_bits iw (Integer width) x) (signed_bits iw (Integer width) y)))).
    { unfold eval_scalar; rewrite Hval, Hargs; unfold eval_scalar_payload; cbn [op scalar_instruction scalar_result].
      cbn [eval_binary_payload payload_of]; rewrite Hynz, Hovf; reflexivity. }
    split; [exact Hev | unfold scalar_defined_check; rewrite Hev; reflexivity].
  - exists (Z.rem (signed_bits iw (Integer width) x) (signed_bits iw (Integer width) y)).
    assert (Hev : eval_scalar iw op [Bits (Integer width) x; Bits (Integer width) y] =
      Returned (make_bits iw (Integer width)
        (Z.rem (signed_bits iw (Integer width) x) (signed_bits iw (Integer width) y)))).
    { unfold eval_scalar; rewrite Hval, Hargs; unfold eval_scalar_payload; cbn [op scalar_instruction scalar_result].
      cbn [eval_binary_payload payload_of]; rewrite Hynz; reflexivity. }
    split; [exact Hev | unfold scalar_defined_check; rewrite Hev; cbn [conservative_remainder_check op scalar_instruction]; rewrite Hovf; reflexivity].
Qed.
