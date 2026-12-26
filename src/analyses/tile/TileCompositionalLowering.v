(** * Compositional Proved Lowering from [NormalizedStructured] / [decoded_function] to [TileKernelIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*],
    [Kcert.Spec.*], and [Kcert.Analyses.*]. Zero axioms, zero [Admitted],
    zero [Reals] (100% [Closed under the global context]).

    Provides a genuinely compositional structural lowerer with 4 proved
    primitive leaf lowerers composed inside outer structural recursion
    (sequential stages, outer [ForInstruction] loops, [IfInstruction] guards):
    1. HBM-to-[ByteMemory] state correspondence ([hbm_buf_corresponds],
       [hbm_mem_state_rel]) with scratchpad/accumulator framing and cell/window
       store preservation theorems.
    2. Four proved primitive leaf lowerers over [TileScalarDag]:
       - Leaf 1 ([lower_elemwise_leaf]): 1D/2D elementwise DAGs with
         [DlkFull]/[DlkRowBcast]/[DlkColBcast]/[DlkScalar] load deduplication,
         strict exact IEEE-754 binary32 mode ([lower_elemwise_leaf_exact_sound])
         and bounded LUT/cast mode.
       - Leaf 2 ([lower_contraction_leaf]): BF16 & FP8 contractions supporting
         both logical [[m, k]] and pre-transposed [[k, m]] LHS (eliding
         [TsTranspose] when pre-transposed), Trainium PSUM / TPU VMEM emission,
         and [MmaEnvelope] / [MmaFp8Numerics] soundness ([lower_contraction_leaf_sound]).
       - Leaf 3 ([lower_row_reduce_leaf]): strictly matched [RrkRmsNorm] and
         [RrkOnlineSoftmax] row reductions with Trainium & TPU LUT domain
         discharge ([lower_row_reduce_leaf_sound]).
       - Leaf 4 ([lower_affine_scan_leaf]): strictly matched linear recurrence
         [h_t = a_t * h_{t-1} + b_t] lowering to [TsAffineScan] on Trainium and
         sequential [TsFor] recurrence on TPU ([lower_affine_scan_leaf_sound]).
    3. Compositional structural recursion ([lower_region_to_tile]),
       TPU top-level allocation hoisting ([hoist_allocs_for_tpu]), top-level
       entrypoints ([lower_normalized_to_tile_certified],
       [lower_normalized_to_tile]), and master refinement theorems:
       - [lower_normalized_to_tile_rejects_cuda]
       - [lower_normalized_to_tile_policy_ok]
       - [lower_normalized_to_tile_exact_refines]
       - [lower_normalized_to_tile_refines]. *)

From Stdlib Require Import ZArith.ZArith Strings.String Strings.Ascii Lists.List
  Arith.PeanoNat Bool.Bool Lia Floats.SpecFloat.
From Kcert.Spec.ir Require Import
  Scalar ScalarOps ScalarSemantics ExecutionOutcome
  RuntimeBinding RuntimeTypes Structured RuntimeStructured StructuredIR
  RuntimeMemory NormalizedDeclarations NormalizedStructured
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary
  FloatingConversions FloatingSoftware FloatingHardware FloatingOps
  FloatingNumericalBudget.
From Kcert.Spec.machine Require Import
  ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref LaunchContext.
From Kcert.Spec.target Require Import
  MmaEnvelope MmaBFloatNumerics MmaFp8Numerics
  TrnTensorEngine TrnVectorActivation
  TpuMxuNumerics TpuVpuApprox.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import
  TrnLayoutAndPaddingTheory TrnDomainDischargeTheory.
From Kcert.Analyses.tpu Require Import
  TpuDomainDischargeTheory.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileKernelIR AtomicTileSemantics
  TileProgramAlloc TileScalarDag.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** 0. Decimal Naming, Format Conversion, and Affine Evaluation Soundness *)

Fixpoint nat_to_dec_aux (fuel n : nat) (acc : string) : string :=
  match fuel with
  | O => acc
  | S fuel' =>
      let q := Nat.div n 10 in
      let r := Nat.modulo n 10 in
      let acc' := String (ascii_of_nat (48 + r)) acc in
      match q with
      | O => acc'
      | S _ => nat_to_dec_aux fuel' q acc'
      end
  end.

Definition nat_to_dec (n : nat) : string :=
  nat_to_dec_aux (S n) n EmptyString.

Fixpoint dec_to_nat_aux (acc : nat) (s : string) : option nat :=
  match s with
  | EmptyString => Some acc
  | String ch rest =>
      let d := nat_of_ascii ch in
      if (48 <=? d)%nat && (d <? 58)%nat then
        dec_to_nat_aux (acc * 10 + (d - 48))%nat rest
      else None
  end.

Local Lemma nat_to_dec_aux_left_inv : forall fuel n acc,
  (n < fuel)%nat ->
  dec_to_nat_aux 0%nat (nat_to_dec_aux fuel n acc) = dec_to_nat_aux n acc.
Proof.
  induction fuel as [|fuel IH]; intros n acc Hlt; [lia|].
  cbn [nat_to_dec_aux].
  set (q := Nat.div n 10).
  set (r := Nat.modulo n 10).
  assert (Hr : (r < 10)%nat) by (apply Nat.mod_upper_bound; lia).
  assert (Hdm : (n = 10 * q + r)%nat) by (apply Nat.div_mod; lia).
  assert (Hstep : forall a,
    dec_to_nat_aux a (String (ascii_of_nat (48 + r)) acc) =
    dec_to_nat_aux (a * 10 + r)%nat acc).
  { intro a; cbn [dec_to_nat_aux].
    rewrite nat_ascii_embedding by lia.
    assert (Hb : ((48 <=? 48 + r)%nat && (48 + r <? 58)%nat) = true)
      by (apply Bool.andb_true_iff; split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia).
    rewrite Hb; replace (48 + r - 48)%nat with r by lia; reflexivity. }
  destruct q as [|q'] eqn:Eq.
  - rewrite Hstep; cbn [Nat.mul Nat.add]; replace r with n by lia; reflexivity.
  - assert (Hql : (S q' < fuel)%nat) by lia.
    rewrite (IH (S q') _ Hql), Hstep.
    replace (S q' * 10 + r)%nat with n by lia; reflexivity.
Qed.

Lemma nat_to_dec_inj : forall n1 n2,
  nat_to_dec n1 = nat_to_dec n2 -> n1 = n2.
Proof.
  intros n1 n2 Heq.
  assert (H1 : dec_to_nat_aux 0%nat (nat_to_dec n1) = Some n1)
    by (unfold nat_to_dec; rewrite nat_to_dec_aux_left_inv by lia; reflexivity).
  assert (H2 : dec_to_nat_aux 0%nat (nat_to_dec n2) = Some n2)
    by (unfold nat_to_dec; rewrite nat_to_dec_aux_left_inv by lia; reflexivity).
  rewrite Heq in H1; rewrite H1 in H2; injection H2; auto.
Qed.

Definition tile_hbm_name (pos : nat) : string :=
  ("arg" ++ nat_to_dec pos)%string.

Definition tile_param_name (pos : nat) : string :=
  ("p" ++ nat_to_dec pos)%string.

Definition tile_var_name (tid : nat) : string :=
  ("t" ++ nat_to_dec tid)%string.

Definition tile_accum_name (tid : nat) : string :=
  ("acc" ++ nat_to_dec tid)%string.

Definition tile_iv_name (ssa : nat) : string :=
  ("iv" ++ nat_to_dec ssa)%string.

Definition tile_tr_name (tid : nat) : string :=
  ("tr_" ++ nat_to_dec tid)%string.

Lemma tile_var_name_inj : forall a b,
  tile_var_name a = tile_var_name b -> a = b.
Proof.
  intros a b H; unfold tile_var_name in H; cbn [append] in H.
  injection H as H; apply nat_to_dec_inj; exact H.
Qed.

Lemma tile_hbm_name_inj : forall a b,
  tile_hbm_name a = tile_hbm_name b -> a = b.
Proof.
  intros a b H; unfold tile_hbm_name in H; cbn [append] in H.
  injection H as H; apply nat_to_dec_inj; exact H.
Qed.

Definition floating_format_to_tile_dtype (fmt : floating_format) : option tile_dtype :=
  match fmt with
  | Binary32 => Some TileF32
  | BFloat16 => Some TileBF16
  | Float8E4M3FN => Some TileF8E4M3
  | _ => None
  end.

Definition tile_dtype_to_floating_format (dt : tile_dtype) : floating_format :=
  match dt with
  | TileF32 => Binary32
  | TileBF16 => BFloat16
  | TileF8E4M3 => Float8E4M3FN
  end.

Definition tile_dtype_eqb (a b : tile_dtype) : bool :=
  match a, b with
  | TileF32, TileF32 | TileBF16, TileBF16 | TileF8E4M3, TileF8E4M3 => true
  | _, _ => false
  end.

Lemma floating_format_to_tile_dtype_roundtrip : forall fmt dt,
  floating_format_to_tile_dtype fmt = Some dt ->
  tile_dtype_to_floating_format dt = fmt.
Proof.
  intros [] dt H; cbn in H; try discriminate; injection H as <-; reflexivity.
Qed.

(** Upper bound guaranteeing zero index overflow for both [Index32] and [Index64]. *)
Definition tile_index_bound : Z := scalar_half Index32 Index.

Arguments nat_to_dec _ : simpl never.
Arguments tile_hbm_name _ : simpl never.
Arguments tile_param_name _ : simpl never.
Arguments tile_var_name _ : simpl never.
Arguments tile_accum_name _ : simpl never.
Arguments tile_iv_name _ : simpl never.
Arguments tile_tr_name _ : simpl never.
Arguments tile_index_bound : simpl never.

Lemma tile_index_bound_le_half : forall iw,
  tile_index_bound <= scalar_half iw Index.
Proof.
  intros []; unfold tile_index_bound; cbn; lia.
Qed.

Lemma tile_index_bound_lt_modulus : forall iw,
  tile_index_bound < scalar_modulus iw Index.
Proof.
  intros []; unfold tile_index_bound; cbn; lia.
Qed.

Lemma small_nonneg_index_props : forall iw z,
  0 <= z < tile_index_bound ->
  nonnegative_index iw z /\
  signed_index_range iw z /\
  value_well_formed iw (Bits Index z) /\
  normalize_bits iw Index z = z /\
  signed_bits iw Index z = z.
Proof.
  intros iw z Hz.
  pose proof (tile_index_bound_le_half iw) as Hh.
  pose proof (tile_index_bound_lt_modulus iw) as Hm.
  assert (Hwf : value_well_formed iw (Bits Index z)) by (cbn; lia).
  repeat split; try exact Hwf; try (unfold nonnegative_index, signed_index_range; lia).
  - apply normalize_bits_small; exact Hwf.
  - unfold signed_bits; rewrite normalize_bits_small by exact Hwf.
    destruct (z >=? scalar_half iw Index) eqn:E; [apply Z.geb_le in E; lia | reflexivity].
Qed.

(** Exact FP32 constant conversion with verified roundtrip check. *)
Definition eval_tile_scalar_exact_const (sc : tile_scalar) : option Z :=
  match sc with
  | TscInt z => fp32_exact_eval_int z
  | TscSci m e => fp32_exact_eval_sci m e
  | TscRatio n d => fp32_exact_eval_ratio n d
  | TscRef _ => None
  end.

Definition fp32_raw_to_exact_tile_scalar (raw : Z) : option tile_scalar :=
  if negb (floating_raw_validb Binary32 raw) then None
  else
    let cand :=
      if Z.eqb raw 0 then Some (TscInt 0)
      else
        match floating_compute_decode Binary32 raw with
        | S754_finite s m e =>
            let sm := if s then (- Z.pos m)%Z else Z.pos m in
            if Z.eqb e 0 then Some (TscInt sm)
            else if (0 <? e)%Z && (e <=? 24)%Z then
              let v := (sm * Z.shiftl 1 e)%Z in
              if int_fp32_exactb v then Some (TscInt v) else None
            else if (-126 <=? e)%Z && (e <? 0)%Z then
              Some (TscRatio sm (Z.shiftl 1 (- e)))
            else None
        | _ => None
        end in
    match cand with
    | Some sc =>
        if tile_scalar_val_exact_okb sc then
          match eval_tile_scalar_exact_const sc with
          | Some r => if Z.eqb r raw then Some sc else None
          | None => None
          end
        else None
    | None => None
    end.

Lemma fp32_raw_to_exact_tile_scalar_sound : forall raw sc,
  fp32_raw_to_exact_tile_scalar raw = Some sc ->
  floating_raw_validb Binary32 raw = true /\
  tile_scalar_val_exact_okb sc = true /\
  forall st, eval_tile_scalar tile_hw_exact_ieee st sc = Some raw.
Proof.
  intros raw sc H; unfold fp32_raw_to_exact_tile_scalar in H.
  destruct (floating_raw_validb Binary32 raw) eqn:Hv; [|discriminate]; cbn [negb] in H.
  match goal with
  | H : match ?c with Some _ => _ | None => None end = Some sc |- _ =>
      destruct c as [sc0|]; [|discriminate]
  end.
  destruct (tile_scalar_val_exact_okb sc0) eqn:Hok; [|discriminate].
  destruct (eval_tile_scalar_exact_const sc0) as [r|] eqn:Eev; [|discriminate].
  destruct (Z.eqb r raw) eqn:Er; [|discriminate].
  apply Z.eqb_eq in Er; subst r; injection H as <-.
  repeat split; try assumption.
  intro st; destruct sc0; cbn in Eev |- *; try discriminate; exact Eev.
Qed.

(** Evaluate a constant (non-[TscRef]) [tile_scalar] under hardware model [hw]. *)
Definition eval_const_tile_scalar (hw : tile_hw_ops) (sc : tile_scalar) : option Z :=
  match sc with
  | TscInt z => thw_eval_int hw z
  | TscSci m e => thw_eval_sci hw m e
  | TscRatio n d => thw_eval_ratio hw n d
  | TscRef _ => None
  end.

Lemma eval_const_tile_scalar_eq : forall hw st sc v,
  eval_const_tile_scalar hw sc = Some v ->
  eval_tile_scalar hw st sc = Some v.
Proof.
  intros hw st [] v H; cbn in H |- *; try discriminate; exact H.
Qed.

(** Bounded FP32 constant conversion (also handles approximate constants like [1e-5]).
    Fails closed ([None]) whenever the decoded binary32 exponent lies outside [[-126, 24]]
    so zero silent exponent clamping can ever occur. *)
Definition fp32_raw_to_bounded_tile_scalar (raw : Z) : option tile_scalar :=
  match fp32_raw_to_exact_tile_scalar raw with
  | Some sc => Some sc
  | None =>
      if floating_raw_validb Binary32 raw then
        match floating_compute_decode Binary32 raw with
        | S754_finite s m e =>
            if (e <? -126)%Z || (24 <? e)%Z then None
            else
              let sm := if s then (- Z.pos m)%Z else Z.pos m in
              if (0 <=? e)%Z then Some (TscInt (sm * Z.shiftl 1 e))
              else Some (TscRatio sm (Z.shiftl 1 (- e)))
        | S754_zero _ => Some (TscInt 0)
        | _ => None
        end
      else None
  end.

Lemma fp32_raw_to_bounded_tile_scalar_valid : forall raw sc,
  fp32_raw_to_bounded_tile_scalar raw = Some sc ->
  floating_raw_validb Binary32 raw = true /\
  (forall hw st, eval_tile_scalar hw st sc = eval_const_tile_scalar hw sc) /\
  ((exists s, floating_compute_decode Binary32 raw = S754_zero s /\ sc = TscInt 0) \/
   (exists s m e,
      floating_compute_decode Binary32 raw = S754_finite s m e /\
      (-126 <= e <= 24)%Z /\
      let sm := if s then (- Z.pos m)%Z else Z.pos m in
      sc = if (0 <=? e)%Z then TscInt (sm * Z.shiftl 1 e)
           else TscRatio sm (Z.shiftl 1 (- e)))).
Proof.
  intros raw sc H.
  unfold fp32_raw_to_bounded_tile_scalar in H.
  destruct (fp32_raw_to_exact_tile_scalar raw) as [sc_ex|] eqn:Eex.
  - injection H as <-.
    unfold fp32_raw_to_exact_tile_scalar in Eex.
    destruct (floating_raw_validb Binary32 raw) eqn:Hv; [|discriminate]; cbn [negb] in Eex.
    destruct (Z.eqb raw 0) eqn:Ez.
    + apply Z.eqb_eq in Ez; subst raw.
      destruct (tile_scalar_val_exact_okb (TscInt 0)); [|discriminate].
      destruct (eval_tile_scalar_exact_const (TscInt 0)) as [r|]; [|discriminate].
      destruct (Z.eqb r 0); [|discriminate].
      injection Eex as <-.
      split; [reflexivity|split; [intros; reflexivity|]].
      left; exists false; split; [vm_compute; reflexivity | reflexivity].
    + destruct (floating_compute_decode Binary32 raw) as [s|s| |s m e] eqn:Edec; try discriminate.
      destruct (Z.eqb e 0) eqn:Ee0.
      * apply Z.eqb_eq in Ee0; subst e.
        set (sm := if s then (- Z.pos m)%Z else Z.pos m) in *.
        destruct (tile_scalar_val_exact_okb (TscInt sm)); [|discriminate].
        destruct (eval_tile_scalar_exact_const (TscInt sm)) as [r|]; [|discriminate].
        destruct (Z.eqb r raw); [|discriminate].
        injection Eex as <-.
        split; [reflexivity|split; [intros; reflexivity|]].
        right; exists s, m, 0; split; [reflexivity|split; [lia|]].
        cbn [Z.leb Z.shiftl]; f_equal; rewrite Z.mul_1_r; reflexivity.
      * destruct ((0 <? e)%Z && (e <=? 24)%Z) eqn:Epos.
        -- apply Bool.andb_true_iff in Epos as [Hgt Hle]; apply Z.ltb_lt in Hgt; apply Z.leb_le in Hle.
           set (sm := if s then (- Z.pos m)%Z else Z.pos m) in *.
           destruct (int_fp32_exactb (sm * Z.shiftl 1 e)); [|discriminate].
           destruct (tile_scalar_val_exact_okb (TscInt (sm * Z.shiftl 1 e))); [|discriminate].
           destruct (eval_tile_scalar_exact_const (TscInt (sm * Z.shiftl 1 e))) as [r|]; [|discriminate].
           destruct (Z.eqb r raw); [|discriminate].
           injection Eex as <-.
           split; [reflexivity|split; [intros; reflexivity|]].
           right; exists s, m, e; split; [reflexivity|split; [lia|]].
           rewrite (proj2 (Z.leb_le 0 e) ltac:(lia)); reflexivity.
        -- destruct ((-126 <=? e)%Z && (e <? 0)%Z) eqn:Eneg; [|discriminate].
           apply Bool.andb_true_iff in Eneg as [Hge Hlt]; apply Z.leb_le in Hge; apply Z.ltb_lt in Hlt.
           set (sm := if s then (- Z.pos m)%Z else Z.pos m) in *.
           destruct (tile_scalar_val_exact_okb (TscRatio sm (Z.shiftl 1 (- e)))); [|discriminate].
           destruct (eval_tile_scalar_exact_const (TscRatio sm (Z.shiftl 1 (- e)))) as [r|]; [|discriminate].
           destruct (Z.eqb r raw); [|discriminate].
           injection Eex as <-.
           split; [reflexivity|split; [intros; reflexivity|]].
           right; exists s, m, e; split; [reflexivity|split; [lia|]].
           rewrite (proj2 (Z.leb_gt 0 e) ltac:(lia)); reflexivity.
  - destruct (floating_raw_validb Binary32 raw) eqn:Hv; [|discriminate].
    destruct (floating_compute_decode Binary32 raw) as [s|s| |s m e] eqn:Edec; try discriminate.
    + injection H as <-.
      split; [reflexivity|split; [intros; reflexivity|left; exists s; split; reflexivity]].
    + destruct ((e <? -126)%Z || (24 <? e)%Z) eqn:Eoor; [discriminate|].
      apply Bool.orb_false_iff in Eoor as [Hlo Hhi].
      apply Z.ltb_ge in Hlo; apply Z.ltb_ge in Hhi.
      destruct (0 <=? e)%Z eqn:Ege; injection H as <-;
        (split; [reflexivity|split; [intros; reflexivity|right; exists s, m, e; split; [reflexivity|split; [lia|rewrite Ege; reflexivity]]]]).
Qed.

(** Affine equality soundness: [affine_eqb x y = true -> eval_affine env x = eval_affine env y]. *)
Local Fixpoint affine_drop_atom (a : index_atom) (ts : list (index_atom * Z))
    : list (index_atom * Z) :=
  match ts with
  | [] => []
  | (a', k) :: rest =>
      if index_atom_eqb a a' then affine_drop_atom a rest
      else (a', k) :: affine_drop_atom a rest
  end.

Local Lemma affine_drop_atom_eval : forall env a ts,
  eval_affine_terms env ts =
  affine_coeff_terms a ts * eval_index_atom env a +
  eval_affine_terms env (affine_drop_atom a ts).
Proof.
  intros env a ts; induction ts as [|[a' k] rest IH]; cbn; [lia|].
  destruct (index_atom_eqb a a') eqn:Ea.
  - apply index_atom_eqb_spec in Ea; subst a'; nia.
  - cbn; nia.
Qed.

Local Lemma affine_drop_atom_coeff : forall a b ts,
  affine_coeff_terms b (affine_drop_atom a ts) =
  if index_atom_eqb a b then 0 else affine_coeff_terms b ts.
Proof.
  intros a b ts; induction ts as [|[a' k] rest IH]; cbn.
  - destruct (index_atom_eqb a b); reflexivity.
  - destruct (index_atom_eqb a a') eqn:Eaa'.
    + apply index_atom_eqb_spec in Eaa'; subst a'.
      rewrite IH; destruct (index_atom_eqb a b) eqn:Eab; [reflexivity|].
      destruct (index_atom_eqb b a) eqn:Eba; [|reflexivity].
      apply index_atom_eqb_spec in Eba; subst; rewrite (proj2 (index_atom_eqb_spec _ _) eq_refl) in Eab; discriminate.
    + cbn; rewrite IH.
      destruct (index_atom_eqb a b) eqn:Eab.
      * apply index_atom_eqb_spec in Eab; subst b.
        destruct (index_atom_eqb a a') eqn:Eaa2; [congruence|reflexivity].
      * destruct (index_atom_eqb b a') eqn:Eba'; lia.
Qed.

Local Lemma affine_drop_atom_len_lt : forall a k rest,
  (length (affine_drop_atom a ((a, k) :: rest)) < length ((a, k) :: rest))%nat.
Proof.
  intros a k rest; cbn; rewrite (proj2 (index_atom_eqb_spec a a) eq_refl).
  assert (Hle : forall ts, (length (affine_drop_atom a ts) <= length ts)%nat).
  { induction ts as [|[a' k'] r IH]; cbn; [lia|destruct (index_atom_eqb a a'); cbn; lia]. }
  specialize (Hle rest); lia.
Qed.

Local Lemma affine_coeff_zero_eval : forall env ts,
  (forall a, affine_coeff_terms a ts = 0) ->
  eval_affine_terms env ts = 0.
Proof.
  intros env ts.
  remember (length ts) as n eqn:Hn; revert ts Hn.
  induction n as [n IH] using lt_wf_ind; intros ts Hn Hzero.
  destruct ts as [|[a k] rest]; [reflexivity|].
  rewrite (affine_drop_atom_eval env a ((a, k) :: rest)).
  rewrite (Hzero a), Z.mul_0_l, Z.add_0_l.
  apply (IH (length (affine_drop_atom a ((a, k) :: rest)))); [subst; apply affine_drop_atom_len_lt|reflexivity|].
  intro b; rewrite affine_drop_atom_coeff; destruct (index_atom_eqb a b); [reflexivity|apply Hzero].
Qed.

Local Lemma affine_coeff_eq_eval : forall env t1 t2,
  (forall a, affine_coeff_terms a t1 = affine_coeff_terms a t2) ->
  eval_affine_terms env t1 = eval_affine_terms env t2.
Proof.
  intros env t1.
  remember (length t1) as n eqn:Hn; revert t1 Hn.
  induction n as [n IH] using lt_wf_ind; intros t1 Hn t2 Heq.
  destruct t1 as [|[a k] rest].
  - symmetry; apply affine_coeff_zero_eval; intro a; symmetry; exact (Heq a).
  - rewrite (affine_drop_atom_eval env a ((a, k) :: rest)), (affine_drop_atom_eval env a t2).
    rewrite (Heq a); f_equal.
    apply (IH (length (affine_drop_atom a ((a, k) :: rest))));
      [subst; apply affine_drop_atom_len_lt|reflexivity|].
    intro b; rewrite !affine_drop_atom_coeff; destruct (index_atom_eqb a b); [reflexivity|apply Heq].
Qed.

Local Lemma affine_coeff_not_in_zero : forall a ts,
  (forall k, ~ In (a, k) ts) ->
  affine_coeff_terms a ts = 0.
Proof.
  intros a ts; induction ts as [|[a' k] rest IH]; intro Hnin; cbn; [reflexivity|].
  destruct (index_atom_eqb a a') eqn:Ea.
  - apply index_atom_eqb_spec in Ea; subst a'; exfalso; apply (Hnin k); left; reflexivity.
  - apply IH; intros k' Hin; apply (Hnin k'); right; exact Hin.
Qed.

Theorem affine_eqb_eval : forall env x y,
  affine_eqb x y = true ->
  eval_affine env x = eval_affine env y.
Proof.
  intros env [cx tx] [cy ty] H.
  unfold affine_eqb, affine_coeff in H; cbn [fst snd] in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hc Hx] Hy].
  apply Z.eqb_eq in Hc; subst cy.
  rewrite forallb_forall in Hx, Hy.
  unfold eval_affine; cbn [fst snd]; f_equal.
  apply affine_coeff_eq_eval; intro a.
  destruct (existsb (fun p => index_atom_eqb a (fst p)) tx) eqn:Ex.
  - apply existsb_exists in Ex as [[a' k'] [Hin Ea]].
    cbn [fst] in Ea; apply index_atom_eqb_spec in Ea; subst a'.
    specialize (Hx (a, k') Hin); cbn in Hx; apply Z.eqb_eq in Hx; exact Hx.
  - destruct (existsb (fun p => index_atom_eqb a (fst p)) ty) eqn:Ey.
    + apply existsb_exists in Ey as [[a' k'] [Hin Ea]].
      cbn [fst] in Ea; apply index_atom_eqb_spec in Ea; subst a'.
      specialize (Hy (a, k') Hin); cbn in Hy; apply Z.eqb_eq in Hy; exact Hy.
    + assert (Hnx : forall k, ~ In (a, k) tx).
      { intros k Hin.
        assert (Htr : existsb (fun p => index_atom_eqb a (fst p)) tx = true).
        { apply existsb_exists; exists (a, k); split; [exact Hin|apply index_atom_eqb_spec; reflexivity]. }
        congruence. }
      assert (Hny : forall k, ~ In (a, k) ty).
      { intros k Hin.
        assert (Htr : existsb (fun p => index_atom_eqb a (fst p)) ty = true).
        { apply existsb_exists; exists (a, k); split; [exact Hin|apply index_atom_eqb_spec; reflexivity]. }
        congruence. }
      rewrite (affine_coeff_not_in_zero a tx Hnx), (affine_coeff_not_in_zero a ty Hny); reflexivity.
Qed.

(** Memory-independent preservation of [sym_env] across sequential loops. *)
Definition se_keep_mem_independent (env : sym_env) : sym_env :=
  {| se_params := se_params env;
     se_bufs := se_bufs env;
     se_idx := se_idx env;
     se_float :=
       if forallb (fun p => match scalar_expr_reads_raw (snd p) with [] => true | _ => false end)
            (se_float env)
       then se_float env else [];
     se_bool :=
       if forallb (fun p => match bool_expr_reads_raw (snd p) with [] => true | _ => false end)
            (se_bool env)
       then se_bool env else [];
     se_i32 := [];
     se_stores := [] |}.

Local Lemma eval_bound_expr_no_reads_mem_indep_mut : forall params iw cfg ctx renv mem1 mem2,
  (forall e, scalar_expr_reads_raw e = [] ->
     eval_bound_scalar_expr params iw cfg ctx renv mem1 e =
     eval_bound_scalar_expr params iw cfg ctx renv mem2 e) /\
  (forall b, bool_expr_reads_raw b = [] ->
     eval_bound_bool_expr params iw cfg ctx renv mem1 b =
     eval_bound_bool_expr params iw cfg ctx renv mem2 b).
Proof.
  intros params iw cfg ctx renv mem1 mem2.
  apply bound_expr_mutind; intros; cbn in *; try reflexivity; try discriminate;
    repeat match goal with
    | H : _ ++ _ = [] |- _ => apply app_eq_nil in H as [? ?]
    end;
    repeat match goal with
    | IH : _ = [] -> _ = _, H : _ = [] |- _ => rewrite (IH H)
    end;
    reflexivity.
Qed.

Local Lemma env_find_in : forall {A : Type} (xs : list (nat * A)) id v,
  env_find xs id = Some v -> In (id, v) xs.
Proof.
  intros A xs id v H; unfold env_find in H.
  destruct (find (fun p => Nat.eqb (fst p) id) xs) as [[k x]|] eqn:Ef; cbn in H; [|discriminate].
  injection H as <-; apply find_some in Ef as [Hin Ek]; cbn in Ek; apply Nat.eqb_eq in Ek; subst k; exact Hin.
Qed.

Lemma sym_env_matches_keep_mem_independent : forall iw cfg ctx renv0 renv mem0 mem mem' senv,
  sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
  sym_env_matches iw cfg ctx renv0 renv mem' mem' (se_keep_mem_independent senv).
Proof.
  intros iw cfg ctx renv0 renv mem0 mem mem' senv Hm.
  constructor; cbn [se_keep_mem_independent se_params se_bufs se_idx se_float se_bool se_i32 se_stores];
    try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
    try exact (sem_params_typed _ _ _ _ _ _ _ _ Hm);
    try exact (sem_env_ext _ _ _ _ _ _ _ _ Hm);
    try exact (sem_idx_match _ _ _ _ _ _ _ _ Hm);
    try reflexivity.
  - intros id fe Hfind.
    destruct (forallb _ (se_float senv)) eqn:Hall; [|cbn in Hfind; discriminate].
    destruct (sem_float_match _ _ _ _ _ _ _ _ Hm id fe Hfind) as [fmt [raw [He [Hr Hv]]]].
    exists fmt, raw; split; [|split; assumption].
    rewrite forallb_forall in Hall.
    specialize (Hall (id, fe) (env_find_in _ _ _ Hfind)); cbn [snd] in Hall.
    destruct (scalar_expr_reads_raw fe) eqn:Er; [|discriminate].
    rewrite <- (proj1 (eval_bound_expr_no_reads_mem_indep_mut (se_params senv) iw cfg ctx renv0 mem0 mem') fe Er).
    exact He.
  - intros id be Hfind; unfold se_lookup_bool in Hfind; cbn [se_keep_mem_independent se_bool] in Hfind.
    destruct (forallb _ (se_bool senv)) eqn:Hall; [|cbn in Hfind; discriminate].
    destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm id be Hfind) as [b [He Hr]].
    exists b; split; [|exact Hr].
    rewrite forallb_forall in Hall.
    specialize (Hall (id, be) (env_find_in _ _ _ Hfind)); cbn [snd] in Hall.
    destruct (bool_expr_reads_raw be) eqn:Er; [|discriminate].
    rewrite <- (proj2 (eval_bound_expr_no_reads_mem_indep_mut (se_params senv) iw cfg ctx renv0 mem0 mem') be Er).
    exact He.
  - intros id i32e Hfind; cbn in Hfind; discriminate.
Qed.

(** ** 1. HBM-to-[ByteMemory] State Correspondence and Framing Proofs *)

Record tile_hbm_shape_spec : Type := mk_tile_hbm_shape_spec {
  thss_buf_pos : nat;
  thss_rows : nat;
  thss_cols : nat;
  thss_is_output : bool
}.

Definition tile_hbm_decl_of_pbi (spec : tile_hbm_shape_spec) (pbi : param_buf_info)
    : option tile_hbm_decl :=
  if Nat.eqb (thss_buf_pos spec) (pbi_pos pbi) &&
     Nat.ltb 0%nat (thss_rows spec) &&
     Nat.ltb 0%nat (thss_cols spec) &&
     Nat.eqb (thss_rows spec * thss_cols spec)%nat (Z.to_nat (pbi_extent pbi)) then
    match floating_format_to_tile_dtype (pbi_format pbi) with
    | Some dt =>
        Some (mk_tile_hbm_decl
                (pbi_pos pbi)
                (tile_hbm_name (pbi_pos pbi))
                [TixConst (Z.of_nat (thss_rows spec)); TixConst (Z.of_nat (thss_cols spec))]
                [thss_rows spec; thss_cols spec]
                dt
                (thss_is_output spec)
                false)
    | None => None
    end
  else None.

Definition hbm_decl_shape (d : tile_hbm_decl) : nat * nat :=
  match thd_static_shape d with
  | [r; c] => (r, c)
  | [r] => (r, 1%nat)
  | _ => (0%nat, 0%nat)
  end.

Definition hbm_buf_corresponds
    (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv : runtime_environment) (mem : byte_memory)
    (hbm : string -> tile_grid)
    (decl : tile_hbm_decl) (pbi : param_buf_info) : Prop :=
  thd_buf_id decl = pbi_pos pbi /\
  thd_name decl = tile_hbm_name (pbi_pos pbi) /\
  floating_format_to_tile_dtype (pbi_format pbi) = Some (thd_dt decl) /\
  let '(rows, cols) := hbm_decl_shape decl in
  (0 < rows)%nat /\ (0 < cols)%nat /\
  (rows * cols)%nat = Z.to_nat (pbi_extent pbi) /\
  exists view,
    renv (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) view) /\
    view_extents view = [pbi_extent pbi] /\
    view_strides view = [1%Z] /\
    forall r c,
      (r < rows)%nat -> (c < cols)%nat ->
      eval_runtime_memref_load iw cfg ctx mem
        (FloatingMemrefBinding (pbi_format pbi) view)
        [Bits Index (Z.of_nat (r * cols + c))] =
      Returned (FloatingBinding (FloatBits (pbi_format pbi) (hbm (thd_name decl) r c))).

Definition hbm_bufs_non_aliasing
    (renv : runtime_environment) (bufs : list param_buf_info) : Prop :=
  forall b1 b2 v1 v2,
    In b1 bufs -> In b2 bufs -> pbi_pos b1 <> pbi_pos b2 ->
    renv (pbi_ssa_id b1) = Some (FloatingMemrefBinding (pbi_format b1) v1) ->
    renv (pbi_ssa_id b2) = Some (FloatingMemrefBinding (pbi_format b2) v2) ->
    view_allocation v1 <> view_allocation v2.

Record hbm_mem_state_rel
    (iw : index_width) (cfg : byte_memory_config) (ctx : access_context)
    (renv : runtime_environment) (mem : byte_memory)
    (hbm : string -> tile_grid)
    (decls : list tile_hbm_decl) (bufs : list param_buf_info) : Prop := {
  hmsr_corresponds :
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm) decls bufs;
  hmsr_non_aliasing : hbm_bufs_non_aliasing renv bufs;
  hmsr_pos_nodup : NoDup (map pbi_pos bufs);
  hmsr_names_nodup : NoDup (map thd_name decls);
}.

(** Framing: scratchpad ([TbrTile]) and accumulator ([TbrAccum]) writes never touch HBM. *)
Theorem hbm_mem_state_rel_tile_frame :
  forall iw cfg ctx renv mem tst1 tst2 decls bufs,
    (forall nm r c, tes_hbm tst1 nm r c = tes_hbm tst2 nm r c) ->
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm tst1) decls bufs ->
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm tst2) decls bufs.
Proof.
  intros iw cfg ctx renv mem tst1 tst2 decls bufs Hhbm Hrel.
  constructor; try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel).
  eapply Forall2_impl; [|exact (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel)].
  intros decl pbi [Hid [Hnm [Hdt Hrest]]].
  repeat split; try assumption.
  destruct (hbm_decl_shape decl) as [rows cols].
  destruct Hrest as [Hr [Hc [Hprod [view [Hview [Hext [Hstr Hload]]]]]]].
  repeat split; try assumption.
  exists view; repeat split; try assumption.
  intros r c Hrl Hcl; rewrite <- Hhbm; apply Hload; assumption.
Qed.

Lemma hbm_mem_state_rel_sbuf_set :
  forall iw cfg ctx renv mem tst nm g decls bufs,
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm tst) decls bufs ->
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm (sbuf_set tst nm g)) decls bufs.
Proof. intros iw cfg ctx renv mem tst nm g decls bufs H; exact H. Qed.

Lemma hbm_mem_state_rel_psum_set :
  forall iw cfg ctx renv mem tst nm g decls bufs,
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm tst) decls bufs ->
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm (psum_set tst nm g)) decls bufs.
Proof. intros iw cfg ctx renv mem tst nm g decls bufs H; exact H. Qed.

Lemma hbm_mem_state_rel_env_set :
  forall iw cfg ctx renv mem tst v z decls bufs,
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm tst) decls bufs ->
    hbm_mem_state_rel iw cfg ctx renv mem (tes_hbm (state_env_set tst v z)) decls bufs.
Proof. intros iw cfg ctx renv mem tst v z decls bufs H; exact H. Qed.

Lemma hbm_mem_state_rel_lookup_nth :
  forall iw cfg ctx renv mem hbm decls bufs pbi,
    hbm_mem_state_rel iw cfg ctx renv mem hbm decls bufs ->
    In pbi bufs ->
    exists idx decl,
      nth_error decls idx = Some decl /\
      nth_error bufs idx = Some pbi /\
      hbm_buf_corresponds iw cfg ctx renv mem hbm decl pbi.
Proof.
  intros iw cfg ctx renv mem hbm decls bufs pbi Hrel Hin.
  pose proof (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel) as Hfa.
  clear Hrel; induction Hfa as [|d b ds bs Hc Hrest IH]; [inversion Hin|].
  destruct Hin as [<-|Hin].
  - exists 0%nat, d; split; [reflexivity|split; [reflexivity|exact Hc]].
  - destruct (IH Hin) as [idx [d' [Hd [Hb Hc']]]].
    exists (S idx), d'; split; [exact Hd|split; [exact Hb|exact Hc']].
Qed.

Local Lemma nodup_map_nth_eq : forall {A B : Type} (f : A -> B) (xs : list A) i j x y,
  NoDup (map f xs) ->
  nth_error xs i = Some x ->
  nth_error xs j = Some y ->
  f x = f y ->
  i = j /\ x = y.
Proof.
  intros A B f xs; induction xs as [|a rest IH]; intros [|i] [|j] x y Hnd Hi Hj Hf;
    cbn in *; try discriminate; inversion Hnd as [|? ? Hni Hndt]; subst.
  - injection Hi as <-; injection Hj as <-; split; reflexivity.
  - injection Hi as <-; exfalso; apply Hni; rewrite Hf.
    change (f y) with (f y); apply in_map; eapply nth_error_In; exact Hj.
  - injection Hj as <-; exfalso; apply Hni; rewrite <- Hf.
    apply in_map; eapply nth_error_In; exact Hi.
  - destruct (IH i j x y Hndt Hi Hj Hf) as [-> ->]; split; reflexivity.
Qed.

Local Lemma runtime_memref_store_same_cell :
  forall iw cfg ctx mem mem' fmt view idx raw old_v,
    eval_runtime_memref_load iw cfg ctx mem (FloatingMemrefBinding fmt view) [Bits Index idx] = Returned old_v ->
    eval_runtime_memref_store iw cfg ctx mem (FloatingMemrefBinding fmt view) [Bits Index idx]
      (FloatingBinding (FloatBits fmt raw)) = Returned mem' ->
    eval_runtime_memref_load iw cfg ctx mem' (FloatingMemrefBinding fmt view) [Bits Index idx] =
    Returned (FloatingBinding (FloatBits fmt raw)).
Proof.
  intros iw cfg ctx mem mem' fmt view idx raw old_v Hload Hstore.
  rewrite runtime_load_erasure_equation in Hload |- *.
  rewrite runtime_store_erasure_equation in Hstore.
  cbn [runtime_view_check runtime_view_layout] in *.
  destruct (typed_view_check _) eqn:Etvc; [|discriminate].
  cbn [runtime_store_value] in Hstore.
  rewrite (proj2 (floating_format_eqb_spec fmt fmt) eq_refl) in Hstore.
  destruct (floating_raw_validb fmt raw) eqn:Hraw; cbn [andb bind_execution] in Hstore; [|discriminate].
  unfold eval_memref_load in Hload |- *; unfold eval_memref_store in Hstore.
  destruct (admit_descriptor iw cfg mem view) as [[]|r| |r|r] eqn:Eadm; cbn [bind_execution] in Hload, Hstore; try discriminate.
  destruct (resolve_memref_access iw view [Bits Index idx]) as [off|r| |r|r] eqn:Eres; cbn [bind_execution] in Hload, Hstore; try discriminate.
  destruct (eval_byte_load iw cfg ctx mem (view_allocation view) off (view_element view))
    as [ldv|r| |r|r] eqn:Ebld; cbn [bind_execution] in Hload; try discriminate.
  assert (Hve : view_element view = storage_representation (FloatingStorage fmt))
    by (apply typed_view_check_spec in Etvc; exact Etvc).
  pose proof (eval_byte_load_safe iw cfg ctx mem (view_allocation view) off (view_element view) ldv Ebld)
    as [a [bs [Hma [Hval [Hrd _]]]]].
  unfold eval_byte_store in Hstore.
  rewrite <- Hve in Hstore.
  destruct (scalar_type_eqb (storage_type (view_element view)) (storage_type (view_element view)) &&
            value_wfb iw (Bits (storage_type (view_element view)) raw)) eqn:Ewf; [|discriminate].
  rewrite Hma in Hstore.
  destruct (allocation_validb cfg a) eqn:Eav; [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a off (view_element view)) eqn:Ewr; [|discriminate].
  injection Hstore as <-.
  assert (Hwf : value_well_formed iw (Bits (storage_type (view_element view)) raw)).
  { apply Bool.andb_true_iff in Ewf as [_ Hwfb]; apply value_wfb_spec; exact Hwfb. }
  assert (Hrd_b : byte_access_check cfg ctx ReadAccess a off (view_element view) = true)
    by (apply byte_access_check_spec; exact Hrd).
  assert (Hadm' : admit_descriptor iw cfg
                    (replace_allocation mem (view_allocation view)
                       (with_cells a (write_bytes (allocation_cells a) off
                                        (encode_integer (config_byte_order cfg) (view_element view) raw))))
                    view = Returned tt).
  { unfold admit_descriptor in Eadm |- *.
    destruct (descriptor_shape_check iw view); [|discriminate].
    rewrite replace_allocation_same; rewrite Hma in Eadm.
    unfold with_cells, allocation_validb, descriptor_allocation_check in *; cbn in *.
    exact Eadm. }
  rewrite Hadm'; cbn [bind_execution].
  destruct (typed_store_load_roundtrip iw cfg ctx mem (view_allocation view) a off (view_element view) raw
              Hma Eav Ewr Hrd_b Hwf) as [m'' [Hs'' Hl'']].
  unfold eval_byte_store in Hs''.
  rewrite (proj2 (scalar_type_eqb_spec _ _) eq_refl), (proj2 (value_wfb_spec _ _) Hwf),
    Hma, Eav, Ewr in Hs''.
  injection Hs'' as <-.
  rewrite Hl''; cbn [bind_execution runtime_load_value storage_from_container typed_storage_bits]; reflexivity.
Qed.

Local Lemma runtime_memref_store_other_cell :
  forall iw cfg ctx mem mem' fmt view idx0 idx1 raw,
    view_strides view = [1%Z] ->
    idx1 <> idx0 ->
    eval_runtime_memref_store iw cfg ctx mem (FloatingMemrefBinding fmt view) [Bits Index idx0]
      (FloatingBinding (FloatBits fmt raw)) = Returned mem' ->
    eval_runtime_memref_load iw cfg ctx mem' (FloatingMemrefBinding fmt view) [Bits Index idx1] =
    eval_runtime_memref_load iw cfg ctx mem (FloatingMemrefBinding fmt view) [Bits Index idx1].
Proof.
  intros iw cfg ctx mem mem' fmt view idx0 idx1 raw Hstr Hneq Hstore.
  rewrite !runtime_load_erasure_equation.
  rewrite runtime_store_erasure_equation in Hstore.
  cbn [runtime_view_check runtime_view_layout] in *.
  destruct (typed_view_check _) eqn:Etvc; [|reflexivity].
  cbn [runtime_store_value] in Hstore.
  rewrite (proj2 (floating_format_eqb_spec fmt fmt) eq_refl) in Hstore.
  destruct (floating_raw_validb fmt raw) eqn:Hraw; cbn [andb bind_execution] in Hstore; [|discriminate].
  unfold eval_memref_store in Hstore.
  destruct (admit_descriptor iw cfg mem view) as [[]|r| |r|r] eqn:Eadm; cbn [bind_execution] in Hstore; try discriminate.
  destruct (resolve_memref_access iw view [Bits Index idx0]) as [off0|r| |r|r] eqn:Eres0; cbn [bind_execution] in Hstore; try discriminate.
  assert (Hve : view_element view = storage_representation (FloatingStorage fmt))
    by (apply typed_view_check_spec in Etvc; exact Etvc).
  unfold eval_byte_store in Hstore; rewrite <- Hve in Hstore.
  destruct (scalar_type_eqb _ _ && value_wfb _ _); [|discriminate].
  destruct (mem (view_allocation view)) as [a|] eqn:Hma; [|discriminate].
  destruct (allocation_validb cfg a) eqn:Eav; [|discriminate].
  destruct (byte_access_check cfg ctx WriteAccess a off0 (view_element view)) eqn:Ewr; [|discriminate].
  injection Hstore as <-.
  unfold eval_memref_load.
  assert (Hadm' : admit_descriptor iw cfg
                    (replace_allocation mem (view_allocation view)
                       (with_cells a (write_bytes (allocation_cells a) off0
                                        (encode_integer (config_byte_order cfg) (view_element view) raw))))
                    view = Returned tt).
  { unfold admit_descriptor in Eadm |- *.
    destruct (descriptor_shape_check iw view); [|discriminate].
    rewrite replace_allocation_same; rewrite Hma in Eadm.
    unfold with_cells, allocation_validb, descriptor_allocation_check in *; cbn in *.
    exact Eadm. }
  rewrite Hadm', Eadm; cbn [bind_execution].
  destruct (resolve_memref_access iw view [Bits Index idx1]) as [off1|r| |r|r] eqn:Eres1;
    cbn [bind_execution]; try reflexivity.
  unfold eval_byte_load; rewrite replace_allocation_same, Hma.
  assert (Hav' : allocation_validb cfg (with_cells a (write_bytes (allocation_cells a) off0
                    (encode_integer (config_byte_order cfg) (view_element view) raw))) = true)
    by (unfold allocation_validb, with_cells in *; cbn; exact Eav).
  assert (Hbac' : byte_access_check cfg ctx ReadAccess
                    (with_cells a (write_bytes (allocation_cells a) off0
                      (encode_integer (config_byte_order cfg) (view_element view) raw)))
                    off1 (view_element view) =
                  byte_access_check cfg ctx ReadAccess a off1 (view_element view))
    by reflexivity.
  rewrite Hav', Eav, Hbac'.
  destruct (byte_access_check cfg ctx ReadAccess a off1 (view_element view)); [|reflexivity].
  cbn [with_cells allocation_cells].
  assert (Hdisj : off1 + Z.of_nat (storage_bytes (view_element view)) <= off0 \/
                  off0 + Z.of_nat (length (encode_integer (config_byte_order cfg) (view_element view) raw)) <= off1).
  { rewrite encode_integer_length.
    unfold resolve_memref_access in Eres0, Eres1; cbn [decode_indices] in Eres0, Eres1.
    destruct (value_wfb iw (Bits Index idx0)); [|discriminate].
    destruct (value_wfb iw (Bits Index idx1)); [|discriminate].
    destruct (indices_check (view_extents view) [idx0]); [|discriminate].
    destruct (indices_check (view_extents view) [idx1]); [|discriminate].
    destruct (nonnegative_indexb iw (view_offset view + dot_indices [idx0] (view_strides view))); [|discriminate].
    destruct (nonnegative_indexb iw (view_offset view + dot_indices [idx1] (view_strides view))); [|discriminate].
    injection Eres0 as <-; injection Eres1 as <-.
    unfold memref_byte_offset; rewrite Hstr; cbn [dot_indices].
    assert (Hsb : 0 < Z.of_nat (storage_bytes (view_element view)))
      by (destruct (view_element view); cbn; lia).
    destruct (Z_lt_ge_dec idx1 idx0); [left|right]; nia. }
  rewrite (read_bytes_write_disjoint (storage_bytes (view_element view))
             (allocation_cells a) off1 off0 _ Hdisj).
  reflexivity.
Qed.

(** Single-cell store correspondence: updating cell [(r0, c0)] of output buffer [out_decl]
    via [eval_runtime_memref_store] preserves [hbm_mem_state_rel] with the pointwise-updated
    HBM grid while framing all other buffers and all other coordinates. *)
Theorem hbm_mem_state_rel_store_cell :
  forall iw cfg ctx renv mem mem' hbm decls bufs k out_decl out_pbi view r0 c0 raw,
    hbm_mem_state_rel iw cfg ctx renv mem hbm decls bufs ->
    nth_error decls k = Some out_decl ->
    nth_error bufs k = Some out_pbi ->
    renv (pbi_ssa_id out_pbi) = Some (FloatingMemrefBinding (pbi_format out_pbi) view) ->
    let '(rows, cols) := hbm_decl_shape out_decl in
    (r0 < rows)%nat -> (c0 < cols)%nat ->
    eval_runtime_memref_store iw cfg ctx mem
      (FloatingMemrefBinding (pbi_format out_pbi) view)
      [Bits Index (Z.of_nat (r0 * cols + c0))]
      (FloatingBinding (FloatBits (pbi_format out_pbi) raw)) = Returned mem' ->
    hbm_mem_state_rel iw cfg ctx renv mem'
      (grid_map_set hbm (thd_name out_decl)
         (fun r c => if Nat.eqb r r0 && Nat.eqb c c0 then raw else hbm (thd_name out_decl) r c))
      decls bufs.
Proof.
  intros iw cfg ctx renv mem mem' hbm decls bufs k out_decl out_pbi view r0 c0 raw
    Hrel Hnk_d Hnk_b Hview.
  assert (Hout_corr : hbm_buf_corresponds iw cfg ctx renv mem hbm out_decl out_pbi).
  { pose proof (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel) as Hfa.
    clear -Hfa Hnk_d Hnk_b. revert k Hnk_d Hnk_b.
    induction Hfa as [|d b ds bs Hc Hrest IH]; intros [|k] Hd Hb; cbn in Hd, Hb; try discriminate.
    - injection Hd as <-; injection Hb as <-; exact Hc.
    - exact (IH k Hd Hb). }
  destruct Hout_corr as [Hoid [Honm [Hodt Horest]]].
  destruct (hbm_decl_shape out_decl) as [rows cols] eqn:Eosh.
  destruct Horest as [Hor [Hoc [Hoprod [view0 [Hview0 [Hoext [Hostr Hoload]]]]]]].
  rewrite Hview0 in Hview; injection Hview as <-.
  intros Hr0 Hc0 Hstore.
  constructor; try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel).
  pose proof (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel) as Hfa.
  assert (Hstep : forall base ds bs,
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem hbm) ds bs ->
    (forall i d, nth_error ds i = Some d -> nth_error decls (base + i)%nat = Some d) ->
    (forall i b, nth_error bs i = Some b -> nth_error bufs (base + i)%nat = Some b) ->
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem'
      (grid_map_set hbm (thd_name out_decl)
         (fun r c => if Nat.eqb r r0 && Nat.eqb c c0 then raw else hbm (thd_name out_decl) r c))) ds bs).
  { intros base ds; revert base.
    induction ds as [|d ds IH]; intros base bs Hfb Hd_sub Hb_sub;
      inversion Hfb as [|? ? ? ? Hc Hrest]; subst; [constructor|].
    constructor.
    2:{ apply (IH (S base) l' Hrest);
        [intros i d' Hi; replace (S base + i)%nat with (base + S i)%nat by lia; apply Hd_sub; exact Hi
        |intros i b' Hi; replace (S base + i)%nat with (base + S i)%nat by lia; apply Hb_sub; exact Hi]. }
    pose proof (Hd_sub 0%nat d eq_refl) as Hd_at.
    pose proof (Hb_sub 0%nat y eq_refl) as Hb_at.
    rewrite Nat.add_0_r in Hd_at, Hb_at.
    destruct Hc as [Hid [Hnm [Hdt Hc_rest]]].
    repeat split; try assumption.
    destruct (hbm_decl_shape d) as [dr dc] eqn:Edsh.
    destruct Hc_rest as [Hdr [Hdc [Hdprod [vd [Hvd [Hdext [Hdstr Hdload]]]]]]].
    repeat split; try assumption.
    exists vd; repeat split; try assumption.
    intros r c Hr Hc; unfold grid_map_set.
    destruct (Nat.eq_dec base k) as [Hbk|Hbk].
    - subst base.
      rewrite Hnk_d in Hd_at; injection Hd_at as <-.
      rewrite Hnk_b in Hb_at; injection Hb_at as <-.
      rewrite String.eqb_refl.
      rewrite Eosh in Edsh; injection Edsh as <- <-.
      rewrite Hview0 in Hvd; injection Hvd as <-.
      destruct (Nat.eqb r r0 && Nat.eqb c c0) eqn:Erc.
      + apply Bool.andb_true_iff in Erc as [Err Ecc]; apply Nat.eqb_eq in Err, Ecc; subst r c.
        eapply runtime_memref_store_same_cell; [exact (Hoload r0 c0 Hr0 Hc0)|exact Hstore].
      + assert (Hne_idx : Z.of_nat (r * cols + c) <> Z.of_nat (r0 * cols + c0)).
        { intro Heq; apply Nat2Z.inj in Heq.
          assert (Hrc : r = r0 /\ c = c0).
          { destruct (Nat.eq_dec r r0) as [->|Hnr]; [split; [reflexivity|lia]|].
            destruct (Nat.lt_gt_cases r r0); nia. }
          destruct Hrc as [-> ->]; rewrite !Nat.eqb_refl in Erc; discriminate. }
        rewrite (runtime_memref_store_other_cell iw cfg ctx mem mem' (pbi_format out_pbi) view0
                   (Z.of_nat (r0 * cols + c0)) (Z.of_nat (r * cols + c)) raw Hostr Hne_idx Hstore).
        apply Hoload; assumption.
    - assert (Hnm_neq : thd_name d <> thd_name out_decl).
      { intro Heq.
        destruct (nodup_map_nth_eq thd_name decls base k d out_decl
                    (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel) Hd_at Hnk_d Heq) as [Hki _]; congruence. }
      assert (Hpos_neq : pbi_pos y <> pbi_pos out_pbi).
      { intro Heq.
        destruct (nodup_map_nth_eq pbi_pos bufs base k y out_pbi
                    (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel) Hb_at Hnk_b Heq) as [Hki _]; congruence. }
      destruct (String.eqb_spec (thd_name d) (thd_name out_decl)) as [Heq|_]; [congruence|].
      assert (Halloc_neq : view_allocation vd <> view_allocation view0).
      { apply (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel y out_pbi vd view0);
          [eapply nth_error_In; exact Hb_at|eapply nth_error_In; exact Hnk_b|exact Hpos_neq|exact Hvd|exact Hview0]. }
      assert (Hmem_eq : mem' (view_allocation vd) = mem (view_allocation vd)).
      { rewrite runtime_store_erasure_equation in Hstore.
        cbn [runtime_view_check runtime_view_layout] in Hstore.
        destruct (typed_view_check _); [|discriminate].
        destruct (runtime_store_value _ _) as [sc| | | |]; cbn in Hstore; try discriminate.
        eapply eval_memref_store_frame_other; [exact Hstore|exact Halloc_neq]. }
      rewrite (eval_runtime_memref_load_mem_agree iw cfg ctx mem' mem (pbi_format y) vd _ Hmem_eq).
      apply Hdload; assumption. }
  apply (Hstep 0%nat decls bufs Hfa); intros i x Hi; exact Hi.
Qed.

(** Window store correspondence: [TsHbmStore] over [[r0, r0+p_len) x [c0, c0+f_len)]
    matches any [ByteMemory] update [mem1] that updates exactly that window to [g_src]
    and preserves all out-of-window cells and all other buffers. *)
Theorem hbm_mem_state_rel_hbm_store_window :
  forall hw iw cfg ctx renv mem0 mem1 tst0 tst1 decls bufs k out_decl out_pbi
         view r0 c0 p_len f_len src_ref g_src,
    hbm_mem_state_rel iw cfg ctx renv mem0 (tes_hbm tst0) decls bufs ->
    nth_error decls k = Some out_decl ->
    nth_error bufs k = Some out_pbi ->
    renv (pbi_ssa_id out_pbi) = Some (FloatingMemrefBinding (pbi_format out_pbi) view) ->
    let '(rows, cols) := hbm_decl_shape out_decl in
    (0 < p_len)%nat -> (0 < f_len)%nat ->
    (r0 + p_len <= rows)%nat -> (c0 + f_len <= cols)%nat ->
    eval_ref_read tst0 src_ref = Some g_src ->
    eval_tile_stmt hw tst0
      (TsHbmStore
         (mk_tile_ref (TbrHbm (thd_buf_id out_decl) (thd_name out_decl))
            [TisRange (TixConst (Z.of_nat r0)) (TixConst (Z.of_nat (r0 + p_len)));
             TisRange (TixConst (Z.of_nat c0)) (TixConst (Z.of_nat (c0 + f_len)))])
         src_ref p_len f_len)
      tst1 ->
    (forall r c,
       (r < rows)%nat -> (c < cols)%nat ->
       eval_runtime_memref_load iw cfg ctx mem1
         (FloatingMemrefBinding (pbi_format out_pbi) view)
         [Bits Index (Z.of_nat (r * cols + c))] =
       if (r0 <=? r)%nat && (r <? r0 + p_len)%nat &&
          (c0 <=? c)%nat && (c <? c0 + f_len)%nat
       then Returned (FloatingBinding (FloatBits (pbi_format out_pbi) (g_src (r - r0)%nat (c - c0)%nat)))
       else eval_runtime_memref_load iw cfg ctx mem0
              (FloatingMemrefBinding (pbi_format out_pbi) view)
              [Bits Index (Z.of_nat (r * cols + c))]) ->
    (forall alloc, alloc <> view_allocation view -> mem1 alloc = mem0 alloc) ->
    hbm_mem_state_rel iw cfg ctx renv mem1 (tes_hbm tst1) decls bufs.
Proof.
  intros hw iw cfg ctx renv mem0 mem1 tst0 tst1 decls bufs k out_decl out_pbi
    view r0 c0 p_len f_len src_ref g_src Hrel Hnk_d Hnk_b Hview.
  destruct (hbm_decl_shape out_decl) as [rows cols] eqn:Eosh.
  intros Hp Hf Hrb Hcb Hrd Hst Hmem_win Hmem_other.
  inversion Hst; subst.
  match goal with
  | Hrd' : eval_ref_read tst0 src_ref = Some _ |- _ => rewrite Hrd in Hrd'; injection Hrd' as <-
  end.
  match goal with
  | Hwr : eval_ref_write tst0 _ _ _ = Some tst1 |- _ =>
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all eval_slice_axis eval_tix] in Hwr;
      assert (Hr_le : (0 <=? Z.of_nat r0) && (Z.of_nat r0 <=? Z.of_nat (r0 + p_len)) = true)
        by (apply Bool.andb_true_iff; split; [apply Z.leb_le|apply Z.leb_le]; lia);
      assert (Hc_le : (0 <=? Z.of_nat c0) && (Z.of_nat c0 <=? Z.of_nat (c0 + f_len)) = true)
        by (apply Bool.andb_true_iff; split; [apply Z.leb_le|apply Z.leb_le]; lia);
      rewrite Hr_le, Hc_le in Hwr;
      cbn [slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      rewrite !Nat2Z.id in Hwr;
      replace (Z.to_nat (Z.of_nat (r0 + p_len) - Z.of_nat r0)) with p_len in Hwr by lia;
      replace (Z.to_nat (Z.of_nat (c0 + f_len) - Z.of_nat c0)) with f_len in Hwr by lia;
      injection Hwr as <-
  end.
  constructor; try exact (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel);
    try exact (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel).
  pose proof (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel) as Hfa.
  assert (Hstep : forall base ds bs,
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem0 (tes_hbm tst0)) ds bs ->
    (forall i d, nth_error ds i = Some d -> nth_error decls (base + i)%nat = Some d) ->
    (forall i b, nth_error bs i = Some b -> nth_error bufs (base + i)%nat = Some b) ->
    Forall2 (hbm_buf_corresponds iw cfg ctx renv mem1
      (grid_map_set (tes_hbm tst0) (thd_name out_decl)
         (fun i j =>
            if ((r0 <=? i)%nat && (i <? r0 + p_len)%nat) &&
               ((c0 <=? j)%nat && (j <? c0 + f_len)%nat)
            then g_src (i - r0)%nat (j - c0)%nat
            else tes_hbm tst0 (thd_name out_decl) i j))) ds bs).
  { intros base ds; revert base.
    induction ds as [|d ds IH]; intros base bs Hfb Hd_sub Hb_sub;
      inversion Hfb as [|? ? ? ? Hc Hrest]; subst; [constructor|].
    constructor.
    2:{ apply (IH (S base) l' Hrest);
        [intros i d' Hi; replace (S base + i)%nat with (base + S i)%nat by lia; apply Hd_sub; exact Hi
        |intros i b' Hi; replace (S base + i)%nat with (base + S i)%nat by lia; apply Hb_sub; exact Hi]. }
    pose proof (Hd_sub 0%nat d eq_refl) as Hd_at.
    pose proof (Hb_sub 0%nat y eq_refl) as Hb_at.
    rewrite Nat.add_0_r in Hd_at, Hb_at.
    destruct Hc as [Hid [Hnm [Hdt Hc_rest]]].
    repeat split; try assumption.
    destruct (hbm_decl_shape d) as [dr dc] eqn:Edsh.
    destruct Hc_rest as [Hdr [Hdc [Hdprod [vd [Hvd [Hdext [Hdstr Hdload]]]]]]].
    repeat split; try assumption.
    exists vd; repeat split; try assumption.
    intros r c Hr Hc; unfold grid_map_set.
    destruct (Nat.eq_dec base k) as [Hbk|Hbk].
    - subst base.
      rewrite Hnk_d in Hd_at; injection Hd_at as <-.
      rewrite Hnk_b in Hb_at; injection Hb_at as <-.
      rewrite String.eqb_refl.
      rewrite Eosh in Edsh; injection Edsh as <- <-.
      rewrite Hview in Hvd; injection Hvd as <-.
      rewrite (Hmem_win r c Hr Hc).
      destruct (r0 <=? r)%nat, (r <? r0 + p_len)%nat, (c0 <=? c)%nat, (c <? c0 + f_len)%nat;
        cbn [andb]; try reflexivity; apply Hdload; assumption.
    - assert (Hnm_neq : thd_name d <> thd_name out_decl).
      { intro Heq.
        destruct (nodup_map_nth_eq thd_name decls base k d out_decl
                    (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel) Hd_at Hnk_d Heq) as [Hki _]; congruence. }
      assert (Hpos_neq : pbi_pos y <> pbi_pos out_pbi).
      { intro Heq.
        destruct (nodup_map_nth_eq pbi_pos bufs base k y out_pbi
                    (hmsr_pos_nodup _ _ _ _ _ _ _ _ Hrel) Hb_at Hnk_b Heq) as [Hki _]; congruence. }
      destruct (String.eqb_spec (thd_name d) (thd_name out_decl)) as [Heq|_]; [congruence|].
      assert (Halloc_neq : view_allocation vd <> view_allocation view).
      { apply (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel y out_pbi vd view);
          [eapply nth_error_In; exact Hb_at|eapply nth_error_In; exact Hnk_b|exact Hpos_neq|exact Hvd|exact Hview]. }
      rewrite (eval_runtime_memref_load_mem_agree iw cfg ctx mem1 mem0 (pbi_format y) vd _
                 (Hmem_other (view_allocation vd) Halloc_neq)).
      apply Hdload; assumption. }
  apply (Hstep 0%nat decls bufs Hfa); intros i x Hi; exact Hi.
Qed.

(** ** 2. Leaf 1 — Elementwise Tile DAG Leaf ([lower_elemwise_leaf]) *)

Inductive dag_load_kind : Type :=
| DlkFull
| DlkRowBcast
| DlkColBcast
| DlkScalar.

Definition dag_load_kind_eqb (a b : dag_load_kind) : bool :=
  match a, b with
  | DlkFull, DlkFull | DlkRowBcast, DlkRowBcast
  | DlkColBcast, DlkColBcast | DlkScalar, DlkScalar => true
  | _, _ => false
  end.

Lemma dag_load_kind_eqb_spec : forall a b, dag_load_kind_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.

Record elemwise_leaf_desc : Type := mk_elemwise_leaf_desc {
  eld_is_2d : bool;
  eld_rows : nat;
  eld_cols : nat;
  eld_iv_r : nat;
  eld_iv_c : nat;
  eld_out_buf : nat;
  eld_out_fmt : floating_format;
  eld_expr_raw : bound_scalar_expr;
  eld_expr_norm : bound_scalar_expr;
  eld_loads : list (nat * floating_format * dag_load_kind);
  eld_body_instrs : list structured_instruction;
}.

Definition classify_load_index (is_2d : bool) (iv_r iv_c : nat) (cols : Z) (idx : index_expr)
    : option dag_load_kind :=
  if negb (index_expr_no_divrem idx) then None
  else if is_2d then
    if affine_matches idx (0, [(AtomVar iv_r, cols); (AtomVar iv_c, 1)]) then Some DlkFull
    else if affine_matches idx (0, [(AtomVar iv_r, 1)]) then Some DlkRowBcast
    else if affine_matches idx (0, [(AtomVar iv_c, 1)]) then Some DlkColBcast
    else if affine_matches idx (0, []) then Some DlkScalar
    else None
  else
    if affine_matches idx (0, [(AtomVar iv_r, 1)]) then Some DlkFull
    else if affine_matches idx (0, []) then Some DlkScalar
    else None.

Fixpoint collect_dag_loads (is_2d : bool) (iv_r iv_c : nat) (cols : Z) (e : bound_scalar_expr)
    : option (list (nat * floating_format * dag_load_kind)) :=
  match e with
  | SEConstF _ _ | SEParamFloat _ _ => Some []
  | SECarry _ => None
  | SELoad buf fmt idx =>
      match classify_load_index is_2d iv_r iv_c cols idx with
      | Some lk => Some [(buf, fmt, lk)]
      | None => None
      end
  | SEConvert _ _ _ x | SEUnary _ x | SESoftUnary _ x | SEHwUnary _ x =>
      collect_dag_loads is_2d iv_r iv_c cols x
  | SEBinary _ a b | SESoftBinary _ a b | SEHwBinary _ a b =>
      match collect_dag_loads is_2d iv_r iv_c cols a,
            collect_dag_loads is_2d iv_r iv_c cols b with
      | Some la, Some lb => Some (la ++ lb)
      | _, _ => None
      end
  | SEFma a b c =>
      match collect_dag_loads is_2d iv_r iv_c cols a,
            collect_dag_loads is_2d iv_r iv_c cols b,
            collect_dag_loads is_2d iv_r iv_c cols c with
      | Some la, Some lb, Some lc => Some (la ++ lb ++ lc)
      | _, _, _ => None
      end
  | SESelect _ _ _ => None
  end.

Definition load_key_eqb (a b : nat * floating_format * dag_load_kind) : bool :=
  let '(b1, f1, k1) := a in
  let '(b2, f2, k2) := b in
  Nat.eqb b1 b2 && floating_format_eqb f1 f2 && dag_load_kind_eqb k1 k2.

Fixpoint dedup_dag_loads (xs : list (nat * floating_format * dag_load_kind))
    : list (nat * floating_format * dag_load_kind) :=
  match xs with
  | [] => []
  | x :: rest =>
      if existsb (load_key_eqb x) rest then dedup_dag_loads rest
      else x :: dedup_dag_loads rest
  end.

Definition check_elemwise_loads_ok (out_buf : nat)
    (loads : list (nat * floating_format * dag_load_kind))
    (bufs : list param_buf_info) (rows cols : nat) (pol : tile_numerical_policy) : bool :=
  forallb (fun '(b, fmt, lk) =>
    match lookup_param_buf_by_pos bufs b with
    | Some pbi =>
        floating_format_eqb (pbi_format pbi) fmt &&
        (match pol with
         | TilePolicyExact => floating_format_eqb fmt Binary32
         | TilePolicyBounded => match floating_format_to_tile_dtype fmt with Some _ => true | None => false end
         end) &&
        (negb (Nat.eqb b out_buf) || match lk with DlkFull => true | _ => false end) &&
        (match lk with
         | DlkFull => Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent pbi))
         | DlkRowBcast => Nat.eqb rows (Z.to_nat (pbi_extent pbi))
         | DlkColBcast => Nat.eqb cols (Z.to_nat (pbi_extent pbi))
         | DlkScalar => Nat.eqb 1%nat (Z.to_nat (pbi_extent pbi))
         end)
    | None => false
    end) loads.

(** Check that every constant in [e] is exactly convertible to a [tile_scalar] under [TilePolicyExact]. *)
Fixpoint dag_expr_exact_lowerableb (e : bound_scalar_expr) : bool :=
  match e with
  | SEConstF Binary32 raw =>
      match fp32_raw_to_exact_tile_scalar raw with Some _ => true | None => false end
  | SELoad _ Binary32 _ => true
  | SEConvert Binary32 Binary32 false x => dag_expr_exact_lowerableb x
  | SEUnary UnaryNeg x | SEUnary UnaryAbs x => dag_expr_exact_lowerableb x
  | SEBinary BinAdd a b | SEBinary BinSub a b | SEBinary BinMul a b =>
      dag_expr_exact_lowerableb a && dag_expr_exact_lowerableb b
  | _ => false
  end.

Lemma dag_expr_exact_lowerableb_implies_exact_okb : forall e,
  dag_expr_exact_lowerableb e = true ->
  bound_scalar_expr_exact_okb e = true.
Proof.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intro H; cbn in H |- *; try discriminate; try reflexivity.
  - destruct fmt; try discriminate.
    destruct (fp32_raw_to_exact_tile_scalar raw) as [sc|] eqn:Esc; [|discriminate].
    exact (proj1 (fp32_raw_to_exact_tile_scalar_sound raw sc Esc)).
  - destruct fmt; try discriminate; reflexivity.
  - destruct src, dst, sat; try discriminate; apply IHx; exact H.
  - destruct op; try discriminate; apply IHx; exact H.
  - destruct op; try discriminate;
      apply Bool.andb_true_iff in H as [Ha Hb];
      rewrite (IHa Ha), (IHb Hb); reflexivity.
Qed.

Lemma dag_expr_exact_lowerableb_no_carry : forall e sid,
  dag_expr_exact_lowerableb e = true ->
  scalar_expr_uses_carry sid e = false.
Proof.
  induction e as [fmt raw | pos fmt | cid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros sid H; cbn in H |- *; try discriminate; try reflexivity.
  - destruct src, dst, sat; try discriminate; apply IHx; exact H.
  - destruct op; try discriminate; apply IHx; exact H.
  - destruct op; try discriminate;
      apply Bool.andb_true_iff in H as [Ha Hb];
      rewrite (IHa sid Ha), (IHb sid Hb); reflexivity.
Qed.

Fixpoint instrs_loads_before_stores (seen_store : bool) (instrs : list structured_instruction) : bool :=
  match instrs with
  | [] => true
  | StoreInstruction _ _ _ :: rest => instrs_loads_before_stores true rest
  | LoadInstruction _ _ _ :: rest => negb seen_store && instrs_loads_before_stores seen_store rest
  | _ :: rest => instrs_loads_before_stores seen_store rest
  end.

(** Recognize a 1D or 2D elementwise [ForInstruction] leaf. *)
Definition recognize_elemwise_leaf (pol : tile_numerical_policy) (senv : sym_env)
    (lo hi step iv : nat) (body : structured_region) : option elemwise_leaf_desc :=
  match check_unit_for_bounds senv lo hi step with
  | None => None
  | Some r_z =>
      if negb (r_z <? tile_index_bound) then None
      else
        let senv_r := se_bind_idx (se_keep_mem_independent senv) iv (IdxVar iv) in
        match body with
        | RegionDo (ForInstruction lo_c hi_c step_c iv_c [] [] [] [] inner_body) (RegionEnd YieldExit []) =>
            (* 2D elementwise leaf *)
            match check_unit_for_bounds senv_r lo_c hi_c step_c with
            | None => None
            | Some c_z =>
                if negb ((c_z <? tile_index_bound) && (r_z * c_z <? tile_index_bound)) then None
                else
                  let '(instrs, tail) := split_straight_region inner_body in
                  match tail with
                  | RegionEnd YieldExit [] =>
                      if negb (instrs_loads_before_stores false instrs) then None else
                      let senv_rc := se_bind_idx senv_r iv_c (IdxVar iv_c) in
                      match run_straight_instrs true senv_rc instrs with
                      | Some senv_end =>
                          match se_stores senv_end with
                          | [st] =>
                              if index_expr_no_divrem (ss_idx st) &&
                                 affine_matches (ss_idx st) (0, [(AtomVar iv, c_z); (AtomVar iv_c, 1)]) then
                                let rows := Z.to_nat r_z in
                                let cols := Z.to_nat c_z in
                                let expr_raw := ss_val st in
                                let expr_norm := normalize_scalar_expr_for pol expr_raw in
                                let out_ok :=
                                  match lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) with
                                  | Some pbi =>
                                      floating_format_eqb (pbi_format pbi) (ss_buf_fmt st) &&
                                      Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent pbi)) &&
                                      (match pol with
                                       | TilePolicyExact =>
                                           floating_format_eqb (ss_buf_fmt st) Binary32 &&
                                           dag_expr_exact_lowerableb expr_raw
                                       | TilePolicyBounded =>
                                           match floating_format_to_tile_dtype (ss_buf_fmt st) with
                                           | Some _ => true | None => false
                                           end
                                       end)
                                  | None => false
                                  end in
                                if out_ok then
                                  match collect_dag_loads true iv iv_c c_z expr_norm with
                                  | Some raw_loads =>
                                      let loads := dedup_dag_loads raw_loads in
                                      if check_elemwise_loads_ok (ss_buf_pos st) loads (se_bufs senv) rows cols pol then
                                        Some (mk_elemwise_leaf_desc true rows cols iv iv_c
                                                (ss_buf_pos st) (ss_buf_fmt st)
                                                expr_raw expr_norm loads instrs)
                                      else None
                                  | None => None
                                  end
                                else None
                              else None
                          | _ => None
                          end
                      | None => None
                      end
                  | _ => None
                  end
            end
        | _ =>
            (* 1D elementwise leaf *)
            let '(instrs, tail) := split_straight_region body in
            match tail with
            | RegionEnd YieldExit [] =>
                if negb (instrs_loads_before_stores false instrs) then None else
                match run_straight_instrs true senv_r instrs with
                | Some senv_end =>
                    match se_stores senv_end with
                    | [st] =>
                        if index_expr_no_divrem (ss_idx st) &&
                           affine_matches (ss_idx st) (0, [(AtomVar iv, 1)]) then
                          let rows := Z.to_nat r_z in
                          let expr_raw := ss_val st in
                          let expr_norm := normalize_scalar_expr_for pol expr_raw in
                          let out_ok :=
                            match lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) with
                            | Some pbi =>
                                floating_format_eqb (pbi_format pbi) (ss_buf_fmt st) &&
                                Nat.eqb rows (Z.to_nat (pbi_extent pbi)) &&
                                (match pol with
                                 | TilePolicyExact =>
                                     floating_format_eqb (ss_buf_fmt st) Binary32 &&
                                     dag_expr_exact_lowerableb expr_raw
                                 | TilePolicyBounded =>
                                     match floating_format_to_tile_dtype (ss_buf_fmt st) with
                                     | Some _ => true | None => false
                                     end
                                 end)
                            | None => false
                            end in
                          if out_ok then
                            match collect_dag_loads false iv iv 1 expr_norm with
                            | Some raw_loads =>
                                let loads := dedup_dag_loads raw_loads in
                                if check_elemwise_loads_ok (ss_buf_pos st) loads (se_bufs senv) rows 1%nat pol then
                                  Some (mk_elemwise_leaf_desc false rows 1%nat iv iv
                                          (ss_buf_pos st) (ss_buf_fmt st)
                                          expr_raw expr_norm loads instrs)
                                else None
                            | None => None
                            end
                          else None
                        else None
                    | _ => None
                    end
                | None => None
                end
            | _ => None
            end
        end
  end.

(** Lookup loaded input tile reference for a [(buf_pos, fmt, load_kind)] key. *)
Fixpoint lookup_load_tile (env : list (nat * floating_format * dag_load_kind * tile_ref))
    (buf : nat) (fmt : floating_format) (lk : dag_load_kind) : option tile_ref :=
  match env with
  | [] => None
  | (b, f, k, tref) :: rest =>
      if Nat.eqb b buf && floating_format_eqb f fmt && dag_load_kind_eqb k lk then Some tref
      else lookup_load_tile rest buf fmt lk
  end.

Definition bound_binary_to_tile_bin (op : bound_binary_op) : tile_bin_op :=
  match op with
  | BinAdd => TileBinAdd
  | BinSub => TileBinSub
  | BinMul => TileBinMul
  | BinDiv => TileBinDiv
  | BinMax => TileBinMax
  | BinMin => TileBinMin
  end.

(** Emit tile statements for one deduplicated input load into a [(len_r, len_c)] tile. *)
Definition emit_dag_input_load (r_off len_r c_off len_c : nat)
    (b : nat) (fmt : floating_format) (lk : dag_load_kind) (tid : nat)
    : option (list tile_stmt * tile_ref * list nat * nat) :=
  match floating_format_to_tile_dtype fmt with
  | None => None
  | Some dt =>
      let hbm_nm := tile_hbm_name b in
      match lk with
      | DlkFull =>
          let nm := tile_var_name tid in
          let dst := tile_var_ref tid nm in
          let src := mk_tile_ref (TbrHbm b hbm_nm)
                       [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                        TisRange (TixConst (Z.of_nat c_off)) (TixConst (Z.of_nat (c_off + len_c)))] in
          Some ([TsAllocTile tid nm len_r [len_c] dt false;
                 TsHbmLoad dst src len_r len_c false],
                dst, [tid], S tid)
      | DlkRowBcast =>
          (* Load (len_r, 1) from [r_off..r_off+len_r, 0..1], then bit-exact
             transpose -> broadcast_row -> transpose to (len_r, len_c). *)
          let nm_col := tile_var_name tid in
          let t_col := tile_var_ref tid nm_col in
          let src := mk_tile_ref (TbrHbm b hbm_nm)
                       [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                        TisRange (TixConst 0) (TixConst 1)] in
          if Nat.eqb len_c 1%nat then
            Some ([TsAllocTile tid nm_col len_r [1%nat] dt false;
                   TsHbmLoad t_col src len_r 1%nat false],
                  t_col, [tid], S tid)
          else
            let tid_row := S tid in
            let nm_row := tile_var_name tid_row in
            let t_row := tile_var_ref tid_row nm_row in
            let tid_bct := S tid_row in
            let nm_bct := tile_var_name tid_bct in
            let t_bct := tile_var_ref tid_bct nm_bct in
            let tid_out := S tid_bct in
            let nm_out := tile_var_name tid_out in
            let t_out := tile_var_ref tid_out nm_out in
            Some ([TsAllocTile tid nm_col len_r [1%nat] dt false;
                   TsHbmLoad t_col src len_r 1%nat false;
                   TsAllocTile tid_row nm_row 1%nat [len_r] dt false;
                   TsTranspose 1 (tile_tr_name tid_row) t_row t_col len_r 1%nat dt true;
                   TsAllocTile tid_bct nm_bct len_c [len_r] dt false;
                   TsBroadcastRow t_bct t_row len_c len_r dt;
                   TsAllocTile tid_out nm_out len_r [len_c] dt false;
                   TsTranspose 1 (tile_tr_name tid_out) t_out t_bct len_c len_r dt true],
                  t_out, [tid_out; tid_bct; tid_row; tid], S tid_out)
      | DlkColBcast =>
          let nm_row := tile_var_name tid in
          let t_row := tile_var_ref tid nm_row in
          let src := mk_tile_ref (TbrHbm b hbm_nm)
                       [TisRange (TixConst 0) (TixConst 1);
                        TisRange (TixConst (Z.of_nat c_off)) (TixConst (Z.of_nat (c_off + len_c)))] in
          if Nat.eqb len_r 1%nat then
            Some ([TsAllocTile tid nm_row 1%nat [len_c] dt false;
                   TsHbmLoad t_row src 1%nat len_c false],
                  t_row, [tid], S tid)
          else
            let tid_bc := S tid in
            let nm_bc := tile_var_name tid_bc in
            let t_bc := tile_var_ref tid_bc nm_bc in
            Some ([TsAllocTile tid nm_row 1%nat [len_c] dt false;
                   TsHbmLoad t_row src 1%nat len_c false;
                   TsAllocTile tid_bc nm_bc len_r [len_c] dt false;
                   TsBroadcastRow t_bc t_row len_r len_c dt],
                  t_bc, [tid_bc; tid], S tid_bc)
      | DlkScalar =>
          let nm_sc := tile_var_name tid in
          let t_sc := tile_var_ref tid nm_sc in
          let src := mk_tile_ref (TbrHbm b hbm_nm)
                       [TisRange (TixConst 0) (TixConst 1);
                        TisRange (TixConst 0) (TixConst 1)] in
          if Nat.eqb len_r 1%nat && Nat.eqb len_c 1%nat then
            Some ([TsAllocTile tid nm_sc 1%nat [1%nat] dt false;
                   TsHbmLoad t_sc src 1%nat 1%nat false],
                  t_sc, [tid], S tid)
          else
            let tid_bc := S tid in
            let nm_bc := tile_var_name tid_bc in
            let t_bc := tile_var_ref tid_bc nm_bc in
            Some ([TsAllocTile tid nm_sc 1%nat [1%nat] dt false;
                   TsHbmLoad t_sc src 1%nat 1%nat false;
                   TsAllocTile tid_bc nm_bc len_r [len_c] dt false;
                   TsFillScalar t_bc (TscRef t_sc) (Some (len_r, len_c))],
                  t_bc, [tid_bc; tid], S tid_bc)
      end
  end.

Fixpoint emit_dag_input_loads (r_off len_r c_off len_c : nat)
    (loads : list (nat * floating_format * dag_load_kind)) (tid : nat)
    : option (list tile_stmt * list (nat * floating_format * dag_load_kind * tile_ref) * list nat * nat) :=
  match loads with
  | [] => Some ([], [], [], tid)
  | (b, fmt, lk) :: rest =>
      match emit_dag_input_load r_off len_r c_off len_c b fmt lk tid with
      | None => None
      | Some (s1, tref, tids1, tid1) =>
          match emit_dag_input_loads r_off len_r c_off len_c rest tid1 with
          | None => None
          | Some (s2, env2, tids2, tid2) =>
              Some (s1 ++ s2, (b, fmt, lk, tref) :: env2, tids2 ++ tids1, tid2)
          end
      end
  end.

(** Recursive DAG compiler from [bound_scalar_expr] to [TileKernelIR] statements. *)
Fixpoint compile_dag_expr (pol : tile_numerical_policy) (is_2d : bool) (iv_r iv_c : nat)
    (cols_z : Z) (len_r len_c : nat)
    (load_env : list (nat * floating_format * dag_load_kind * tile_ref))
    (e : bound_scalar_expr) (tid : nat)
    : option (list tile_stmt * tile_ref * list nat * nat) :=
  let dims := Some (len_r, len_c) in
  match e with
  | SEConstF Binary32 raw =>
      let sc_opt :=
        match pol with
        | TilePolicyExact => fp32_raw_to_exact_tile_scalar raw
        | TilePolicyBounded => fp32_raw_to_bounded_tile_scalar raw
        end in
      match sc_opt with
      | Some sc =>
          let nm := tile_var_name tid in
          let dst := tile_var_ref tid nm in
          Some ([TsAllocTile tid nm len_r [len_c] TileF32 false;
                 TsFillScalar dst sc dims],
                dst, [tid], S tid)
      | None => None
      end
  | SELoad b fmt idx =>
      match classify_load_index is_2d iv_r iv_c cols_z idx with
      | Some lk =>
          match lookup_load_tile load_env b fmt lk with
          | Some tref => Some ([], tref, [], tid)
          | None => None
          end
      | None => None
      end
  | SEConvert src dst sat x =>
      match pol with
      | TilePolicyExact =>
          if floating_format_eqb src Binary32 && floating_format_eqb dst Binary32 && negb sat then
            match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env x tid with
            | Some (sx, rx, tx, tid1) =>
                let nm := tile_var_name tid1 in
                let out := tile_var_ref tid1 nm in
                Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                             TsElemUnaryExact out rx (TileUnaryCast TileF32) false dims],
                      out, tid1 :: tx, S tid1)
            | None => None
            end
          else None
      | TilePolicyBounded =>
          match floating_format_to_tile_dtype dst with
          | Some dt_dst =>
              match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env x tid with
              | Some (sx, rx, tx, tid1) =>
                  let nm := tile_var_name tid1 in
                  let out := tile_var_ref tid1 nm in
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] dt_dst false;
                               TsElemUnaryExact out rx (TileUnaryCast dt_dst) false dims],
                        out, tid1 :: tx, S tid1)
              | None => None
              end
          | None => None
          end
      end
  | SEUnary op x =>
      match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env x tid with
      | None => None
      | Some (sx, rx, tx, tid1) =>
          let nm := tile_var_name tid1 in
          let out := tile_var_ref tid1 nm in
          match op with
          | UnaryNeg =>
              Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                           TsElemUnaryExact out rx TileUnaryNeg false dims],
                    out, tid1 :: tx, S tid1)
          | UnaryAbs =>
              Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                           TsElemUnaryExact out rx TileUnaryAbs false dims],
                    out, tid1 :: tx, S tid1)
          | UnarySqrt =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                               TsElemUnaryExact out rx TileUnarySqrt false dims],
                        out, tid1 :: tx, S tid1)
              end
          | UnaryExp =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                               TsElemLut out rx TileLutExp None None false dims],
                        out, tid1 :: tx, S tid1)
              end
          | UnaryRsqrt =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                               TsElemLut out rx TileLutRsqrt None None false dims],
                        out, tid1 :: tx, S tid1)
              end
          | UnaryRecip =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                               TsElemLut out rx TileLutRecip None None false dims],
                        out, tid1 :: tx, S tid1)
              end
          | UnarySilu =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                               TsElemLut out rx TileLutSilu None None false dims],
                        out, tid1 :: tx, S tid1)
              end
          | UnaryTanh =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                               TsElemLut out rx TileLutTanh None None false dims],
                        out, tid1 :: tx, S tid1)
              end
          | UnaryExpScaled sc_raw =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  match fp32_raw_to_bounded_tile_scalar sc_raw with
                  | Some sc =>
                      Some (sx ++ [TsAllocTile tid1 nm len_r [len_c] TileF32 false;
                                   TsElemLut out rx TileLutExp (Some sc) None false dims],
                            out, tid1 :: tx, S tid1)
                  | None => None
                  end
              end
          | _ => None
          end
      end
  | SEBinary op a b =>
      let bop_ok :=
        match pol, op with
        | TilePolicyExact, BinAdd | TilePolicyExact, BinSub | TilePolicyExact, BinMul => true
        | TilePolicyExact, _ => false
        | TilePolicyBounded, _ => true
        end in
      if bop_ok then
        match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env a tid with
        | None => None
        | Some (sa, ra, ta, tid1) =>
            match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env b tid1 with
            | None => None
            | Some (sb, rb, tb, tid2) =>
                let nm := tile_var_name tid2 in
                let out := tile_var_ref tid2 nm in
                Some (sa ++ sb ++ [TsAllocTile tid2 nm len_r [len_c] TileF32 false;
                                   TsElemBinary out ra rb (bound_binary_to_tile_bin op) dims],
                      out, tid2 :: tb ++ ta, S tid2)
            end
        end
      else None
  | SEFma a b c =>
      match pol with
      | TilePolicyExact => None
      | TilePolicyBounded =>
          match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env a tid with
          | None => None
          | Some (sa, ra, ta, tid1) =>
              match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env b tid1 with
              | None => None
              | Some (sb, rb, tb, tid2) =>
                  match compile_dag_expr pol is_2d iv_r iv_c cols_z len_r len_c load_env c tid2 with
                  | None => None
                  | Some (sc, rc, tc, tid3) =>
                      let nm_p := tile_var_name tid3 in
                      let rp := tile_var_ref tid3 nm_p in
                      let tid4 := S tid3 in
                      let nm_o := tile_var_name tid4 in
                      let ro := tile_var_ref tid4 nm_o in
                      Some (sa ++ sb ++ sc ++
                            [TsAllocTile tid3 nm_p len_r [len_c] TileF32 false;
                             TsElemBinary rp ra rb TileBinMul dims;
                             TsAllocTile tid4 nm_o len_r [len_c] TileF32 false;
                             TsElemBinary ro rp rc TileBinAdd dims],
                            ro, tid4 :: tid3 :: tc ++ tb ++ ta, S tid4)
                  end
              end
          end
      end
  | _ => None
  end.

Definition emit_elemwise_chunk (pol : tile_numerical_policy) (d : elemwise_leaf_desc)
    (r_off len_r c_off len_c tid : nat) : option (list tile_stmt * nat) :=
  match emit_dag_input_loads r_off len_r c_off len_c (eld_loads d) tid with
  | None => None
  | Some (s_loads, load_env, tids_in, tid1) =>
      match compile_dag_expr pol (eld_is_2d d) (eld_iv_r d) (eld_iv_c d)
              (Z.of_nat (eld_cols d)) len_r len_c load_env (eld_expr_norm d) tid1 with
      | None => None
      | Some (s_expr, out_ref, tids_expr, tid2) =>
          let hbm_dst :=
            mk_tile_ref (TbrHbm (eld_out_buf d) (tile_hbm_name (eld_out_buf d)))
              [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
               TisRange (TixConst (Z.of_nat c_off)) (TixConst (Z.of_nat (c_off + len_c)))] in
          let frees := map TsFreeTile (tids_expr ++ tids_in) in
          Some (s_loads ++ s_expr ++ [TsHbmStore hbm_dst out_ref len_r len_c] ++ frees, tid2)
      end
  end.

Fixpoint emit_elemwise_col_chunks (pol : tile_numerical_policy) (d : elemwise_leaf_desc)
    (r_off len_r : nat) (c_chunks : list (nat * nat)) (tid : nat)
    : option (list tile_stmt * nat) :=
  match c_chunks with
  | [] => Some ([], tid)
  | (c_off, len_c) :: rest =>
      match emit_elemwise_chunk pol d r_off len_r c_off len_c tid with
      | None => None
      | Some (s1, tid1) =>
          match emit_elemwise_col_chunks pol d r_off len_r rest tid1 with
          | None => None
          | Some (s2, tid2) => Some (s1 ++ s2, tid2)
          end
      end
  end.

Fixpoint emit_elemwise_row_chunks (pol : tile_numerical_policy) (d : elemwise_leaf_desc)
    (r_chunks c_chunks : list (nat * nat)) (tid : nat)
    : option (list tile_stmt * nat) :=
  match r_chunks with
  | [] => Some ([], tid)
  | (r_off, len_r) :: rest =>
      match emit_elemwise_col_chunks pol d r_off len_r c_chunks tid with
      | None => None
      | Some (s1, tid1) =>
          match emit_elemwise_row_chunks pol d rest c_chunks tid1 with
          | None => None
          | Some (s2, tid2) => Some (s1 ++ s2, tid2)
          end
      end
  end.

Definition elemwise_leaf_shape_specs (d : elemwise_leaf_desc) : list tile_hbm_shape_spec :=
  let out_sp := mk_tile_hbm_shape_spec (eld_out_buf d) (eld_rows d) (eld_cols d) true in
  let in_sps :=
    map (fun '(b, _, lk) =>
           match lk with
           | DlkFull => mk_tile_hbm_shape_spec b (eld_rows d) (eld_cols d) false
           | DlkRowBcast => mk_tile_hbm_shape_spec b (eld_rows d) 1%nat false
           | DlkColBcast => mk_tile_hbm_shape_spec b 1%nat (eld_cols d) false
           | DlkScalar => mk_tile_hbm_shape_spec b 1%nat 1%nat false
           end) (eld_loads d) in
  out_sp :: in_sps.

Definition lower_elemwise_leaf (caps : tile_target_caps) (pol : tile_numerical_policy)
    (senv : sym_env) (tid : nat) (lo hi step iv : nat) (body : structured_region)
    : option (list tile_stmt * elemwise_leaf_desc * nat * list tile_hbm_shape_spec) :=
  match recognize_elemwise_leaf pol senv lo hi step iv body with
  | None => None
  | Some d =>
      let has_rb := existsb (fun '(_, _, lk) => dag_load_kind_eqb lk DlkRowBcast) (eld_loads d) in
      let col_tile := if has_rb then Nat.min (ttc_tile_p caps) (ttc_tile_f caps) else ttc_tile_f caps in
      let r_chunks := tile_peel_chunks (eld_rows d) (ttc_tile_p caps) in
      let c_chunks := tile_peel_chunks (eld_cols d) col_tile in
      match emit_elemwise_row_chunks pol d r_chunks c_chunks tid with
      | None => None
      | Some (stmts, tid') =>
          Some (stmts, d, tid', elemwise_leaf_shape_specs d)
      end
  end.

(** ** 2b. Leaf 1 Policy Soundness and Bit-Exact Semantic Soundness *)

Local Lemma tile_stmts_policy_okb_app : forall pol s1 s2,
  tile_stmts_policy_okb pol (s1 ++ s2) =
  tile_stmts_policy_okb pol s1 && tile_stmts_policy_okb pol s2.
Proof.
  intros [] s1 s2; cbn; [apply forallb_app | reflexivity].
Qed.

Local Lemma emit_dag_input_load_exact_ok : forall r_off len_r c_off len_c b fmt lk tid stmts tref tids tid',
  emit_dag_input_load r_off len_r c_off len_c b fmt lk tid = Some (stmts, tref, tids, tid') ->
  tile_stmts_policy_okb TilePolicyExact stmts = true.
Proof.
  intros r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' H.
  unfold emit_dag_input_load in H.
  destruct (floating_format_to_tile_dtype fmt) as [dt|]; [|discriminate].
  destruct lk;
    repeat match goal with
    | H : (if ?c then _ else _) = Some _ |- _ => destruct c
    end;
    injection H as <- _ _ _; reflexivity.
Qed.

Local Lemma emit_dag_input_loads_exact_ok : forall r_off len_r c_off len_c loads tid stmts env tids tid',
  emit_dag_input_loads r_off len_r c_off len_c loads tid = Some (stmts, env, tids, tid') ->
  tile_stmts_policy_okb TilePolicyExact stmts = true.
Proof.
  intros r_off len_r c_off len_c loads; induction loads as [|[[b fmt] lk] rest IH];
    intros tid stmts env tids tid' H; cbn in H.
  - injection H as <- _ _ _; reflexivity.
  - destruct (emit_dag_input_load _ _ _ _ _ _ _ _) as [[[[s1 tr1] t1] tid1]|] eqn:E1; [|discriminate].
    destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[s2 e2] t2] tid2]|] eqn:E2; [|discriminate].
    injection H as <- _ _ _.
    rewrite tile_stmts_policy_okb_app, (emit_dag_input_load_exact_ok _ _ _ _ _ _ _ _ _ _ _ _ E1),
      (IH _ _ _ _ _ E2); reflexivity.
Qed.

Local Lemma compile_dag_expr_exact_ok : forall is_2d iv_r iv_c cols_z len_r len_c load_env e tid stmts out tids tid',
  compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env e tid =
    Some (stmts, out, tids, tid') ->
  tile_stmts_policy_okb TilePolicyExact stmts = true.
Proof.
  intros is_2d iv_r iv_c cols_z len_r len_c load_env e.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros tid stmts out tids tid' H; cbn [compile_dag_expr] in H; try discriminate.
  - destruct fmt; try discriminate.
    destruct (fp32_raw_to_exact_tile_scalar raw) as [sc|] eqn:Esc; [|discriminate].
    injection H as <- _ _ _.
    destruct (fp32_raw_to_exact_tile_scalar_sound raw sc Esc) as [_ [Hok _]].
    cbn; rewrite Hok; reflexivity.
  - destruct (classify_load_index is_2d iv_r iv_c cols_z idx); [|discriminate].
    destruct (lookup_load_tile load_env buf fmt _); [|discriminate].
    injection H as <- _ _ _; reflexivity.
  - destruct (floating_format_eqb src Binary32 && floating_format_eqb dst Binary32 && negb sat); [|discriminate].
    destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env x tid)
      as [[[[sx rx] tx] tid1]|] eqn:Ex; [|discriminate].
    injection H as <- _ _ _.
    rewrite tile_stmts_policy_okb_app, (IHx _ _ _ _ _ Ex); reflexivity.
  - destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env x tid)
      as [[[[sx rx] tx] tid1]|] eqn:Ex; [|discriminate].
    destruct op; try discriminate;
      injection H as <- _ _ _;
      rewrite tile_stmts_policy_okb_app, (IHx _ _ _ _ _ Ex); reflexivity.
  - destruct op; try discriminate;
      destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env a tid)
        as [[[[sa ra] ta] tid1]|] eqn:Ea; try discriminate;
      destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env b tid1)
        as [[[[sb rb] tb] tid2]|] eqn:Eb; try discriminate;
      injection H as <- _ _ _;
      rewrite !tile_stmts_policy_okb_app, (IHa _ _ _ _ _ Ea), (IHb _ _ _ _ _ Eb); reflexivity.
Qed.

Local Lemma emit_elemwise_chunk_policy_ok : forall pol d r_off len_r c_off len_c tid stmts tid',
  emit_elemwise_chunk pol d r_off len_r c_off len_c tid = Some (stmts, tid') ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros [] d r_off len_r c_off len_c tid stmts tid' H; [|reflexivity].
  unfold emit_elemwise_chunk in H.
  destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[s1 e1] t1] tid1]|] eqn:E1; [|discriminate].
  destruct (compile_dag_expr _ _ _ _ _ _ _ _ _ _) as [[[[s2 r2] t2] tid2]|] eqn:E2; [|discriminate].
  injection H as <- _.
  rewrite !tile_stmts_policy_okb_app, (emit_dag_input_loads_exact_ok _ _ _ _ _ _ _ _ _ _ E1),
    (compile_dag_expr_exact_ok _ _ _ _ _ _ _ _ _ _ _ _ _ E2).
  cbn [tile_stmts_policy_okb forallb tile_stmt_exact_okb andb].
  induction (t2 ++ t1) as [|h tl IH]; cbn; [reflexivity|exact IH].
Qed.

Local Lemma emit_elemwise_col_chunks_policy_ok : forall pol d r_off len_r cs tid stmts tid',
  emit_elemwise_col_chunks pol d r_off len_r cs tid = Some (stmts, tid') ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros pol d r_off len_r cs; induction cs as [|[c_off len_c] rest IH];
    intros tid stmts tid' H; cbn in H.
  - injection H as <- _; destruct pol; reflexivity.
  - destruct (emit_elemwise_chunk pol d r_off len_r c_off len_c tid) as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_col_chunks pol d r_off len_r rest tid1) as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection H as <- _.
    rewrite tile_stmts_policy_okb_app, (emit_elemwise_chunk_policy_ok _ _ _ _ _ _ _ _ _ E1),
      (IH _ _ _ E2); reflexivity.
Qed.

Local Lemma emit_elemwise_row_chunks_policy_ok : forall pol d rs cs tid stmts tid',
  emit_elemwise_row_chunks pol d rs cs tid = Some (stmts, tid') ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros pol d rs; induction rs as [|[r_off len_r] rest IH];
    intros cs tid stmts tid' H; cbn in H.
  - injection H as <- _; destruct pol; reflexivity.
  - destruct (emit_elemwise_col_chunks pol d r_off len_r cs tid) as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_row_chunks pol d rest cs tid1) as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection H as <- _.
    rewrite tile_stmts_policy_okb_app, (emit_elemwise_col_chunks_policy_ok _ _ _ _ _ _ _ _ E1),
      (IH _ _ _ _ E2); reflexivity.
Qed.

Theorem lower_elemwise_leaf_policy_ok : forall caps pol senv tid lo hi step iv body stmts d tid' specs,
  lower_elemwise_leaf caps pol senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros caps pol senv tid lo hi step iv body stmts d tid' specs H.
  unfold lower_elemwise_leaf in H.
  destruct (recognize_elemwise_leaf pol senv lo hi step iv body) as [d0|]; [|discriminate].
  destruct (emit_elemwise_row_chunks pol d0 _ _ tid) as [[ss t']|] eqn:Er; [|discriminate].
  injection H as <- <- <- <-.
  eapply emit_elemwise_row_chunks_policy_ok; exact Er.
Qed.

(** ** 2c. Bit-Exact Soundness of Leaf 1 ([lower_elemwise_leaf_exact_sound]) *)

Definition hbm_decls_match_specs (decls : list tile_hbm_decl)
    (specs : list tile_hbm_shape_spec) : Prop :=
  forall sp, In sp specs ->
    exists d, In d decls /\
      thd_buf_id d = thss_buf_pos sp /\
      thd_name d = tile_hbm_name (thss_buf_pos sp) /\
      hbm_decl_shape d = (thss_rows sp, thss_cols sp).

Lemma hbm_decls_match_specs_app : forall decls s1 s2,
  hbm_decls_match_specs decls (s1 ++ s2) <->
  hbm_decls_match_specs decls s1 /\ hbm_decls_match_specs decls s2.
Proof.
  intros decls s1 s2; unfold hbm_decls_match_specs; split.
  - intro H; split; intros sp Hin; apply H; apply in_app_iff; [left|right]; exact Hin.
  - intros [H1 H2] sp Hin; apply in_app_iff in Hin as [Hin|Hin]; [apply H1|apply H2]; exact Hin.
Qed.

Local Definition load_kind_hbm_val (hbm : string -> tile_grid)
    (r_off c_off i j : nat) (b : nat) (lk : dag_load_kind) : Z :=
  match lk with
  | DlkFull => hbm (tile_hbm_name b) (r_off + i)%nat (c_off + j)%nat
  | DlkRowBcast => hbm (tile_hbm_name b) (r_off + i)%nat 0%nat
  | DlkColBcast => hbm (tile_hbm_name b) 0%nat (c_off + j)%nat
  | DlkScalar => hbm (tile_hbm_name b) 0%nat 0%nat
  end.

Local Lemma eval_hbm_load_nopad_exact : forall hw tst dst_tid r0 c0 p_len f_len bid hbm_nm tst',
  (0 < p_len)%nat -> (0 < f_len)%nat ->
  eval_tile_stmt hw tst
    (TsHbmLoad (tile_var_ref dst_tid (tile_var_name dst_tid))
       (mk_tile_ref (TbrHbm bid hbm_nm)
          [TisRange (TixConst (Z.of_nat r0)) (TixConst (Z.of_nat (r0 + p_len)));
           TisRange (TixConst (Z.of_nat c0)) (TixConst (Z.of_nat (c0 + f_len)))])
       p_len f_len false) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i j, (i < p_len)%nat -> (j < f_len)%nat ->
     tes_sbuf tst' (tile_var_name dst_tid) i j = tes_hbm tst hbm_nm (r0 + i)%nat (c0 + j)%nat).
Proof.
  intros hw tst dst_tid r0 c0 p_len f_len bid hbm_nm tst' Hp Hf Hst.
  inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read tst _ = Some _, Hwr : eval_ref_write tst _ _ _ = Some tst' |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all eval_slice_axis eval_tix] in Hrd;
      assert (Hrl : (0 <=? Z.of_nat r0) && (Z.of_nat r0 <=? Z.of_nat (r0 + p_len)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      assert (Hcl : (0 <=? Z.of_nat c0) && (Z.of_nat c0 <=? Z.of_nat (c0 + f_len)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      rewrite Hrl, Hcl in Hrd; cbn [slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd;
      rewrite !Nat2Z.id in Hrd;
      replace (Z.to_nat (Z.of_nat (r0 + p_len) - Z.of_nat r0)) with p_len in Hrd by lia;
      replace (Z.to_nat (Z.of_nat (c0 + f_len) - Z.of_nat c0)) with f_len in Hrd by lia;
      injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      injection Hwr as <-
  end.
  split; [reflexivity|split].
  - intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
    destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [Heq|_];
      [exfalso; apply Hne; apply tile_var_name_inj; exact Heq | reflexivity].
  - intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
    destruct f_len as [|fl]; [lia|].
    rewrite (proj2 (Nat.ltb_lt i p_len) Hi), (proj2 (Nat.ltb_lt j (S fl)) Hj), !Nat.sub_0_r; cbn [andb].
    rewrite (proj2 (Nat.ltb_lt i p_len) Hi), (proj2 (Nat.ltb_lt j (S fl)) Hj); reflexivity.
Qed.

Local Lemma eval_tile_frees_noop : forall hw tids tst tst',
  eval_tile_stmts hw tst (map TsFreeTile tids) tst' ->
  tst' = tst.
Proof.
  intros hw tids; induction tids as [|t rest IH]; intros tst tst' H; cbn in H;
    inversion H; subst; [reflexivity|].
  match goal with H1 : eval_tile_stmt _ _ (TsFreeTile _) _ |- _ => inversion H1; subst end.
  apply IH; assumption.
Qed.

Local Lemma eval_tile_stmts_cons_inv : forall hw st s rest st',
  eval_tile_stmts hw st (s :: rest) st' ->
  exists sm, eval_tile_stmt hw st s sm /\ eval_tile_stmts hw sm rest st'.
Proof. intros hw st s rest st' H; inversion H; eauto. Qed.

Local Lemma eval_tile_stmts_nil_inv : forall hw st st',
  eval_tile_stmts hw st [] st' -> st' = st.
Proof. intros hw st st' H; inversion H; reflexivity. Qed.

Local Lemma eval_alloc_false_inv : forall hw st tid nm p f dt st',
  eval_tile_stmt hw st (TsAllocTile tid nm p f dt false) st' -> st' = st.
Proof. intros hw st tid nm p f dt st' H; inversion H; reflexivity. Qed.

Local Lemma eval_alloc_true_inv : forall hw st tid nm p f dt st',
  eval_tile_stmt hw st (TsAllocTile tid nm p f dt true) st' -> st' = sbuf_set st nm tile_grid_zero.
Proof. intros hw st tid nm p f dt st' H; inversion H; reflexivity. Qed.

Local Lemma eval_free_inv : forall hw st tid st',
  eval_tile_stmt hw st (TsFreeTile tid) st' -> st' = st.
Proof. intros hw st tid st' H; inversion H; reflexivity. Qed.

Local Ltac step_noop H :=
  let sm := fresh "sn" in let hs := fresh "Hn" in
  apply eval_tile_stmts_cons_inv in H as [sm [hs H]];
  first [ apply eval_alloc_false_inv in hs; subst sm
        | apply eval_alloc_true_inv in hs; subst sm
        | apply eval_free_inv in hs; subst sm ].

Local Ltac step_stmt H sname hname :=
  apply eval_tile_stmts_cons_inv in H as [sname [hname H]].

Local Ltac step_nil H :=
  apply eval_tile_stmts_nil_inv in H; subst.

Local Lemma emit_dag_input_load_exact_eval :
  forall r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    emit_dag_input_load r_off len_r c_off len_c b fmt lk tid = Some (stmts, tref, tids, tid') ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    (tid < tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    (forall t, (t < tid)%nat -> tes_sbuf tst1 (tile_var_name t) = tes_sbuf tst0 (tile_var_name t)) /\
    exists t_out,
      tref = tile_var_ref t_out (tile_var_name t_out) /\
      (tid <= t_out < tid')%nat /\
      forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
        tes_sbuf tst1 (tile_var_name t_out) i j = load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk.
Proof.
  intros r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' tst0 tst1 Hr Hc Hemit Hev.
  unfold emit_dag_input_load in Hemit.
  destruct (floating_format_to_tile_dtype fmt) as [dt|]; [|discriminate].
  destruct lk.
  - (* DlkFull *)
    injection Hemit as <- <- <- <-.
    step_noop Hev; step_stmt Hev s2 H2; step_nil Hev.
    destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hr Hc H2) as [Hh [Hfr Hval]].
    split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
    exists tid; split; [reflexivity|split; [lia|exact Hval]].
  - (* DlkRowBcast *)
    destruct (Nat.eqb len_c 1%nat) eqn:Ec1.
    + apply Nat.eqb_eq in Ec1; subst len_c.
      injection Hemit as <- <- <- <-.
      inversion Hev as [|? ? ? s1 ? H1 Hr1]; subst; inversion H1; subst.
      inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst; inversion Hr2; subst.
      destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r 1%nat _ _ _ Hr ltac:(lia) H2) as [Hh [Hfr Hval]].
      split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
      exists tid; split; [reflexivity|split; [lia|]].
      intros i j Hi Hj; replace j with 0%nat by lia.
      replace (0 + 0)%nat with 0%nat in Hval by lia; apply Hval; lia.
    + injection Hemit as <- <- <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
      step_noop Hev; step_stmt Hev s6 H6; step_noop Hev; step_stmt Hev s8 H8; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r 1%nat _ _ _ Hr ltac:(lia) H2) as [Hh2 [Hfr2 Hval2]].
      inversion H4; subst.
      match goal with Hx : eval_ref_read _ _ = Some _ |- _ =>
        unfold eval_ref_read in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hx; injection Hx as <-; clear Hx end.
      match goal with Hx : thw_transpose _ _ _ _ _ _ = Some _ |- _ =>
        cbn [thw_transpose tile_hw_exact_ieee] in Hx; injection Hx as <-; clear Hx end.
      match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <-; clear Hx end.
      inversion H6; subst.
      match goal with Hx : eval_ref_read _ _ = Some _ |- _ =>
        unfold eval_ref_read in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hx; injection Hx as <-; clear Hx end.
      match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <-; clear Hx end.
      inversion H8; subst.
      match goal with Hx : eval_ref_read _ _ = Some _ |- _ =>
        unfold eval_ref_read in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hx; injection Hx as <-; clear Hx end.
      match goal with Hx : thw_transpose _ _ _ _ _ _ = Some _ |- _ =>
        cbn [thw_transpose tile_hw_exact_ieee] in Hx; injection Hx as <-; clear Hx end.
      match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <-; clear Hx end.
      split; [lia|split; [cbn [tes_hbm sbuf_set]; exact Hh2|split]].
      * intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name (S (S (S tid))))) as [E|];
          [apply tile_var_name_inj in E; lia|].
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name (S (S tid)))) as [E|];
          [apply tile_var_name_inj in E; lia|].
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name (S tid))) as [E|];
          [apply tile_var_name_inj in E; lia|].
        apply Hfr2; lia.
      * exists (S (S (S tid))); split; [reflexivity|split; [lia|]].
        intros i j Hi Hj; cbn [tes_sbuf sbuf_set thw_bcast_row tile_hw_exact_ieee]; unfold grid_map_set; rewrite !String.eqb_refl.
        unfold tile_bcast_row_exact; rewrite !Nat.sub_0_r.
        rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj); cbn [Nat.ltb andb].
        replace (0 + 0)%nat with 0%nat in Hval2 by lia.
        apply Hval2; lia.
  - (* DlkColBcast *)
    destruct (Nat.eqb len_r 1%nat) eqn:Er1.
    + apply Nat.eqb_eq in Er1; subst len_r.
      injection Hemit as <- <- <- <-.
      inversion Hev as [|? ? ? s1 ? H1 Hr1]; subst; inversion H1; subst.
      inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst; inversion Hr2; subst.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat c_off 1%nat len_c _ _ _ ltac:(lia) Hc H2) as [Hh [Hfr Hval]].
      split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
      exists tid; split; [reflexivity|split; [lia|]].
      intros i j Hi Hj; replace i with 0%nat by lia; apply Hval; lia.
    + injection Hemit as <- <- <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat c_off 1%nat len_c _ _ _ ltac:(lia) Hc H2) as [Hh2 [Hfr2 Hval2]].
      inversion H4; subst.
      match goal with Hx : eval_ref_read _ _ = Some _ |- _ =>
        unfold eval_ref_read in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hx; injection Hx as <-; clear Hx end.
      match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <-; clear Hx end.
      split; [lia|split; [cbn [tes_hbm sbuf_set]; exact Hh2|split]].
      * intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name (S tid))) as [E|];
          [apply tile_var_name_inj in E; lia|apply Hfr2; lia].
      * exists (S tid); split; [reflexivity|split; [lia|]].
        intros i j Hi Hj; cbn [tes_sbuf sbuf_set thw_bcast_row tile_hw_exact_ieee]; unfold grid_map_set; rewrite String.eqb_refl.
        unfold tile_bcast_row_exact; rewrite !Nat.sub_0_r.
        rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj); cbn [andb].
        apply Hval2; lia.
  - (* DlkScalar *)
    destruct (Nat.eqb len_r 1%nat && Nat.eqb len_c 1%nat) eqn:Erc1.
    + apply Bool.andb_true_iff in Erc1 as [Er1 Ec1]; apply Nat.eqb_eq in Er1, Ec1; subst len_r len_c.
      injection Hemit as <- <- <- <-.
      inversion Hev as [|? ? ? s1 ? H1 Hr1]; subst; inversion H1; subst.
      inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst; inversion Hr2; subst.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat 0%nat 1%nat 1%nat _ _ _ ltac:(lia) ltac:(lia) H2) as [Hh [Hfr Hval]].
      split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
      exists tid; split; [reflexivity|split; [lia|]].
      intros i j Hi Hj; replace i with 0%nat by lia; replace j with 0%nat by lia; apply Hval; lia.
    + injection Hemit as <- <- <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat 0%nat 1%nat 1%nat _ _ _ ltac:(lia) ltac:(lia) H2) as [Hh2 [Hfr2 Hval2]].
      inversion H4; subst.
      match goal with Hx : eval_tile_scalar _ _ _ = Some _ |- _ =>
        unfold eval_tile_scalar, eval_ref_read in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hx; injection Hx as <- end.
      match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <- end.
      split; [lia|split; [cbn [tes_hbm sbuf_set]; exact Hh2|split]].
      * intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name (S tid))) as [E|];
          [apply tile_var_name_inj in E; lia|apply Hfr2; lia].
      * exists (S tid); split; [reflexivity|split; [lia|]].
        intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj); cbn [andb].
        apply Hval2; lia.
Qed.

Local Lemma emit_dag_input_loads_exact_eval :
  forall r_off len_r c_off len_c loads tid stmts env tids tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    emit_dag_input_loads r_off len_r c_off len_c loads tid = Some (stmts, env, tids, tid') ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    (tid <= tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    (forall t, (t < tid)%nat -> tes_sbuf tst1 (tile_var_name t) = tes_sbuf tst0 (tile_var_name t)) /\
    forall b fmt lk tref,
      lookup_load_tile env b fmt lk = Some tref ->
      exists t_out,
        tref = tile_var_ref t_out (tile_var_name t_out) /\
        (tid <= t_out < tid')%nat /\
        forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
          tes_sbuf tst1 (tile_var_name t_out) i j = load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk.
Proof.
  intros r_off len_r c_off len_c loads; induction loads as [|[[b0 fmt0] lk0] rest IH];
    intros tid stmts env tids tid' tst0 tst1 Hr Hc Hemit Hev; cbn in Hemit.
  - injection Hemit as <- <- <- <-; inversion Hev; subst.
    split; [lia|split; [reflexivity|split; [intros; reflexivity|intros ? ? ? ? Hlu; discriminate]]].
  - destruct (emit_dag_input_load r_off len_r c_off len_c b0 fmt0 lk0 tid)
      as [[[[s1 tr1] t1] tid1]|] eqn:E1; [|discriminate].
    destruct (emit_dag_input_loads r_off len_r c_off len_c rest tid1)
      as [[[[s2 e2] t2] tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <- <- <-.
    apply eval_tile_stmts_app in Hev as [tst_mid [Hev1 Hev2]].
    destruct (emit_dag_input_load_exact_eval _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc E1 Hev1)
      as [Hlt1 [Hh1 [Hfr1 [tout1 [Htr1 [Hrg1 Hval1]]]]]].
    destruct (IH _ _ _ _ _ _ _ Hr Hc E2 Hev2) as [Hle2 [Hh2 [Hfr2 Hlu2]]].
    repeat split; [lia|congruence|intros t Ht; rewrite Hfr2 by lia; apply Hfr1; lia|].
    intros b fmt lk tref Hlu; cbn [lookup_load_tile] in Hlu.
    destruct (Nat.eqb b0 b && floating_format_eqb fmt0 fmt && dag_load_kind_eqb lk0 lk) eqn:Ekey.
    + repeat rewrite Bool.andb_true_iff in Ekey; destruct Ekey as [[Eb Ef] Ek].
      apply Nat.eqb_eq in Eb; apply floating_format_eqb_spec in Ef; apply dag_load_kind_eqb_spec in Ek;
        subst b0 fmt0 lk0; injection Hlu as <-.
      exists tout1; split; [exact Htr1|split; [lia|]].
      intros i j Hi Hj; rewrite Hfr2 by lia; apply Hval1; assumption.
    + destruct (Hlu2 b fmt lk tref Hlu) as [tout2 [Htr2 [Hrg2 Hval2]]].
      exists tout2; split; [exact Htr2|split; [lia|]].
      intros i j Hi Hj; rewrite (Hval2 i j Hi Hj), Hh1; reflexivity.
Qed.

Local Lemma compile_dag_expr_exact_eval :
  forall is_2d iv_r iv_c cols_z r_off len_r c_off len_c load_env hbm0 e tid stmts out tids tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    (forall b fmt lk tref,
       lookup_load_tile load_env b fmt lk = Some tref ->
       exists t_in,
         tref = tile_var_ref t_in (tile_var_name t_in) /\
         (t_in < tid)%nat /\
         forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
           tes_sbuf tst0 (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b lk) ->
    compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env e tid =
      Some (stmts, out, tids, tid') ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    (tid <= tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    (forall t, (t < tid)%nat -> tes_sbuf tst1 (tile_var_name t) = tes_sbuf tst0 (tile_var_name t)) /\
    exists t_out,
      out = tile_var_ref t_out (tile_var_name t_out) /\
      (t_out < tid')%nat /\
      forall i j v, (i < len_r)%nat -> (j < len_c)%nat ->
        eval_scalar_expr_hw tile_hw_exact_ieee
          (fun _ => None) (fun _ => None)
          (fun b idx =>
             match classify_load_index is_2d iv_r iv_c cols_z idx with
             | Some lk => Some (load_kind_hbm_val hbm0 r_off c_off i j b lk)
             | None => None
             end) e = Some v ->
        tes_sbuf tst1 (tile_var_name t_out) i j = v.
Proof.
  intros is_2d iv_r iv_c cols_z r_off len_r c_off len_c load_env hbm0 e.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros tid stmts out tids tid' tst0 tst1 Hr Hc Hloads Hcomp Hev;
    cbn [compile_dag_expr] in Hcomp; try discriminate.
  - (* SEConstF *)
    destruct fmt; try discriminate.
    destruct (fp32_raw_to_exact_tile_scalar raw) as [sc|] eqn:Esc; [|discriminate].
    injection Hcomp as <- <- <- <-.
    destruct (fp32_raw_to_exact_tile_scalar_sound raw sc Esc) as [Hv [_ Hsc]].
    step_noop Hev; step_stmt Hev s2 H2; step_nil Hev.
    inversion H2; subst.
    match goal with Hx : eval_tile_scalar _ _ sc = Some _ |- _ => rewrite Hsc in Hx; injection Hx as <- end.
    match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <- end.
    split; [lia|split; [reflexivity|split]].
    + intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
      destruct (String.eqb_spec (tile_var_name t) (tile_var_name tid)) as [E|];
        [apply tile_var_name_inj in E; lia|reflexivity].
    + exists tid; split; [reflexivity|split; [lia|]].
      intros i j v Hi Hj Heval; cbn [eval_scalar_expr_hw] in Heval; rewrite Hv in Heval; injection Heval as <-.
      cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
      cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj); reflexivity.
  - (* SELoad *)
    destruct (classify_load_index is_2d iv_r iv_c cols_z idx) as [lk|] eqn:Elk; [|discriminate].
    destruct (lookup_load_tile load_env buf fmt lk) as [tref|] eqn:Etr; [|discriminate].
    injection Hcomp as <- <- <- <-; inversion Hev; subst.
    destruct (Hloads buf fmt lk tref Etr) as [tin [Htr [Hlt Hval]]].
    split; [lia|split; [reflexivity|split; [intros; reflexivity|]]].
    exists tin; split; [exact Htr|split; [exact Hlt|]].
    intros i j v Hi Hj Heval; cbn in Heval; destruct fmt; try discriminate.
    rewrite Elk in Heval; injection Heval as <-; apply Hval; assumption.
  - (* SEConvert *)
    destruct (floating_format_eqb src Binary32 && floating_format_eqb dst Binary32 && negb sat) eqn:Ef; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ef; destruct Ef as [[Hs Hd] Hns].
    apply floating_format_eqb_spec in Hs, Hd; destruct sat; [discriminate|]; subst src dst.
    destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env x tid)
      as [[[[sx rx] tx] tid1]|] eqn:Ex; [|discriminate].
    injection Hcomp as <- <- <- <-.
    apply eval_tile_stmts_app in Hev as [smid [Hevx Hev_end]].
    destruct (IHx tid sx rx tx tid1 tst0 smid Hr Hc Hloads Ex Hevx)
      as [Hle1 [Hh1 [Hfr1 [tx_id [Hrx [Hlt_x Hval_x]]]]]].
    step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end.
    inversion H2; subst.
    match goal with
    | Hrd : eval_ref_read _ _ = Some _, Hpw : grid_pointwise_ok _ _ _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
        unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-
    end.
    split; [lia|split; [cbn [tes_hbm sbuf_set]; exact Hh1|split]].
    + intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
      destruct (String.eqb_spec (tile_var_name t) (tile_var_name tid1)) as [E|];
        [apply tile_var_name_inj in E; lia|apply Hfr1; lia].
    + exists tid1; split; [reflexivity|split; [lia|]].
      intros i j v Hi Hj Heval; cbn [eval_scalar_expr_hw] in Heval.
      destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ x) as [vx|] eqn:Evx; [|discriminate].
      cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
      cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj), !Nat.sub_0_r; cbn [andb].
      match goal with Hpw : grid_pointwise_ok _ _ _ |- _ =>
        cbn [grid_pointwise_ok] in Hpw;
        specialize (Hpw i j Hi Hj); rewrite (Hval_x i j vx Hi Hj Evx) in Hpw;
        rewrite Heval in Hpw; injection Hpw; auto
      end.
  - (* SEUnary *)
    destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env x tid)
      as [[[[sx rx] tx] tid1]|] eqn:Ex; [|discriminate].
    destruct op; try discriminate;
     (injection Hcomp as <- <- <- <-;
      apply eval_tile_stmts_app in Hev as [smid [Hevx Hev_end]];
      destruct (IHx tid sx rx tx tid1 tst0 smid Hr Hc Hloads Ex Hevx)
        as [Hle1 [Hh1 [Hfr1 [tx_id [Hrx [Hlt_x Hval_x]]]]]];
      step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end;
      inversion H2; subst;
      (match goal with
       | Hrd : eval_ref_read _ _ = Some _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
           unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
           unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-
       end);
      split; [lia|split; [cbn [tes_hbm sbuf_set]; exact Hh1|split]];
      [ intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name tid1)) as [E|];
          [apply tile_var_name_inj in E; lia|apply Hfr1; lia]
      | exists tid1; split; [reflexivity|split; [lia|]];
        intros i j v Hi Hj Heval; cbn [eval_scalar_expr_hw] in Heval;
        destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ x) as [vx|] eqn:Evx; [|discriminate];
        cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj), !Nat.sub_0_r; cbn [andb];
        match goal with Hpw : grid_pointwise_ok _ _ _ |- _ =>
          cbn [grid_pointwise_ok] in Hpw;
          specialize (Hpw i j Hi Hj); rewrite (Hval_x i j vx Hi Hj Evx) in Hpw;
          rewrite Heval in Hpw; injection Hpw; auto
        end ]).
  - (* SEBinary *)
    destruct op; try discriminate;
     (destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env a tid)
        as [[[[sa ra] ta] tid1]|] eqn:Ea; try discriminate;
      destruct (compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c load_env b tid1)
        as [[[[sb rb] tb] tid2]|] eqn:Eb; try discriminate;
      injection Hcomp as <- <- <- <-;
      apply eval_tile_stmts_app in Hev as [smid1 [Heva Hev_rest]];
      apply eval_tile_stmts_app in Hev_rest as [smid2 [Hevb Hev_end]];
      destruct (IHa tid sa ra ta tid1 tst0 smid1 Hr Hc Hloads Ea Heva)
        as [Hle1 [Hh1 [Hfr1 [ta_id [Hra [Hlt_a Hval_a]]]]]];
      assert (Hloads1 : forall b0 fmt0 lk0 tref,
        lookup_load_tile load_env b0 fmt0 lk0 = Some tref ->
        exists t_in,
          tref = tile_var_ref t_in (tile_var_name t_in) /\
          (t_in < tid1)%nat /\
          forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
            tes_sbuf smid1 (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b0 lk0)
        by (intros b0 fmt0 lk0 tref Hlu;
            destruct (Hloads b0 fmt0 lk0 tref Hlu) as [tin [Htr [Hlt Hval]]];
            exists tin; repeat split; [exact Htr|lia|intros i j Hi Hj; rewrite Hfr1 by lia; apply Hval; assumption]);
      destruct (IHb tid1 sb rb tb tid2 smid1 smid2 Hr Hc Hloads1 Eb Hevb)
        as [Hle2 [Hh2 [Hfr2 [tb_id [Hrb [Hlt_b Hval_b]]]]]];
      subst ra rb;
      step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end;
      inversion H2; subst;
      (match goal with
       | Hrd1 : eval_ref_read ?st (tile_var_ref ta_id _) = Some ?ga,
         Hrd2 : eval_ref_read ?st (tile_var_ref tb_id _) = Some ?gb,
         Hwr : eval_ref_write ?st _ _ _ = Some _ |- _ =>
           unfold eval_ref_read in Hrd1, Hrd2; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd1, Hrd2;
           injection Hrd1 as Hga_eq; injection Hrd2 as Hgb_eq;
           unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-
       end);
      split; [lia|split; [cbn [tes_hbm sbuf_set]; congruence|split]];
      [ intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name tid2)) as [E|];
          [apply tile_var_name_inj in E; lia|rewrite Hfr2 by lia; apply Hfr1; lia]
      | exists tid2; split; [reflexivity|split; [lia|]];
        intros i j v Hi Hj Heval; cbn [eval_scalar_expr_hw] in Heval;
        destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ a) as [va|] eqn:Eva; [|discriminate];
        destruct (eval_scalar_expr_hw tile_hw_exact_ieee _ _ _ b) as [vb|] eqn:Evb; [|discriminate];
        cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj), !Nat.sub_0_r; cbn [andb];
        match goal with Hpw : grid_pointwise_ok _ _ _ |- _ =>
          cbn [grid_pointwise_ok] in Hpw;
          specialize (Hpw i j Hi Hj);
          match goal with
          | Hga_eq : _ = ?ga, Hgb_eq : _ = ?gb |- _ =>
              assert (Hva2 : ga i j = va) by (rewrite <- Hga_eq; rewrite (Hfr2 ta_id Hlt_a); apply Hval_a; assumption);
              assert (Hvb2 : gb i j = vb) by (rewrite <- Hgb_eq; apply Hval_b; assumption);
              rewrite Hva2, Hvb2 in Hpw
          end;
          rewrite Heval in Hpw; injection Hpw; auto
        end ]).
Qed.

(** Helper: check [elemwise_leaf_desc] evaluated against a fixed initial HBM [hbm0]. *)
Local Definition elemwise_cell_hw_eval (d : elemwise_leaf_desc) (hbm0 : string -> tile_grid)
    (r c : nat) : option Z :=
  eval_scalar_expr_hw tile_hw_exact_ieee
    (fun _ => None) (fun _ => None)
    (fun b idx =>
       match classify_load_index (eld_is_2d d) (eld_iv_r d) (eld_iv_c d)
               (Z.of_nat (eld_cols d)) idx with
       | Some lk => Some (load_kind_hbm_val hbm0 r c 0%nat 0%nat b lk)
       | None => None
       end)
    (eld_expr_norm d).

Local Lemma load_kind_hbm_val_shift : forall hbm r_off c_off i j b lk,
  load_kind_hbm_val hbm r_off c_off i j b lk =
  load_kind_hbm_val hbm (r_off + i)%nat (c_off + j)%nat 0%nat 0%nat b lk.
Proof.
  intros hbm r_off c_off i j b []; unfold load_kind_hbm_val; try rewrite !Nat.add_0_r; reflexivity.
Qed.

Local Lemma eval_scalar_expr_hw_ext : forall hw rp1 rp2 rc1 rc2 rl1 rl2 e,
  (forall p, rp1 p = rp2 p) ->
  (forall c, rc1 c = rc2 c) ->
  (forall b idx, rl1 b idx = rl2 b idx) ->
  eval_scalar_expr_hw hw rp1 rc1 rl1 e = eval_scalar_expr_hw hw rp2 rc2 rl2 e.
Proof.
  intros hw rp1 rp2 rc1 rc2 rl1 rl2 e Hp Hc Hl.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    cbn; try reflexivity; try apply Hc; try (destruct fmt; auto).
  - destruct src, dst, sat; try reflexivity; rewrite IHx; reflexivity.
  - destruct op; try reflexivity; rewrite IHx; reflexivity.
  - destruct op; try reflexivity; rewrite IHa, IHb; reflexivity.
Qed.

Local Lemma eval_elemwise_chunk_exact :
  forall d hbm0 r_off len_r c_off len_c tid stmts tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    (forall b fmt lk,
       In (b, fmt, lk) (eld_loads d) ->
       forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
         load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk =
         load_kind_hbm_val hbm0 r_off c_off i j b lk) ->
    emit_elemwise_chunk TilePolicyExact d r_off len_r c_off len_c tid = Some (stmts, tid') ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst1 nm = tes_hbm tst0 nm) /\
    (forall r c,
       ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (c < c_off)%nat \/ (c_off + len_c <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c) /\
    (forall r c v,
       (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
       elemwise_cell_hw_eval d hbm0 r c = Some v ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c = v).
Proof.
  intros d hbm0 r_off len_r c_off len_c tid stmts tid' tst0 tst1 Hr Hc Hagree Hemit Hev.
  unfold emit_elemwise_chunk in Hemit.
  destruct (emit_dag_input_loads r_off len_r c_off len_c (eld_loads d) tid)
    as [[[[s_ld lenv] tids_in] tid1]|] eqn:Eld; [|discriminate].
  destruct (compile_dag_expr TilePolicyExact (eld_is_2d d) (eld_iv_r d) (eld_iv_c d)
              (Z.of_nat (eld_cols d)) len_r len_c lenv (eld_expr_norm d) tid1)
    as [[[[s_ex out_ref] tids_ex] tid2]|] eqn:Eex; [|discriminate].
  injection Hemit as <- <-.
  apply eval_tile_stmts_app in Hev as [tst_ld [Hev_ld Hev_r1]].
  apply eval_tile_stmts_app in Hev_r1 as [tst_ex [Hev_ex Hev_r2]].
  inversion Hev_r2 as [|? ? ? tst_st ? Hst Hev_fr]; subst.
  apply eval_tile_frees_noop in Hev_fr; subst tst1.
  destruct (emit_dag_input_loads_exact_eval _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc Eld Hev_ld)
    as [Hle1 [Hh1 [Hfr1 Hlu1]]].
  assert (Hlu_in : forall b fmt lk tref,
    lookup_load_tile lenv b fmt lk = Some tref ->
    In (b, fmt, lk) (eld_loads d)).
  { clear -Eld. revert tid s_ld lenv tids_in tid1 Eld.
    induction (eld_loads d) as [|[[b0 f0] k0] rest IH]; intros tid s lenv ti tid1 H b fmt lk tref Hlu;
      cbn in H; [injection H as <- <- <- <-; discriminate|].
    destruct (emit_dag_input_load _ _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; [|discriminate].
    destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[? ?] ?] ?]|] eqn:E2; [|discriminate].
    injection H as <- <- <- <-; cbn in Hlu.
    destruct (Nat.eqb b0 b && floating_format_eqb f0 fmt && dag_load_kind_eqb k0 lk) eqn:Ek.
    - repeat rewrite Bool.andb_true_iff in Ek; destruct Ek as [[Eb Ef] Ek].
      apply Nat.eqb_eq in Eb; apply floating_format_eqb_spec in Ef; apply dag_load_kind_eqb_spec in Ek; subst; left; reflexivity.
    - right; eapply IH; [exact E2|exact Hlu]. }
  assert (Hloads_ok : forall b fmt lk tref,
    lookup_load_tile lenv b fmt lk = Some tref ->
    exists t_in,
      tref = tile_var_ref t_in (tile_var_name t_in) /\
      (t_in < tid1)%nat /\
      forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
        tes_sbuf tst_ld (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b lk).
  { intros b fmt lk tref Hlu.
    destruct (Hlu1 b fmt lk tref Hlu) as [tin [Htr [Hrg Hval]]].
    exists tin; repeat split; [exact Htr|lia|].
    intros i j Hi Hj; rewrite (Hval i j Hi Hj).
    apply (Hagree b fmt lk (Hlu_in _ _ _ _ Hlu) i j Hi Hj). }
  destruct (compile_dag_expr_exact_eval _ _ _ _ _ _ _ _ _ hbm0 _ _ _ _ _ _ _ _ Hr Hc Hloads_ok Eex Hev_ex)
    as [Hle2 [Hh2 [Hfr2 [tout [Hout [Hlt_out Hval_out]]]]]].
  subst out_ref; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all eval_slice_axis eval_tix] in Hwr;
      assert (Hr_le : (0 <=? Z.of_nat r_off) && (Z.of_nat r_off <=? Z.of_nat (r_off + len_r)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      assert (Hc_le : (0 <=? Z.of_nat c_off) && (Z.of_nat c_off <=? Z.of_nat (c_off + len_c)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      rewrite Hr_le, Hc_le in Hwr;
      cbn [slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      rewrite !Nat2Z.id in Hwr;
      replace (Z.to_nat (Z.of_nat (r_off + len_r) - Z.of_nat r_off)) with len_r in Hwr by lia;
      replace (Z.to_nat (Z.of_nat (c_off + len_c) - Z.of_nat c_off)) with len_c in Hwr by lia;
      injection Hwr as <-
  end.
  repeat split.
  - intros nm Hne; cbn [tes_hbm hbm_set]; unfold grid_map_set.
    destruct (String.eqb_spec nm (tile_hbm_name (eld_out_buf d))); [congruence|congruence].
  - intros r c Hout_rc; cbn [tes_hbm hbm_set]; unfold grid_map_set; rewrite String.eqb_refl.
    assert (Hf : (((r_off <=? r)%nat && (r <? r_off + len_r)%nat) &&
                  ((c_off <=? c)%nat && (c <? c_off + len_c)%nat)) = false).
    { destruct Hout_rc as [H1|[H2|[H3|H4]]];
        [rewrite (proj2 (Nat.leb_gt r_off r) H1); reflexivity
        |rewrite (proj2 (Nat.ltb_ge r (r_off + len_r)) H2), Bool.andb_false_r; reflexivity
        |rewrite (proj2 (Nat.leb_gt c_off c) H3), Bool.andb_false_r; reflexivity
        |rewrite (proj2 (Nat.ltb_ge c (c_off + len_c)) H4), !Bool.andb_false_r; reflexivity]. }
    rewrite Hf, Hh2, Hh1; reflexivity.
  - intros r c v Hrb Hcb Heval; cbn [tes_hbm hbm_set]; unfold grid_map_set; rewrite String.eqb_refl.
    assert (Ht : (((r_off <=? r)%nat && (r <? r_off + len_r)%nat) &&
                  ((c_off <=? c)%nat && (c <? c_off + len_c)%nat)) = true)
      by (repeat rewrite Bool.andb_true_iff; repeat split; [apply Nat.leb_le|apply Nat.ltb_lt|apply Nat.leb_le|apply Nat.ltb_lt]; lia).
    rewrite Ht.
    apply (Hval_out (r - r_off)%nat (c - c_off)%nat v ltac:(lia) ltac:(lia)).
    unfold elemwise_cell_hw_eval in Heval.
    rewrite <- Heval; apply eval_scalar_expr_hw_ext; [intro; reflexivity|intro; reflexivity|].
    intros b idx; destruct (classify_load_index _ _ _ _ idx) as [lk|]; [|reflexivity].
    f_equal; rewrite load_kind_hbm_val_shift.
    replace (r_off + (r - r_off))%nat with r by lia.
    replace (c_off + (c - c_off))%nat with c by lia; reflexivity.
Qed.

(** Ordered non-overlapping chunks predicate for [tile_peel_chunks]. *)
Local Fixpoint chunks_ordered_from (lo : nat) (cs : list (nat * nat)) : Prop :=
  match cs with
  | [] => True
  | (off, len) :: rest =>
      (0 < len)%nat /\ (lo <= off)%nat /\ chunks_ordered_from (off + len)%nat rest
  end.

Local Lemma chunks_ordered_from_mono : forall lo1 lo2 cs,
  (lo1 <= lo2)%nat -> chunks_ordered_from lo2 cs -> chunks_ordered_from lo1 cs.
Proof.
  intros lo1 lo2 [|[off len] rest] Hle H; cbn in *; [exact I|destruct H as [H1 [H2 H3]]; repeat split; [exact H1|lia|exact H3]].
Qed.

Local Lemma tile_peel_chunks_ordered_from : forall total tile,
  (0 < tile)%nat ->
  chunks_ordered_from 0%nat (tile_peel_chunks total tile).
Proof.
  intros total tile Htile.
  unfold tile_peel_chunks; destruct (Nat.eqb_spec tile 0%nat); [lia|].
  assert (Hseq : forall k start,
    chunks_ordered_from (start * tile)%nat (map (fun i => (i * tile, tile)%nat) (seq start k))).
  { induction k as [|k IH]; intro start; cbn; [exact I|].
    repeat split; [exact Htile|lia|].
    replace (start * tile + tile)%nat with (S start * tile)%nat by nia.
    apply IH. }
  destruct (Nat.eqb_spec (total mod tile) 0%nat).
  - specialize (Hseq (total / tile)%nat 0%nat); cbn in Hseq; exact Hseq.
  - assert (Happ : forall k start rem,
      (0 < rem)%nat ->
      chunks_ordered_from (start * tile)%nat
        (map (fun i => (i * tile, tile)%nat) (seq start k) ++ [((start + k) * tile, rem)%nat])).
    { induction k as [|k IH]; intros start rem Hrem; cbn.
      - rewrite Nat.add_0_r; repeat split; lia.
      - repeat split; [exact Htile|lia|].
        replace (start * tile + tile)%nat with (S start * tile)%nat by nia.
        replace (start + S k)%nat with (S start + k)%nat by lia.
        apply IH; exact Hrem. }
    specialize (Happ (total / tile)%nat 0%nat (total mod tile)%nat ltac:(lia)); cbn in Happ; exact Happ.
Qed.

Local Lemma eval_elemwise_col_chunks_exact :
  forall d hbm0 r_off len_r c_lo cs tid stmts tid' tst0 tst1,
    (0 < len_r)%nat ->
    chunks_ordered_from c_lo cs ->
    (forall b fmt lk, In (b, fmt, lk) (eld_loads d) ->
       b <> eld_out_buf d \/ lk = DlkFull) ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    (forall r c, (r_off <= r < r_off + len_r)%nat -> (c_lo <= c)%nat ->
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c) ->
    emit_elemwise_col_chunks TilePolicyExact d r_off len_r cs tid = Some (stmts, tid') ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (c < c_lo)%nat) ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c) /\
    (forall c_off len_c, In (c_off, len_c) cs ->
       forall r c v, (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
         elemwise_cell_hw_eval d hbm0 r c = Some v ->
         tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c = v).
Proof.
  intros d hbm0 r_off len_r c_lo cs; revert c_lo.
  induction cs as [|[c_off len_c] rest IH];
    intros c_lo tid stmts tid' tst0 tst1 Hr Hord Hsafe Hother Huntouch Hemit Hev; cbn in Hemit, Hord.
  - injection Hemit as <- <-; inversion Hev; subst.
    split; [exact Hother|split; [intros; reflexivity|intros ? ? Hin; inversion Hin]].
  - destruct Hord as [Hlc [Hle Hord_rest]].
    destruct (emit_elemwise_chunk TilePolicyExact d r_off len_r c_off len_c tid)
      as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_col_chunks TilePolicyExact d r_off len_r rest tid1)
      as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hagree1 : forall b fmt lk, In (b, fmt, lk) (eld_loads d) ->
      forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
        load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk =
        load_kind_hbm_val hbm0 r_off c_off i j b lk).
    { intros b fmt lk Hin i j Hi Hj.
      destruct (Hsafe b fmt lk Hin) as [Hnb| ->].
      - assert (Hnm : tile_hbm_name b <> tile_hbm_name (eld_out_buf d))
          by (intro Hq; apply Hnb; apply tile_hbm_name_inj; exact Hq).
        destruct lk; unfold load_kind_hbm_val; rewrite Hother by exact Hnm; reflexivity.
      - unfold load_kind_hbm_val; destruct (Nat.eq_dec b (eld_out_buf d)) as [->|Hnb];
          [apply Huntouch; lia
          |rewrite Hother; [reflexivity|intro Hq; apply Hnb; apply tile_hbm_name_inj; exact Hq]]. }
    destruct (eval_elemwise_chunk_exact d hbm0 r_off len_r c_off len_c tid s1 tid1 tst0 tst_m
                Hr Hlc Hagree1 E1 Hev1) as [Ho1 [Hout1 Hwin1]].
    assert (Ho_m : forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst_m nm = hbm0 nm)
      by (intros nm Hne; rewrite Ho1 by exact Hne; apply Hother; exact Hne).
    assert (Hu_m : forall r c, (r_off <= r < r_off + len_r)%nat -> (c_off + len_c <= c)%nat ->
      tes_hbm tst_m (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c).
    { intros r c Hrb Hcb; rewrite Hout1 by lia; apply Huntouch; lia. }
    destruct (IH (c_off + len_c)%nat tid1 s2 tid2 tst_m tst1 Hr Hord_rest Hsafe Ho_m Hu_m E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    split; [exact Ho2 | split].
    + intros r c Hrc; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros co lc [Heq|Hin] r c v Hrb Hcb Heval.
      * inversion Heq; subst co lc.
        rewrite Hout2 by lia; apply Hwin1; assumption.
      * apply (Hwin2 co lc Hin r c v Hrb Hcb Heval).
Qed.

Local Lemma eval_elemwise_row_chunks_exact :
  forall d hbm0 r_lo rs cs tid stmts tid' tst0 tst1,
    chunks_ordered_from r_lo rs ->
    chunks_ordered_from 0%nat cs ->
    (forall b fmt lk, In (b, fmt, lk) (eld_loads d) ->
       b <> eld_out_buf d \/ lk = DlkFull) ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    (forall r c, (r_lo <= r)%nat ->
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c) ->
    emit_elemwise_row_chunks TilePolicyExact d rs cs tid = Some (stmts, tid') ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, (r < r_lo)%nat ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c) /\
    (forall r_off len_r c_off len_c,
       In (r_off, len_r) rs -> In (c_off, len_c) cs ->
       forall r c v, (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
         elemwise_cell_hw_eval d hbm0 r c = Some v ->
         tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c = v).
Proof.
  intros d hbm0 r_lo rs; revert r_lo.
  induction rs as [|[r_off len_r] rest IH];
    intros r_lo cs tid stmts tid' tst0 tst1 Hord_r Hord_c Hsafe Hother Huntouch Hemit Hev;
    cbn in Hemit, Hord_r.
  - injection Hemit as <- <-; inversion Hev; subst.
    split; [exact Hother|split; [intros; reflexivity|intros ? ? ? ? Hin; inversion Hin]].
  - destruct Hord_r as [Hlr [Hle Hord_rest]].
    destruct (emit_elemwise_col_chunks TilePolicyExact d r_off len_r cs tid)
      as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_row_chunks TilePolicyExact d rest cs tid1)
      as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hu1 : forall r c, (r_off <= r < r_off + len_r)%nat -> (0 <= c)%nat ->
      tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c)
      by (intros r c Hrb _; apply Huntouch; lia).
    destruct (eval_elemwise_col_chunks_exact d hbm0 r_off len_r 0%nat cs tid s1 tid1 tst0 tst_m
                Hlr Hord_c Hsafe Hother Hu1 E1 Hev1) as [Ho1 [Hout1 Hwin1]].
    assert (Hu_m : forall r c, (r_off + len_r <= r)%nat ->
      tes_hbm tst_m (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c)
      by (intros r c Hrb; rewrite Hout1 by lia; apply Huntouch; lia).
    destruct (IH (r_off + len_r)%nat cs tid1 s2 tid2 tst_m tst1 Hord_rest Hord_c Hsafe Ho1 Hu_m E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    repeat split; [exact Ho2| |].
    + intros r c Hr; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros ro lr co lc [Heq|Hin] Hc_in r c v Hrb Hcb Heval.
      * inversion Heq; subst ro lr.
        rewrite Hout2 by lia; apply (Hwin1 co lc Hc_in r c v Hrb Hcb Heval).
      * apply (Hwin2 ro lr co lc Hin Hc_in r c v Hrb Hcb Heval).
Qed.

(** Helpers linking [eval_bound_scalar_expr] to [elemwise_cell_hw_eval] when [hbm_mem_state_rel] holds. *)
Local Lemma lookup_param_buf_by_pos_in : forall bufs pos pbi,
  lookup_param_buf_by_pos bufs pos = Some pbi ->
  In pbi bufs /\ pbi_pos pbi = pos.
Proof.
  intros bufs pos pbi H; unfold lookup_param_buf_by_pos in H.
  apply find_some in H as [Hin Heq]; apply Nat.eqb_eq in Heq; auto.
Qed.

Local Lemma dedup_dag_loads_in : forall xs x,
  In x (dedup_dag_loads xs) <-> In x xs.
Proof.
  induction xs as [|[[b0 f0] k0] rest IH]; intro x; cbn; [tauto|].
  destruct (existsb (load_key_eqb (b0, f0, k0)) rest) eqn:E.
  - apply existsb_exists in E as [[[b1 f1] k1] [Hin Ek]].
    unfold load_key_eqb in Ek; repeat rewrite Bool.andb_true_iff in Ek; destruct Ek as [[Eb Ef] Ek].
    apply Nat.eqb_eq in Eb; apply floating_format_eqb_spec in Ef; apply dag_load_kind_eqb_spec in Ek;
      subst b1 f1 k1.
    rewrite IH; split; [right; auto|intros [<-|Hr]; auto].
  - cbn; rewrite IH; tauto.
Qed.

Local Lemma nat_2d_index_lt_bound : forall r c rows cols,
  (r < rows)%nat -> (c < cols)%nat ->
  (Z.of_nat rows * Z.of_nat cols < tile_index_bound)%Z ->
  0 <= Z.of_nat (r * cols + c) < tile_index_bound /\
  0 <= Z.of_nat r < tile_index_bound /\
  0 <= Z.of_nat c < tile_index_bound /\
  0 <= 0 < tile_index_bound.
Proof.
  intros r c rows cols Hr Hc Hbd.
  assert (Hrc : (r * cols + c < rows * cols)%nat) by (clear -Hr Hc; nia).
  assert (Hr1 : (r < rows * cols)%nat) by (clear -Hr Hc; nia).
  assert (Hc1 : (c < rows * cols)%nat) by (clear -Hr Hc; nia).
  assert (Hz : Z.of_nat (rows * cols) < tile_index_bound) by (rewrite Nat2Z.inj_mul; exact Hbd).
  repeat split; lia.
Qed.

Local Lemma eval_elemwise_expr_matches_hw :
  forall params iw cfg ctx renv0 renv_iter mem0 mem_cur hbm0 decls bufs
         is_2d iv_r iv_c rows cols out_buf out_view r c e raw_loads,
    hbm_mem_state_rel iw cfg ctx renv0 mem0 hbm0 decls bufs ->
    bufs = extract_param_bufs params ->
    (forall s v, renv0 s = Some v -> renv_iter s = Some v) ->
    renv_iter iv_r = Some (ScalarBinding (Bits Index (Z.of_nat r))) ->
    (is_2d = true -> renv_iter iv_c = Some (ScalarBinding (Bits Index (Z.of_nat c)))) ->
    (r < rows)%nat -> (c < cols)%nat ->
    (is_2d = false -> cols = 1%nat) ->
    (Z.of_nat rows * Z.of_nat cols < tile_index_bound)%Z ->
    (forall pbi, In pbi bufs ->
       forall v, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v) ->
       pbi_pos pbi <> out_buf -> mem_cur (view_allocation v) = mem0 (view_allocation v)) ->
    (eval_runtime_memref_load iw cfg ctx mem_cur (FloatingMemrefBinding Binary32 out_view)
       [Bits Index (Z.of_nat (r * cols + c))] =
     eval_runtime_memref_load iw cfg ctx mem0 (FloatingMemrefBinding Binary32 out_view)
       [Bits Index (Z.of_nat (r * cols + c))]) ->
    (forall pbi, In pbi bufs -> pbi_pos pbi = out_buf ->
       renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding Binary32 out_view)) ->
    hbm_decls_match_specs decls
      (map (fun '(b, _, lk) =>
              match lk with
              | DlkFull => mk_tile_hbm_shape_spec b rows cols false
              | DlkRowBcast => mk_tile_hbm_shape_spec b rows 1%nat false
              | DlkColBcast => mk_tile_hbm_shape_spec b 1%nat cols false
              | DlkScalar => mk_tile_hbm_shape_spec b 1%nat 1%nat false
              end) (dedup_dag_loads raw_loads)) ->
    check_elemwise_loads_ok out_buf (dedup_dag_loads raw_loads) bufs rows cols TilePolicyExact = true ->
    dag_expr_exact_lowerableb e = true ->
    collect_dag_loads is_2d iv_r iv_c (Z.of_nat cols) e = Some raw_loads ->
    forall fmt raw,
      eval_bound_scalar_expr params iw cfg ctx renv_iter mem_cur e = Some (fmt, raw) ->
      fmt = Binary32 /\
      eval_scalar_expr_hw tile_hw_exact_ieee
        (fun _ => None) (fun _ => None)
        (fun b idx =>
           match classify_load_index is_2d iv_r iv_c (Z.of_nat cols) idx with
           | Some lk => Some (load_kind_hbm_val hbm0 r c 0%nat 0%nat b lk)
           | None => None
           end) e = Some raw.
Proof.
  intros params iw cfg ctx renv0 renv_iter mem0 mem_cur hbm0 decls bufs
    is_2d iv_r iv_c rows cols out_buf out_view r c e.
  induction e as [efmt eraw | pos efmt | sid | buf efmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c0 IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros raw_loads Hrel Hbufs Hext Hivr Hivc Hr Hc H1d Hbd Hmem_other Hmem_out Hout_v Hms Hchk Hex Hcol fmt raw Hev;
    cbn [dag_expr_exact_lowerableb collect_dag_loads] in Hex, Hcol; try discriminate.
  - (* SEConstF *)
    destruct efmt; try discriminate.
    cbn in Hev; destruct (floating_raw_validb Binary32 eraw) eqn:Hv; [|discriminate].
    injection Hev as <- <-; cbn; rewrite Hv; split; reflexivity.
  - (* SELoad *)
    destruct efmt; try discriminate.
    destruct (classify_load_index is_2d iv_r iv_c (Z.of_nat cols) idx) as [lk|] eqn:Elk; [|discriminate].
    injection Hcol as <-.
    cbn [eval_bound_scalar_expr] in Hev.
    destruct (nth_error params buf) as [[sid [| | |bfmt cs]]|] eqn:Enth; try discriminate.
    destruct (eval_index_expr_rt iw renv_iter idx) as [idx_z|] eqn:Eidx; try discriminate.
    destruct bfmt; try discriminate.
    destruct (renv_iter sid) as [[| | |bfmt2 desc]|] eqn:Erv; try discriminate.
    destruct bfmt2; try discriminate.
    destruct (eval_runtime_memref_load iw cfg ctx mem_cur (FloatingMemrefBinding Binary32 desc) [Bits Index idx_z])
      as [[| |[rfmt rraw|]|]| | | |] eqn:Eload; try discriminate.
    destruct rfmt; try discriminate.
    destruct (floating_raw_validb Binary32 rraw) eqn:Hvraw; try discriminate.
    injection Hev as <- <-.
    (* Check lk from Hchk & Hms *)
    cbn [dedup_dag_loads existsb check_elemwise_loads_ok forallb] in Hchk, Hms.
    rewrite Bool.andb_true_r in Hchk.
    destruct (lookup_param_buf_by_pos bufs buf) as [pbi|] eqn:Epbi; [|discriminate].
    destruct (lookup_param_buf_by_pos_in bufs buf pbi Epbi) as [Hpbi_in Hpbi_pos].
    assert (Hpbi_sound : pbi_pos pbi = buf /\ 0 < pbi_extent pbi /\
      exists cs0, nth_error params buf = Some (pbi_ssa_id pbi, FloatingMemrefType (pbi_format pbi) cs0)).
    { rewrite Hbufs in Epbi; exact (lookup_param_buf_by_pos_sound params buf pbi Epbi). }
    destruct Hpbi_sound as [_ [_ [cs0 Hnth0]]].
    rewrite Enth in Hnth0; injection Hnth0 as Hsid_eq Hfmt_eq _; subst sid.
    destruct (hbm_mem_state_rel_lookup_nth _ _ _ _ _ _ _ _ pbi Hrel Hpbi_in)
      as [d_idx [decl [Hnd [Hnb Hcorr]]]].
    destruct Hcorr as [Hdid [Hdnm [Hddt Hcrest]]].
    destruct (hbm_decl_shape decl) as [dr dc] eqn:Edsh.
    destruct Hcrest as [Hdr [Hdc [Hdprod [view0 [Hview0 [Hdext [Hdstr Hdload]]]]]]].
    rewrite <- Hfmt_eq in Hview0, Hdload.
    pose proof (Hext (pbi_ssa_id pbi) _ Hview0) as Hrv0.
    rewrite Erv in Hrv0; injection Hrv0 as <-.
    (* Match shape of decl with spec *)
    assert (Hsp : exists d0, In d0 decls /\
      thd_buf_id d0 = buf /\ thd_name d0 = tile_hbm_name buf /\
      hbm_decl_shape d0 = match lk with
                          | DlkFull => (rows, cols)
                          | DlkRowBcast => (rows, 1%nat)
                          | DlkColBcast => (1%nat, cols)
                          | DlkScalar => (1%nat, 1%nat)
                          end).
    { destruct lk; apply (Hms _ (or_introl eq_refl)). }
    destruct Hsp as [d0 [Hd0_in [Hd0_id [Hd0_nm Hd0_sh]]]].
    assert (Hdecl_eq : d0 = decl).
    { apply In_nth_error in Hd0_in as [i0 Hi0].
      assert (Hnm_eq : thd_name d0 = thd_name decl) by congruence.
      destruct (nodup_map_nth_eq thd_name decls i0 d_idx d0 decl
                  (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel) Hi0 Hnd Hnm_eq) as [_ Heq]; exact Heq. }
    subst d0; rewrite Hd0_sh in Edsh.
    (* Compute idx_z from classify_load_index *)
    unfold classify_load_index in Elk.
    destruct (index_expr_no_divrem idx) eqn:Hndiv; [|discriminate]; cbn [negb] in Elk.
    assert (Hidx_val :
      idx_z = match lk with
              | DlkFull => Z.of_nat (r * cols + c)
              | DlkRowBcast => Z.of_nat r
              | DlkColBcast => Z.of_nat c
              | DlkScalar => 0%Z
              end).
    { pose proof (nat_2d_index_lt_bound r c rows cols Hr Hc Hbd) as [Hb_rc [Hb_r [Hb_c Hb_0]]].
      destruct is_2d eqn:E2d.
      - destruct (affine_matches idx (0, [(AtomVar iv_r, Z.of_nat cols); (AtomVar iv_c, 1)])) eqn:Em1.
        + injection Elk as <-.
          unfold affine_matches in Em1; destruct (index_expr_to_affine idx) as [aff|] eqn:Eaff; [|discriminate].
          pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter idx aff idx_z Hndiv Eaff Eidx) as Hm.
          rewrite (affine_eqb_eval _ _ _ Em1) in Hm; unfold eval_affine in Hm; cbn [fst snd eval_affine_terms eval_index_atom] in Hm.
          unfold renv_index_map in Hm; rewrite Hivr, (Hivc eq_refl) in Hm.
          replace (0 + (Z.of_nat cols * Z.of_nat r + (1 * Z.of_nat c + 0))) with (Z.of_nat (r * cols + c)) in Hm by lia.
          rewrite Hm; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hb_rc))))).
        + destruct (affine_matches idx (0, [(AtomVar iv_r, 1)])) eqn:Em2.
          * injection Elk as <-.
            unfold affine_matches in Em2; destruct (index_expr_to_affine idx) as [aff|] eqn:Eaff; [|discriminate].
            pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter idx aff idx_z Hndiv Eaff Eidx) as Hm.
            rewrite (affine_eqb_eval _ _ _ Em2) in Hm; unfold eval_affine in Hm; cbn [fst snd eval_affine_terms eval_index_atom] in Hm.
            unfold renv_index_map in Hm; rewrite Hivr in Hm.
            replace (0 + (1 * Z.of_nat r + 0)) with (Z.of_nat r) in Hm by lia.
            rewrite Hm; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hb_r))))).
          * destruct (affine_matches idx (0, [(AtomVar iv_c, 1)])) eqn:Em3.
            -- injection Elk as <-.
               unfold affine_matches in Em3; destruct (index_expr_to_affine idx) as [aff|] eqn:Eaff; [|discriminate].
               pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter idx aff idx_z Hndiv Eaff Eidx) as Hm.
               rewrite (affine_eqb_eval _ _ _ Em3) in Hm; unfold eval_affine in Hm; cbn [fst snd eval_affine_terms eval_index_atom] in Hm.
               unfold renv_index_map in Hm; rewrite (Hivc eq_refl) in Hm.
               replace (0 + (1 * Z.of_nat c + 0)) with (Z.of_nat c) in Hm by lia.
               rewrite Hm; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hb_c))))).
            -- destruct (affine_matches idx (0, [])) eqn:Em4; [|discriminate].
               injection Elk as <-.
               unfold affine_matches in Em4; destruct (index_expr_to_affine idx) as [aff|] eqn:Eaff; [|discriminate].
               pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter idx aff idx_z Hndiv Eaff Eidx) as Hm.
               rewrite (affine_eqb_eval _ _ _ Em4) in Hm; unfold eval_affine in Hm; cbn [fst snd eval_affine_terms] in Hm.
               rewrite Hm; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw 0 Hb_0))))).
      - destruct (affine_matches idx (0, [(AtomVar iv_r, 1)])) eqn:Em1.
        + injection Elk as <-.
          unfold affine_matches in Em1; destruct (index_expr_to_affine idx) as [aff|] eqn:Eaff; [|discriminate].
          pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter idx aff idx_z Hndiv Eaff Eidx) as Hm.
          rewrite (affine_eqb_eval _ _ _ Em1) in Hm; unfold eval_affine in Hm; cbn [fst snd eval_affine_terms eval_index_atom] in Hm.
          unfold renv_index_map in Hm; rewrite Hivr in Hm.
          specialize (H1d eq_refl); subst cols; replace c with 0%nat in * by lia.
          replace (0 + (1 * Z.of_nat r + 0)) with (Z.of_nat (r * 1 + 0)) in Hm by lia.
          rewrite Hm; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hb_rc))))).
        + destruct (affine_matches idx (0, [])) eqn:Em2; [|discriminate].
          injection Elk as <-.
          unfold affine_matches in Em2; destruct (index_expr_to_affine idx) as [aff|] eqn:Eaff; [|discriminate].
          pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter idx aff idx_z Hndiv Eaff Eidx) as Hm.
          rewrite (affine_eqb_eval _ _ _ Em2) in Hm; unfold eval_affine in Hm; cbn [fst snd eval_affine_terms] in Hm.
          rewrite Hm; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw 0 Hb_0))))). }
    (* Replace mem_cur with mem0 using Hmem_other or Hmem_out *)
    assert (Hload0 :
      eval_runtime_memref_load iw cfg ctx mem0 (FloatingMemrefBinding Binary32 desc) [Bits Index idx_z] =
      Returned (FloatingBinding (FloatBits Binary32 rraw))).
    { destruct (Nat.eq_dec buf out_buf) as [Hbo|Hbo].
      - repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[_ Hno] _].
        rewrite Hbo, Nat.eqb_refl in Hno; cbn in Hno.
        destruct lk; try discriminate.
        pose proof (Hout_v pbi Hpbi_in (eq_trans Hpbi_pos Hbo)) as Hvo.
        rewrite Hview0 in Hvo; injection Hvo as <-.
        rewrite Hidx_val in Eload |- *; rewrite Hmem_out in Eload; exact Eload.
      - assert (Hmeq : mem_cur (view_allocation desc) = mem0 (view_allocation desc)).
        { apply (Hmem_other pbi Hpbi_in desc); [rewrite <- Hfmt_eq; exact Hview0|congruence]. }
        rewrite (eval_runtime_memref_load_mem_agree iw cfg ctx mem_cur mem0 Binary32 desc _ Hmeq) in Eload; exact Eload. }
    split; [reflexivity|].
    cbn [eval_scalar_expr_hw]; unfold classify_load_index; rewrite Hndiv; cbn [negb].
    destruct lk; inversion Edsh; subst dr dc;
      (match goal with
       | H : (if is_2d then _ else _) = Some _ |- _ => rewrite H
       end);
      unfold load_kind_hbm_val; try rewrite !Nat.add_0_r; rewrite Hidx_val in Hload0;
      rewrite Hdnm, Hpbi_pos in Hdload.
    + specialize (Hdload r c Hr Hc); rewrite Hload0 in Hdload; injection Hdload as Heq; congruence.
    + specialize (Hdload r 0%nat Hr ltac:(lia)); replace (r * 1 + 0)%nat with r in Hdload by lia;
        rewrite Hload0 in Hdload; injection Hdload as Heq; congruence.
    + specialize (Hdload 0%nat c ltac:(lia) Hc); replace (0 * cols + c)%nat with c in Hdload by lia;
        rewrite Hload0 in Hdload; injection Hdload as Heq; congruence.
    + specialize (Hdload 0%nat 0%nat ltac:(lia) ltac:(lia)); cbn [Nat.mul Nat.add Z.of_nat] in Hdload;
        rewrite Hload0 in Hdload; injection Hdload as Heq; congruence.
  - (* SEConvert *)
    destruct src, dst, sat; try discriminate.
    cbn [eval_bound_scalar_expr eval_scalar_expr_hw] in Hev |- *.
    destruct (eval_bound_scalar_expr params iw cfg ctx renv_iter mem_cur x) as [[fx rx]|] eqn:Evx; [|discriminate].
    destruct (IHx raw_loads Hrel Hbufs Hext Hivr Hivc Hr Hc H1d Hbd Hmem_other Hmem_out Hout_v Hms Hchk Hex Hcol fx rx eq_refl)
      as [-> Hhwx].
    cbn [floating_format_eqb option_map] in Hev; rewrite Hhwx; cbn [thw_uop tile_hw_exact_ieee fp32_exact_uop].
    destruct (floating_compute_format_sat Binary32 Binary32 NearestEven false rx) as [res|]; [|discriminate].
    cbn [option_map] in Hev; injection Hev as <- <-; split; reflexivity.
  - (* SEUnary *)
    destruct op; try discriminate;
      (cbn [eval_bound_scalar_expr eval_scalar_expr_hw] in Hev |- *;
       destruct (eval_bound_scalar_expr params iw cfg ctx renv_iter mem_cur x) as [[fx rx]|] eqn:Evx; [|discriminate];
       destruct (IHx raw_loads Hrel Hbufs Hext Hivr Hivc Hr Hc H1d Hbd Hmem_other Hmem_out Hout_v Hms Hchk Hex Hcol fx rx eq_refl)
         as [-> Hhwx];
       rewrite Hhwx; cbn [eval_bound_unary_rt thw_uop tile_hw_exact_ieee fp32_exact_uop floating_format_eqb] in Hev |- *;
       destruct (floating_raw_validb Binary32 rx); [|discriminate];
       try (destruct (floating_compute_unary Binary32 NearestEven _ rx) as [res|]; [|discriminate]);
       injection Hev as <- <-; split; reflexivity).
  - (* SEBinary *)
    destruct op; try discriminate;
      (apply Bool.andb_true_iff in Hex as [Hex_a Hex_b];
       destruct (collect_dag_loads is_2d iv_r iv_c (Z.of_nat cols) a) as [la|] eqn:Eca; [|discriminate];
       destruct (collect_dag_loads is_2d iv_r iv_c (Z.of_nat cols) b) as [lb|] eqn:Ecb; [|discriminate];
       injection Hcol as <-;
       assert (Hsub_a : forall x, In x (dedup_dag_loads la) -> In x (dedup_dag_loads (la ++ lb)))
         by (intro x; rewrite !dedup_dag_loads_in, in_app_iff; left; auto);
       assert (Hsub_b : forall x, In x (dedup_dag_loads lb) -> In x (dedup_dag_loads (la ++ lb)))
         by (intro x; rewrite !dedup_dag_loads_in, in_app_iff; right; auto);
       assert (Hms_a : hbm_decls_match_specs decls (map (fun '(b0, _, lk) => match lk with DlkFull => mk_tile_hbm_shape_spec b0 rows cols false | DlkRowBcast => mk_tile_hbm_shape_spec b0 rows 1%nat false | DlkColBcast => mk_tile_hbm_shape_spec b0 1%nat cols false | DlkScalar => mk_tile_hbm_shape_spec b0 1%nat 1%nat false end) (dedup_dag_loads la)))
         by (intros sp Hin; apply in_map_iff in Hin as [[[b0 f0] k0] [<- Hin]]; apply Hms; apply in_map_iff; exists (b0, f0, k0); split; [reflexivity|apply Hsub_a; exact Hin]);
       assert (Hms_b : hbm_decls_match_specs decls (map (fun '(b0, _, lk) => match lk with DlkFull => mk_tile_hbm_shape_spec b0 rows cols false | DlkRowBcast => mk_tile_hbm_shape_spec b0 rows 1%nat false | DlkColBcast => mk_tile_hbm_shape_spec b0 1%nat cols false | DlkScalar => mk_tile_hbm_shape_spec b0 1%nat 1%nat false end) (dedup_dag_loads lb)))
         by (intros sp Hin; apply in_map_iff in Hin as [[[b0 f0] k0] [<- Hin]]; apply Hms; apply in_map_iff; exists (b0, f0, k0); split; [reflexivity|apply Hsub_b; exact Hin]);
       assert (Hchk_a : check_elemwise_loads_ok out_buf (dedup_dag_loads la) bufs rows cols TilePolicyExact = true)
         by (unfold check_elemwise_loads_ok in *; rewrite forallb_forall in *; intros x Hx; apply Hchk; apply Hsub_a; exact Hx);
       assert (Hchk_b : check_elemwise_loads_ok out_buf (dedup_dag_loads lb) bufs rows cols TilePolicyExact = true)
         by (unfold check_elemwise_loads_ok in *; rewrite forallb_forall in *; intros x Hx; apply Hchk; apply Hsub_b; exact Hx);
       cbn [eval_bound_scalar_expr eval_scalar_expr_hw] in Hev |- *;
       destruct (eval_bound_scalar_expr params iw cfg ctx renv_iter mem_cur a) as [[fa ra]|] eqn:Eva; [|discriminate];
       destruct (eval_bound_scalar_expr params iw cfg ctx renv_iter mem_cur b) as [[fb rb]|] eqn:Evb; [|discriminate];
       destruct (IHa la Hrel Hbufs Hext Hivr Hivc Hr Hc H1d Hbd Hmem_other Hmem_out Hout_v Hms_a Hchk_a Hex_a eq_refl fa ra eq_refl)
         as [-> Hhwa];
       destruct (IHb lb Hrel Hbufs Hext Hivr Hivc Hr Hc H1d Hbd Hmem_other Hmem_out Hout_v Hms_b Hchk_b Hex_b eq_refl fb rb eq_refl)
         as [-> Hhwb];
       rewrite Hhwa, Hhwb; cbn [eval_bound_binary_rt thw_bin_op tile_hw_exact_ieee fp32_exact_bin_op floating_format_eqb] in Hev |- *;
       destruct (floating_compute_binary Binary32 NearestEven _ ra rb) as [res|]; [|discriminate];
       injection Hev as <- <-; split; reflexivity).
Qed.

Local Lemma instrs_loads_before_stores_no_raw_alias : forall params renv0 bufs instrs,
  instrs_loads_before_stores false instrs = true ->
  instrs_no_raw_alias params renv0 [] bufs instrs.
Proof.
  intros params renv0 bufs instrs; induction instrs as [|i rest IH]; intro H; cbn in *; [exact I|].
  destruct i; try (apply IH; exact H).
  - split; [intros ? _ ? ? ? ? ? ? ? ? ? Hin; inversion Hin | apply IH; exact H].
  - (* After first store, no loads appear in rest *)
    clear IH.
    assert (Hno_ld : forall written xs,
      instrs_loads_before_stores true xs = true ->
      instrs_no_raw_alias params renv0 written bufs xs).
    { intros written xs; revert written; induction xs as [|j r IHr]; intros w Hj; cbn in *; [exact I|].
      destruct j; try discriminate; apply IHr; exact Hj. }
    apply Hno_ld; exact H.
Qed.


(** Pointwise-in-shape HBM grid extensionality for [hbm_mem_state_rel] (axiom-free). *)
Lemma hbm_mem_state_rel_hbm_ext : forall iw cfg ctx renv mem hbm1 hbm2 decls bufs,
  hbm_mem_state_rel iw cfg ctx renv mem hbm1 decls bufs ->
  (forall decl, In decl decls ->
     forall r c, (r < fst (hbm_decl_shape decl))%nat -> (c < snd (hbm_decl_shape decl))%nat ->
       hbm2 (thd_name decl) r c = hbm1 (thd_name decl) r c) ->
  hbm_mem_state_rel iw cfg ctx renv mem hbm2 decls bufs.
Proof.
  intros iw cfg ctx renv mem hbm1 hbm2 decls bufs Hrel Hext.
  destruct Hrel as [Hfa Hna Hpnd Hnnd].
  constructor; try assumption.
  clear Hna Hpnd Hnnd.
  revert Hext; induction Hfa as [|d b ds bs Hc Hrest IH]; intro Hext; constructor.
  - destruct Hc as [Hid [Hnm [Hdt Hc]]].
    split; [exact Hid|split; [exact Hnm|split; [exact Hdt|]]].
    destruct (hbm_decl_shape d) as [dr dc] eqn:Edsh.
    destruct Hc as [Hdr [Hdc [Hprod [v [Hv [Hve [Hvs Hld]]]]]]].
    split; [exact Hdr|split; [exact Hdc|split; [exact Hprod|]]].
    exists v; split; [exact Hv|split; [exact Hve|split; [exact Hvs|]]].
    intros r c Hr Hc.
    rewrite (Hext d (or_introl eq_refl) r c); [apply Hld; assumption | rewrite Edsh; exact Hr | rewrite Edsh; exact Hc].
  - apply IH; intros d0 Hin; apply Hext; right; exact Hin.
Qed.

(** Environment extension monotonicity for [eval_index_expr_rt] and [eval_bound_scalar_expr]. *)
Local Lemma eval_index_expr_rt_env_ext : forall iw env1 env2 e z,
  (forall s v, env1 s = Some v -> env2 s = Some v) ->
  eval_index_expr_rt iw env1 e = Some z ->
  eval_index_expr_rt iw env2 e = Some z.
Proof.
  intros iw env1 env2 e; induction e as [c | id | a IHa b IHb | a IHa b IHb | a IHa b IHb | a IHa d | a IHa d];
    intros z Hext Hev; cbn [eval_index_expr_rt] in Hev |- *; try exact Hev.
  - destruct (env1 id) as [[[]| | |]|] eqn:E; try discriminate.
    rewrite (Hext _ _ E); exact Hev.
  - destruct (eval_index_expr_rt iw env1 a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw env1 b) as [vb|] eqn:Eb; [|discriminate].
    rewrite (IHa _ Hext eq_refl), (IHb _ Hext eq_refl); exact Hev.
  - destruct (eval_index_expr_rt iw env1 a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw env1 b) as [vb|] eqn:Eb; [|discriminate].
    rewrite (IHa _ Hext eq_refl), (IHb _ Hext eq_refl); exact Hev.
  - destruct (eval_index_expr_rt iw env1 a) as [va|] eqn:Ea; [|discriminate].
    destruct (eval_index_expr_rt iw env1 b) as [vb|] eqn:Eb; [|discriminate].
    rewrite (IHa _ Hext eq_refl), (IHb _ Hext eq_refl); exact Hev.
  - destruct (normalize_bits iw Index d =? 0); [discriminate|].
    destruct (eval_index_expr_rt iw env1 a) as [va|] eqn:Ea; [|discriminate].
    rewrite (IHa _ Hext eq_refl); exact Hev.
  - destruct (normalize_bits iw Index d =? 0); [discriminate|].
    destruct (eval_index_expr_rt iw env1 a) as [va|] eqn:Ea; [|discriminate].
    rewrite (IHa _ Hext eq_refl); exact Hev.
Qed.

Local Lemma eval_bound_expr_env_ext_mut : forall params iw cfg ctx env1 env2 mem,
  (forall s v, env1 s = Some v -> env2 s = Some v) ->
  (forall e res,
     eval_bound_scalar_expr params iw cfg ctx env1 mem e = Some res ->
     eval_bound_scalar_expr params iw cfg ctx env2 mem e = Some res) /\
  (forall b res,
     eval_bound_bool_expr params iw cfg ctx env1 mem b = Some res ->
     eval_bound_bool_expr params iw cfg ctx env2 mem b = Some res).
Proof.
  intros params iw cfg ctx env1 env2 mem Hext.
  apply bound_expr_mutind; intros; cbn [eval_bound_scalar_expr eval_bound_bool_expr] in *;
    repeat match goal with
    | H : context [nth_error params ?p] |- _ =>
        destruct (nth_error params p) as [[? [| |? |? ?]]|]; try discriminate
    | H : context [eval_index_expr_rt iw env1 ?ie] |- _ =>
        let z := fresh "z" in let Ez := fresh "Ez" in
        destruct (eval_index_expr_rt iw env1 ie) as [z|] eqn:Ez; [|discriminate];
        rewrite (eval_index_expr_rt_env_ext iw env1 env2 ie z Hext Ez)
    | H : context [eval_bound_scalar_expr params iw cfg ctx env1 mem ?x],
      IH : forall res, eval_bound_scalar_expr params iw cfg ctx env1 mem ?x = Some res -> _ |- _ =>
        let f := fresh "f" in let r := fresh "r" in let Er := fresh "Er" in
        destruct (eval_bound_scalar_expr params iw cfg ctx env1 mem x) as [[f r]|] eqn:Er; [|discriminate];
        (rewrite (IH (f, r) eq_refl) || rewrite (IH (f, r) Er))
    | H : context [eval_bound_bool_expr params iw cfg ctx env1 mem ?x],
      IH : forall res, eval_bound_bool_expr params iw cfg ctx env1 mem ?x = Some res -> _ |- _ =>
        let r := fresh "r" in let Er := fresh "Er" in
        destruct (eval_bound_bool_expr params iw cfg ctx env1 mem x) as [r|] eqn:Er; [|discriminate];
        (rewrite (IH r eq_refl) || rewrite (IH r Er))
    | H : context [env1 ?sid] |- _ =>
        let v := fresh "v" in let Ev := fresh "Ev" in
        destruct (env1 sid) as [v|] eqn:Ev; [|discriminate];
        rewrite (Hext sid v Ev)
    | H : match ?f with Binary32 => _ | Binary16 => None | BFloat16 => None | Float8E4M3FN => None | Float8E5M2 => None end = Some _ |- _ =>
        destruct f; try discriminate
    | H : (if ?c then _ else None) = Some _ |- _ =>
        destruct c; [|discriminate]
    end;
    assumption.
Qed.

Local Lemma sym_env_matches_enter_iv :
  forall iw cfg ctx renv0 renv renv' mem0 mem mem_cur senv iv z,
    sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
    bind_fresh renv iv (ScalarBinding (Bits Index z)) = Returned renv' ->
    value_well_formed iw (Bits Index z) ->
    sym_env_matches iw cfg ctx renv' renv' mem_cur mem_cur
      (se_bind_idx (se_keep_mem_independent senv) iv (IdxVar iv)).
Proof.
  intros iw cfg ctx renv0 renv renv' mem0 mem mem_cur senv iv z Hm Hbf Hwf.
  pose proof (sym_env_matches_keep_mem_independent iw cfg ctx renv0 renv mem0 mem mem_cur senv Hm) as Hm1.
  assert (Hext_rr' : forall s v, renv s = Some v -> renv' s = Some v).
  { intros s v Hs; destruct (Nat.eq_dec s iv) as [->|Hne].
    - unfold bind_fresh in Hbf; rewrite Hs in Hbf; discriminate.
    - rewrite (bind_fresh_frame _ _ _ _ _ Hbf Hne); exact Hs. }
  assert (Hext_0r' : forall s v, renv0 s = Some v -> renv' s = Some v).
  { intros s v Hs; apply Hext_rr'; apply (sem_env_ext _ _ _ _ _ _ _ _ Hm1); exact Hs. }
  assert (Hm2 : sym_env_matches iw cfg ctx renv' renv' mem_cur mem_cur (se_keep_mem_independent senv)).
  { constructor;
      try exact (sem_bufs_eq _ _ _ _ _ _ _ _ Hm1);
      try exact (sem_stores_match _ _ _ _ _ _ _ _ Hm1).
    - intros pos sid ty Hnth.
      destruct (sem_params_typed _ _ _ _ _ _ _ _ Hm1 pos sid ty Hnth) as [v [Hr0 Hrest]].
      exists v; split; [apply Hext_0r'; exact Hr0 | exact Hrest].
    - intros s v Hs; exact Hs.
    - intros id ie Hfind.
      destruct (sem_idx_match _ _ _ _ _ _ _ _ Hm1 id ie Hfind) as [iz [Hev [Hrv Hwfz]]].
      exists iz; split; [eapply eval_index_expr_rt_env_ext; [exact Hext_0r'|exact Hev]
                        |split; [apply Hext_rr'; exact Hrv|exact Hwfz]].
    - intros id fe Hfind.
      destruct (sem_float_match _ _ _ _ _ _ _ _ Hm1 id fe Hfind) as [fmt [raw [Hev [Hrv Hval]]]].
      exists fmt, raw; split; [eapply (proj1 (eval_bound_expr_env_ext_mut _ _ _ _ _ _ _ Hext_0r')); exact Hev
                              |split; [apply Hext_rr'; exact Hrv|exact Hval]].
    - intros id be Hfind.
      destruct (sem_bool_match _ _ _ _ _ _ _ _ Hm1 id be Hfind) as [b [Hev Hrv]].
      exists b; split; [eapply (proj2 (eval_bound_expr_env_ext_mut _ _ _ _ _ _ _ Hext_0r')); exact Hev
                       |apply Hext_rr'; exact Hrv].
    - intros id ei Hfind; cbn [se_keep_mem_independent se_i32] in Hfind; discriminate. }
  apply (sym_env_matches_bind_idx_var iw cfg ctx renv' renv' mem_cur mem_cur
           (se_keep_mem_independent senv) iv z Hm2);
    [eapply bind_fresh_lookup; exact Hbf | exact Hwf].
Qed.

Local Lemma check_unit_for_bounds_sound :
  forall iw cfg ctx renv0 renv mem0 mem senv lo hi step n_z,
    sym_env_matches iw cfg ctx renv0 renv mem0 mem senv ->
    check_unit_for_bounds senv lo hi step = Some n_z ->
    (0 < n_z)%Z /\
    renv lo = Some (ScalarBinding (Bits Index 0)) /\
    renv step = Some (ScalarBinding (Bits Index 1)) /\
    renv hi = Some (ScalarBinding (Bits Index (normalize_bits iw Index n_z))).
Proof.
  intros iw cfg ctx renv0 renv mem0 mem senv lo hi step n_z Hm Hchk.
  unfold check_unit_for_bounds in Hchk.
  destruct (se_lookup_const_idx senv lo) as [lo_z|] eqn:Elo; [|discriminate].
  destruct (se_lookup_const_idx senv hi) as [hi_z|] eqn:Ehi; [|discriminate].
  destruct (se_lookup_const_idx senv step) as [st_z|] eqn:Est; [|discriminate].
  destruct ((lo_z =? 0) && (st_z =? 1) && (0 <? hi_z)) eqn:Eb; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Eb; destruct Eb as [[El Es] Eh].
  apply Z.eqb_eq in El, Es; apply Z.ltb_lt in Eh; subst lo_z st_z.
  injection Hchk as <-.
  pose proof (sym_env_matches_lookup_const_idx _ _ _ _ _ _ _ _ _ _ Hm Elo) as Hlo.
  pose proof (sym_env_matches_lookup_const_idx _ _ _ _ _ _ _ _ _ _ Hm Ehi) as Hhi.
  pose proof (sym_env_matches_lookup_const_idx _ _ _ _ _ _ _ _ _ _ Hm Est) as Hst.
  assert (Hn0 : normalize_bits iw Index 0 = 0)
    by (exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw 0 ltac:(unfold tile_index_bound; cbn; lia))))))).
  assert (Hn1 : normalize_bits iw Index 1 = 1)
    by (exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw 1 ltac:(unfold tile_index_bound; cbn; lia))))))).
  rewrite Hn0 in Hlo; rewrite Hn1 in Hst.
  split; [exact Eh|split; [exact Hlo|split; [exact Hst|exact Hhi]]].
Qed.

(** Single-cell execution of a recognized elementwise body under [TilePolicyExact]. *)
Local Lemma eval_elemwise_body_step_exact :
  forall iw cfg context fuel renv0 renv_iter mem0 mem_cur mem_next hbm0 hbm_cur
         decls senv_iter senv_end is_2d iv_r iv_c rows cols st raw_loads d r c,
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem0 hbm0 decls (se_bufs senv_iter) ->
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem_cur hbm_cur decls (se_bufs senv_iter) ->
    (forall s v, renv0 s = Some v -> renv_iter s = Some v) ->
    sym_env_matches iw cfg (execution_access_context context) renv_iter renv_iter mem_cur mem_cur senv_iter ->
    se_stores senv_iter = [] ->
    renv_iter iv_r = Some (ScalarBinding (Bits Index (Z.of_nat r))) ->
    (is_2d = true -> renv_iter iv_c = Some (ScalarBinding (Bits Index (Z.of_nat c)))) ->
    (r < rows)%nat -> (c < cols)%nat ->
    (is_2d = false -> cols = 1%nat) ->
    (Z.of_nat rows * Z.of_nat cols < tile_index_bound)%Z ->
    (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_cur nm = hbm0 nm) ->
    hbm_cur (tile_hbm_name (ss_buf_pos st)) r c = hbm0 (tile_hbm_name (ss_buf_pos st)) r c ->
    (forall pbi, In pbi (se_bufs senv_iter) ->
       forall v, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v) ->
       pbi_pos pbi <> ss_buf_pos st -> mem_cur (view_allocation v) = mem0 (view_allocation v)) ->
    instrs_loads_before_stores false (eld_body_instrs d) = true ->
    run_straight_instrs true senv_iter (eld_body_instrs d) = Some senv_end ->
    se_stores senv_end = [st] ->
    eld_is_2d d = is_2d ->
    eld_rows d = rows ->
    eld_cols d = cols ->
    eld_iv_r d = iv_r ->
    eld_iv_c d = iv_c ->
    eld_out_buf d = ss_buf_pos st ->
    eld_expr_raw d = ss_val st ->
    eld_expr_norm d = ss_val st ->
    index_expr_no_divrem (ss_idx st) = true ->
    affine_matches (ss_idx st)
      (if is_2d then (0, [(AtomVar iv_r, Z.of_nat cols); (AtomVar iv_c, 1)])
       else (0, [(AtomVar iv_r, 1)])) = true ->
    ss_buf_fmt st = Binary32 ->
    dag_expr_exact_lowerableb (ss_val st) = true ->
    collect_dag_loads is_2d iv_r iv_c (Z.of_nat cols) (ss_val st) = Some raw_loads ->
    eld_loads d = dedup_dag_loads raw_loads ->
    check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv_iter) rows cols TilePolicyExact = true ->
    hbm_decls_match_specs decls (elemwise_leaf_shape_specs d) ->
    (exists pbi, lookup_param_buf_by_pos (se_bufs senv_iter) (ss_buf_pos st) = Some pbi /\
       pbi_format pbi = Binary32 /\ (rows * cols)%nat = Z.to_nat (pbi_extent pbi)) ->
    eval_region_in_context fuel iw cfg context YieldExit []
      (region_prepend_instrs (eld_body_instrs d) (RegionEnd YieldExit [])) renv_iter mem_cur =
      Returned ([], mem_next) ->
    exists v,
      elemwise_cell_hw_eval d hbm0 r c = Some v /\
      hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem_next
        (grid_map_set hbm_cur (tile_hbm_name (ss_buf_pos st))
           (fun r' c' => if Nat.eqb r' r && Nat.eqb c' c then v else hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c'))
        decls (se_bufs senv_iter) /\
      (forall pbi, In pbi (se_bufs senv_iter) ->
         forall v0, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v0) ->
         pbi_pos pbi <> ss_buf_pos st -> mem_next (view_allocation v0) = mem0 (view_allocation v0)).
Proof.
  intros iw cfg context fuel renv0 renv_iter mem0 mem_cur mem_next hbm0 hbm_cur
    decls senv_iter senv_end is_2d iv_r iv_c rows cols st raw_loads d r c
    Hrel0 Hrel_cur Hext Hm Hst0 Hivr Hivc Hr Hc H1d Hbd Hhbm_oth Hhbm_rc Hmem_oth
    Hlbs Hrun Hstores H2d Hrows Hcols Hivr_d Hivc_d Hout_d Hraw_d Hnorm_d
    Hst_ndiv Hst_aff Hst_fmt Hex Hcol Hlds Hchk Hms [out_pbi [Eout_pbi [Hout_fmt Hout_ext]]] Hev_reg.
  assert (Halias : instrs_no_raw_alias (se_params senv_iter) renv_iter
                     (map ss_buf_pos (se_stores senv_iter)) (se_bufs senv_iter) (eld_body_instrs d)).
  { rewrite Hst0; cbn [map]; apply instrs_loads_before_stores_no_raw_alias; exact Hlbs. }
  destruct (run_straight_instrs_sound true (eld_body_instrs d) (RegionEnd YieldExit [])
              fuel iw cfg context YieldExit [] renv_iter renv_iter mem_cur mem_cur
              senv_iter senv_end ([], mem_next) Hrun Hm Halias Hev_reg)
    as [fuel' [renv_end [mem_end [Hle [Hm_end [Hev_tail _]]]]]].
  destruct fuel' as [|fuel'']; cbn [eval_region_in_context] in Hev_tail;
    destruct (check_execution_context iw context) as [[]|?| |?|?]; cbn [bind_execution] in Hev_tail;
    try discriminate.
  cbn [exit_eqb check_runtime_region_result check_typed_region_result lookup_bindings bind_execution
       runtime_arguments_check] in Hev_tail; injection Hev_tail as <-.
  pose proof (sem_stores_match _ _ _ _ _ _ _ _ Hm_end) as Hsm.
  rewrite Hstores in Hsm; cbn [eval_sym_stores] in Hsm.
  unfold eval_sym_store in Hsm.
  assert (Hparams_eq : se_params senv_end = se_params senv_iter).
  { clear -Hrun. revert senv_iter Hrun; induction (eld_body_instrs d) as [|i rest IH]; intros s H;
      cbn in H; [injection H as <-; reflexivity|].
    destruct (step_straight_instr true s i) as [sm|] eqn:Es; [|discriminate].
    assert (Hp : se_params sm = se_params s).
    { clear -Es; destruct i; cbn [step_straight_instr] in Es; try discriminate.
      - unfold step_scalar_instr in Es; destruct (scalar_instruction operation), (scalar_result operation) as [[| | | |]|], operands as [|? [|? [|? ?]]];
          try discriminate; repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
          injection Es as <-; reflexivity.
      - destruct indices as [|idx1 [|? ?]]; try discriminate; destruct (lookup_param_buf_by_ssa (se_bufs s) view), (se_lookup_idx s idx1); try discriminate; injection Es as <-; reflexivity.
      - destruct indices as [|idx1 [|? ?]]; try discriminate; destruct (lookup_param_buf_by_ssa (se_bufs s) view), (se_lookup_idx s idx1), (se_lookup_float s value); try discriminate; injection Es as <-; reflexivity.
      - unfold step_float_instr in Es; destruct operation, operands as [|? [|? [|? [|? ?]]]];
          try discriminate; repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end;
          injection Es as <-; reflexivity. }
    rewrite (IH sm H); exact Hp. }
  rewrite Hparams_eq in Hsm.
  destruct (nth_error (se_params senv_iter) (ss_buf_pos st)) as [[osid [| | |ofmt ocs]]|] eqn:Eonth;
    try discriminate.
  rewrite Hst_fmt in Hsm.
  destruct (floating_format_eqb ofmt Binary32) eqn:Eof; [|discriminate];
    apply floating_format_eqb_spec in Eof; subst ofmt.
  destruct (renv_iter osid) as [[| | |ofmt2 oview]|] eqn:Eorv; try discriminate.
  destruct (eval_index_expr_rt iw renv_iter (ss_idx st)) as [oidx|] eqn:Eoidx; try discriminate.
  destruct (eval_bound_scalar_expr (se_params senv_iter) iw cfg (execution_access_context context)
              renv_iter mem_cur (ss_val st)) as [[vfmt vraw]|] eqn:Evval; try discriminate.
  destruct (floating_format_eqb ofmt2 Binary32 && floating_format_eqb vfmt Binary32) eqn:Efv; [|discriminate].
  apply Bool.andb_true_iff in Efv as [Hf2 Hv2];
    apply floating_format_eqb_spec in Hf2, Hv2; subst ofmt2 vfmt.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) mem_cur
              (FloatingMemrefBinding Binary32 oview) [Bits Index oidx]
              (FloatingBinding (FloatBits Binary32 vraw))) as [m_st| | | |] eqn:Emst;
    cbn [bind_execution] in Hsm; try discriminate; injection Hsm as <-.
  (* Link out_pbi to osid, oview, and out_decl *)
  destruct (lookup_param_buf_by_pos_in _ _ _ Eout_pbi) as [Hop_in Hop_pos].
  pose proof (sem_bufs_eq _ _ _ _ _ _ _ _ Hm) as Hbufs_eq.
  assert (Hop_sound : pbi_pos out_pbi = ss_buf_pos st /\ 0 < pbi_extent out_pbi /\
    exists cs0, nth_error (se_params senv_iter) (ss_buf_pos st) =
      Some (pbi_ssa_id out_pbi, FloatingMemrefType (pbi_format out_pbi) cs0)).
  { rewrite Hbufs_eq in Eout_pbi; exact (lookup_param_buf_by_pos_sound _ _ _ Eout_pbi). }
  destruct Hop_sound as [_ [_ [cs0 Hnth0]]].
  rewrite Eonth in Hnth0; injection Hnth0 as Hsid_eq _ _; subst osid.
  destruct (hbm_mem_state_rel_lookup_nth _ _ _ _ _ _ _ _ out_pbi Hrel0 Hop_in)
    as [k_out [out_decl [Hnk_d [Hnk_b Hcorr0]]]].
  destruct (hbm_mem_state_rel_lookup_nth _ _ _ _ _ _ _ _ out_pbi Hrel_cur Hop_in)
    as [k_out2 [out_decl2 [Hnk_d2 [Hnk_b2 Hcorr_cur]]]].
  destruct Hcorr0 as [Hoid0 [Honm0 [Hodt0 Hcr0]]].
  destruct (hbm_decl_shape out_decl) as [odr odc] eqn:Eosh.
  destruct Hcr0 as [Hodr [Hodc [Hoprod [oview0 [Hov0 [Hoext0 [Hostr0 Hold0]]]]]]].
  rewrite Hout_fmt in Hov0, Hold0.
  pose proof (Hext _ _ Hov0) as Hov_iter; rewrite Eorv in Hov_iter; injection Hov_iter as <-.
  (* Check out_decl shape = (rows, cols) from Hms *)
  assert (Hout_sp : exists d0, In d0 decls /\
    thd_buf_id d0 = ss_buf_pos st /\ thd_name d0 = tile_hbm_name (ss_buf_pos st) /\
    hbm_decl_shape d0 = (rows, cols)).
  { unfold elemwise_leaf_shape_specs in Hms; rewrite Hout_d, Hrows, Hcols in Hms.
    exact (Hms _ (or_introl eq_refl)). }
  destruct Hout_sp as [d0 [Hd0_in [_ [Hd0_nm Hd0_sh]]]].
  assert (Hdecl_eq : d0 = out_decl).
  { apply In_nth_error in Hd0_in as [i0 Hi0].
    assert (Hnm_eq : thd_name d0 = thd_name out_decl) by congruence.
    destruct (nodup_map_nth_eq thd_name decls i0 k_out d0 out_decl
                (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel0) Hi0 Hnk_d Hnm_eq) as [_ Heq]; exact Heq. }
  subst d0; rewrite Hd0_sh in Eosh; injection Eosh as <- <-.
  (* Check out_decl2 = out_decl *)
  assert (Hdecl2_eq : out_decl2 = out_decl).
  { destruct Hcorr_cur as [_ [Hnm2 _]].
    assert (Hnm_eq : thd_name out_decl2 = thd_name out_decl) by congruence.
    destruct (nodup_map_nth_eq thd_name decls k_out2 k_out out_decl2 out_decl
                (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel0) Hnk_d2 Hnk_d Hnm_eq) as [_ Heq]; exact Heq. }
  subst out_decl2.
  (* Compute oidx = Z.of_nat (r * cols + c) *)
  assert (Hoidx_val : oidx = Z.of_nat (r * cols + c)).
  { pose proof (nat_2d_index_lt_bound r c rows cols Hr Hc Hbd) as [Hb_rc _].
    unfold affine_matches in Hst_aff; destruct (index_expr_to_affine (ss_idx st)) as [aff|] eqn:Eaff; [|discriminate].
    pose proof (eval_index_expr_rt_mod_to_affine_sound iw renv_iter (ss_idx st) aff oidx Hst_ndiv Eaff Eoidx) as Hm_a.
    rewrite (affine_eqb_eval _ _ _ Hst_aff) in Hm_a.
    destruct is_2d eqn:E2d.
    - unfold eval_affine in Hm_a; cbn [fst snd eval_affine_terms eval_index_atom] in Hm_a.
      unfold renv_index_map in Hm_a; rewrite Hivr, (Hivc eq_refl) in Hm_a.
      replace (0 + (Z.of_nat cols * Z.of_nat r + (1 * Z.of_nat c + 0))) with (Z.of_nat (r * cols + c)) in Hm_a by lia.
      rewrite Hm_a; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hb_rc))))).
    - unfold eval_affine in Hm_a; cbn [fst snd eval_affine_terms eval_index_atom] in Hm_a.
      unfold renv_index_map in Hm_a; rewrite Hivr in Hm_a.
      specialize (H1d eq_refl); subst cols; replace c with 0%nat in * by lia.
      replace (0 + (1 * Z.of_nat r + 0)) with (Z.of_nat (r * 1 + 0)) in Hm_a by lia.
      rewrite Hm_a; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hb_rc))))). }
  (* Show load of out_view at (r, c) in mem_cur equals load in mem0 *)
  assert (Hmem_out_rc :
    eval_runtime_memref_load iw cfg (execution_access_context context) mem_cur
      (FloatingMemrefBinding Binary32 oview) [Bits Index (Z.of_nat (r * cols + c))] =
    eval_runtime_memref_load iw cfg (execution_access_context context) mem0
      (FloatingMemrefBinding Binary32 oview) [Bits Index (Z.of_nat (r * cols + c))]).
  { destruct Hcorr_cur as [_ [Hnmc [_ Hcrc]]]; rewrite Hd0_sh in Hcrc.
    destruct Hcrc as [_ [_ [_ [ovc [Hovc [_ [_ Holdc]]]]]]].
    rewrite Hout_fmt in Hovc, Holdc.
    rewrite Hov0 in Hovc; injection Hovc as <-.
    rewrite (Holdc r c Hr Hc), (Hold0 r c Hr Hc), Honm0, Hop_pos, Hhbm_rc; reflexivity. }
  assert (Hout_v : forall pbi, In pbi (se_bufs senv_iter) -> pbi_pos pbi = ss_buf_pos st ->
    renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding Binary32 oview)).
  { intros pbi Hpbi_in Hpbi_p.
    destruct (hbm_mem_state_rel_lookup_nth _ _ _ _ _ _ _ _ pbi Hrel0 Hpbi_in)
      as [k2 [d2 [Hnd2 [Hnb2 [Hid2 [Hnm2 _]]]]]].
    assert (Hnm_eq : thd_name d2 = thd_name out_decl) by congruence.
    destruct (nodup_map_nth_eq thd_name decls k2 k_out d2 out_decl
                (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel0) Hnd2 Hnk_d Hnm_eq) as [Hk_eq _].
    subst k2; rewrite Hnb2 in Hnk_b; injection Hnk_b as <-; exact Hov0. }
  assert (Hms_in : hbm_decls_match_specs decls
    (map (fun '(b, _, lk) =>
            match lk with
            | DlkFull => mk_tile_hbm_shape_spec b rows cols false
            | DlkRowBcast => mk_tile_hbm_shape_spec b rows 1%nat false
            | DlkColBcast => mk_tile_hbm_shape_spec b 1%nat cols false
            | DlkScalar => mk_tile_hbm_shape_spec b 1%nat 1%nat false
            end) (dedup_dag_loads raw_loads))).
  { intros sp Hin; apply Hms; unfold elemwise_leaf_shape_specs; right.
    rewrite Hrows, Hcols, Hlds; exact Hin. }
  destruct (eval_elemwise_expr_matches_hw (se_params senv_iter) iw cfg (execution_access_context context)
              renv0 renv_iter mem0 mem_cur hbm0 decls (se_bufs senv_iter)
              is_2d iv_r iv_c rows cols (ss_buf_pos st) oview r c (ss_val st) raw_loads
              Hrel0 Hbufs_eq Hext Hivr Hivc Hr Hc H1d Hbd Hmem_oth Hmem_out_rc Hout_v
              Hms_in Hchk Hex Hcol Binary32 vraw Evval) as [_ Hhw].
  exists vraw; split.
  - unfold elemwise_cell_hw_eval; rewrite H2d, Hivr_d, Hivc_d, Hcols, Hnorm_d; exact Hhw.
  - split.
    + rewrite Hoidx_val in Emst.
      pose proof (hbm_mem_state_rel_store_cell iw cfg (execution_access_context context)
                    renv0 mem_cur m_st hbm_cur decls (se_bufs senv_iter) k_out out_decl out_pbi
                    oview r c vraw Hrel_cur Hnk_d Hnk_b) as Hsc.
      rewrite Hout_fmt in Hsc; rewrite Hd0_sh in Hsc.
      specialize (Hsc Hov0 Hr Hc Emst).
      rewrite Honm0, Hop_pos in Hsc; exact Hsc.
    + intros pbi Hpbi_in v0 Hv0 Hpos_ne.
      assert (Halloc_ne : view_allocation v0 <> view_allocation oview).
      { pose proof (hmsr_non_aliasing _ _ _ _ _ _ _ _ Hrel0 pbi out_pbi v0 oview Hpbi_in Hop_in ltac:(congruence) Hv0) as Hna.
        rewrite Hout_fmt in Hna; exact (Hna Hov0). }
      assert (Hfrm : m_st (view_allocation v0) = mem_cur (view_allocation v0)).
      { rewrite runtime_store_erasure_equation in Emst; cbn [runtime_view_check runtime_view_layout] in Emst.
        destruct (typed_view_check _); [|discriminate].
        destruct (runtime_store_value _ _) as [c0| | | |]; cbn [bind_execution] in Emst; try discriminate.
        eapply eval_memref_store_frame_other; [exact Emst|exact Halloc_ne]. }
      rewrite Hfrm; apply (Hmem_oth pbi Hpbi_in v0 Hv0 Hpos_ne).
Qed.

(** Helper: run a 1D or 2D inner column [run_typed_for] over [c = c0..cols-1]. *)
Local Lemma se_keep_mem_independent_idemp : forall senv,
  se_keep_mem_independent (se_keep_mem_independent senv) = se_keep_mem_independent senv.
Proof.
  intro senv; unfold se_keep_mem_independent; cbn [se_params se_bufs se_idx se_float se_bool se_i32 se_stores].
  destruct (forallb (fun p => match scalar_expr_reads_raw (snd p) with [] => true | _ => false end) (se_float senv)) eqn:Ef;
    destruct (forallb (fun p => match bool_expr_reads_raw (snd p) with [] => true | _ => false end) (se_bool senv)) eqn:Eb;
    try rewrite Ef; try rewrite Eb; reflexivity.
Qed.

Local Lemma se_keep_mem_independent_bind_idx : forall senv iv ie,
  se_keep_mem_independent (se_bind_idx senv iv ie) =
  se_bind_idx (se_keep_mem_independent senv) iv ie.
Proof. intros; reflexivity. Qed.

(** Helper: run a 2D inner column [run_typed_for] over [c = c0..cols-1]. *)
Local Lemma eval_elemwise_col_for_exact :
  forall iw cfg context loop_fuel body_fuel renv0 renv_r mem0 hbm0 decls senv0 senv_end
         iv_r iv_c rows cols st raw_loads d r c0 mem_cur hbm_cur mem_end,
    let senv_r := se_bind_idx (se_keep_mem_independent senv0) iv_r (IdxVar iv_r) in
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem0 hbm0 decls (se_bufs senv_r) ->
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem_cur hbm_cur decls (se_bufs senv_r) ->
    (forall s v, renv0 s = Some v -> renv_r s = Some v) ->
    sym_env_matches iw cfg (execution_access_context context) renv_r renv_r mem_cur mem_cur senv_r ->
    renv_r iv_r = Some (ScalarBinding (Bits Index (Z.of_nat r))) ->
    (r < rows)%nat -> (c0 <= cols)%nat ->
    (Z.of_nat rows * Z.of_nat cols < tile_index_bound)%Z ->
    (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_cur nm = hbm0 nm) ->
    (forall r' c', ((r < r')%nat \/ (r' = r /\ (c0 <= c')%nat)) ->
       hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c' = hbm0 (tile_hbm_name (ss_buf_pos st)) r' c') ->
    (forall r' c', (r' < rows)%nat -> (c' < cols)%nat -> ((r' < r)%nat \/ (r' = r /\ (c' < c0)%nat)) ->
       elemwise_cell_hw_eval d hbm0 r' c' = Some (hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c')) ->
    (forall pbi, In pbi (se_bufs senv_r) ->
       forall v, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v) ->
       pbi_pos pbi <> ss_buf_pos st -> mem_cur (view_allocation v) = mem0 (view_allocation v)) ->
    instrs_loads_before_stores false (eld_body_instrs d) = true ->
    run_straight_instrs true (se_bind_idx senv_r iv_c (IdxVar iv_c))
      (eld_body_instrs d) = Some senv_end ->
    se_stores senv_end = [st] ->
    eld_is_2d d = true ->
    eld_rows d = rows ->
    eld_cols d = cols ->
    eld_iv_r d = iv_r ->
    eld_iv_c d = iv_c ->
    eld_out_buf d = ss_buf_pos st ->
    eld_expr_raw d = ss_val st ->
    eld_expr_norm d = ss_val st ->
    index_expr_no_divrem (ss_idx st) = true ->
    affine_matches (ss_idx st) (0, [(AtomVar iv_r, Z.of_nat cols); (AtomVar iv_c, 1)]) = true ->
    ss_buf_fmt st = Binary32 ->
    dag_expr_exact_lowerableb (ss_val st) = true ->
    collect_dag_loads true iv_r iv_c (Z.of_nat cols) (ss_val st) = Some raw_loads ->
    eld_loads d = dedup_dag_loads raw_loads ->
    check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv_r) rows cols TilePolicyExact = true ->
    hbm_decls_match_specs decls (elemwise_leaf_shape_specs d) ->
    (exists pbi, lookup_param_buf_by_pos (se_bufs senv_r) (ss_buf_pos st) = Some pbi /\
       pbi_format pbi = Binary32 /\ (rows * cols)%nat = Z.to_nat (pbi_extent pbi)) ->
    run_typed_for loop_fuel iw (runtime_arguments_check iw [])
      (fun iv_z carried m =>
         bind_execution (bind_runtime_values renv_r [iv_c] (ScalarBinding (make_bits iw Index iv_z) :: carried))
           (fun local =>
              eval_region_in_context body_fuel iw cfg context YieldExit []
                (region_prepend_instrs (eld_body_instrs d) (RegionEnd YieldExit [])) local m))
      (Z.of_nat c0) (Z.of_nat cols) 1 [] mem_cur = Returned ([], mem_end) ->
    exists hbm_end,
      hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem_end hbm_end decls (se_bufs senv_r) /\
      (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_end nm = hbm0 nm) /\
      (forall r' c', (r < r')%nat ->
         hbm_end (tile_hbm_name (ss_buf_pos st)) r' c' = hbm0 (tile_hbm_name (ss_buf_pos st)) r' c') /\
      (forall r' c', (r' < rows)%nat -> (c' < cols)%nat -> (r' <= r)%nat ->
         elemwise_cell_hw_eval d hbm0 r' c' = Some (hbm_end (tile_hbm_name (ss_buf_pos st)) r' c')) /\
      (forall pbi, In pbi (se_bufs senv_r) ->
         forall v, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v) ->
         pbi_pos pbi <> ss_buf_pos st -> mem_end (view_allocation v) = mem0 (view_allocation v)).
Proof.
  intros iw cfg context loop_fuel; induction loop_fuel as [|lf IH];
    intros body_fuel renv0 renv_r mem0 hbm0 decls senv0 senv_end iv_r iv_c rows cols st raw_loads d
      r c0 mem_cur hbm_cur mem_end senv_r
      Hrel0 Hrel_cur Hext Hm Hivr Hr Hc0 Hbd Hhbm_oth Hhbm_unt Hhbm_done Hmem_oth
      Hlbs Hrun Hstores H2d Hrows Hcols Hivr_d Hivc_d Hout_d Hraw_d Hnorm_d
      Hst_ndiv Hst_aff Hst_fmt Hex Hcol Hlds Hchk Hms Hout_pbi Hfor;
    cbn [run_typed_for] in Hfor.
  - destruct (Z.of_nat c0 <? Z.of_nat cols) eqn:Elt; [discriminate|].
    apply Z.ltb_ge in Elt; assert (Hc_eq : c0 = cols) by lia; subst c0.
    injection Hfor as <-; exists hbm_cur; split; [exact Hrel_cur|split; [exact Hhbm_oth|split; [|split; [|exact Hmem_oth]]]].
    + intros r' c' Hr'; apply Hhbm_unt; left; exact Hr'.
    + intros r' c' Hr' Hc' Hle; apply Hhbm_done; try assumption; lia.
  - destruct (Z.of_nat c0 <? Z.of_nat cols) eqn:Elt.
    + apply Z.ltb_lt in Elt; assert (Hc0_lt : (c0 < cols)%nat) by lia.
      destruct (signed_index_rangeb iw (Z.of_nat c0 + 1)); [|discriminate].
      cbn [bind_runtime_values] in Hfor.
      destruct (bind_fresh renv_r iv_c (ScalarBinding (make_bits iw Index (Z.of_nat c0))))
        as [renv_rc| | | |] eqn:Hbf; cbn [bind_execution] in Hfor; try discriminate.
      destruct (eval_region_in_context body_fuel iw cfg context YieldExit []
                  (region_prepend_instrs (eld_body_instrs d) (RegionEnd YieldExit []))
                  renv_rc mem_cur) as [[vs m_next]| | | |] eqn:Hev_b;
        cbn [check_typed_region_result bind_execution] in Hfor; try discriminate.
      destruct (runtime_arguments_check iw [] vs) eqn:Evs; [|discriminate];
        destruct vs; [|cbn in Evs; discriminate]; cbn [bind_execution] in Hfor.
      pose proof (nat_2d_index_lt_bound r c0 rows cols Hr Hc0_lt Hbd) as [_ [_ [Hb_c _]]].
      pose proof (small_nonneg_index_props iw (Z.of_nat c0) Hb_c) as [_ [_ [Hwf_c [Hn_c _]]]].
      unfold make_bits in Hbf; rewrite Hn_c in Hbf.
      assert (Hext_rc : forall s v, renv0 s = Some v -> renv_rc s = Some v).
      { intros s v Hs; destruct (Nat.eq_dec s iv_c) as [->|Hne].
        - unfold bind_fresh in Hbf; rewrite (Hext _ _ Hs) in Hbf; discriminate.
        - rewrite (bind_fresh_frame _ _ _ _ _ Hbf Hne); apply Hext; exact Hs. }
      assert (Hivr_rc : renv_rc iv_r = Some (ScalarBinding (Bits Index (Z.of_nat r)))).
      { destruct (Nat.eq_dec iv_r iv_c) as [->|Hne].
        - unfold bind_fresh in Hbf; rewrite Hivr in Hbf; discriminate.
        - rewrite (bind_fresh_frame _ _ _ _ _ Hbf Hne); exact Hivr. }
      assert (Hivc_rc : renv_rc iv_c = Some (ScalarBinding (Bits Index (Z.of_nat c0))))
        by (eapply bind_fresh_lookup; exact Hbf).
      pose proof (sym_env_matches_enter_iv iw cfg (execution_access_context context)
                    renv_r renv_r renv_rc mem_cur mem_cur mem_cur senv_r iv_c (Z.of_nat c0)
                    Hm Hbf Hwf_c) as Hm_rc.
      assert (Hsenv_idem : se_keep_mem_independent senv_r = senv_r)
        by (subst senv_r; rewrite se_keep_mem_independent_bind_idx, se_keep_mem_independent_idemp; reflexivity).
      rewrite Hsenv_idem in Hm_rc.
      destruct (eval_elemwise_body_step_exact iw cfg context body_fuel renv0 renv_rc mem0 mem_cur m_next
                  hbm0 hbm_cur decls (se_bind_idx senv_r iv_c (IdxVar iv_c))
                  senv_end true iv_r iv_c rows cols st raw_loads d r c0
                  Hrel0 Hrel_cur Hext_rc Hm_rc eq_refl Hivr_rc (fun _ => Hivc_rc)
                  Hr Hc0_lt (fun H => match Bool.diff_true_false H with end) Hbd
                  Hhbm_oth (Hhbm_unt r c0 (or_intror (conj eq_refl (Nat.le_refl c0))))
                  Hmem_oth Hlbs Hrun Hstores H2d Hrows Hcols Hivr_d Hivc_d Hout_d Hraw_d Hnorm_d
                  Hst_ndiv Hst_aff Hst_fmt Hex Hcol Hlds Hchk Hms Hout_pbi Hev_b)
        as [v [Hv_eq [Hrel_next Hmem_next]]].
      set (hbm_next := grid_map_set hbm_cur (tile_hbm_name (ss_buf_pos st))
             (fun r' c' => if Nat.eqb r' r && Nat.eqb c' c0 then v
                           else hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c')) in *.
      replace (Z.of_nat c0 + 1) with (Z.of_nat (S c0)) in Hfor by lia.
      assert (Hm_next : sym_env_matches iw cfg (execution_access_context context) renv_r renv_r m_next m_next senv_r).
      { rewrite <- Hsenv_idem.
        exact (sym_env_matches_keep_mem_independent iw cfg (execution_access_context context)
                 renv_r renv_r mem_cur mem_cur m_next senv_r Hm). }
      eapply (IH body_fuel renv0 renv_r mem0 hbm0 decls senv0 senv_end iv_r iv_c rows cols st raw_loads d
                r (S c0) m_next hbm_next mem_end
                Hrel0 Hrel_next Hext Hm_next Hivr Hr ltac:(lia) Hbd); try assumption.
      * intros nm Hne; subst hbm_next; unfold grid_map_set.
        destruct (String.eqb_spec nm (tile_hbm_name (ss_buf_pos st))); [congruence|apply Hhbm_oth; exact Hne].
      * intros r' c' Hrc; subst hbm_next; unfold grid_map_set; rewrite String.eqb_refl.
        destruct (Nat.eqb_spec r' r) as [->|]; [destruct (Nat.eqb_spec c' c0) as [->|]; [lia|]|];
          apply Hhbm_unt; lia.
      * intros r' c' Hr' Hc' Hord; subst hbm_next; unfold grid_map_set; rewrite String.eqb_refl.
        destruct (Nat.eqb_spec r' r) as [->|Hrn]; [destruct (Nat.eqb_spec c' c0) as [->|Hcn]|]; cbn [andb].
        -- exact Hv_eq.
        -- apply Hhbm_done; try assumption; lia.
        -- apply Hhbm_done; try assumption; lia.
    + apply Z.ltb_ge in Elt; assert (Hc_eq : c0 = cols) by lia; subst c0.
      injection Hfor as <-; exists hbm_cur; split; [exact Hrel_cur|split; [exact Hhbm_oth|split; [|split; [|exact Hmem_oth]]]].
      * intros r' c' Hr'; apply Hhbm_unt; left; exact Hr'.
      * intros r' c' Hr' Hc' Hle; apply Hhbm_done; try assumption; lia.
Qed.

(** Helper: run the outer row [run_typed_for] over [r = r0..rows-1] for either 1D or 2D elementwise leaf. *)
Local Lemma eval_elemwise_row_for_exact :
  forall iw cfg context loop_fuel body_fuel renv0 renv mem0 hbm0 decls senv
         iv_r rows cols st raw_loads d body r0 mem_cur hbm_cur mem_end,
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem0 hbm0 decls (se_bufs senv) ->
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem_cur hbm_cur decls (se_bufs senv) ->
    (forall s v, renv0 s = Some v -> renv s = Some v) ->
    sym_env_matches iw cfg (execution_access_context context) renv0 renv mem0 mem0 senv ->
    (r0 <= rows)%nat -> (0 < cols)%nat ->
    (Z.of_nat rows * Z.of_nat cols < tile_index_bound)%Z ->
    (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_cur nm = hbm0 nm) ->
    (forall r' c', (r0 <= r')%nat ->
       hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c' = hbm0 (tile_hbm_name (ss_buf_pos st)) r' c') ->
    (forall r' c', (r' < r0)%nat -> (c' < cols)%nat ->
       elemwise_cell_hw_eval d hbm0 r' c' = Some (hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c')) ->
    (forall pbi, In pbi (se_bufs senv) ->
       forall v, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v) ->
       pbi_pos pbi <> ss_buf_pos st -> mem_cur (view_allocation v) = mem0 (view_allocation v)) ->
    (* Either 2D inner loop or 1D straight body *)
    ((eld_is_2d d = true /\
      exists lo_c hi_c step_c iv_c inner_body senv_end,
        body = RegionDo (ForInstruction lo_c hi_c step_c iv_c [] [] [] [] inner_body) (RegionEnd YieldExit []) /\
        check_unit_for_bounds (se_bind_idx (se_keep_mem_independent senv) iv_r (IdxVar iv_r)) lo_c hi_c step_c = Some (Z.of_nat cols) /\
        split_straight_region inner_body = (eld_body_instrs d, RegionEnd YieldExit []) /\
        run_straight_instrs true
          (se_bind_idx (se_bind_idx (se_keep_mem_independent senv) iv_r (IdxVar iv_r)) iv_c (IdxVar iv_c))
          (eld_body_instrs d) = Some senv_end /\
        se_stores senv_end = [st] /\
        eld_iv_c d = iv_c /\
        affine_matches (ss_idx st) (0, [(AtomVar iv_r, Z.of_nat cols); (AtomVar iv_c, 1)]) = true /\
        collect_dag_loads true iv_r iv_c (Z.of_nat cols) (ss_val st) = Some raw_loads)
     \/
     (eld_is_2d d = false /\
      cols = 1%nat /\
      exists senv_end,
        split_straight_region body = (eld_body_instrs d, RegionEnd YieldExit []) /\
        run_straight_instrs true (se_bind_idx (se_keep_mem_independent senv) iv_r (IdxVar iv_r))
          (eld_body_instrs d) = Some senv_end /\
        se_stores senv_end = [st] /\
        eld_iv_c d = iv_r /\
        affine_matches (ss_idx st) (0, [(AtomVar iv_r, 1)]) = true /\
        collect_dag_loads false iv_r iv_r 1 (ss_val st) = Some raw_loads)) ->
    instrs_loads_before_stores false (eld_body_instrs d) = true ->
    eld_rows d = rows ->
    eld_cols d = cols ->
    eld_iv_r d = iv_r ->
    eld_out_buf d = ss_buf_pos st ->
    eld_expr_raw d = ss_val st ->
    eld_expr_norm d = ss_val st ->
    index_expr_no_divrem (ss_idx st) = true ->
    ss_buf_fmt st = Binary32 ->
    dag_expr_exact_lowerableb (ss_val st) = true ->
    eld_loads d = dedup_dag_loads raw_loads ->
    check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv) rows cols TilePolicyExact = true ->
    hbm_decls_match_specs decls (elemwise_leaf_shape_specs d) ->
    (exists pbi, lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) = Some pbi /\
       pbi_format pbi = Binary32 /\ (rows * cols)%nat = Z.to_nat (pbi_extent pbi)) ->
    run_typed_for loop_fuel iw (runtime_arguments_check iw [])
      (fun iv_z carried m =>
         bind_execution (bind_runtime_values renv [iv_r] (ScalarBinding (make_bits iw Index iv_z) :: carried))
           (fun local => eval_region_in_context body_fuel iw cfg context YieldExit [] body local m))
      (Z.of_nat r0) (Z.of_nat rows) 1 [] mem_cur = Returned ([], mem_end) ->
    exists hbm_end,
      hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem_end hbm_end decls (se_bufs senv) /\
      (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_end nm = hbm0 nm) /\
      (forall r' c', (r' < rows)%nat -> (c' < cols)%nat ->
         elemwise_cell_hw_eval d hbm0 r' c' = Some (hbm_end (tile_hbm_name (ss_buf_pos st)) r' c')).
Proof.
  intros iw cfg context loop_fuel; induction loop_fuel as [|lf IH];
    intros body_fuel renv0 renv mem0 hbm0 decls senv iv_r rows cols st raw_loads d body
      r0 mem_cur hbm_cur mem_end
      Hrel0 Hrel_cur Hext Hm Hr0 Hcpos Hbd Hhbm_oth Hhbm_unt Hhbm_done Hmem_oth
      Hshape Hlbs Hrows Hcols Hivr_d Hout_d Hraw_d Hnorm_d Hst_ndiv Hst_fmt Hex Hlds Hchk Hms Hout_pbi Hfor;
    cbn [run_typed_for] in Hfor.
  - destruct (Z.of_nat r0 <? Z.of_nat rows) eqn:Elt; [discriminate|].
    apply Z.ltb_ge in Elt; assert (Hr_eq : r0 = rows) by lia; subst r0.
    injection Hfor as <-; exists hbm_cur; split; [exact Hrel_cur|split; [exact Hhbm_oth|exact Hhbm_done]].
  - destruct (Z.of_nat r0 <? Z.of_nat rows) eqn:Elt.
    + apply Z.ltb_lt in Elt; assert (Hr0_lt : (r0 < rows)%nat) by lia.
      destruct (signed_index_rangeb iw (Z.of_nat r0 + 1)); [|discriminate].
      cbn [bind_runtime_values] in Hfor.
      destruct (bind_fresh renv iv_r (ScalarBinding (make_bits iw Index (Z.of_nat r0))))
        as [renv_r| | | |] eqn:Hbf; cbn [bind_execution] in Hfor; try discriminate.
      destruct (eval_region_in_context body_fuel iw cfg context YieldExit [] body renv_r mem_cur)
        as [[vs m_next]| | | |] eqn:Hev_b;
        cbn [check_typed_region_result bind_execution] in Hfor; try discriminate.
      destruct (runtime_arguments_check iw [] vs) eqn:Evs; [|discriminate];
        destruct vs; [|cbn in Evs; discriminate]; cbn [bind_execution] in Hfor.
      pose proof (nat_2d_index_lt_bound r0 0%nat rows cols Hr0_lt Hcpos Hbd) as [_ [Hb_r [_ _]]].
      pose proof (small_nonneg_index_props iw (Z.of_nat r0) Hb_r) as [_ [_ [Hwf_r [Hn_r _]]]].
      unfold make_bits in Hbf; rewrite Hn_r in Hbf.
      assert (Hext_r : forall s v, renv0 s = Some v -> renv_r s = Some v).
      { intros s v Hs; destruct (Nat.eq_dec s iv_r) as [->|Hne].
        - unfold bind_fresh in Hbf; rewrite (Hext _ _ Hs) in Hbf; discriminate.
        - rewrite (bind_fresh_frame _ _ _ _ _ Hbf Hne); apply Hext; exact Hs. }
      assert (Hivr_r : renv_r iv_r = Some (ScalarBinding (Bits Index (Z.of_nat r0))))
        by (eapply bind_fresh_lookup; exact Hbf).
      pose proof (sym_env_matches_enter_iv iw cfg (execution_access_context context)
                    renv0 renv renv_r mem0 mem0 mem_cur senv iv_r (Z.of_nat r0) Hm Hbf Hwf_r) as Hm_r.
      (* Step one row: either 2D inner loop or 1D single cell *)
      assert (Hrow_step : exists hbm_next,
        hbm_mem_state_rel iw cfg (execution_access_context context) renv0 m_next hbm_next decls (se_bufs senv) /\
        (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_next nm = hbm0 nm) /\
        (forall r' c', (S r0 <= r')%nat ->
           hbm_next (tile_hbm_name (ss_buf_pos st)) r' c' = hbm0 (tile_hbm_name (ss_buf_pos st)) r' c') /\
        (forall r' c', (r' < S r0)%nat -> (c' < cols)%nat ->
           elemwise_cell_hw_eval d hbm0 r' c' = Some (hbm_next (tile_hbm_name (ss_buf_pos st)) r' c')) /\
        (forall pbi, In pbi (se_bufs senv) ->
           forall v, renv0 (pbi_ssa_id pbi) = Some (FloatingMemrefBinding (pbi_format pbi) v) ->
           pbi_pos pbi <> ss_buf_pos st -> m_next (view_allocation v) = mem0 (view_allocation v))).
      { destruct Hshape as [[H2d [lo_c [hi_c [step_c [iv_c [inner_body [senv_end [Hbody [Hcb [Hsp [Hrun [Hst [Hivc_d [Haff Hcol]]]]]]]]]]]]]]
                          |[H1d [Hcols1 [senv_end [Hsp [Hrun [Hst [Hivc_d [Haff Hcol]]]]]]]]].
        - (* 2D inner loop *)
          subst body.
          destruct body_fuel as [|bf1]; cbn [eval_region_in_context] in Hev_b;
            destruct (check_execution_context iw context) as [[]|?| |?|?]; cbn [bind_execution] in Hev_b;
            try discriminate.
          destruct (eval_instruction_in_context iw cfg context bf1 (eval_region_in_context bf1 iw cfg context)
                      (ForInstruction lo_c hi_c step_c iv_c [] [] [] [] inner_body) renv_r mem_cur)
            as [[renv_after m_after]| | | |] eqn:Efor_c; cbn [bind_execution] in Hev_b; try discriminate.
          destruct bf1 as [|bf2]; cbn [eval_region_in_context] in Hev_b;
            destruct (check_execution_context iw context) as [[]|?| |?|?]; cbn [bind_execution] in Hev_b;
            try discriminate.
          cbn [exit_eqb check_runtime_region_result check_typed_region_result lookup_bindings bind_execution
               runtime_arguments_check] in Hev_b; injection Hev_b as <-.
          unfold eval_instruction_in_context in Efor_c;
            destruct (check_execution_context iw context) as [[]|?| |?|?]; cbn [bind_execution] in Efor_c;
            try discriminate.
          destruct (check_unit_for_bounds_sound _ _ _ _ _ _ _ _ _ _ _ _ Hm_r Hcb)
            as [_ [Hlo_c [Hst_c Hhi_c]]].
          assert (Hb_cols : 0 <= Z.of_nat cols < tile_index_bound).
          { assert (Hrc : (cols <= rows * cols)%nat) by (clear -Hr0_lt; nia).
            assert (Hz : Z.of_nat (rows * cols) < tile_index_bound) by (rewrite Nat2Z.inj_mul; exact Hbd).
            lia. }
          pose proof (small_nonneg_index_props iw (Z.of_nat cols) Hb_cols) as [_ [_ [_ [Hn_cols Hs_cols]]]].
          rewrite Hn_cols in Hhi_c.
          unfold lookup_scalar in Efor_c; rewrite Hlo_c, Hhi_c, Hst_c in Efor_c;
            cbn [lookup_bindings bind_execution length Nat.eqb andb] in Efor_c.
          unfold eval_runtime_for, eval_typed_for in Efor_c.
          destruct (scalar_arguments_check iw [Index; Index; Index] _ && runtime_arguments_check iw [] []) eqn:Esac;
            [|discriminate].
          pose proof (small_nonneg_index_props iw 0 ltac:(unfold tile_index_bound; cbn; lia)) as [_ [_ [_ [_ Hs_0]]]].
          pose proof (small_nonneg_index_props iw 1 ltac:(unfold tile_index_bound; cbn; lia)) as [_ [_ [_ [_ Hs_1]]]].
          rewrite Hs_0, Hs_cols, Hs_1 in Efor_c; cbn [Z.ltb] in Efor_c.
          unfold bind_instruction_results in Efor_c.
          destruct (run_typed_for (S bf2) iw (runtime_arguments_check iw []) _ 0 (Z.of_nat cols) 1 [] mem_cur)
            as [[vs_c m_c]| | | |] eqn:Erun_c; cbn [bind_execution] in Efor_c; try discriminate.
          destruct vs_c; cbn [bind_runtime_values bind_execution] in Efor_c; try discriminate;
            injection Efor_c as _ <-.
          rewrite (split_straight_region_reconstruct inner_body _ _ Hsp) in Erun_c.
          destruct (eval_elemwise_col_for_exact iw cfg context (S bf2) (S bf2) renv0 renv_r mem0 hbm0 decls
                      senv senv_end iv_r iv_c rows cols st raw_loads d r0 0%nat mem_cur hbm_cur _
                      Hrel0 Hrel_cur Hext_r Hm_r Hivr_r Hr0_lt ltac:(lia) Hbd
                      Hhbm_oth (fun r' c' Hrc => Hhbm_unt r' c' ltac:(lia))
                      (fun r' c' Hr' Hc' Hord => Hhbm_done r' c' ltac:(lia) Hc')
                      Hmem_oth Hlbs Hrun Hst H2d Hrows Hcols Hivr_d Hivc_d Hout_d Hraw_d Hnorm_d
                      Hst_ndiv Haff Hst_fmt Hex Hcol Hlds Hchk Hms Hout_pbi Erun_c)
            as [hbm_next [Hr_n [Ho_n [Hu_n [Hd_n Hm_n]]]]].
          exists hbm_next; split; [exact Hr_n|split; [exact Ho_n|split; [|split; [|exact Hm_n]]]].
          * intros r' c' Hr'; apply Hu_n; lia.
          * intros r' c' Hr' Hc'; apply Hd_n; lia.
        - (* 1D single cell body *)
          rewrite (split_straight_region_reconstruct body _ _ Hsp) in Hev_b.
          assert (Haff1 : affine_matches (ss_idx st)
            (if false then (0, [(AtomVar iv_r, Z.of_nat cols); (AtomVar iv_r, 1)])
             else (0, [(AtomVar iv_r, 1)])) = true) by exact Haff.
          assert (Hcol1 : collect_dag_loads false iv_r iv_r (Z.of_nat cols) (ss_val st) = Some raw_loads)
            by (rewrite Hcols1; exact Hcol).
          destruct (eval_elemwise_body_step_exact iw cfg context body_fuel renv0 renv_r mem0 mem_cur m_next
                      hbm0 hbm_cur decls (se_bind_idx (se_keep_mem_independent senv) iv_r (IdxVar iv_r))
                      senv_end false iv_r iv_r rows cols st raw_loads d r0 0%nat
                      Hrel0 Hrel_cur Hext_r Hm_r eq_refl Hivr_r (fun H => match Bool.diff_false_true H with end)
                      Hr0_lt Hcpos (fun _ => Hcols1) Hbd
                      Hhbm_oth (Hhbm_unt r0 0%nat (Nat.le_refl r0))
                      Hmem_oth Hlbs Hrun Hst H1d Hrows Hcols Hivr_d Hivc_d Hout_d Hraw_d Hnorm_d
                      Hst_ndiv Haff1 Hst_fmt Hex Hcol1 Hlds Hchk Hms Hout_pbi Hev_b)
            as [v [Hv_eq [Hrel_next Hmem_next]]].
          set (hbm_next := grid_map_set hbm_cur (tile_hbm_name (ss_buf_pos st))
                 (fun r' c' => if Nat.eqb r' r0 && Nat.eqb c' 0%nat then v
                               else hbm_cur (tile_hbm_name (ss_buf_pos st)) r' c')) in *.
          exists hbm_next; split; [exact Hrel_next|split; [|split; [|split; [|exact Hmem_next]]]].
          * intros nm Hne; subst hbm_next; unfold grid_map_set.
            destruct (String.eqb_spec nm (tile_hbm_name (ss_buf_pos st))); [congruence|apply Hhbm_oth; exact Hne].
          * intros r' c' Hr'; subst hbm_next; unfold grid_map_set; rewrite String.eqb_refl.
            destruct (Nat.eqb_spec r' r0); [lia|apply Hhbm_unt; lia].
          * intros r' c' Hr' Hc'; subst hbm_next; unfold grid_map_set; rewrite String.eqb_refl.
            replace c' with 0%nat by lia.
            destruct (Nat.eqb_spec r' r0) as [->|Hrn]; cbn [Nat.eqb andb].
            -- exact Hv_eq.
            -- apply Hhbm_done; lia. }
      destruct Hrow_step as [hbm_next [Hr_n [Ho_n [Hu_n [Hd_n Hm_n]]]]].
      replace (Z.of_nat r0 + 1) with (Z.of_nat (S r0)) in Hfor by lia.
      eapply (IH body_fuel renv0 renv mem0 hbm0 decls senv iv_r rows cols st raw_loads d body
                (S r0) m_next hbm_next mem_end
                Hrel0 Hr_n Hext Hm ltac:(lia) Hcpos Hbd Ho_n Hu_n Hd_n Hm_n
                Hshape Hlbs Hrows Hcols Hivr_d Hout_d Hraw_d Hnorm_d Hst_ndiv Hst_fmt Hex Hlds Hchk Hms Hout_pbi Hfor).
    + apply Z.ltb_ge in Elt; assert (Hr_eq : r0 = rows) by lia; subst r0.
      injection Hfor as <-; exists hbm_cur; split; [exact Hrel_cur|split; [exact Hhbm_oth|exact Hhbm_done]].
Qed.

(** ** Master Leaf 1 Exact Soundness Theorem
    Under [TilePolicyExact] and [tile_hw_exact_ieee], running the lowered tile
    statements preserves [hbm_mem_state_rel] bit-for-bit against
    [StructuredIR.eval_instruction_in_context] for the recognized 1D or 2D
    elementwise [ForInstruction]! *)
Theorem lower_elemwise_leaf_exact_sound :
  forall caps senv tid lo hi step iv body stmts d tid' specs
         iw cfg context fuel renv0 renv renv1 mem0 mem1 decls tst0 tst1,
    lower_elemwise_leaf caps TilePolicyExact senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat ->
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem0 (tes_hbm tst0) decls (se_bufs senv) ->
    hbm_decls_match_specs decls specs ->
    sym_env_matches iw cfg (execution_access_context context) renv0 renv mem0 mem0 senv ->
    eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lo hi step iv [] [] [] [] body) renv mem0 = Returned (renv1, mem1) ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    renv1 = renv /\
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem1 (tes_hbm tst1) decls (se_bufs senv).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs
    iw cfg context fuel renv0 renv renv1 mem0 mem1 decls tst0 tst1
    Hlow Htp Htf Hrel0 Hms Hm Hsrc Htile.
  unfold lower_elemwise_leaf in Hlow.
  destruct (recognize_elemwise_leaf TilePolicyExact senv lo hi step iv body) as [d0|] eqn:Erec; [|discriminate].
  set (has_rb := existsb (fun '(_, _, lk) => dag_load_kind_eqb lk DlkRowBcast) (eld_loads d0)) in *.
  set (col_tile := if has_rb then Nat.min (ttc_tile_p caps) (ttc_tile_f caps) else ttc_tile_f caps) in *.
  destruct (emit_elemwise_row_chunks TilePolicyExact d0
              (tile_peel_chunks (eld_rows d0) (ttc_tile_p caps))
              (tile_peel_chunks (eld_cols d0) col_tile) tid) as [[s_em t_em]|] eqn:Eem; [|discriminate].
  injection Hlow as <- <- <- <-.
  (* Unpack source ForInstruction *)
  unfold eval_instruction_in_context in Hsrc.
  destruct (check_execution_context iw context) as [[]|?| |?|?]; cbn [bind_execution] in Hsrc; try discriminate.
  (* Unpack recognize_elemwise_leaf *)
  unfold recognize_elemwise_leaf in Erec.
  destruct (check_unit_for_bounds senv lo hi step) as [r_z|] eqn:Erb; [|discriminate].
  destruct (r_z <? tile_index_bound) eqn:Er_bd; [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  apply Z.ltb_lt in Er_bd.
  destruct (check_unit_for_bounds_sound _ _ _ _ _ _ _ _ _ _ _ _ Hm Erb) as [Hr_pos [Hlo_r [Hst_r Hhi_r]]].
  pose proof (small_nonneg_index_props iw r_z ltac:(lia)) as [_ [_ [_ [Hn_rz Hs_rz]]]].
  rewrite Hn_rz in Hhi_r.
  unfold lookup_scalar in Hsrc; rewrite Hlo_r, Hhi_r, Hst_r in Hsrc;
    cbn [lookup_bindings bind_execution length Nat.eqb andb] in Hsrc.
  unfold eval_runtime_for, eval_typed_for in Hsrc.
  destruct (scalar_arguments_check iw [Index; Index; Index] _ && runtime_arguments_check iw [] []) eqn:Esac;
    [|discriminate].
  pose proof (small_nonneg_index_props iw 0 ltac:(unfold tile_index_bound; cbn; lia)) as [_ [_ [_ [_ Hs_0]]]].
  pose proof (small_nonneg_index_props iw 1 ltac:(unfold tile_index_bound; cbn; lia)) as [_ [_ [_ [_ Hs_1]]]].
  rewrite Hs_0, Hs_rz, Hs_1 in Hsrc; cbn [Z.ltb] in Hsrc.
  unfold bind_instruction_results in Hsrc.
  destruct (run_typed_for fuel iw (runtime_arguments_check iw []) _ 0 r_z 1 [] mem0)
    as [[vs_r m_r]| | | |] eqn:Erun_r; cbn [bind_execution] in Hsrc; try discriminate.
  destruct vs_r; cbn [bind_runtime_values bind_execution] in Hsrc; try discriminate;
    injection Hsrc as <- ->.
  split; [reflexivity|].
  (* Helper to finish from source final HBM + tile execution *)
  assert (Hfinish : forall rows cols st raw_loads,
    eld_rows d0 = rows -> eld_cols d0 = cols ->
    eld_out_buf d0 = ss_buf_pos st ->
    eld_loads d0 = dedup_dag_loads raw_loads ->
    check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv) rows cols TilePolicyExact = true ->
    (exists hbm_src,
       hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem1 hbm_src decls (se_bufs senv) /\
       (forall nm, nm <> tile_hbm_name (ss_buf_pos st) -> hbm_src nm = tes_hbm tst0 nm) /\
       (forall r c, (r < rows)%nat -> (c < cols)%nat ->
          elemwise_cell_hw_eval d0 (tes_hbm tst0) r c = Some (hbm_src (tile_hbm_name (ss_buf_pos st)) r c))) ->
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem1 (tes_hbm tst1) decls (se_bufs senv)).
  { intros rows cols st raw_loads Hr_eq Hc_eq Ho_eq Hl_eq Hchk [hbm_src [Hrel_src [Hsrc_oth Hsrc_rc]]].
    assert (Hct_pos : (0 < col_tile)%nat) by (subst col_tile; destruct has_rb; lia).
    assert (Hsafe : forall b fmt lk, In (b, fmt, lk) (eld_loads d0) -> b <> eld_out_buf d0 \/ lk = DlkFull).
    { intros b fmt lk Hin; rewrite Hl_eq in Hin; rewrite Ho_eq.
      unfold check_elemwise_loads_ok in Hchk; rewrite forallb_forall in Hchk.
      specialize (Hchk (b, fmt, lk) Hin); cbn [fst snd] in Hchk.
      destruct (lookup_param_buf_by_pos (se_bufs senv) b) as [pbi|]; [|discriminate].
      repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[_ Hno] _].
      apply Bool.orb_true_iff in Hno as [Hne|Hlk].
      - left; apply Bool.negb_true_iff in Hne; apply Nat.eqb_neq; exact Hne.
      - right; destruct lk; try discriminate; reflexivity. }
    destruct (eval_elemwise_row_chunks_exact d0 (tes_hbm tst0) 0%nat
                (tile_peel_chunks (eld_rows d0) (ttc_tile_p caps))
                (tile_peel_chunks (eld_cols d0) col_tile)
                tid s_em t_em tst0 tst1
                (tile_peel_chunks_ordered_from (eld_rows d0) (ttc_tile_p caps) Htp)
                (tile_peel_chunks_ordered_from (eld_cols d0) col_tile Hct_pos)
                Hsafe (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) Eem Htile)
      as [Ht_oth [_ Ht_win]].
    eapply hbm_mem_state_rel_hbm_ext; [exact Hrel_src|].
    intros decl Hdin r c Hr_d Hc_d.
    destruct (String.eqb_spec (thd_name decl) (tile_hbm_name (eld_out_buf d0))) as [Hnm_eq|Hnm_ne].
    - rewrite Hnm_eq, Ho_eq.
      (* Show hbm_decl_shape decl = (rows, cols) *)
      assert (Hout_sp : exists d_out, In d_out decls /\
        thd_buf_id d_out = eld_out_buf d0 /\ thd_name d_out = tile_hbm_name (eld_out_buf d0) /\
        hbm_decl_shape d_out = (rows, cols)).
      { unfold elemwise_leaf_shape_specs in Hms; rewrite Hr_eq, Hc_eq in Hms.
        exact (Hms _ (or_introl eq_refl)). }
      destruct Hout_sp as [d_out [Hdout_in [_ [Hdout_nm Hdout_sh]]]].
      assert (Heqd : decl = d_out).
      { apply In_nth_error in Hdin as [i1 Hi1]; apply In_nth_error in Hdout_in as [i2 Hi2].
        assert (Hn : thd_name decl = thd_name d_out) by congruence.
        destruct (nodup_map_nth_eq thd_name decls i1 i2 decl d_out
                    (hmsr_names_nodup _ _ _ _ _ _ _ _ Hrel0) Hi1 Hi2 Hn) as [_ Heq]; exact Heq. }
      subst d_out; rewrite Hdout_sh in Hr_d, Hc_d; cbn [fst snd] in Hr_d, Hc_d.
      destruct (tile_peel_chunks_complete (eld_rows d0) (ttc_tile_p caps) r Htp ltac:(lia))
        as [r_off [len_r [Hr_in Hr_rg]]].
      destruct (tile_peel_chunks_complete (eld_cols d0) col_tile c Hct_pos ltac:(lia))
        as [c_off [len_c [Hc_in Hc_rg]]].
      rewrite <- Ho_eq; apply (Ht_win r_off len_r c_off len_c Hr_in Hc_in r c _ Hr_rg Hc_rg).
      rewrite Ho_eq; exact (Hsrc_rc r c Hr_d Hc_d).
    - rewrite <- Ho_eq in Hsrc_oth; rewrite (Ht_oth _ Hnm_ne), (Hsrc_oth _ Hnm_ne); reflexivity. }
  (* Dispatch 2D vs 1D in recognize_elemwise_leaf *)
  set (senv_r := se_bind_idx (se_keep_mem_independent senv) iv (IdxVar iv)) in *.
  replace r_z with (Z.of_nat (Z.to_nat r_z)) in Erun_r by lia.
  replace 0%Z with (Z.of_nat 0%nat) in Erun_r by reflexivity.
  assert (H1d_branch : forall b0,
    (let '(instrs, tail) := split_straight_region b0 in
     match tail with
     | RegionEnd YieldExit [] =>
         if negb (instrs_loads_before_stores false instrs) then None
         else match run_straight_instrs true senv_r instrs with
              | Some senv_end =>
                  match se_stores senv_end with
                  | [st] =>
                      if index_expr_no_divrem (ss_idx st) &&
                         affine_matches (ss_idx st) (0, [(AtomVar iv, 1)]) then
                        let rows := Z.to_nat r_z in
                        let expr_raw := ss_val st in
                        let expr_norm := normalize_scalar_expr_for TilePolicyExact expr_raw in
                        let out_ok :=
                          match lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) with
                          | Some pbi =>
                              floating_format_eqb (pbi_format pbi) (ss_buf_fmt st) &&
                              Nat.eqb rows (Z.to_nat (pbi_extent pbi)) &&
                              (floating_format_eqb (ss_buf_fmt st) Binary32 &&
                               dag_expr_exact_lowerableb expr_raw)
                          | None => false
                          end in
                        if out_ok then
                          match collect_dag_loads false iv iv 1 expr_norm with
                          | Some raw_loads =>
                              let loads := dedup_dag_loads raw_loads in
                              if check_elemwise_loads_ok (ss_buf_pos st) loads (se_bufs senv) rows 1%nat TilePolicyExact then
                                Some (mk_elemwise_leaf_desc false rows 1%nat iv iv
                                        (ss_buf_pos st) (ss_buf_fmt st)
                                        expr_raw expr_norm loads instrs)
                              else None
                          | None => None
                          end
                        else None
                      else None
                  | _ => None
                  end
              | None => None
              end
     | _ => None
     end) = Some d0 ->
    run_typed_for fuel iw (runtime_arguments_check iw [])
      (fun iv0 carried m =>
         bind_execution (bind_runtime_values renv [iv] (ScalarBinding (make_bits iw Index iv0) :: carried))
           (fun local => eval_region_in_context fuel iw cfg context YieldExit [] b0 local m))
      (Z.of_nat 0) (Z.of_nat (Z.to_nat r_z)) 1 [] mem0 = Returned ([], mem1) ->
    hbm_mem_state_rel iw cfg (execution_access_context context) renv0 mem1 (tes_hbm tst1) decls (se_bufs senv)).
  { intros b0 Hrec1 Hfor1.
    destruct (split_straight_region b0) as [instrs tail] eqn:Esp.
    destruct tail as [[|] tids|]; try discriminate; destruct tids; try discriminate.
    destruct (instrs_loads_before_stores false instrs) eqn:Elbs; [|cbn in Hrec1; discriminate]; cbn [negb] in Hrec1.
    destruct (run_straight_instrs true senv_r instrs) as [senv_end|] eqn:Erun_s; [|discriminate].
    destruct (se_stores senv_end) as [|st [|? ?]] eqn:Ests; try discriminate.
    destruct (index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) (0, [(AtomVar iv, 1)])) eqn:Eaff; [|discriminate].
    apply Bool.andb_true_iff in Eaff as [Hndiv Haff].
    destruct (lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st)) as [opbi|] eqn:Eopbi; [|discriminate].
    cbn [normalize_scalar_expr_for] in Hrec1.
    destruct (floating_format_eqb (pbi_format opbi) (ss_buf_fmt st) &&
              (Z.to_nat r_z =? Z.to_nat (pbi_extent opbi))%nat &&
              (floating_format_eqb (ss_buf_fmt st) Binary32 && dag_expr_exact_lowerableb (ss_val st))) eqn:Eout_ok; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Eout_ok; destruct Eout_ok as [[Hpf Hpe] [Hsf Hex]].
    apply floating_format_eqb_spec in Hpf, Hsf; apply Nat.eqb_eq in Hpe.
    destruct (collect_dag_loads false iv iv 1 (ss_val st)) as [raw_loads|] eqn:Ecol; [|discriminate].
    destruct (check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv) (Z.to_nat r_z) 1%nat TilePolicyExact) eqn:Echk; [|discriminate].
    injection Hrec1 as <-.
    eapply (Hfinish (Z.to_nat r_z) 1%nat st raw_loads eq_refl eq_refl eq_refl eq_refl Echk).
    eapply (eval_elemwise_row_for_exact iw cfg context fuel fuel renv0 renv mem0 (tes_hbm tst0) decls senv
              iv (Z.to_nat r_z) 1%nat st raw_loads _ b0 0%nat mem0 (tes_hbm tst0) mem1
              Hrel0 Hrel0 (sem_env_ext _ _ _ _ _ _ _ _ Hm) Hm ltac:(lia) ltac:(lia) ltac:(lia)
              (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ H => ltac:(lia)) (fun _ _ _ _ _ => eq_refl)).
    - right; split; [reflexivity|split; [reflexivity|exists senv_end;
        cbn [eld_is_2d eld_rows eld_cols eld_iv_r eld_iv_c eld_out_buf eld_expr_raw eld_expr_norm eld_loads eld_body_instrs];
        split; [exact Esp | split; [exact Erun_s | split; [exact Ests |
          split; [reflexivity | split; [exact Haff | exact Ecol]]]]]]].
    - exact Elbs.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - exact Hndiv.
    - exact Hsf.
    - exact Hex.
    - reflexivity.
    - exact Echk.
    - exact Hms.
    - exists opbi; split; [exact Eopbi|split; [congruence|lia]].
    - exact Hfor1. }
  destruct body as [k ids | i1 next1];
    [exact (H1d_branch (RegionEnd k ids) Erec Erun_r)|].
  destruct i1 as [? ? ? | ? ? ? | ? ? ? | ? ? ? | ? ? ? | ? ? ? | ? ? ? | ? ? | ? ? ? ? ? |
                  lo_c hi_c step_c iv_c args_c init_c res_c tys_c inner_body | ? ? ? | ?];
    try (match goal with _ : context [RegionDo ?i next1] |- _ => exact (H1d_branch (RegionDo i next1) Erec Erun_r) end).
  destruct args_c, init_c, res_c, tys_c, next1 as [[|] ids_n |];
    try (match goal with H : context [split_straight_region ?b] |- _ => exact (H1d_branch b Erec Erun_r) end).
  destruct ids_n;
    try (match goal with H : context [split_straight_region ?b] |- _ => exact (H1d_branch b Erec Erun_r) end).
  (* 2D case *)
  destruct (check_unit_for_bounds senv_r lo_c hi_c step_c) as [c_z|] eqn:Ecb; [|discriminate].
  destruct ((c_z <? tile_index_bound) && (r_z * c_z <? tile_index_bound)) eqn:Ec_bd;
    [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  apply Bool.andb_true_iff in Ec_bd as [Ec_lt Erc_lt]; apply Z.ltb_lt in Ec_lt, Erc_lt.
  destruct (split_straight_region inner_body) as [instrs tail] eqn:Esp.
  destruct tail as [[|] tids|]; try discriminate; destruct tids; try discriminate.
  destruct (instrs_loads_before_stores false instrs) eqn:Elbs; [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  destruct (run_straight_instrs true (se_bind_idx senv_r iv_c (IdxVar iv_c)) instrs) as [senv_end|] eqn:Erun_s; [|discriminate].
  destruct (se_stores senv_end) as [|st [|? ?]] eqn:Ests; try discriminate.
  destruct (index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) (0, [(AtomVar iv, c_z); (AtomVar iv_c, 1)])) eqn:Eaff; [|discriminate].
  apply Bool.andb_true_iff in Eaff as [Hndiv Haff].
  destruct (lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st)) as [opbi|] eqn:Eopbi; [|discriminate].
  cbn [normalize_scalar_expr_for] in Erec.
  destruct (floating_format_eqb (pbi_format opbi) (ss_buf_fmt st) &&
            ((Z.to_nat r_z * Z.to_nat c_z)%nat =? Z.to_nat (pbi_extent opbi))%nat &&
            (floating_format_eqb (ss_buf_fmt st) Binary32 && dag_expr_exact_lowerableb (ss_val st))) eqn:Eout_ok; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Eout_ok; destruct Eout_ok as [[Hpf Hpe] [Hsf Hex]].
  apply floating_format_eqb_spec in Hpf, Hsf; apply Nat.eqb_eq in Hpe.
  destruct (collect_dag_loads true iv iv_c c_z (ss_val st)) as [raw_loads|] eqn:Ecol; [|discriminate].
  destruct (check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv) (Z.to_nat r_z) (Z.to_nat c_z) TilePolicyExact) eqn:Echk; [|discriminate].
  injection Erec as <-.
  assert (Hc_pos : (0 < c_z)%Z).
  { unfold check_unit_for_bounds in Ecb.
    destruct (se_lookup_const_idx senv_r lo_c), (se_lookup_const_idx senv_r hi_c), (se_lookup_const_idx senv_r step_c); try discriminate.
    destruct ((_ =? 0) && (_ =? 1) && (0 <? _)) eqn:Ec0; [|discriminate].
    repeat rewrite Bool.andb_true_iff in Ec0; destruct Ec0 as [_ Ec0]; apply Z.ltb_lt in Ec0; injection Ecb as <-; exact Ec0. }
  eapply (Hfinish (Z.to_nat r_z) (Z.to_nat c_z) st raw_loads eq_refl eq_refl eq_refl eq_refl Echk).
  eapply (eval_elemwise_row_for_exact iw cfg context fuel fuel renv0 renv mem0 (tes_hbm tst0) decls senv
            iv (Z.to_nat r_z) (Z.to_nat c_z) st raw_loads _ _ 0%nat mem0 (tes_hbm tst0) mem1
            Hrel0 Hrel0 (sem_env_ext _ _ _ _ _ _ _ _ Hm) Hm ltac:(lia) ltac:(lia) ltac:(lia)
            (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) (fun _ _ H => ltac:(lia)) (fun _ _ _ _ _ => eq_refl)).
  - left; split; [reflexivity|exists lo_c, hi_c, step_c, iv_c, inner_body, senv_end;
      cbn [eld_is_2d eld_rows eld_cols eld_iv_r eld_iv_c eld_out_buf eld_expr_raw eld_expr_norm eld_loads eld_body_instrs];
      split; [reflexivity | split; [replace (Z.of_nat (Z.to_nat c_z)) with c_z by lia; exact Ecb |
        split; [exact Esp | split; [exact Erun_s | split; [exact Ests |
          split; [reflexivity | split; [replace (Z.of_nat (Z.to_nat c_z)) with c_z by lia; exact Haff |
            replace (Z.of_nat (Z.to_nat c_z)) with c_z by lia; exact Ecol]]]]]]]].
  - exact Elbs.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - exact Hndiv.
  - exact Hsf.
  - exact Hex.
  - reflexivity.
  - exact Echk.
  - exact Hms.
  - exists opbi; split; [exact Eopbi|split; [congruence|exact Hpe]].
  - exact Erun_r.
Qed.

(** ** 2c'. Shared Bounded-Mode Operational Helpers & Leaf 1 Bounded Soundness *)

(** Layout-exactness property for a hardware model [hw]:
    transposes swap coordinates and row broadcasts replicate row 0.
    Satisfied by [tile_hw_exact_ieee] and by any conforming Trainium/TPU hardware model. *)
Definition bounded_tile_layout_hw_ok (hw : tile_hw_ops) : Prop :=
  (forall be dt rows cols g g_out,
     thw_transpose hw be dt rows cols g = Some g_out ->
     forall r c, (r < cols)%nat -> (c < rows)%nat -> g_out r c = g c r) /\
  (forall p f g r c,
     (r < p)%nat -> (c < f)%nat ->
     thw_bcast_row hw p f g r c = g 0%nat c).

Lemma tile_hw_exact_ieee_layout_ok : bounded_tile_layout_hw_ok tile_hw_exact_ieee.
Proof.
  split.
  - intros [] dt rows cols g g_out H r c Hr Hc; cbn in H; [injection H as <-; reflexivity | discriminate].
  - intros p f g r c Hr Hc; exact (tile_bcast_row_exact_spec p f g r c Hr Hc).
Qed.

(** Generic HBM window store operational lemma. *)
Local Lemma eval_hbm_store_window : forall hw tst src_tid r_off len_r c_off len_c bid hbm_nm tst',
  (0 < len_r)%nat -> (0 < len_c)%nat ->
  eval_tile_stmt hw tst
    (TsHbmStore
       (mk_tile_ref (TbrHbm bid hbm_nm)
          [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
           TisRange (TixConst (Z.of_nat c_off)) (TixConst (Z.of_nat (c_off + len_c)))])
       (tile_var_ref src_tid (tile_var_name src_tid)) len_r len_c) tst' ->
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_sbuf tst' = tes_sbuf tst /\
  tes_psum tst' = tes_psum tst /\
  (forall nm, nm <> hbm_nm -> tes_hbm tst' nm = tes_hbm tst nm) /\
  (forall r c,
     ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (c < c_off)%nat \/ (c_off + len_c <= c)%nat) ->
     tes_hbm tst' hbm_nm r c = tes_hbm tst hbm_nm r c) /\
  (forall r c,
     (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
     tes_hbm tst' hbm_nm r c = tes_sbuf tst (tile_var_name src_tid) (r - r_off)%nat (c - c_off)%nat).
Proof.
  intros hw tst src_tid r_off len_r c_off len_c bid hbm_nm tst' Hr Hc Hst.
  inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all eval_slice_axis eval_tix] in Hwr;
      assert (Hr_le : (0 <=? Z.of_nat r_off) && (Z.of_nat r_off <=? Z.of_nat (r_off + len_r)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      assert (Hc_le : (0 <=? Z.of_nat c_off) && (Z.of_nat c_off <=? Z.of_nat (c_off + len_c)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      rewrite Hr_le, Hc_le in Hwr;
      cbn [slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      rewrite !Nat2Z.id in Hwr;
      replace (Z.to_nat (Z.of_nat (r_off + len_r) - Z.of_nat r_off)) with len_r in Hwr by lia;
      replace (Z.to_nat (Z.of_nat (c_off + len_c) - Z.of_nat c_off)) with len_c in Hwr by lia;
      injection Hwr as <-
  end.
  repeat split.
  - intros nm Hne; cbn [tes_hbm hbm_set]; unfold grid_map_set.
    destruct (String.eqb_spec nm hbm_nm); [congruence | reflexivity].
  - intros r c Hout; cbn [tes_hbm hbm_set]; unfold grid_map_set; rewrite String.eqb_refl.
    assert (Hf : (((r_off <=? r)%nat && (r <? r_off + len_r)%nat) &&
                  ((c_off <=? c)%nat && (c <? c_off + len_c)%nat)) = false).
    { destruct Hout as [H1|[H2|[H3|H4]]];
        [rewrite (proj2 (Nat.leb_gt r_off r) H1); reflexivity
        |rewrite (proj2 (Nat.ltb_ge r (r_off + len_r)) H2), Bool.andb_false_r; reflexivity
        |rewrite (proj2 (Nat.leb_gt c_off c) H3), Bool.andb_false_r; reflexivity
        |rewrite (proj2 (Nat.ltb_ge c (c_off + len_c)) H4), !Bool.andb_false_r; reflexivity]. }
    rewrite Hf; reflexivity.
  - intros r c Hrb Hcb; cbn [tes_hbm hbm_set]; unfold grid_map_set; rewrite String.eqb_refl.
    assert (Ht : (((r_off <=? r)%nat && (r <? r_off + len_r)%nat) &&
                  ((c_off <=? c)%nat && (c <? c_off + len_c)%nat)) = true)
      by (repeat rewrite Bool.andb_true_iff; repeat split; [apply Nat.leb_le|apply Nat.ltb_lt|apply Nat.leb_le|apply Nat.ltb_lt]; lia).
    rewrite Ht; reflexivity.
Qed.

Local Lemma eval_sbuf_unary_step : forall hw tst dst_tid src_tid uop use_se p f tst',
  eval_tile_stmt hw tst
    (TsElemUnaryExact (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) uop use_se (Some (p, f))) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i j, (i < p)%nat -> (j < f)%nat ->
     thw_uop hw uop (tes_sbuf tst (tile_var_name src_tid) i j) = Some (tes_sbuf tst' (tile_var_name dst_tid) i j)).
Proof.
  intros hw tst dst_tid src_tid uop use_se p f tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hpw : grid_pointwise_ok _ _ _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt j f) Hj), !Nat.sub_0_r; cbn [andb];
        cbn [grid_pointwise_ok] in Hpw; exact (Hpw i j Hi Hj) ]
  end.
Qed.

Local Lemma eval_sbuf_binary_step : forall hw tst dst_tid lhs_tid rhs_tid bop p f tst',
  eval_tile_stmt hw tst
    (TsElemBinary (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref lhs_tid (tile_var_name lhs_tid))
       (tile_var_ref rhs_tid (tile_var_name rhs_tid)) bop (Some (p, f))) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i j, (i < p)%nat -> (j < f)%nat ->
     thw_bin_op hw bop (tes_sbuf tst (tile_var_name lhs_tid) i j) (tes_sbuf tst (tile_var_name rhs_tid) i j) =
     Some (tes_sbuf tst' (tile_var_name dst_tid) i j)).
Proof.
  intros hw tst dst_tid lhs_tid rhs_tid bop p f tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd1 : eval_ref_read _ (tile_var_ref lhs_tid _) = Some _,
    Hrd2 : eval_ref_read _ (tile_var_ref rhs_tid _) = Some _,
    Hpw : grid_pointwise_ok _ _ _,
    Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd1, Hrd2;
      cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd1, Hrd2;
      injection Hrd1 as <-; injection Hrd2 as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt j f) Hj), !Nat.sub_0_r; cbn [andb];
        cbn [grid_pointwise_ok] in Hpw; exact (Hpw i j Hi Hj) ]
  end.
Qed.

Local Lemma eval_sbuf_lut_step : forall hw tst dst_tid src_tid lop sc_opt dom_opt ve p f tst',
  eval_tile_stmt hw tst
    (TsElemLut (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) lop sc_opt dom_opt ve (Some (p, f))) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  exists sc_val,
    eval_tile_scalar_opt hw tst sc_opt = Some sc_val /\
    (forall i j, (i < p)%nat -> (j < f)%nat ->
       thw_lut_op hw lop sc_val (tes_sbuf tst (tile_var_name src_tid) i j) =
       Some (tes_sbuf tst' (tile_var_name dst_tid) i j)).
Proof.
  intros hw tst dst_tid src_tid lop sc_opt dom_opt ve p f tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hsc : eval_tile_scalar_opt _ _ _ = Some ?sv,
    Hpw : grid_pointwise_ok _ _ _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | exists sv; split; [exact Hsc|];
        intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt j f) Hj), !Nat.sub_0_r; cbn [andb];
        cbn [grid_pointwise_ok] in Hpw; exact (Hpw i j Hi Hj) ]
  end.
Qed.

Local Lemma eval_sbuf_row_reduce_step : forall hw tst dst_tid src_tid rop p f tst',
  eval_tile_stmt hw tst
    (TsRowReduce (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) rop 1%nat p f) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i, (i < p)%nat ->
     eval_reduce_list (thw_red_step hw rop)
       (map (fun j => tes_sbuf tst (tile_var_name src_tid) i j) (seq 0 f)) =
     Some (tes_sbuf tst' (tile_var_name dst_tid) i 0%nat)).
Proof.
  intros hw tst dst_tid src_tid rop p f tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hpw : grid_pointwise_ok _ _ _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | intros i Hi; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt 0%nat 1%nat) ltac:(lia)), !Nat.sub_0_r; cbn [andb];
        cbn [grid_pointwise_ok] in Hpw; exact (Hpw i 0%nat Hi ltac:(lia)) ]
  end.
Qed.

Local Lemma eval_sbuf_bcast_row_step : forall hw tst dst_tid src_tid p f dt tst',
  eval_tile_stmt hw tst
    (TsBroadcastRow (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) p f dt) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i j, (i < p)%nat -> (j < f)%nat ->
     tes_sbuf tst' (tile_var_name dst_tid) i j =
     thw_bcast_row hw p f (tes_sbuf tst (tile_var_name src_tid)) i j).
Proof.
  intros hw tst dst_tid src_tid p f dt tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt j f) Hj), !Nat.sub_0_r; reflexivity ]
  end.
Qed.

Local Lemma eval_sbuf_transpose_step : forall hw tst tb tn dst_tid src_tid rows cols dt be tst',
  eval_tile_stmt hw tst
    (TsTranspose tb tn (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) rows cols dt be) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  exists g_out,
    thw_transpose hw be dt rows cols (tes_sbuf tst (tile_var_name src_tid)) = Some g_out /\
    (forall i j, (i < cols)%nat -> (j < rows)%nat ->
       tes_sbuf tst' (tile_var_name dst_tid) i j = g_out i j).
Proof.
  intros hw tst tb tn dst_tid src_tid rows cols dt be tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Htr : thw_transpose _ _ _ _ _ _ = Some ?go,
    Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | exists go; split; [exact Htr|];
        intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i cols) Hi), (proj2 (Nat.ltb_lt j rows) Hj), !Nat.sub_0_r; reflexivity ]
  end.
Qed.

Local Lemma eval_sbuf_elem_scalar1_ref : forall hw tst dst_tid src_tid op0 ref_tid use_se p f tst',
  eval_tile_stmt hw tst
    (TsElemScalar (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) op0
       (TscRef (tile_var_ref ref_tid (tile_var_name ref_tid))) None use_se (Some (p, f))) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i j, (i < p)%nat -> (j < f)%nat ->
     thw_bin_op hw op0 (tes_sbuf tst (tile_var_name src_tid) i j) (tes_sbuf tst (tile_var_name ref_tid) i 0%nat) =
     Some (tes_sbuf tst' (tile_var_name dst_tid) i j)).
Proof.
  intros hw tst dst_tid src_tid op0 ref_tid use_se p f tst' Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hsc : eval_tile_scalar_row _ _ _ = Some _,
    Hpw : grid_pointwise_ok _ _ _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_tile_scalar_row, eval_ref_read in Hsc; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hsc; injection Hsc as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <-;
      repeat split;
      [ intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
          [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity]
      | intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl;
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt j f) Hj), !Nat.sub_0_r; cbn [andb];
        cbn [grid_pointwise_ok] in Hpw; exact (Hpw i j Hi Hj) ]
  end.
Qed.

Local Lemma eval_tile_scalar_row_const : forall hw st c fn,
  (match c with TscRef _ => False | _ => True end) ->
  eval_tile_scalar_row hw st c = Some fn ->
  exists v, eval_const_tile_scalar hw c = Some v /\ fn = fun _ => v.
Proof.
  intros hw st [] fn Hnr H; try contradiction;
    cbn [eval_tile_scalar_row eval_tile_scalar eval_const_tile_scalar] in *;
    match goal with
    | H0 : match ?x with Some _ => _ | None => None end = Some fn |- _ =>
        destruct x as [v|]; [injection H0 as <-; exists v; split; reflexivity | discriminate]
    end.
Qed.

Local Lemma eval_sbuf_elem_scalar2_const : forall hw tst dst_tid src_tid op0 c0 op1 c1 use_se p f tst',
  (forall st, eval_tile_scalar hw st c0 = eval_const_tile_scalar hw c0) ->
  (forall st, eval_tile_scalar hw st c1 = eval_const_tile_scalar hw c1) ->
  (match c0 with TscRef _ => False | _ => True end) ->
  (match c1 with TscRef _ => False | _ => True end) ->
  eval_tile_stmt hw tst
    (TsElemScalar (tile_var_ref dst_tid (tile_var_name dst_tid))
       (tile_var_ref src_tid (tile_var_name src_tid)) op0 c0 (Some (op1, c1)) use_se (Some (p, f))) tst' ->
  tes_hbm tst' = tes_hbm tst /\
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_psum tst' = tes_psum tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  exists v0 v1,
    eval_const_tile_scalar hw c0 = Some v0 /\
    eval_const_tile_scalar hw c1 = Some v1 /\
    (forall i j, (i < p)%nat -> (j < f)%nat ->
       exists mid,
         thw_bin_op hw op0 (tes_sbuf tst (tile_var_name src_tid) i j) v0 = Some mid /\
         thw_bin_op hw op1 mid v1 = Some (tes_sbuf tst' (tile_var_name dst_tid) i j)).
Proof.
  intros hw tst dst_tid src_tid op0 c0 op1 c1 use_se p f tst' _ _ Hnr0 Hnr1 Hst; inversion Hst; subst.
  match goal with Hrd : eval_ref_read _ _ = Some _ |- _ =>
    unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <- end.
  match goal with Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
    unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr; injection Hwr as <- end.
  match goal with
  | Hs0 : eval_tile_scalar_row _ _ c0 = Some _,
    Hs1 : eval_tile_scalar_row _ _ c1 = Some _ |- _ =>
      destruct (eval_tile_scalar_row_const _ _ _ _ Hnr0 Hs0) as [v0 [Ev0 ->]];
      destruct (eval_tile_scalar_row_const _ _ _ _ Hnr1 Hs1) as [v1 [Ev1 ->]]
  end.
  repeat split.
  - intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
    destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
      [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity].
  - exists v0, v1; split; [exact Ev0|split; [exact Ev1|]].
    intros i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
    cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i p) Hi), (proj2 (Nat.ltb_lt j f) Hj), !Nat.sub_0_r; cbn [andb].
    match goal with Hpw : grid_pointwise_ok _ _ _ |- _ =>
      cbn [grid_pointwise_ok] in Hpw; specialize (Hpw i j Hi Hj);
      destruct (thw_bin_op hw op0 _ v0) as [mid|]; [exists mid; split; [reflexivity | exact Hpw] | discriminate] end.
Qed.

(** Bounded-mode hardware evaluator for elementwise scalar DAGs over an arbitrary [hw : tile_hw_ops]. *)
Fixpoint eval_scalar_expr_hw_bounded (hw : tile_hw_ops)
    (read_load : nat -> index_expr -> option Z) (e : bound_scalar_expr) : option Z :=
  match e with
  | SEConstF Binary32 raw =>
      match fp32_raw_to_bounded_tile_scalar raw with
      | Some sc => eval_const_tile_scalar hw sc
      | None => None
      end
  | SELoad buf _ idx => read_load buf idx
  | SEConvert _ dst _ x =>
      match floating_format_to_tile_dtype dst, eval_scalar_expr_hw_bounded hw read_load x with
      | Some dt_dst, Some rx => thw_uop hw (TileUnaryCast dt_dst) rx
      | _, _ => None
      end
  | SEUnary op x =>
      match eval_scalar_expr_hw_bounded hw read_load x with
      | None => None
      | Some rx =>
          match op with
          | UnaryNeg => thw_uop hw TileUnaryNeg rx
          | UnaryAbs => thw_uop hw TileUnaryAbs rx
          | UnarySqrt => thw_uop hw TileUnarySqrt rx
          | UnaryExp => thw_lut_op hw TileLutExp None rx
          | UnaryRsqrt => thw_lut_op hw TileLutRsqrt None rx
          | UnaryRecip => thw_lut_op hw TileLutRecip None rx
          | UnarySilu => thw_lut_op hw TileLutSilu None rx
          | UnaryTanh => thw_lut_op hw TileLutTanh None rx
          | UnaryExpScaled sc_raw =>
              match fp32_raw_to_bounded_tile_scalar sc_raw with
              | Some sc =>
                  match eval_const_tile_scalar hw sc with
                  | Some sv => thw_lut_op hw TileLutExp (Some sv) rx
                  | None => None
                  end
              | None => None
              end
          | _ => None
          end
      end
  | SEBinary op a b =>
      match eval_scalar_expr_hw_bounded hw read_load a,
            eval_scalar_expr_hw_bounded hw read_load b with
      | Some ra, Some rb => thw_bin_op hw (bound_binary_to_tile_bin op) ra rb
      | _, _ => None
      end
  | SEFma a b c =>
      match eval_scalar_expr_hw_bounded hw read_load a,
            eval_scalar_expr_hw_bounded hw read_load b,
            eval_scalar_expr_hw_bounded hw read_load c with
      | Some ra, Some rb, Some rc =>
          match thw_bin_op hw TileBinMul ra rb with
          | Some prod => thw_bin_op hw TileBinAdd prod rc
          | None => None
          end
      | _, _, _ => None
      end
  | _ => None
  end.

Local Lemma eval_scalar_expr_hw_bounded_ext : forall hw rl1 rl2 e,
  (forall b idx, rl1 b idx = rl2 b idx) ->
  eval_scalar_expr_hw_bounded hw rl1 e = eval_scalar_expr_hw_bounded hw rl2 e.
Proof.
  intros hw rl1 rl2 e Hl.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    cbn; try reflexivity; try apply Hl.
  - rewrite IHx; reflexivity.
  - rewrite IHx; reflexivity.
  - rewrite IHa, IHb; reflexivity.
  - rewrite IHa, IHb, IHc; reflexivity.
Qed.

Definition elemwise_cell_hw_eval_with (hw : tile_hw_ops) (d : elemwise_leaf_desc)
    (hbm0 : string -> tile_grid) (r c : nat) : option Z :=
  eval_scalar_expr_hw_bounded hw
    (fun b idx =>
       match classify_load_index (eld_is_2d d) (eld_iv_r d) (eld_iv_c d)
               (Z.of_nat (eld_cols d)) idx with
       | Some lk => Some (load_kind_hbm_val hbm0 r c 0%nat 0%nat b lk)
       | None => None
       end)
    (eld_expr_norm d).

(** Operational HBM specification for a bounded-mode Leaf 1 elementwise leaf. *)
Definition elemwise_bounded_hbm_spec (hw : tile_hw_ops) (d : elemwise_leaf_desc)
    (hbm0 hbm1 : string -> tile_grid) : Prop :=
  (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> hbm1 nm = hbm0 nm) /\
  (forall r c, ((eld_rows d <= r)%nat \/ (eld_cols d <= c)%nat) ->
     hbm1 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c) /\
  (bounded_tile_layout_hw_ok hw ->
   forall r c v, (r < eld_rows d)%nat -> (c < eld_cols d)%nat ->
     elemwise_cell_hw_eval_with hw d hbm0 r c = Some v ->
     hbm1 (tile_hbm_name (eld_out_buf d)) r c = v).

Local Lemma emit_dag_input_load_gen_eval :
  forall hw r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    emit_dag_input_load r_off len_r c_off len_c b fmt lk tid = Some (stmts, tref, tids, tid') ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    (tid < tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    (forall t, (t < tid)%nat -> tes_sbuf tst1 (tile_var_name t) = tes_sbuf tst0 (tile_var_name t)) /\
    exists t_out,
      tref = tile_var_ref t_out (tile_var_name t_out) /\
      (tid <= t_out < tid')%nat /\
      (bounded_tile_layout_hw_ok hw ->
       forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
         tes_sbuf tst1 (tile_var_name t_out) i j = load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk).
Proof.
  intros hw r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' tst0 tst1 Hr Hc Hemit Hev.
  unfold emit_dag_input_load in Hemit.
  destruct (floating_format_to_tile_dtype fmt) as [dt|]; [|discriminate].
  destruct lk.
  - (* DlkFull *)
    injection Hemit as <- <- <- <-.
    step_noop Hev; step_stmt Hev s2 H2; step_nil Hev.
    destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hr Hc H2) as [Hh [Hfr Hval]].
    split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
    exists tid; split; [reflexivity|split; [lia|intros _; exact Hval]].
  - (* DlkRowBcast *)
    destruct (Nat.eqb len_c 1%nat) eqn:Ec1.
    + apply Nat.eqb_eq in Ec1; subst len_c.
      injection Hemit as <- <- <- <-.
      inversion Hev as [|? ? ? s1 ? H1 Hr1]; subst; inversion H1; subst.
      inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst; inversion Hr2; subst.
      destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r 1%nat _ _ _ Hr ltac:(lia) H2) as [Hh [Hfr Hval]].
      split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
      exists tid; split; [reflexivity|split; [lia|]].
      intros _ i j Hi Hj; replace j with 0%nat by lia; replace (0 + 0)%nat with 0%nat in Hval by lia; apply Hval; lia.
    + injection Hemit as <- <- <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
      step_noop Hev; step_stmt Hev s6 H6; step_noop Hev; step_stmt Hev s8 H8; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r 1%nat _ _ _ Hr ltac:(lia) H2) as [Hh2 [Hfr2 Hval2]].
      destruct (eval_sbuf_transpose_step _ _ _ _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [_ [Hfr4 [gt1 [Htr1 Hv4]]]]]]].
      destruct (eval_sbuf_bcast_row_step _ _ _ _ _ _ _ _ H6) as [Hh6 [_ [_ [_ [Hfr6 Hv6]]]]].
      destruct (eval_sbuf_transpose_step _ _ _ _ _ _ _ _ _ _ _ H8) as [Hh8 [_ [_ [_ [Hfr8 [gt2 [Htr2 Hv8]]]]]]].
      split; [lia|split; [congruence|split]].
      * intros t Ht; rewrite Hfr8 by lia; rewrite Hfr6 by lia; rewrite Hfr4 by lia; apply Hfr2; lia.
      * exists (S (S (S tid))); split; [reflexivity|split; [lia|]].
        intros [Hhtr Hhbc] i j Hi Hj.
        rewrite (Hv8 i j Hi Hj), (Hhtr _ _ _ _ _ _ Htr2 i j Hi Hj),
                (Hv6 j i Hj Hi), (Hhbc _ _ _ j i Hj Hi),
                (Hv4 0%nat i ltac:(lia) Hi), (Hhtr _ _ _ _ _ _ Htr1 0%nat i ltac:(lia) Hi).
        replace (0 + 0)%nat with 0%nat in Hval2 by lia; apply Hval2; lia.
  - (* DlkColBcast *)
    destruct (Nat.eqb len_r 1%nat) eqn:Er1.
    + apply Nat.eqb_eq in Er1; subst len_r.
      injection Hemit as <- <- <- <-.
      inversion Hev as [|? ? ? s1 ? H1 Hr1]; subst; inversion H1; subst.
      inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst; inversion Hr2; subst.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat c_off 1%nat len_c _ _ _ ltac:(lia) Hc H2) as [Hh [Hfr Hval]].
      split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
      exists tid; split; [reflexivity|split; [lia|]].
      intros _ i j Hi Hj; replace i with 0%nat by lia; apply Hval; lia.
    + injection Hemit as <- <- <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat c_off 1%nat len_c _ _ _ ltac:(lia) Hc H2) as [Hh2 [Hfr2 Hval2]].
      destruct (eval_sbuf_bcast_row_step _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [_ [Hfr4 Hv4]]]]].
      split; [lia|split; [congruence|split]].
      * intros t Ht; rewrite Hfr4 by lia; apply Hfr2; lia.
      * exists (S tid); split; [reflexivity|split; [lia|]].
        intros [_ Hhbc] i j Hi Hj.
        rewrite (Hv4 i j Hi Hj), (Hhbc _ _ _ i j Hi Hj); apply Hval2; lia.
  - (* DlkScalar *)
    destruct (Nat.eqb len_r 1%nat && Nat.eqb len_c 1%nat) eqn:Erc1.
    + apply Bool.andb_true_iff in Erc1 as [Er1 Ec1]; apply Nat.eqb_eq in Er1, Ec1; subst len_r len_c.
      injection Hemit as <- <- <- <-.
      inversion Hev as [|? ? ? s1 ? H1 Hr1]; subst; inversion H1; subst.
      inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst; inversion Hr2; subst.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat 0%nat 1%nat 1%nat _ _ _ ltac:(lia) ltac:(lia) H2) as [Hh [Hfr Hval]].
      split; [lia|split; [exact Hh|split; [intros t Ht; apply Hfr; lia|]]].
      exists tid; split; [reflexivity|split; [lia|]].
      intros _ i j Hi Hj; replace i with 0%nat by lia; replace j with 0%nat by lia; apply Hval; lia.
    + injection Hemit as <- <- <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat 0%nat 1%nat 1%nat _ _ _ ltac:(lia) ltac:(lia) H2) as [Hh2 [Hfr2 Hval2]].
      inversion H4; subst.
      match goal with Hx : eval_tile_scalar _ _ _ = Some _ |- _ =>
        unfold eval_tile_scalar, eval_ref_read in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hx; injection Hx as <- end.
      match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <- end.
      split; [lia|split; [cbn [tes_hbm sbuf_set]; exact Hh2|split]].
      * intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
        destruct (String.eqb_spec (tile_var_name t) (tile_var_name (S tid))) as [E|];
          [apply tile_var_name_inj in E; lia|apply Hfr2; lia].
      * exists (S tid); split; [reflexivity|split; [lia|]].
        intros _ i j Hi Hj; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj); cbn [andb].
        apply Hval2; lia.
Qed.

Local Lemma emit_dag_input_loads_gen_eval :
  forall hw r_off len_r c_off len_c loads tid stmts env tids tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    emit_dag_input_loads r_off len_r c_off len_c loads tid = Some (stmts, env, tids, tid') ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    (tid <= tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    (forall t, (t < tid)%nat -> tes_sbuf tst1 (tile_var_name t) = tes_sbuf tst0 (tile_var_name t)) /\
    forall b fmt lk tref,
      lookup_load_tile env b fmt lk = Some tref ->
      exists t_out,
        tref = tile_var_ref t_out (tile_var_name t_out) /\
        (tid <= t_out < tid')%nat /\
        (bounded_tile_layout_hw_ok hw ->
         forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
           tes_sbuf tst1 (tile_var_name t_out) i j = load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk).
Proof.
  intros hw r_off len_r c_off len_c loads; induction loads as [|[[b0 fmt0] lk0] rest IH];
    intros tid stmts env tids tid' tst0 tst1 Hr Hc Hemit Hev; cbn in Hemit.
  - injection Hemit as <- <- <- <-; inversion Hev; subst.
    split; [lia|split; [reflexivity|split; [intros; reflexivity|intros ? ? ? ? Hlu; discriminate]]].
  - destruct (emit_dag_input_load r_off len_r c_off len_c b0 fmt0 lk0 tid)
      as [[[[s1 tr1] t1] tid1]|] eqn:E1; [|discriminate].
    destruct (emit_dag_input_loads r_off len_r c_off len_c rest tid1)
      as [[[[s2 e2] t2] tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <- <- <-.
    apply eval_tile_stmts_app in Hev as [tst_mid [Hev1 Hev2]].
    destruct (emit_dag_input_load_gen_eval hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc E1 Hev1)
      as [Hlt1 [Hh1 [Hfr1 [tout1 [Htr1 [Hrg1 Hval1]]]]]].
    destruct (IH _ _ _ _ _ _ _ Hr Hc E2 Hev2) as [Hle2 [Hh2 [Hfr2 Hlu2]]].
    repeat split; [lia|congruence|intros t Ht; rewrite Hfr2 by lia; apply Hfr1; lia|].
    intros b fmt lk tref Hlu; cbn [lookup_load_tile] in Hlu.
    destruct (Nat.eqb b0 b && floating_format_eqb fmt0 fmt && dag_load_kind_eqb lk0 lk) eqn:Ekey.
    + repeat rewrite Bool.andb_true_iff in Ekey; destruct Ekey as [[Eb Ef] Ek].
      apply Nat.eqb_eq in Eb; apply floating_format_eqb_spec in Ef; apply dag_load_kind_eqb_spec in Ek;
        subst b0 fmt0 lk0; injection Hlu as <-.
      exists tout1; split; [exact Htr1|split; [lia|]].
      intros Hlay i j Hi Hj; rewrite Hfr2 by lia; apply Hval1; assumption.
    + destruct (Hlu2 b fmt lk tref Hlu) as [tout2 [Htr2 [Hrg2 Hval2]]].
      exists tout2; split; [exact Htr2|split; [lia|]].
      intros Hlay i j Hi Hj; rewrite (Hval2 Hlay i j Hi Hj), Hh1; reflexivity.
Qed.

Local Lemma compile_dag_expr_bounded_eval :
  forall hw is_2d iv_r iv_c cols_z r_off len_r c_off len_c load_env hbm0 e tid stmts out tids tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    (forall b fmt lk tref,
       lookup_load_tile load_env b fmt lk = Some tref ->
       exists t_in,
         tref = tile_var_ref t_in (tile_var_name t_in) /\
         (t_in < tid)%nat /\
         (bounded_tile_layout_hw_ok hw ->
          forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
            tes_sbuf tst0 (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b lk)) ->
    compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env e tid =
      Some (stmts, out, tids, tid') ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    (tid <= tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    (forall t, (t < tid)%nat -> tes_sbuf tst1 (tile_var_name t) = tes_sbuf tst0 (tile_var_name t)) /\
    exists t_out,
      out = tile_var_ref t_out (tile_var_name t_out) /\
      (t_out < tid')%nat /\
      (bounded_tile_layout_hw_ok hw ->
       forall i j v, (i < len_r)%nat -> (j < len_c)%nat ->
         eval_scalar_expr_hw_bounded hw
           (fun b idx =>
              match classify_load_index is_2d iv_r iv_c cols_z idx with
              | Some lk => Some (load_kind_hbm_val hbm0 r_off c_off i j b lk)
              | None => None
              end) e = Some v ->
         tes_sbuf tst1 (tile_var_name t_out) i j = v).
Proof.
  intros hw is_2d iv_r iv_c cols_z r_off len_r c_off len_c load_env hbm0 e.
  induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                  op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                  alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros tid stmts out tids tid' tst0 tst1 Hr Hc Hloads Hcomp Hev;
    cbn [compile_dag_expr] in Hcomp; try discriminate.
  - (* SEConstF *)
    destruct fmt; try discriminate.
    destruct (fp32_raw_to_bounded_tile_scalar raw) as [sc|] eqn:Esc; [|discriminate].
    injection Hcomp as <- <- <- <-.
    destruct (fp32_raw_to_bounded_tile_scalar_valid raw sc Esc) as [_ [Hsc _]].
    step_noop Hev; step_stmt Hev s2 H2; step_nil Hev.
    inversion H2; subst.
    match goal with Hx : eval_tile_scalar _ _ sc = Some ?v0 |- _ => rewrite Hsc in Hx end.
    match goal with Hx : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_write in Hx; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hx; injection Hx as <- end.
    split; [lia|split; [reflexivity|split]].
    + intros t Ht; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
      destruct (String.eqb_spec (tile_var_name t) (tile_var_name tid)) as [E|];
        [apply tile_var_name_inj in E; lia|reflexivity].
    + exists tid; split; [reflexivity|split; [lia|]].
      intros _ i j v0 Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval; rewrite Esc in Heval.
      cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
      cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_r) Hi), (proj2 (Nat.ltb_lt j len_c) Hj); cbn [andb].
      congruence.
  - (* SELoad *)
    destruct (classify_load_index is_2d iv_r iv_c cols_z idx) as [lk|] eqn:Elk; [|discriminate].
    destruct (lookup_load_tile load_env buf fmt lk) as [tref|] eqn:Etr; [|discriminate].
    injection Hcomp as <- <- <- <-; inversion Hev; subst.
    destruct (Hloads buf fmt lk tref Etr) as [tin [Htr [Hlt Hval]]].
    split; [lia|split; [reflexivity|split; [intros; reflexivity|]]].
    exists tin; split; [exact Htr|split; [exact Hlt|]].
    intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval.
    rewrite Elk in Heval; injection Heval as <-; apply Hval; assumption.
  - (* SEConvert *)
    destruct (floating_format_to_tile_dtype dst) as [dt_dst|] eqn:Edt; [|discriminate].
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env x tid)
      as [[[[sx rx] tx] tid1]|] eqn:Ex; [|discriminate].
    injection Hcomp as <- <- <- <-.
    apply eval_tile_stmts_app in Hev as [smid [Hevx Hev_end]].
    destruct (IHx tid sx rx tx tid1 tst0 smid Hr Hc Hloads Ex Hevx)
      as [Hle1 [Hh1 [Hfr1 [tx_id [Hrx [Hlt_x Hval_x]]]]]].
    subst rx.
    step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end.
    destruct (eval_sbuf_unary_step _ _ _ _ _ _ _ _ _ H2) as [Hh2 [_ [_ [_ [Hfr2 Hu2]]]]].
    split; [lia|split; [congruence|split]].
    + intros t Ht; rewrite Hfr2 by lia; apply Hfr1; lia.
    + exists tid1; split; [reflexivity|split; [lia|]].
      intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval; rewrite Edt in Heval.
      destruct (eval_scalar_expr_hw_bounded hw _ x) as [vx|] eqn:Evx; [|discriminate].
      specialize (Hu2 i j Hi Hj); rewrite (Hval_x Hlay i j vx Hi Hj Evx) in Hu2; congruence.
  - (* SEUnary *)
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env x tid)
      as [[[[sx rx] tx] tid1]|] eqn:Ex; [|discriminate].
    destruct op; try discriminate.
    all: try (injection Hcomp as <- <- <- <-;
      apply eval_tile_stmts_app in Hev as [smid [Hevx Hev_end]];
      destruct (IHx tid sx rx tx tid1 tst0 smid Hr Hc Hloads Ex Hevx)
        as [Hle1 [Hh1 [Hfr1 [tx_id [Hrx [Hlt_x Hval_x]]]]]]; subst rx;
      step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end;
      first [
        destruct (eval_sbuf_unary_step _ _ _ _ _ _ _ _ _ H2) as [Hh2 [_ [_ [_ [Hfr2 Hu2]]]]];
        split; [lia|split; [congruence|split; [intros t Ht; rewrite Hfr2 by lia; apply Hfr1; lia|]]];
        exists tid1; split; [reflexivity|split; [lia|]];
        intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval;
        destruct (eval_scalar_expr_hw_bounded hw _ x) as [vx|] eqn:Evx; [|discriminate];
        specialize (Hu2 i j Hi Hj); rewrite (Hval_x Hlay i j vx Hi Hj Evx) in Hu2; congruence
      | destruct (eval_sbuf_lut_step _ _ _ _ _ _ _ _ _ _ _ H2) as [Hh2 [_ [_ [_ [Hfr2 [sv [Hsv Hlut2]]]]]]];
        cbn [eval_tile_scalar_opt] in Hsv; injection Hsv as <-;
        split; [lia|split; [congruence|split; [intros t Ht; rewrite Hfr2 by lia; apply Hfr1; lia|]]];
        exists tid1; split; [reflexivity|split; [lia|]];
        intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval;
        destruct (eval_scalar_expr_hw_bounded hw _ x) as [vx|] eqn:Evx; [|discriminate];
        specialize (Hlut2 i j Hi Hj); rewrite (Hval_x Hlay i j vx Hi Hj Evx) in Hlut2; congruence ]).
    (* UnaryExpScaled *)
    match goal with
    | H0 : match fp32_raw_to_bounded_tile_scalar ?sr with Some _ => _ | None => None end = Some _ |- _ =>
        destruct (fp32_raw_to_bounded_tile_scalar sr) as [sc|] eqn:Esc; [|discriminate];
        injection H0 as <- <- <- <-;
        destruct (fp32_raw_to_bounded_tile_scalar_valid sr sc Esc) as [_ [Hsc_eq _]]
    end.
    apply eval_tile_stmts_app in Hev as [smid [Hevx Hev_end]].
    destruct (IHx tid sx rx tx tid1 tst0 smid Hr Hc Hloads Ex Hevx)
      as [Hle1 [Hh1 [Hfr1 [tx_id [Hrx [Hlt_x Hval_x]]]]]]; subst rx.
    step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end.
    destruct (eval_sbuf_lut_step _ _ _ _ _ _ _ _ _ _ _ H2) as [Hh2 [_ [_ [_ [Hfr2 [sv [Hsv Hlut2]]]]]]].
    cbn [eval_tile_scalar_opt] in Hsv; rewrite Hsc_eq in Hsv.
    destruct (eval_const_tile_scalar hw sc) as [sv0|] eqn:Esv0; [|discriminate]; injection Hsv as <-.
    split; [lia|split; [congruence|split; [intros t Ht; rewrite Hfr2 by lia; apply Hfr1; lia|]]].
    exists tid1; split; [reflexivity|split; [lia|]].
    intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval.
    destruct (eval_scalar_expr_hw_bounded hw _ x) as [vx|] eqn:Evx; [|discriminate].
    rewrite Esc, Esv0 in Heval.
    specialize (Hlut2 i j Hi Hj); rewrite (Hval_x Hlay i j vx Hi Hj Evx) in Hlut2; congruence.
  - (* SEBinary *)
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env a tid)
      as [[[[sa ra] ta] tid1]|] eqn:Ea; [|discriminate].
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env b tid1)
      as [[[[sb rb] tb] tid2]|] eqn:Eb; [|discriminate].
    injection Hcomp as <- <- <- <-.
    apply eval_tile_stmts_app in Hev as [smid1 [Heva Hev_rest]].
    apply eval_tile_stmts_app in Hev_rest as [smid2 [Hevb Hev_end]].
    destruct (IHa tid sa ra ta tid1 tst0 smid1 Hr Hc Hloads Ea Heva)
      as [Hle1 [Hh1 [Hfr1 [ta_id [Hra [Hlt_a Hval_a]]]]]].
    assert (Hloads1 : forall b0 fmt0 lk0 tref,
      lookup_load_tile load_env b0 fmt0 lk0 = Some tref ->
      exists t_in,
        tref = tile_var_ref t_in (tile_var_name t_in) /\
        (t_in < tid1)%nat /\
        (bounded_tile_layout_hw_ok hw ->
         forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
           tes_sbuf smid1 (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b0 lk0)).
    { intros b0 fmt0 lk0 tref Hlu; destruct (Hloads b0 fmt0 lk0 tref Hlu) as [tin [Htr [Hlt Hval]]].
      exists tin; repeat split; [exact Htr|lia|intros Hlay i j Hi Hj; rewrite Hfr1 by lia; apply Hval; assumption]. }
    destruct (IHb tid1 sb rb tb tid2 smid1 smid2 Hr Hc Hloads1 Eb Hevb)
      as [Hle2 [Hh2 [Hfr2 [tb_id [Hrb [Hlt_b Hval_b]]]]]].
    subst ra rb.
    step_noop Hev_end; step_stmt Hev_end s2 H2; step_nil Hev_end.
    destruct (eval_sbuf_binary_step _ _ _ _ _ _ _ _ _ H2) as [Hh3 [_ [_ [_ [Hfr3 Hb3]]]]].
    split; [lia|split; [congruence|split]].
    + intros t Ht; rewrite Hfr3 by lia; rewrite Hfr2 by lia; apply Hfr1; lia.
    + exists tid2; split; [reflexivity|split; [lia|]].
      intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval.
      destruct (eval_scalar_expr_hw_bounded hw _ a) as [va|] eqn:Eva; [|discriminate].
      destruct (eval_scalar_expr_hw_bounded hw _ b) as [vb|] eqn:Evb; [|discriminate].
      specialize (Hb3 i j Hi Hj).
      rewrite (Hfr2 ta_id Hlt_a), (Hval_a Hlay i j va Hi Hj Eva), (Hval_b Hlay i j vb Hi Hj Evb) in Hb3.
      congruence.
  - (* SEFma *)
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env a tid)
      as [[[[sa ra] ta] tid1]|] eqn:Ea; [|discriminate].
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env b tid1)
      as [[[[sb rb] tb] tid2]|] eqn:Eb; [|discriminate].
    destruct (compile_dag_expr TilePolicyBounded is_2d iv_r iv_c cols_z len_r len_c load_env c tid2)
      as [[[[sc rc] tc] tid3]|] eqn:Ec; [|discriminate].
    injection Hcomp as <- <- <- <-.
    apply eval_tile_stmts_app in Hev as [smid1 [Heva Hev_r1]].
    apply eval_tile_stmts_app in Hev_r1 as [smid2 [Hevb Hev_r2]].
    apply eval_tile_stmts_app in Hev_r2 as [smid3 [Hevc Hev_end]].
    destruct (IHa tid sa ra ta tid1 tst0 smid1 Hr Hc Hloads Ea Heva)
      as [Hle1 [Hh1 [Hfr1 [ta_id [Hra [Hlt_a Hval_a]]]]]].
    assert (Hloads1 : forall b0 fmt0 lk0 tref,
      lookup_load_tile load_env b0 fmt0 lk0 = Some tref ->
      exists t_in, tref = tile_var_ref t_in (tile_var_name t_in) /\ (t_in < tid1)%nat /\
        (bounded_tile_layout_hw_ok hw -> forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
           tes_sbuf smid1 (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b0 lk0)).
    { intros b0 fmt0 lk0 tref Hlu; destruct (Hloads b0 fmt0 lk0 tref Hlu) as [tin [Htr [Hlt Hval]]].
      exists tin; repeat split; [exact Htr|lia|intros Hlay i j Hi Hj; rewrite Hfr1 by lia; apply Hval; assumption]. }
    destruct (IHb tid1 sb rb tb tid2 smid1 smid2 Hr Hc Hloads1 Eb Hevb)
      as [Hle2 [Hh2 [Hfr2 [tb_id [Hrb [Hlt_b Hval_b]]]]]].
    assert (Hloads2 : forall b0 fmt0 lk0 tref,
      lookup_load_tile load_env b0 fmt0 lk0 = Some tref ->
      exists t_in, tref = tile_var_ref t_in (tile_var_name t_in) /\ (t_in < tid2)%nat /\
        (bounded_tile_layout_hw_ok hw -> forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
           tes_sbuf smid2 (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b0 lk0)).
    { intros b0 fmt0 lk0 tref Hlu; destruct (Hloads1 b0 fmt0 lk0 tref Hlu) as [tin [Htr [Hlt Hval]]].
      exists tin; repeat split; [exact Htr|lia|intros Hlay i j Hi Hj; rewrite Hfr2 by lia; apply Hval; assumption]. }
    destruct (IHc tid2 sc rc tc tid3 smid2 smid3 Hr Hc Hloads2 Ec Hevc)
      as [Hle3 [Hh3 [Hfr3 [tc_id [Hrc [Hlt_c Hval_c]]]]]].
    subst ra rb rc.
    step_noop Hev_end; step_stmt Hev_end s2 H2; step_noop Hev_end; step_stmt Hev_end s4 H4; step_nil Hev_end.
    destruct (eval_sbuf_binary_step _ _ _ _ _ _ _ _ _ H2) as [Hh_p [_ [_ [_ [Hfr_p Hb_p]]]]].
    destruct (eval_sbuf_binary_step _ _ _ _ _ _ _ _ _ H4) as [Hh_o [_ [_ [_ [Hfr_o Hb_o]]]]].
    split; [lia|split; [congruence|split]].
    + intros t Ht; rewrite Hfr_o by lia; rewrite Hfr_p by lia; rewrite Hfr3 by lia; rewrite Hfr2 by lia; apply Hfr1; lia.
    + exists (S tid3); split; [reflexivity|split; [lia|]].
      intros Hlay i j v Hi Hj Heval; cbn [eval_scalar_expr_hw_bounded] in Heval.
      destruct (eval_scalar_expr_hw_bounded hw _ a) as [va|] eqn:Eva; [|discriminate].
      destruct (eval_scalar_expr_hw_bounded hw _ b) as [vb|] eqn:Evb; [|discriminate].
      destruct (eval_scalar_expr_hw_bounded hw _ c) as [vc|] eqn:Evc; [|discriminate].
      destruct (thw_bin_op hw TileBinMul va vb) as [vp|] eqn:Evp; [|discriminate].
      specialize (Hb_p i j Hi Hj).
      rewrite (Hfr3 ta_id ltac:(lia)), (Hfr2 ta_id Hlt_a), (Hval_a Hlay i j va Hi Hj Eva),
              (Hfr3 tb_id Hlt_b), (Hval_b Hlay i j vb Hi Hj Evb), Evp in Hb_p; injection Hb_p as Hvp.
      specialize (Hb_o i j Hi Hj).
      rewrite (Hfr_p tc_id ltac:(lia)), (Hval_c Hlay i j vc Hi Hj Evc), <- Hvp in Hb_o; congruence.
Qed.

Local Lemma eval_elemwise_chunk_bounded :
  forall hw d hbm0 r_off len_r c_off len_c tid stmts tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < len_c)%nat ->
    (forall b fmt lk,
       In (b, fmt, lk) (eld_loads d) ->
       forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
         load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk =
         load_kind_hbm_val hbm0 r_off c_off i j b lk) ->
    emit_elemwise_chunk TilePolicyBounded d r_off len_r c_off len_c tid = Some (stmts, tid') ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst1 nm = tes_hbm tst0 nm) /\
    (forall r c,
       ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (c < c_off)%nat \/ (c_off + len_c <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c) /\
    (bounded_tile_layout_hw_ok hw ->
     forall r c v,
       (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
       elemwise_cell_hw_eval_with hw d hbm0 r c = Some v ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c = v).
Proof.
  intros hw d hbm0 r_off len_r c_off len_c tid stmts tid' tst0 tst1 Hr Hc Hagree Hemit Hev.
  unfold emit_elemwise_chunk in Hemit.
  destruct (emit_dag_input_loads r_off len_r c_off len_c (eld_loads d) tid)
    as [[[[s_ld lenv] tids_in] tid1]|] eqn:Eld; [|discriminate].
  destruct (compile_dag_expr TilePolicyBounded (eld_is_2d d) (eld_iv_r d) (eld_iv_c d)
              (Z.of_nat (eld_cols d)) len_r len_c lenv (eld_expr_norm d) tid1)
    as [[[[s_ex out_ref] tids_ex] tid2]|] eqn:Eex; [|discriminate].
  injection Hemit as <- <-.
  apply eval_tile_stmts_app in Hev as [tst_ld [Hev_ld Hev_r1]].
  apply eval_tile_stmts_app in Hev_r1 as [tst_ex [Hev_ex Hev_r2]].
  inversion Hev_r2 as [|? ? ? tst_st ? Hst Hev_fr]; subst.
  apply eval_tile_frees_noop in Hev_fr; subst tst1.
  destruct (emit_dag_input_loads_gen_eval hw _ _ _ _ _ _ _ _ _ _ _ _ Hr Hc Eld Hev_ld)
    as [Hle1 [Hh1 [Hfr1 Hlu1]]].
  assert (Hlu_in : forall b fmt lk tref,
    lookup_load_tile lenv b fmt lk = Some tref -> In (b, fmt, lk) (eld_loads d)).
  { clear -Eld. revert tid s_ld lenv tids_in tid1 Eld.
    induction (eld_loads d) as [|[[b0 f0] k0] rest IH]; intros tid s lenv ti tid1 H b fmt lk tref Hlu;
      cbn in H; [injection H as <- <- <- <-; discriminate|].
    destruct (emit_dag_input_load _ _ _ _ _ _ _ _) as [[[[? ?] ?] ?]|]; [|discriminate].
    destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[? ?] ?] ?]|] eqn:E2; [|discriminate].
    injection H as <- <- <- <-; cbn in Hlu.
    destruct (Nat.eqb b0 b && floating_format_eqb f0 fmt && dag_load_kind_eqb k0 lk) eqn:Ek.
    - repeat rewrite Bool.andb_true_iff in Ek; destruct Ek as [[Eb Ef] Ek].
      apply Nat.eqb_eq in Eb; apply floating_format_eqb_spec in Ef; apply dag_load_kind_eqb_spec in Ek; subst; left; reflexivity.
    - right; eapply IH; [exact E2|exact Hlu]. }
  assert (Hloads_ok : forall b fmt lk tref,
    lookup_load_tile lenv b fmt lk = Some tref ->
    exists t_in, tref = tile_var_ref t_in (tile_var_name t_in) /\ (t_in < tid1)%nat /\
      (bounded_tile_layout_hw_ok hw -> forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
         tes_sbuf tst_ld (tile_var_name t_in) i j = load_kind_hbm_val hbm0 r_off c_off i j b lk)).
  { intros b fmt lk tref Hlu; destruct (Hlu1 b fmt lk tref Hlu) as [tin [Htr [Hrg Hval]]].
    exists tin; repeat split; [exact Htr|lia|intros Hlay i j Hi Hj; rewrite (Hval Hlay i j Hi Hj); apply (Hagree b fmt lk (Hlu_in _ _ _ _ Hlu) i j Hi Hj)]. }
  destruct (compile_dag_expr_bounded_eval hw _ _ _ _ _ _ _ _ _ hbm0 _ _ _ _ _ _ _ _ Hr Hc Hloads_ok Eex Hev_ex)
    as [Hle2 [Hh2 [Hfr2 [tout [Hout [Hlt_out Hval_out]]]]]].
  subst out_ref.
  destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hr Hc Hst) as [_ [_ [_ [_ [Ho [Hout_w Hin_w]]]]]].
  repeat split.
  - intros nm Hne; rewrite (Ho nm Hne), Hh2, Hh1; reflexivity.
  - intros r c Hrc; rewrite (Hout_w r c Hrc), Hh2, Hh1; reflexivity.
  - intros Hlay r c v Hrb Hcb Heval; rewrite (Hin_w r c Hrb Hcb).
    apply (Hval_out Hlay (r - r_off)%nat (c - c_off)%nat v ltac:(lia) ltac:(lia)).
    unfold elemwise_cell_hw_eval_with in Heval; rewrite <- Heval.
    apply eval_scalar_expr_hw_bounded_ext; intros b idx.
    destruct (classify_load_index _ _ _ _ idx) as [lk|]; [|reflexivity].
    f_equal; rewrite load_kind_hbm_val_shift;
      replace (r_off + (r - r_off))%nat with r by lia;
      replace (c_off + (c - c_off))%nat with c by lia; reflexivity.
Qed.

Local Lemma eval_elemwise_col_chunks_bounded :
  forall hw d hbm0 r_off len_r c_lo cs tid stmts tid' tst0 tst1,
    (0 < len_r)%nat ->
    chunks_ordered_from c_lo cs ->
    (forall c_off len_c, In (c_off, len_c) cs -> (c_off + len_c <= eld_cols d)%nat) ->
    (forall b fmt lk, In (b, fmt, lk) (eld_loads d) -> b <> eld_out_buf d \/ lk = DlkFull) ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    (forall r c, (r_off <= r < r_off + len_r)%nat -> (c_lo <= c)%nat ->
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c) ->
    emit_elemwise_col_chunks TilePolicyBounded d r_off len_r cs tid = Some (stmts, tid') ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (c < c_lo)%nat \/ (eld_cols d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c) /\
    (bounded_tile_layout_hw_ok hw ->
     forall c_off len_c, In (c_off, len_c) cs ->
       forall r c v, (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
         elemwise_cell_hw_eval_with hw d hbm0 r c = Some v ->
         tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c = v).
Proof.
  intros hw d hbm0 r_off len_r c_lo cs; revert c_lo.
  induction cs as [|[c_off len_c] rest IH];
    intros c_lo tid stmts tid' tst0 tst1 Hr Hord Hbd Hsafe Hother Huntouch Hemit Hev; cbn in Hemit, Hord.
  - injection Hemit as <- <-; inversion Hev; subst.
    split; [exact Hother|split; [intros; reflexivity|intros _ ? ? Hin; inversion Hin]].
  - destruct Hord as [Hlc [Hle Hord_rest]].
    assert (Hbd1 : (c_off + len_c <= eld_cols d)%nat) by (apply Hbd; left; reflexivity).
    assert (Hbd_r : forall co lc, In (co, lc) rest -> (co + lc <= eld_cols d)%nat)
      by (intros co lc Hin; apply Hbd; right; exact Hin).
    destruct (emit_elemwise_chunk TilePolicyBounded d r_off len_r c_off len_c tid) as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_col_chunks TilePolicyBounded d r_off len_r rest tid1) as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hagree1 : forall b fmt lk, In (b, fmt, lk) (eld_loads d) ->
      forall i j, (i < len_r)%nat -> (j < len_c)%nat ->
        load_kind_hbm_val (tes_hbm tst0) r_off c_off i j b lk =
        load_kind_hbm_val hbm0 r_off c_off i j b lk).
    { intros b fmt lk Hin i j Hi Hj.
      destruct (Hsafe b fmt lk Hin) as [Hnb| ->].
      - assert (Hnm : tile_hbm_name b <> tile_hbm_name (eld_out_buf d))
          by (intro Hq; apply Hnb; apply tile_hbm_name_inj; exact Hq).
        destruct lk; unfold load_kind_hbm_val; rewrite Hother by exact Hnm; reflexivity.
      - unfold load_kind_hbm_val; destruct (Nat.eq_dec b (eld_out_buf d)) as [->|Hnb];
          [apply Huntouch; lia | rewrite Hother; [reflexivity|intro Hq; apply Hnb; apply tile_hbm_name_inj; exact Hq]]. }
    destruct (eval_elemwise_chunk_bounded hw d hbm0 r_off len_r c_off len_c tid s1 tid1 tst0 tst_m
                Hr Hlc Hagree1 E1 Hev1) as [Ho1 [Hout1 Hwin1]].
    assert (Ho_m : forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst_m nm = hbm0 nm)
      by (intros nm Hne; rewrite Ho1 by exact Hne; apply Hother; exact Hne).
    assert (Hu_m : forall r c, (r_off <= r < r_off + len_r)%nat -> (c_off + len_c <= c)%nat ->
      tes_hbm tst_m (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c)
      by (intros r c Hrb Hcb; rewrite Hout1 by lia; apply Huntouch; lia).
    destruct (IH (c_off + len_c)%nat tid1 s2 tid2 tst_m tst1 Hr Hord_rest Hbd_r Hsafe Ho_m Hu_m E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    split; [exact Ho2 | split].
    + intros r c Hrc; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros Hlay co lc [Heq|Hin] r c v Hrb Hcb Heval.
      * inversion Heq; subst co lc; rewrite Hout2 by lia; apply Hwin1; assumption.
      * apply (Hwin2 Hlay co lc Hin r c v Hrb Hcb Heval).
Qed.

Local Lemma eval_elemwise_row_chunks_bounded :
  forall hw d hbm0 r_lo rs cs tid stmts tid' tst0 tst1,
    chunks_ordered_from r_lo rs ->
    chunks_ordered_from 0%nat cs ->
    (forall r_off len_r, In (r_off, len_r) rs -> (r_off + len_r <= eld_rows d)%nat) ->
    (forall c_off len_c, In (c_off, len_c) cs -> (c_off + len_c <= eld_cols d)%nat) ->
    (forall b fmt lk, In (b, fmt, lk) (eld_loads d) -> b <> eld_out_buf d \/ lk = DlkFull) ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    (forall r c, (r_lo <= r)%nat ->
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c) ->
    emit_elemwise_row_chunks TilePolicyBounded d rs cs tid = Some (stmts, tid') ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    (forall nm, nm <> tile_hbm_name (eld_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_lo)%nat \/ (eld_rows d <= r)%nat \/ (eld_cols d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c =
       tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c) /\
    (bounded_tile_layout_hw_ok hw ->
     forall r_off len_r c_off len_c,
       In (r_off, len_r) rs -> In (c_off, len_c) cs ->
       forall r c v, (r_off <= r < r_off + len_r)%nat -> (c_off <= c < c_off + len_c)%nat ->
         elemwise_cell_hw_eval_with hw d hbm0 r c = Some v ->
         tes_hbm tst1 (tile_hbm_name (eld_out_buf d)) r c = v).
Proof.
  intros hw d hbm0 r_lo rs; revert r_lo.
  induction rs as [|[r_off len_r] rest IH];
    intros r_lo cs tid stmts tid' tst0 tst1 Hord_r Hord_c Hbd_r Hbd_c Hsafe Hother Huntouch Hemit Hev;
    cbn in Hemit, Hord_r.
  - injection Hemit as <- <-; inversion Hev; subst.
    split; [exact Hother|split; [intros; reflexivity|intros _ ? ? ? ? Hin; inversion Hin]].
  - destruct Hord_r as [Hlr [Hle Hord_rest]].
    assert (Hbd1 : (r_off + len_r <= eld_rows d)%nat) by (apply Hbd_r; left; reflexivity).
    assert (Hbd_rr : forall ro lr, In (ro, lr) rest -> (ro + lr <= eld_rows d)%nat)
      by (intros ro lr Hin; apply Hbd_r; right; exact Hin).
    destruct (emit_elemwise_col_chunks TilePolicyBounded d r_off len_r cs tid) as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_row_chunks TilePolicyBounded d rest cs tid1) as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hu1 : forall r c, (r_off <= r < r_off + len_r)%nat -> (0 <= c)%nat ->
      tes_hbm tst0 (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c)
      by (intros r c Hrb _; apply Huntouch; lia).
    destruct (eval_elemwise_col_chunks_bounded hw d hbm0 r_off len_r 0%nat cs tid s1 tid1 tst0 tst_m
                Hlr Hord_c Hbd_c Hsafe Hother Hu1 E1 Hev1) as [Ho1 [Hout1 Hwin1]].
    assert (Hu_m : forall r c, (r_off + len_r <= r)%nat ->
      tes_hbm tst_m (tile_hbm_name (eld_out_buf d)) r c = hbm0 (tile_hbm_name (eld_out_buf d)) r c)
      by (intros r c Hrb; rewrite Hout1 by lia; apply Huntouch; lia).
    destruct (IH (r_off + len_r)%nat cs tid1 s2 tid2 tst_m tst1 Hord_rest Hord_c Hbd_rr Hbd_c Hsafe Ho1 Hu_m E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    repeat split; [exact Ho2| |].
    + intros r c Hr; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros Hlay ro lr co lc [Heq|Hin] Hc_in r c v Hrb Hcb Heval.
      * inversion Heq; subst ro lr; rewrite Hout2 by lia; apply (Hwin1 Hlay co lc Hc_in r c v Hrb Hcb Heval).
      * apply (Hwin2 Hlay ro lr co lc Hin Hc_in r c v Hrb Hcb Heval).
Qed.

(** Genuine bounded-mode operational soundness for Leaf 1 ([lower_elemwise_leaf]):
    connects [eval_tile_stmts hw tst0 stmts tst1] on the ACTUAL emitted statements to
    full HBM buffer/coordinate framing and exact [elemwise_cell_hw_eval_with] evaluation! *)
Theorem lower_elemwise_leaf_bounded_sound :
  forall caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1,
    lower_elemwise_leaf caps TilePolicyBounded senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    elemwise_bounded_hbm_spec hw d (tes_hbm tst0) (tes_hbm tst1).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1 Hlow Htp Htf Hev.
  unfold lower_elemwise_leaf in Hlow.
  destruct (recognize_elemwise_leaf TilePolicyBounded senv lo hi step iv body) as [d0|] eqn:Erec; [|discriminate].
  set (has_rb := existsb (fun '(_, _, lk) => dag_load_kind_eqb lk DlkRowBcast) (eld_loads d0)) in *.
  set (col_tile := if has_rb then Nat.min (ttc_tile_p caps) (ttc_tile_f caps) else ttc_tile_f caps) in *.
  destruct (emit_elemwise_row_chunks TilePolicyBounded d0
              (tile_peel_chunks (eld_rows d0) (ttc_tile_p caps))
              (tile_peel_chunks (eld_cols d0) col_tile) tid) as [[s_em t_em]|] eqn:Eem; [|discriminate].
  injection Hlow as <- <- <- <-.
  assert (Hct_pos : (0 < col_tile)%nat) by (subst col_tile; destruct has_rb; lia).
  assert (Hsafe : forall b fmt lk, In (b, fmt, lk) (eld_loads d0) -> b <> eld_out_buf d0 \/ lk = DlkFull).
  { assert (Hchk : check_elemwise_loads_ok (eld_out_buf d0) (eld_loads d0) (se_bufs senv) (eld_rows d0) (eld_cols d0) TilePolicyBounded = true).
    { clear -Erec. unfold recognize_elemwise_leaf in Erec.
      assert (H1d : forall b rz,
        (match split_straight_region b with
         | (instrs, RegionEnd YieldExit []) =>
             if negb (instrs_loads_before_stores false instrs) then None
             else match run_straight_instrs true (se_bind_idx (se_keep_mem_independent senv) iv (IdxVar iv)) instrs with
                  | Some senv_end =>
                      match se_stores senv_end with
                      | [st] =>
                          if index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) (0, [(AtomVar iv, 1)]) then
                            if match lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) with
                               | Some pbi =>
                                   floating_format_eqb (pbi_format pbi) (ss_buf_fmt st) &&
                                   Nat.eqb (Z.to_nat rz) (Z.to_nat (pbi_extent pbi)) &&
                                   match floating_format_to_tile_dtype (ss_buf_fmt st) with Some _ => true | None => false end
                               | None => false
                               end then
                              match collect_dag_loads false iv iv 1 (normalize_scalar_expr_for TilePolicyBounded (ss_val st)) with
                              | Some raw_loads =>
                                  if check_elemwise_loads_ok (ss_buf_pos st) (dedup_dag_loads raw_loads) (se_bufs senv) (Z.to_nat rz) 1%nat TilePolicyBounded then
                                    Some (mk_elemwise_leaf_desc false (Z.to_nat rz) 1%nat iv iv (ss_buf_pos st) (ss_buf_fmt st)
                                            (ss_val st) (normalize_scalar_expr_for TilePolicyBounded (ss_val st)) (dedup_dag_loads raw_loads) instrs)
                                  else None
                              | None => None
                              end
                            else None
                          else None
                      | _ => None
                      end
                  | None => None
                  end
         | _ => None
         end) = Some d0 ->
        check_elemwise_loads_ok (eld_out_buf d0) (eld_loads d0) (se_bufs senv) (eld_rows d0) (eld_cols d0) TilePolicyBounded = true).
      { intros b rz Hb.
        destruct (split_straight_region b) as [instrs [k [|? ?]|? ?]]; try discriminate; destruct k; try discriminate.
        destruct (instrs_loads_before_stores false instrs); [cbn [negb] in Hb|cbn [negb] in Hb; discriminate].
        destruct (run_straight_instrs true _ instrs) as [se|]; [|discriminate].
        destruct (se_stores se) as [|st [|? ?]]; try discriminate.
        destruct (index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) _); [|discriminate].
        destruct (match lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) with Some _ => _ | None => false end); [|discriminate].
        destruct (collect_dag_loads false iv iv 1 _); [|discriminate].
        destruct (check_elemwise_loads_ok (ss_buf_pos st) _ (se_bufs senv) (Z.to_nat rz) 1%nat TilePolicyBounded) eqn:Ec; [|discriminate].
        injection Hb as <-; exact Ec. }
      destruct (check_unit_for_bounds senv lo hi step) as [rz|]; [|discriminate].
      destruct (rz <? tile_index_bound); [cbn [negb] in Erec|cbn [negb] in Erec; discriminate].
      destruct body as [k vals | i0 r0];
        [match goal with H : match split_straight_region ?b with _ => _ end = Some d0 |- _ => exact (H1d b rz H) end|].
      destruct i0;
        try match goal with H : match split_straight_region ?b with _ => _ end = Some d0 |- _ => exact (H1d b rz H) end.
      destruct arguments, initial, results, types;
        try match goal with H : match split_straight_region ?b with _ => _ end = Some d0 |- _ => exact (H1d b rz H) end.
      destruct r0 as [k0 [|? ?]|? ?];
        try match goal with H : match split_straight_region ?b with _ => _ end = Some d0 |- _ => exact (H1d b rz H) end;
        destruct k0;
        try match goal with H : match split_straight_region ?b with _ => _ end = Some d0 |- _ => exact (H1d b rz H) end.
      destruct (check_unit_for_bounds _ lower upper step0) as [cz|]; [|discriminate].
      destruct ((cz <? tile_index_bound) && (rz * cz <? tile_index_bound)); [cbn [negb] in Erec|cbn [negb] in Erec; discriminate].
      destruct (split_straight_region body) as [instrs [kt [|? ?]|? ?]]; try discriminate; destruct kt; try discriminate.
      destruct (instrs_loads_before_stores false instrs); [cbn [negb] in Erec|cbn [negb] in Erec; discriminate].
      destruct (run_straight_instrs true _ instrs) as [se|]; [|discriminate].
      destruct (se_stores se) as [|st [|? ?]]; try discriminate.
      destruct (index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) _); [|discriminate].
      destruct (match lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st) with Some _ => _ | None => false end); [|discriminate].
      destruct (collect_dag_loads true iv induction cz _); [|discriminate].
      destruct (check_elemwise_loads_ok (ss_buf_pos st) _ (se_bufs senv) (Z.to_nat rz) (Z.to_nat cz) TilePolicyBounded) eqn:Ec; [|discriminate].
      injection Erec as <-; exact Ec. }
    intros b fmt lk Hin; unfold check_elemwise_loads_ok in Hchk; rewrite forallb_forall in Hchk.
    specialize (Hchk (b, fmt, lk) Hin); cbn [fst snd] in Hchk.
    destruct (lookup_param_buf_by_pos (se_bufs senv) b); [|discriminate].
    repeat rewrite Bool.andb_true_iff in Hchk; destruct Hchk as [[_ Hno] _].
    apply Bool.orb_true_iff in Hno as [Hne|Hlk].
    - left; apply Bool.negb_true_iff in Hne; apply Nat.eqb_neq; exact Hne.
    - right; destruct lk; try discriminate; reflexivity. }
  destruct (eval_elemwise_row_chunks_bounded hw d0 (tes_hbm tst0) 0%nat
              (tile_peel_chunks (eld_rows d0) (ttc_tile_p caps))
              (tile_peel_chunks (eld_cols d0) col_tile)
              tid s_em t_em tst0 tst1
              (tile_peel_chunks_ordered_from (eld_rows d0) (ttc_tile_p caps) Htp)
              (tile_peel_chunks_ordered_from (eld_cols d0) col_tile Hct_pos)
              (fun ro lr Hin => proj2 (tile_peel_chunks_bounds (eld_rows d0) (ttc_tile_p caps) ro lr Htp Hin))
              (fun co lc Hin => proj2 (tile_peel_chunks_bounds (eld_cols d0) col_tile co lc Hct_pos Hin))
              Hsafe (fun _ _ => eq_refl) (fun _ _ _ => eq_refl) Eem Hev)
    as [Hoth [Hout_fr Hwin]].
  repeat split.
  - exact Hoth.
  - intros r c Hrc; apply Hout_fr; lia.
  - intros Hlay r c v Hr Hc Heval.
    destruct (tile_peel_chunks_complete (eld_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hr_in Hr_rg]]].
    destruct (tile_peel_chunks_complete (eld_cols d0) col_tile c Hct_pos Hc) as [co [lc [Hc_in Hc_rg]]].
    exact (Hwin Hlay ro lr co lc Hr_in Hc_in r c v Hr_rg Hc_rg Heval).
Qed.


(** * Section 2d: Leaf 2 — Contraction Tile Leaf (BF16 / FP8 Matmul, Trainium PSUM & TPU MXU) *)

Record contraction_leaf_desc : Type := mk_contraction_leaf_desc {
  cld_m : nat;
  cld_n : nat;
  cld_k : nat;
  cld_iv_m : nat;
  cld_iv_n : nat;
  cld_iv_k : nat;
  cld_acc_id : nat;
  cld_lhs_buf : nat;
  cld_rhs_buf : nat;
  cld_out_buf : nat;
  cld_in_fmt : floating_format;
  cld_out_fmt : floating_format;
  cld_lhs_transposed : bool;
}.

Definition contraction_in_format_okb (fmt : floating_format) : bool :=
  match fmt with
  | BFloat16 | Float8E4M3FN => true
  | _ => false
  end.

Definition contraction_out_format_okb (fmt : floating_format) : bool :=
  match fmt with
  | Binary32 | BFloat16 => true
  | _ => false
  end.

(** Unwrap an optional widening cast [in_fmt -> Binary32] around an [SELoad]. *)
Definition extract_contraction_load (e : bound_scalar_expr)
    : option (nat * floating_format * index_expr) :=
  match e with
  | SEConvert src Binary32 false (SELoad b fmt idx) =>
      if floating_format_eqb src fmt && contraction_in_format_okb fmt then
        Some (b, fmt, idx)
      else None
  | SELoad b fmt idx =>
      if contraction_in_format_okb fmt then Some (b, fmt, idx) else None
  | _ => None
  end.

(** Match a pure multiply-accumulate step:
    [acc + a * b], [a * b + acc], or [fma(a, b, acc)] with zero unrecognized
    masks or epilogues. *)
Definition match_mac_expr (acc_id : nat) (e : bound_scalar_expr)
    : option (bound_scalar_expr * bound_scalar_expr) :=
  match e with
  | SEFma a b (SECarry cid) =>
      if Nat.eqb cid acc_id then Some (a, b) else None
  | SEBinary BinAdd (SECarry cid) (SEBinary BinMul a b) =>
      if Nat.eqb cid acc_id then Some (a, b) else None
  | SEBinary BinAdd (SEBinary BinMul a b) (SECarry cid) =>
      if Nat.eqb cid acc_id then Some (a, b) else None
  | _ => None
  end.

(** Match LHS/RHS pair with LHS in either [[m, k]] ([lhs_transposed = false]) or
    pre-transposed [[k, m]] ([lhs_transposed = true]) layout, and RHS in [[k, n]] layout. *)
Definition match_contraction_operands (iv_m iv_n iv_k : nat) (m_z n_z k_z : Z)
    (e1 e2 : bound_scalar_expr) : option (nat * nat * floating_format * bool) :=
  match extract_contraction_load e1, extract_contraction_load e2 with
  | Some (b1, f1, i1), Some (b2, f2, i2) =>
      if floating_format_eqb f1 f2 &&
         index_expr_no_divrem i1 && index_expr_no_divrem i2 then
        let is_lhs_mk idx := affine_matches idx (0, [(AtomVar iv_m, k_z); (AtomVar iv_k, 1)]) in
        let is_lhs_km idx := affine_matches idx (0, [(AtomVar iv_k, m_z); (AtomVar iv_m, 1)]) in
        let is_rhs_kn idx := affine_matches idx (0, [(AtomVar iv_k, n_z); (AtomVar iv_n, 1)]) in
        if is_lhs_mk i1 && is_rhs_kn i2 then Some (b1, b2, f1, false)
        else if is_lhs_km i1 && is_rhs_kn i2 then Some (b1, b2, f1, true)
        else if is_lhs_mk i2 && is_rhs_kn i1 then Some (b2, b1, f1, false)
        else if is_lhs_km i2 && is_rhs_kn i1 then Some (b2, b1, f1, true)
        else None
      else None
  | _, _ => None
  end.

(** Match the output store after the K reduction loop: either direct FP32 store
    of [acc_res] or narrowing cast [Binary32 -> BFloat16] of [acc_res]. *)
Definition match_contraction_epilogue (acc_res : nat) (e : bound_scalar_expr)
    : option floating_format :=
  match e with
  | SECarry cid => if Nat.eqb cid acc_res then Some Binary32 else None
  | SEConvert Binary32 BFloat16 false (SECarry cid) =>
      if Nat.eqb cid acc_res then Some BFloat16 else None
  | _ => None
  end.

(** Recognize a 3-deep contraction [ForInstruction] nest (strictly rejected under [TilePolicyExact]). *)
Definition recognize_contraction_leaf (pol : tile_numerical_policy) (senv : sym_env)
    (lo hi step iv_m : nat) (body_m : structured_region) : option contraction_leaf_desc :=
  match pol with
  | TilePolicyExact => None
  | TilePolicyBounded =>
      match check_unit_for_bounds senv lo hi step with
      | None => None
      | Some m_z =>
          if negb (m_z <? tile_index_bound) then None else
          let senv_m := se_bind_idx (se_keep_mem_independent senv) iv_m (IdxVar iv_m) in
          match body_m with
          | RegionDo (ForInstruction lo_n hi_n step_n iv_n [] [] [] [] body_n) (RegionEnd YieldExit []) =>
              match check_unit_for_bounds senv_m lo_n hi_n step_n with
              | None => None
              | Some n_z =>
                  if negb ((n_z <? tile_index_bound) && (m_z * n_z <? tile_index_bound)) then None else
                  let senv_mn := se_bind_idx senv_m iv_n (IdxVar iv_n) in
                  let '(pre_n, tail_n) := split_straight_region body_n in
                  match run_straight_instrs false senv_mn pre_n with
                  | None => None
                  | Some senv_pre =>
                      match tail_n with
                      | RegionDo (ForInstruction lo_k hi_k step_k iv_k [acc_arg] [init_id] [acc_res]
                                    [FloatingType Binary32] body_k) post_n =>
                          match se_lookup_float senv_pre init_id with
                          | Some init_e =>
                              if negb (is_fp32_zero init_e) then None else
                              match check_unit_for_bounds senv_pre lo_k hi_k step_k with
                              | None => None
                              | Some k_z =>
                                  if negb ((k_z <? tile_index_bound) &&
                                           (m_z * k_z <? tile_index_bound) &&
                                           (k_z * n_z <? tile_index_bound)) then None else
                                  let senv_k0 := se_bind_float (se_bind_idx senv_pre iv_k (IdxVar iv_k))
                                                   acc_arg (SECarry acc_arg) in
                                  let '(k_instrs, k_tail) := split_straight_region body_k in
                                  match k_tail with
                                  | RegionEnd YieldExit [next_acc_id] =>
                                      match run_straight_instrs false senv_k0 k_instrs with
                                      | None => None
                                      | Some senv_k1 =>
                                          match se_lookup_float senv_k1 next_acc_id with
                                          | None => None
                                          | Some mac_e =>
                                              match match_mac_expr acc_arg mac_e with
                                              | None => None
                                              | Some (op_a, op_b) =>
                                                  match match_contraction_operands iv_m iv_n iv_k m_z n_z k_z op_a op_b with
                                                  | None => None
                                                  | Some (lhs_b, rhs_b, in_fmt, lhs_tr) =>
                                                      let '(post_instrs, post_tail) := split_straight_region post_n in
                                                      match post_tail with
                                                      | RegionEnd YieldExit [] =>
                                                          let senv_post0 := se_bind_float senv_pre acc_res (SECarry acc_res) in
                                                          match run_straight_instrs true senv_post0 post_instrs with
                                                          | None => None
                                                          | Some senv_post1 =>
                                                              match se_stores senv_post1 with
                                                              | [st] =>
                                                                  if index_expr_no_divrem (ss_idx st) &&
                                                                     affine_matches (ss_idx st) (0, [(AtomVar iv_m, n_z); (AtomVar iv_n, 1)]) then
                                                                    match match_contraction_epilogue acc_res (ss_val st) with
                                                                    | None => None
                                                                    | Some out_fmt =>
                                                                        let out_b := ss_buf_pos st in
                                                                        let m := Z.to_nat m_z in
                                                                        let n := Z.to_nat n_z in
                                                                        let k := Z.to_nat k_z in
                                                                        let bufs := se_bufs senv in
                                                                        match lookup_param_buf_by_pos bufs lhs_b,
                                                                              lookup_param_buf_by_pos bufs rhs_b,
                                                                              lookup_param_buf_by_pos bufs out_b with
                                                                        | Some lp, Some rp, Some op =>
                                                                            if floating_format_eqb (pbi_format lp) in_fmt &&
                                                                               floating_format_eqb (pbi_format rp) in_fmt &&
                                                                               floating_format_eqb (pbi_format op) out_fmt &&
                                                                               floating_format_eqb (ss_buf_fmt st) out_fmt &&
                                                                               Nat.eqb (m * k)%nat (Z.to_nat (pbi_extent lp)) &&
                                                                               Nat.eqb (k * n)%nat (Z.to_nat (pbi_extent rp)) &&
                                                                               Nat.eqb (m * n)%nat (Z.to_nat (pbi_extent op)) &&
                                                                               negb (Nat.eqb out_b lhs_b) &&
                                                                               negb (Nat.eqb out_b rhs_b) then
                                                                              Some (mk_contraction_leaf_desc m n k
                                                                                      iv_m iv_n iv_k acc_arg
                                                                                      lhs_b rhs_b out_b
                                                                                      in_fmt out_fmt lhs_tr)
                                                                            else None
                                                                        | _, _, _ => None
                                                                        end
                                                                    end
                                                                  else None
                                                              | _ => None
                                                              end
                                                          end
                                                      | _ => None
                                                      end
                                                  end
                                              end
                                          end
                                      end
                                  | _ => None
                                  end
                              end
                          | None => None
                          end
                      | _ => None
                      end
                  end
              end
          | _ => None
          end
      end
  end.

Definition contraction_leaf_shape_specs (d : contraction_leaf_desc) : list tile_hbm_shape_spec :=
  let lhs_sp :=
    if cld_lhs_transposed d then
      mk_tile_hbm_shape_spec (cld_lhs_buf d) (cld_k d) (cld_m d) false
    else
      mk_tile_hbm_shape_spec (cld_lhs_buf d) (cld_m d) (cld_k d) false in
  let rhs_sp := mk_tile_hbm_shape_spec (cld_rhs_buf d) (cld_k d) (cld_n d) false in
  let out_sp := mk_tile_hbm_shape_spec (cld_out_buf d) (cld_m d) (cld_n d) true in
  [out_sp; lhs_sp; rhs_sp].

(** Emit one K-chunk contraction step (Trainium stationary-transpose + PSUM bank 0,
    or TPU zeroed VMEM MXU). When [ttc_needs_lhs_transpose caps = true] and
    [cld_lhs_transposed d = true], [TsTranspose] is completely ELIDED! *)
Definition emit_contraction_k_step (caps : tile_target_caps) (d : contraction_leaf_desc)
    (in_dt : tile_dtype) (acc_ref : tile_ref) (m_off len_m n_off len_n k_off len_k : nat)
    (is_first : bool) (tid : nat) : list tile_stmt * nat :=
  let am := if is_first then TamOverwrite else TamAccum in
  let lhs_hbm := tile_hbm_name (cld_lhs_buf d) in
  let rhs_hbm := tile_hbm_name (cld_rhs_buf d) in
  let rhs_src := mk_tile_ref (TbrHbm (cld_rhs_buf d) rhs_hbm)
                   [TisRange (TixConst (Z.of_nat k_off)) (TixConst (Z.of_nat (k_off + len_k)));
                    TisRange (TixConst (Z.of_nat n_off)) (TixConst (Z.of_nat (n_off + len_n)))] in
  if ttc_needs_lhs_transpose caps then
    (* Trainium path: stationary LHS must be [len_k, len_m] *)
    if cld_lhs_transposed d then
      (* Pre-transposed [K, M] in HBM: ELIDE TsTranspose! *)
      let t_lhs := tid in
      let nm_lhs := tile_var_name t_lhs in
      let r_lhs := tile_var_ref t_lhs nm_lhs in
      let t_rhs := S t_lhs in
      let nm_rhs := tile_var_name t_rhs in
      let r_rhs := tile_var_ref t_rhs nm_rhs in
      let lhs_src := mk_tile_ref (TbrHbm (cld_lhs_buf d) lhs_hbm)
                       [TisRange (TixConst (Z.of_nat k_off)) (TixConst (Z.of_nat (k_off + len_k)));
                        TisRange (TixConst (Z.of_nat m_off)) (TixConst (Z.of_nat (m_off + len_m)))] in
      ([TsAllocTile t_lhs nm_lhs len_k [len_m] in_dt false;
        TsHbmLoad r_lhs lhs_src len_k len_m false;
        TsAllocTile t_rhs nm_rhs len_k [len_n] in_dt false;
        TsHbmLoad r_rhs rhs_src len_k len_n false;
        TsContraction 0 acc_ref r_lhs r_rhs len_m len_k len_n in_dt am false;
        TsFreeTile t_rhs;
        TsFreeTile t_lhs], S t_rhs)
    else
      (* Row-major [M, K] in HBM: load [len_m, len_k] then transpose to [len_k, len_m] on bank 1 *)
      let t_lhs_raw := tid in
      let nm_lhs_raw := tile_var_name t_lhs_raw in
      let r_lhs_raw := tile_var_ref t_lhs_raw nm_lhs_raw in
      let t_lhs := S t_lhs_raw in
      let nm_lhs := tile_var_name t_lhs in
      let r_lhs := tile_var_ref t_lhs nm_lhs in
      let t_rhs := S t_lhs in
      let nm_rhs := tile_var_name t_rhs in
      let r_rhs := tile_var_ref t_rhs nm_rhs in
      let lhs_src := mk_tile_ref (TbrHbm (cld_lhs_buf d) lhs_hbm)
                       [TisRange (TixConst (Z.of_nat m_off)) (TixConst (Z.of_nat (m_off + len_m)));
                        TisRange (TixConst (Z.of_nat k_off)) (TixConst (Z.of_nat (k_off + len_k)))] in
      ([TsAllocTile t_lhs_raw nm_lhs_raw len_m [len_k] in_dt false;
        TsHbmLoad r_lhs_raw lhs_src len_m len_k false;
        TsAllocTile t_lhs nm_lhs len_k [len_m] in_dt false;
        TsTranspose 1 (tile_tr_name t_lhs) r_lhs r_lhs_raw len_m len_k in_dt false;
        TsFreeTile t_lhs_raw;
        TsAllocTile t_rhs nm_rhs len_k [len_n] in_dt false;
        TsHbmLoad r_rhs rhs_src len_k len_n false;
        TsContraction 0 acc_ref r_lhs r_rhs len_m len_k len_n in_dt am false;
        TsFreeTile t_rhs;
        TsFreeTile t_lhs], S t_rhs)
  else
    (* TPU path: MXU operands must be [len_m, len_k] and [len_k, len_n], allocated with zeroed = true *)
    if cld_lhs_transposed d then
      let t_lhs_raw := tid in
      let nm_lhs_raw := tile_var_name t_lhs_raw in
      let r_lhs_raw := tile_var_ref t_lhs_raw nm_lhs_raw in
      let t_lhs := S t_lhs_raw in
      let nm_lhs := tile_var_name t_lhs in
      let r_lhs := tile_var_ref t_lhs nm_lhs in
      let t_rhs := S t_lhs in
      let nm_rhs := tile_var_name t_rhs in
      let r_rhs := tile_var_ref t_rhs nm_rhs in
      let lhs_src := mk_tile_ref (TbrHbm (cld_lhs_buf d) lhs_hbm)
                       [TisRange (TixConst (Z.of_nat k_off)) (TixConst (Z.of_nat (k_off + len_k)));
                        TisRange (TixConst (Z.of_nat m_off)) (TixConst (Z.of_nat (m_off + len_m)))] in
      ([TsAllocTile t_lhs_raw nm_lhs_raw len_k [len_m] in_dt true;
        TsHbmLoad r_lhs_raw lhs_src len_k len_m false;
        TsAllocTile t_lhs nm_lhs len_m [len_k] in_dt true;
        TsTranspose 0 (tile_tr_name t_lhs) r_lhs r_lhs_raw len_k len_m in_dt false;
        TsFreeTile t_lhs_raw;
        TsAllocTile t_rhs nm_rhs len_k [len_n] in_dt true;
        TsHbmLoad r_rhs rhs_src len_k len_n false;
        TsContraction 0 acc_ref r_lhs r_rhs len_m len_k len_n in_dt am false;
        TsFreeTile t_rhs;
        TsFreeTile t_lhs], S t_rhs)
    else
      let t_lhs := tid in
      let nm_lhs := tile_var_name t_lhs in
      let r_lhs := tile_var_ref t_lhs nm_lhs in
      let t_rhs := S t_lhs in
      let nm_rhs := tile_var_name t_rhs in
      let r_rhs := tile_var_ref t_rhs nm_rhs in
      let lhs_src := mk_tile_ref (TbrHbm (cld_lhs_buf d) lhs_hbm)
                       [TisRange (TixConst (Z.of_nat m_off)) (TixConst (Z.of_nat (m_off + len_m)));
                        TisRange (TixConst (Z.of_nat k_off)) (TixConst (Z.of_nat (k_off + len_k)))] in
      ([TsAllocTile t_lhs nm_lhs len_m [len_k] in_dt true;
        TsHbmLoad r_lhs lhs_src len_m len_k false;
        TsAllocTile t_rhs nm_rhs len_k [len_n] in_dt true;
        TsHbmLoad r_rhs rhs_src len_k len_n false;
        TsContraction 0 acc_ref r_lhs r_rhs len_m len_k len_n in_dt am false;
        TsFreeTile t_rhs;
        TsFreeTile t_lhs], S t_rhs).

Fixpoint emit_contraction_k_chunks (caps : tile_target_caps) (d : contraction_leaf_desc)
    (in_dt : tile_dtype) (acc_ref : tile_ref) (m_off len_m n_off len_n : nat)
    (is_first : bool) (ks : list (nat * nat)) (tid : nat) : list tile_stmt * nat :=
  match ks with
  | [] => ([], tid)
  | (k_off, len_k) :: rest =>
      let '(s1, tid1) := emit_contraction_k_step caps d in_dt acc_ref m_off len_m n_off len_n k_off len_k is_first tid in
      let '(s2, tid2) := emit_contraction_k_chunks caps d in_dt acc_ref m_off len_m n_off len_n false rest tid1 in
      (s1 ++ s2, tid2)
  end.

Definition emit_contraction_tile (caps : tile_target_caps) (d : contraction_leaf_desc)
    (in_dt out_dt : tile_dtype) (m_off len_m n_off len_n : nat)
    (ks : list (nat * nat)) (tid : nat) : list tile_stmt * nat :=
  let out_dst := mk_tile_ref (TbrHbm (cld_out_buf d) (tile_hbm_name (cld_out_buf d)))
                   [TisRange (TixConst (Z.of_nat m_off)) (TixConst (Z.of_nat (m_off + len_m)));
                    TisRange (TixConst (Z.of_nat n_off)) (TixConst (Z.of_nat (n_off + len_n)))] in
  if ttc_needs_lhs_transpose caps then
    (* Trainium: allocate PSUM bank 0, run K-chunks, drain to SBUF, optional cast, store *)
    let acc_nm := tile_accum_name tid in
    let acc_ref := accum_var_ref 0 acc_nm in
    let '(s_k, tid1) := emit_contraction_k_chunks caps d in_dt acc_ref m_off len_m n_off len_n true ks (S tid) in
    let t_dr := tid1 in
    let nm_dr := tile_var_name t_dr in
    let r_dr := tile_var_ref t_dr nm_dr in
    match out_dt with
    | TileBF16 =>
        let t_out := S t_dr in
        let nm_out := tile_var_name t_out in
        let r_out := tile_var_ref t_out nm_out in
        (TsAllocAccum 0 acc_nm len_m len_n ::
         s_k ++
         [TsAllocTile t_dr nm_dr len_m [len_n] TileF32 false;
          TsAccumDrain r_dr 0 acc_nm len_m len_n None false;
          TsAllocTile t_out nm_out len_m [len_n] TileBF16 false;
          TsElemUnaryExact r_out r_dr (TileUnaryCast TileBF16) false (Some (len_m, len_n));
          TsHbmStore out_dst r_out len_m len_n;
          TsFreeTile t_out;
          TsFreeTile t_dr], S t_out)
    | _ =>
        (TsAllocAccum 0 acc_nm len_m len_n ::
         s_k ++
         [TsAllocTile t_dr nm_dr len_m [len_n] TileF32 false;
          TsAccumDrain r_dr 0 acc_nm len_m len_n None false;
          TsHbmStore out_dst r_dr len_m len_n;
          TsFreeTile t_dr], S t_dr)
    end
  else
    (* TPU: zeroed VMEM accumulator tile, run K-chunks directly into VMEM, optional cast, store *)
    let t_acc := tid in
    let nm_acc := tile_var_name t_acc in
    let acc_ref := tile_var_ref t_acc nm_acc in
    let '(s_k, tid1) := emit_contraction_k_chunks caps d in_dt acc_ref m_off len_m n_off len_n true ks (S tid) in
    match out_dt with
    | TileBF16 =>
        let t_out := tid1 in
        let nm_out := tile_var_name t_out in
        let r_out := tile_var_ref t_out nm_out in
        (TsAllocTile t_acc nm_acc len_m [len_n] TileF32 true ::
         s_k ++
         [TsAllocTile t_out nm_out len_m [len_n] TileBF16 false;
          TsElemUnaryExact r_out acc_ref (TileUnaryCast TileBF16) false (Some (len_m, len_n));
          TsHbmStore out_dst r_out len_m len_n;
          TsFreeTile t_out;
          TsFreeTile t_acc], S t_out)
    | _ =>
        (TsAllocTile t_acc nm_acc len_m [len_n] TileF32 true ::
         s_k ++
         [TsHbmStore out_dst acc_ref len_m len_n;
          TsFreeTile t_acc], tid1)
    end.

Fixpoint emit_contraction_n_chunks (caps : tile_target_caps) (d : contraction_leaf_desc)
    (in_dt out_dt : tile_dtype) (m_off len_m : nat) (ns ks : list (nat * nat)) (tid : nat)
    : list tile_stmt * nat :=
  match ns with
  | [] => ([], tid)
  | (n_off, len_n) :: rest =>
      let '(s1, tid1) := emit_contraction_tile caps d in_dt out_dt m_off len_m n_off len_n ks tid in
      let '(s2, tid2) := emit_contraction_n_chunks caps d in_dt out_dt m_off len_m rest ks tid1 in
      (s1 ++ s2, tid2)
  end.

Fixpoint emit_contraction_m_chunks (caps : tile_target_caps) (d : contraction_leaf_desc)
    (in_dt out_dt : tile_dtype) (ms ns ks : list (nat * nat)) (tid : nat)
    : list tile_stmt * nat :=
  match ms with
  | [] => ([], tid)
  | (m_off, len_m) :: rest =>
      let '(s1, tid1) := emit_contraction_n_chunks caps d in_dt out_dt m_off len_m ns ks tid in
      let '(s2, tid2) := emit_contraction_m_chunks caps d in_dt out_dt rest ns ks tid1 in
      (s1 ++ s2, tid2)
  end.

Definition lower_contraction_leaf (caps : tile_target_caps) (pol : tile_numerical_policy)
    (senv : sym_env) (tid : nat) (lo hi step iv : nat) (body : structured_region)
    : option (list tile_stmt * contraction_leaf_desc * nat * list tile_hbm_shape_spec) :=
  match recognize_contraction_leaf pol senv lo hi step iv body with
  | None => None
  | Some d =>
      match floating_format_to_tile_dtype (cld_in_fmt d),
            floating_format_to_tile_dtype (cld_out_fmt d) with
      | Some in_dt, Some out_dt =>
          let ms := tile_peel_chunks (cld_m d) (ttc_tile_p caps) in
          let ns := tile_peel_chunks (cld_n d) (ttc_tile_f caps) in
          let ks := tile_peel_chunks (cld_k d) (ttc_tile_k caps) in
          let '(stmts, tid') := emit_contraction_m_chunks caps d in_dt out_dt ms ns ks tid in
          Some (stmts, d, tid', contraction_leaf_shape_specs d)
      | _, _ => None
      end
  end.

(** ** Leaf 2 Theorems: Exact Rejection, Policy Legality, Transpose Elision, and MMA Soundness *)

Theorem lower_contraction_leaf_rejects_exact : forall caps senv tid lo hi step iv body,
  lower_contraction_leaf caps TilePolicyExact senv tid lo hi step iv body = None.
Proof. intros; reflexivity. Qed.

Theorem lower_contraction_leaf_policy_ok : forall caps pol senv tid lo hi step iv body stmts d tid' specs,
  lower_contraction_leaf caps pol senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros caps [] senv tid lo hi step iv body stmts d tid' specs H;
    [discriminate | reflexivity].
Qed.

Fixpoint tile_stmt_has_transposeb (st : tile_stmt) : bool :=
  match st with
  | TsTranspose _ _ _ _ _ _ _ _ => true
  | TsFor _ _ _ _ _ b => existsb tile_stmt_has_transposeb b
  | TsIf _ t e => existsb tile_stmt_has_transposeb t || existsb tile_stmt_has_transposeb e
  | _ => false
  end.

Definition tile_stmts_has_transposeb (stmts : list tile_stmt) : bool :=
  existsb tile_stmt_has_transposeb stmts.

Local Lemma tile_stmts_has_transposeb_app : forall s1 s2,
  tile_stmts_has_transposeb (s1 ++ s2) = tile_stmts_has_transposeb s1 || tile_stmts_has_transposeb s2.
Proof.
  intros s1 s2; unfold tile_stmts_has_transposeb; apply existsb_app.
Qed.

(** When LHS is already pre-transposed [[K, M]] on Trainium ([ttc_needs_lhs_transpose caps = true]),
    [lower_contraction_leaf] completely ELIDES [TsTranspose]! *)
Theorem lower_contraction_leaf_elides_transpose :
  forall caps pol senv tid lo hi step iv body stmts d tid' specs,
    ttc_needs_lhs_transpose caps = true ->
    lower_contraction_leaf caps pol senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    cld_lhs_transposed d = true ->
    tile_stmts_has_transposeb stmts = false.
Proof.
  intros caps pol senv tid lo hi step iv body stmts d tid' specs Htrn Hlow Htr.
  unfold lower_contraction_leaf in Hlow.
  destruct (recognize_contraction_leaf pol senv lo hi step iv body) as [d0|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (cld_in_fmt d0)) as [in_dt|]; [|discriminate].
  destruct (floating_format_to_tile_dtype (cld_out_fmt d0)) as [out_dt|]; [|discriminate].
  destruct (emit_contraction_m_chunks caps d0 in_dt out_dt _ _ _ tid) as [s0 t0] eqn:Em.
  injection Hlow as <- <- <- <-.
  assert (Hk : forall acc_ref m_off len_m n_off len_n is_f ks t s t',
    emit_contraction_k_chunks caps d0 in_dt acc_ref m_off len_m n_off len_n is_f ks t = (s, t') ->
    tile_stmts_has_transposeb s = false).
  { intros acc_ref m_off len_m n_off len_n is_f ks; revert is_f;
      induction ks as [|[ko lk] kr IHk]; intros is_f t s t' H; cbn in H;
      [injection H as <- _; reflexivity|].
    unfold emit_contraction_k_step in H; rewrite Htrn, Htr in H.
    destruct (emit_contraction_k_chunks caps d0 in_dt acc_ref m_off len_m n_off len_n false kr _) as [s2 t2] eqn:E2.
    injection H as <- _; unfold tile_stmts_has_transposeb in *; cbn [app existsb tile_stmt_has_transposeb]; exact (IHk false _ _ _ E2). }
  assert (Hn : forall m_off len_m ns ks t s t',
    emit_contraction_n_chunks caps d0 in_dt out_dt m_off len_m ns ks t = (s, t') ->
    tile_stmts_has_transposeb s = false).
  { intros m_off len_m ns ks; induction ns as [|[no ln] nr IHn]; intros t s t' H; cbn in H;
      [injection H as <- _; reflexivity|].
    unfold emit_contraction_tile in H; rewrite Htrn in H.
    destruct (emit_contraction_k_chunks caps d0 in_dt _ m_off len_m no ln true ks (S t)) as [sk tk] eqn:Ek.
    destruct out_dt;
      destruct (emit_contraction_n_chunks caps d0 in_dt _ m_off len_m nr ks _) as [sn tn] eqn:En;
      injection H as <- _;
      unfold tile_stmts_has_transposeb in *; cbn [existsb tile_stmt_has_transposeb];
      rewrite !existsb_app; cbn [existsb tile_stmt_has_transposeb];
      rewrite (Hk _ _ _ _ _ _ _ _ _ _ Ek), (IHn _ _ _ En); reflexivity. }
  assert (Hm : forall ms ns ks t s t',
    emit_contraction_m_chunks caps d0 in_dt out_dt ms ns ks t = (s, t') ->
    tile_stmts_has_transposeb s = false).
  { intros ms ns ks; induction ms as [|[mo lm] mr IHm]; intros t s t' H; cbn in H;
      [injection H as <- _; reflexivity|].
    destruct (emit_contraction_n_chunks caps d0 in_dt out_dt mo lm ns ks t) as [sn tn] eqn:En.
    destruct (emit_contraction_m_chunks caps d0 in_dt out_dt mr ns ks tn) as [sm tm] eqn:Em'.
    injection H as <- _; rewrite tile_stmts_has_transposeb_app, (Hn _ _ _ _ _ _ _ En), (IHm _ _ _ Em'); reflexivity. }
  eapply Hm; exact Em.
Qed.

(** ** Genuine Operational Soundness of Leaf 2 Contraction Lowering *)

Definition contraction_logical_lhs (d : contraction_leaf_desc) (hbm0 : string -> tile_grid)
    (i p : nat) : Z :=
  if cld_lhs_transposed d then hbm0 (tile_hbm_name (cld_lhs_buf d)) p i
  else hbm0 (tile_hbm_name (cld_lhs_buf d)) i p.

Definition contraction_logical_rhs (d : contraction_leaf_desc) (hbm0 : string -> tile_grid)
    (p j : nat) : Z :=
  hbm0 (tile_hbm_name (cld_rhs_buf d)) p j.

Definition contraction_k_chunk_dot (d : contraction_leaf_desc) (hbm0 : string -> tile_grid)
    (i j k_off len_k : nat) (acc : Z) : mma_dot :=
  {| mma_left := map (fun p => contraction_logical_lhs d hbm0 i (k_off + p)%nat) (seq 0 len_k);
     mma_right := map (fun p => contraction_logical_rhs d hbm0 (k_off + p)%nat j) (seq 0 len_k);
     mma_accumulator := acc |}.

(** Operational K-chunk accumulation trace directly witnessing every [thw_matmul] call
    over the ACTUAL HBM tiles loaded from [hbm0] (and transposed when required by [caps]). *)
Inductive contraction_k_chunks_rel (caps : tile_target_caps) (hw : tile_hw_ops)
    (d : contraction_leaf_desc) (in_dt : tile_dtype) (hbm0 : string -> tile_grid)
    (m_off len_m n_off len_n : nat)
    : bool -> list (nat * nat) -> tile_grid -> tile_grid -> Prop :=
| CkcNil : forall is_first acc,
    contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n is_first [] acc acc
| CkcStep : forall is_first k_off len_k rest acc0 g_lhs g_rhs g_mid acc_next acc1,
    (forall p j, (p < len_k)%nat -> (j < len_n)%nat ->
       g_rhs p j = contraction_logical_rhs d hbm0 (k_off + p)%nat (n_off + j)%nat) ->
    (bounded_tile_layout_hw_ok hw ->
     if ttc_needs_lhs_transpose caps then
       forall p i, (p < len_k)%nat -> (i < len_m)%nat ->
         g_lhs p i = contraction_logical_lhs d hbm0 (m_off + i)%nat (k_off + p)%nat
     else
       forall i p, (i < len_m)%nat -> (p < len_k)%nat ->
         g_lhs i p = contraction_logical_lhs d hbm0 (m_off + i)%nat (k_off + p)%nat) ->
    thw_matmul hw in_dt false len_m len_k len_n g_lhs g_rhs acc0 (negb is_first) = Some g_mid ->
    (forall i j, (i < len_m)%nat -> (j < len_n)%nat -> acc_next i j = g_mid i j) ->
    contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n false rest acc_next acc1 ->
    contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n is_first ((k_off, len_k) :: rest) acc0 acc1.

(** Operational HBM specification for a bounded-mode Leaf 2 contraction leaf. *)
Definition contraction_bounded_hbm_spec (caps : tile_target_caps) (hw : tile_hw_ops)
    (d : contraction_leaf_desc) (hbm0 hbm1 : string -> tile_grid) : Prop :=
  (0 < cld_m d /\ 0 < cld_n d /\ 0 < cld_k d)%nat /\
  cld_out_buf d <> cld_lhs_buf d /\
  cld_out_buf d <> cld_rhs_buf d /\
  (forall nm, nm <> tile_hbm_name (cld_out_buf d) -> hbm1 nm = hbm0 nm) /\
  (forall i j, ((cld_m d <= i)%nat \/ (cld_n d <= j)%nat) ->
     hbm1 (tile_hbm_name (cld_out_buf d)) i j = hbm0 (tile_hbm_name (cld_out_buf d)) i j) /\
  exists in_dt out_dt,
    floating_format_to_tile_dtype (cld_in_fmt d) = Some in_dt /\
    floating_format_to_tile_dtype (cld_out_fmt d) = Some out_dt /\
    forall m_off len_m n_off len_n,
      In (m_off, len_m) (tile_peel_chunks (cld_m d) (ttc_tile_p caps)) ->
      In (n_off, len_n) (tile_peel_chunks (cld_n d) (ttc_tile_f caps)) ->
      exists acc0 acc1,
        contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n true
          (tile_peel_chunks (cld_k d) (ttc_tile_k caps)) acc0 acc1 /\
        forall i j, (m_off <= i < m_off + len_m)%nat -> (n_off <= j < n_off + len_n)%nat ->
          match out_dt with
          | TileBF16 =>
              thw_uop hw (TileUnaryCast TileBF16) (acc1 (i - m_off)%nat (j - n_off)%nat) =
              Some (hbm1 (tile_hbm_name (cld_out_buf d)) i j)
          | _ =>
              hbm1 (tile_hbm_name (cld_out_buf d)) i j = acc1 (i - m_off)%nat (j - n_off)%nat
          end.

Local Lemma eval_hbm_load_nopad_psum : forall hw tst dst_tid src p f tst',
  eval_tile_stmt hw tst (TsHbmLoad (tile_var_ref dst_tid (tile_var_name dst_tid)) src p f false) tst' ->
  tes_psum tst' = tes_psum tst.
Proof.
  intros hw tst dst_tid src p f tst' H; inversion H; subst.
  match goal with Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
    unfold eval_ref_write in Hw; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hw;
    injection Hw as <-; reflexivity end.
Qed.

Local Lemma eval_contraction_k_step_rel_exact :
  forall caps hw d in_dt hbm0 acc_ref m_off len_m n_off len_n k_off len_k is_first tid s tid' tst0 tst1,
    (0 < len_m)%nat -> (0 < len_n)%nat -> (0 < len_k)%nat ->
    tes_hbm tst0 (tile_hbm_name (cld_lhs_buf d)) = hbm0 (tile_hbm_name (cld_lhs_buf d)) ->
    tes_hbm tst0 (tile_hbm_name (cld_rhs_buf d)) = hbm0 (tile_hbm_name (cld_rhs_buf d)) ->
    (if ttc_needs_lhs_transpose caps then
       exists acc_nm, acc_ref = accum_var_ref 0 acc_nm
     else
       exists t_acc, acc_ref = tile_var_ref t_acc (tile_var_name t_acc) /\ (t_acc < tid)%nat) ->
    emit_contraction_k_step caps d in_dt acc_ref m_off len_m n_off len_n k_off len_k is_first tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (tid <= tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    exists g_lhs g_rhs g_mid,
      (forall i j, (i < len_m)%nat -> (j < len_n)%nat -> read_buf_grid tst1 (tr_id acc_ref) i j = g_mid i j) /\
      (forall p j, (p < len_k)%nat -> (j < len_n)%nat ->
         g_rhs p j = contraction_logical_rhs d hbm0 (k_off + p)%nat (n_off + j)%nat) /\
      (bounded_tile_layout_hw_ok hw ->
       if ttc_needs_lhs_transpose caps then
         forall p i, (p < len_k)%nat -> (i < len_m)%nat ->
           g_lhs p i = contraction_logical_lhs d hbm0 (m_off + i)%nat (k_off + p)%nat
       else
         forall i p, (i < len_m)%nat -> (p < len_k)%nat ->
           g_lhs i p = contraction_logical_lhs d hbm0 (m_off + i)%nat (k_off + p)%nat) /\
      thw_matmul hw in_dt false len_m len_k len_n g_lhs g_rhs (read_buf_grid tst0 (tr_id acc_ref)) (negb is_first) = Some g_mid.
Proof.
  intros caps hw d in_dt hbm0 acc_ref m_off len_m n_off len_n k_off len_k is_first tid s tid' tst0 tst1
    Hm Hn Hk Hlhs_h Hrhs_h Hacc_ref Hemit Hev.
  unfold emit_contraction_k_step in Hemit.
  destruct (ttc_needs_lhs_transpose caps) eqn:Etrn.
  - destruct Hacc_ref as [acc_nm ->].
    destruct (cld_lhs_transposed d) eqn:Eltr.
    + injection Hemit as <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
      step_stmt Hev s5 H5; step_noop Hev; step_noop Hev; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hk Hm H2) as [Hh2 [Hfr2 Hv2]].
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hk Hn H4) as [Hh4 [Hfr4 Hv4]].
      pose proof (eval_hbm_load_nopad_psum _ _ _ _ _ _ _ H2) as Hps2.
      pose proof (eval_hbm_load_nopad_psum _ _ _ _ _ _ _ H4) as Hps4.
      inversion H5; subst.
      match goal with
      | Ham : eval_acc_mode _ _ = Some ?ia,
        Hrl : eval_ref_read _ _ = Some ?gl,
        Hrr : eval_ref_read _ _ = Some ?gr,
        Hra : eval_ref_read _ _ = Some ?ga,
        Hmm : thw_matmul _ _ _ _ _ _ _ _ _ _ = Some ?go,
        Hwa : eval_ref_write _ _ _ _ = Some _ |- _ =>
          assert (Hisa : ia = negb is_first) by (destruct is_first; cbn in Ham; injection Ham; auto); subst ia;
          unfold eval_ref_read in Hrl, Hrr, Hra; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrl, Hrr, Hra;
          injection Hrl as <-; injection Hrr as <-; injection Hra as <-;
          unfold eval_ref_write in Hwa; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwa; injection Hwa as <-;
          rewrite Hps4, Hps2 in Hmm
      end.
      split; [lia|split; [cbn [tes_hbm psum_set]; congruence|]].
      match goal with
      | Hmm : thw_matmul _ _ _ _ _ _ ?gl ?gr _ _ = Some ?go |- _ =>
          exists gl, gr, go; split; [|split; [|split]]
      end.
      * intros i j Hi Hj; unfold accum_var_ref; cbn [read_buf_grid tr_id tes_psum psum_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_m) Hi), (proj2 (Nat.ltb_lt j len_n) Hj), !Nat.sub_0_r; cbn [andb]; reflexivity.
      * intros p j Hp Hj; unfold contraction_logical_rhs; rewrite (Hv4 p j Hp Hj), Hh2, Hrhs_h; reflexivity.
      * intros _ p i Hp Hi; unfold contraction_logical_lhs; rewrite Eltr.
        rewrite (Hfr4 tid ltac:(lia)), (Hv2 p i Hp Hi), Hlhs_h; reflexivity.
      * unfold accum_var_ref; cbn [read_buf_grid tr_id]; eassumption.
    + injection Hemit as <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
      step_noop Hev; step_noop Hev; step_stmt Hev s7 H7; step_stmt Hev s8 H8;
      step_noop Hev; step_noop Hev; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hm Hk H2) as [Hh2 [Hfr2 Hv2]].
      destruct (eval_sbuf_transpose_step _ _ _ _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [Hps4 [Hfr4 [gt [Htr Hv4]]]]]]].
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hk Hn H7) as [Hh7 [Hfr7 Hv7]].
      pose proof (eval_hbm_load_nopad_psum _ _ _ _ _ _ _ H2) as Hps2.
      pose proof (eval_hbm_load_nopad_psum _ _ _ _ _ _ _ H7) as Hps7.
      inversion H8; subst.
      match goal with
      | Ham : eval_acc_mode _ _ = Some ?ia,
        Hrl : eval_ref_read _ _ = Some ?gl,
        Hrr : eval_ref_read _ _ = Some ?gr,
        Hra : eval_ref_read _ _ = Some ?ga,
        Hmm : thw_matmul _ _ _ _ _ _ _ _ _ _ = Some ?go,
        Hwa : eval_ref_write _ _ _ _ = Some _ |- _ =>
          assert (Hisa : ia = negb is_first) by (destruct is_first; cbn in Ham; injection Ham; auto); subst ia;
          unfold eval_ref_read in Hrl, Hrr, Hra; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrl, Hrr, Hra;
          injection Hrl as <-; injection Hrr as <-; injection Hra as <-;
          unfold eval_ref_write in Hwa; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwa; injection Hwa as <-;
          rewrite Hps7, Hps4, Hps2 in Hmm
      end.
      split; [lia|split; [cbn [tes_hbm psum_set]; congruence|]].
      match goal with
      | Hmm : thw_matmul _ _ _ _ _ _ ?gl ?gr _ _ = Some ?go |- _ =>
          exists gl, gr, go; split; [|split; [|split]]
      end.
      * intros i j Hi Hj; unfold accum_var_ref; cbn [read_buf_grid tr_id tes_psum psum_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_m) Hi), (proj2 (Nat.ltb_lt j len_n) Hj), !Nat.sub_0_r; cbn [andb]; reflexivity.
      * intros p j Hp Hj; unfold contraction_logical_rhs; rewrite (Hv7 p j Hp Hj), Hh4, Hh2, Hrhs_h; reflexivity.
      * intros [Hhtr _] p i Hp Hi; unfold contraction_logical_lhs; rewrite Eltr.
        rewrite (Hfr7 (S tid) ltac:(lia)), (Hv4 p i Hp Hi), (Hhtr _ _ _ _ _ _ Htr p i Hp Hi), (Hv2 i p Hi Hp), Hlhs_h; reflexivity.
      * unfold accum_var_ref; cbn [read_buf_grid tr_id]; eassumption.
  - destruct Hacc_ref as [t_acc [-> Htacc]].
    destruct (cld_lhs_transposed d) eqn:Eltr.
    + injection Hemit as <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
      step_noop Hev; step_noop Hev; step_stmt Hev s7 H7; step_stmt Hev s8 H8;
      step_noop Hev; step_noop Hev; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hk Hm H2) as [Hh2 [Hfr2 Hv2]].
      destruct (eval_sbuf_transpose_step _ _ _ _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [_ [Hfr4 [gt [Htr Hv4]]]]]]].
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hk Hn H7) as [Hh7 [Hfr7 Hv7]].
      assert (Hac_f : tes_sbuf s7 (tile_var_name t_acc) = tes_sbuf tst0 (tile_var_name t_acc)).
      { rewrite Hfr7 by lia; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t_acc) (tile_var_name (S (S tid)))) as [E|]; [apply tile_var_name_inj in E; lia|];
        rewrite Hfr4 by lia; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t_acc) (tile_var_name (S tid))) as [E|]; [apply tile_var_name_inj in E; lia|];
        rewrite Hfr2 by lia; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t_acc) (tile_var_name tid)) as [E|]; [apply tile_var_name_inj in E; lia|reflexivity]. }
      inversion H8; subst.
      match goal with
      | Ham : eval_acc_mode _ _ = Some ?ia,
        Hrl : eval_ref_read _ _ = Some ?gl,
        Hrr : eval_ref_read _ _ = Some ?gr,
        Hra : eval_ref_read _ _ = Some ?ga,
        Hmm : thw_matmul _ _ _ _ _ _ _ _ _ _ = Some ?go,
        Hwa : eval_ref_write _ _ _ _ = Some _ |- _ =>
          assert (Hisa : ia = negb is_first) by (destruct is_first; cbn in Ham; injection Ham; auto); subst ia;
          unfold eval_ref_read in Hrl, Hrr, Hra; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrl, Hrr, Hra;
          injection Hrl as <-; injection Hrr as <-; injection Hra as <-;
          unfold eval_ref_write in Hwa; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwa; injection Hwa as <-;
          rewrite Hac_f in Hmm
      end.
      split; [lia|split; [cbn [tes_hbm sbuf_set] in *; congruence|]].
      match goal with
      | Hmm : thw_matmul _ _ _ _ _ _ ?gl ?gr _ _ = Some ?go |- _ =>
          exists gl, gr, go; split; [|split; [|split]]
      end.
      * intros i j Hi Hj; unfold tile_var_ref; cbn [read_buf_grid tr_id tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_m) Hi), (proj2 (Nat.ltb_lt j len_n) Hj), !Nat.sub_0_r; cbn [andb]; reflexivity.
      * intros p j Hp Hj; unfold contraction_logical_rhs; rewrite (Hv7 p j Hp Hj); cbn [tes_hbm sbuf_set] in *; rewrite Hh4, Hh2, Hrhs_h; reflexivity.
      * intros [Hhtr _] i p Hi Hp; unfold contraction_logical_lhs; rewrite Eltr.
        rewrite (Hfr7 (S tid) ltac:(lia)); cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name (S tid)) (tile_var_name (S (S tid)))) as [E|]; [apply tile_var_name_inj in E; lia|];
        rewrite (Hv4 i p Hi Hp), (Hhtr _ _ _ _ _ _ Htr i p Hi Hp); cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name tid) (tile_var_name (S tid))) as [E|]; [apply tile_var_name_inj in E; lia|];
        rewrite (Hv2 p i Hp Hi); cbn [tes_hbm sbuf_set]; rewrite Hlhs_h; reflexivity.
      * unfold tile_var_ref; cbn [read_buf_grid tr_id]; eassumption.
    + injection Hemit as <- <-.
      step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
      step_stmt Hev s5 H5; step_noop Hev; step_noop Hev; step_nil Hev.
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hm Hk H2) as [Hh2 [Hfr2 Hv2]].
      destruct (eval_hbm_load_nopad_exact _ _ _ _ _ _ _ _ _ _ Hk Hn H4) as [Hh4 [Hfr4 Hv4]].
      assert (Hac_f : tes_sbuf s4 (tile_var_name t_acc) = tes_sbuf tst0 (tile_var_name t_acc)).
      { rewrite Hfr4 by lia; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t_acc) (tile_var_name (S tid))) as [E|]; [apply tile_var_name_inj in E; lia|];
        rewrite Hfr2 by lia; cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name t_acc) (tile_var_name tid)) as [E|]; [apply tile_var_name_inj in E; lia|reflexivity]. }
      inversion H5; subst.
      match goal with
      | Ham : eval_acc_mode _ _ = Some ?ia,
        Hrl : eval_ref_read _ _ = Some ?gl,
        Hrr : eval_ref_read _ _ = Some ?gr,
        Hra : eval_ref_read _ _ = Some ?ga,
        Hmm : thw_matmul _ _ _ _ _ _ _ _ _ _ = Some ?go,
        Hwa : eval_ref_write _ _ _ _ = Some _ |- _ =>
          assert (Hisa : ia = negb is_first) by (destruct is_first; cbn in Ham; injection Ham; auto); subst ia;
          unfold eval_ref_read in Hrl, Hrr, Hra; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrl, Hrr, Hra;
          injection Hrl as <-; injection Hrr as <-; injection Hra as <-;
          unfold eval_ref_write in Hwa; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwa; injection Hwa as <-;
          rewrite Hac_f in Hmm
      end.
      split; [lia|split; [cbn [tes_hbm sbuf_set] in *; congruence|]].
      match goal with
      | Hmm : thw_matmul _ _ _ _ _ _ ?gl ?gr _ _ = Some ?go |- _ =>
          exists gl, gr, go; split; [|split; [|split]]
      end.
      * intros i j Hi Hj; unfold tile_var_ref; cbn [read_buf_grid tr_id tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt i len_m) Hi), (proj2 (Nat.ltb_lt j len_n) Hj), !Nat.sub_0_r; cbn [andb]; reflexivity.
      * intros p j Hp Hj; unfold contraction_logical_rhs; rewrite (Hv4 p j Hp Hj); cbn [tes_hbm sbuf_set] in *; rewrite Hh2, Hrhs_h; reflexivity.
      * intros _ i p Hi Hp; unfold contraction_logical_lhs; rewrite Eltr.
        rewrite (Hfr4 tid ltac:(lia)); cbn [tes_sbuf sbuf_set]; unfold grid_map_set;
        destruct (String.eqb_spec (tile_var_name tid) (tile_var_name (S tid))) as [E|]; [apply tile_var_name_inj in E; lia|];
        rewrite (Hv2 i p Hi Hp); cbn [tes_hbm sbuf_set]; rewrite Hlhs_h; reflexivity.
      * unfold tile_var_ref; cbn [read_buf_grid tr_id]; eassumption.
Qed.

Local Lemma eval_contraction_k_chunks_rel_ok :
  forall caps hw d in_dt hbm0 acc_ref m_off len_m n_off len_n is_first ks tid s tid' tst0 tst1,
    (0 < len_m)%nat -> (0 < len_n)%nat ->
    (forall ko lk, In (ko, lk) ks -> (0 < lk)%nat) ->
    tes_hbm tst0 (tile_hbm_name (cld_lhs_buf d)) = hbm0 (tile_hbm_name (cld_lhs_buf d)) ->
    tes_hbm tst0 (tile_hbm_name (cld_rhs_buf d)) = hbm0 (tile_hbm_name (cld_rhs_buf d)) ->
    (if ttc_needs_lhs_transpose caps then
       exists acc_nm, acc_ref = accum_var_ref 0 acc_nm
     else
       exists t_acc, acc_ref = tile_var_ref t_acc (tile_var_name t_acc) /\ (t_acc < tid)%nat) ->
    emit_contraction_k_chunks caps d in_dt acc_ref m_off len_m n_off len_n is_first ks tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (tid <= tid')%nat /\
    tes_hbm tst1 = tes_hbm tst0 /\
    contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n is_first ks
      (read_buf_grid tst0 (tr_id acc_ref)) (read_buf_grid tst1 (tr_id acc_ref)).
Proof.
  intros caps hw d in_dt hbm0 acc_ref m_off len_m n_off len_n is_first ks; revert is_first.
  induction ks as [|[k_off len_k] rest IH];
    intros is_first tid s tid' tst0 tst1 Hm Hn Hks Hlh Hrh Hacc Hemit Hev; cbn in Hemit.
  - injection Hemit as <- <-; inversion Hev; subst; repeat split; [lia|constructor].
  - destruct (emit_contraction_k_step caps d in_dt acc_ref m_off len_m n_off len_n k_off len_k is_first tid)
      as [s1 tid1] eqn:E1.
    destruct (emit_contraction_k_chunks caps d in_dt acc_ref m_off len_m n_off len_n false rest tid1)
      as [s2 tid2] eqn:E2.
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hlk : (0 < len_k)%nat) by (apply (Hks k_off len_k); left; reflexivity).
    destruct (eval_contraction_k_step_rel_exact caps hw d in_dt hbm0 acc_ref m_off len_m n_off len_n k_off len_k is_first
                tid s1 tid1 tst0 tst_m Hm Hn Hlk Hlh Hrh Hacc E1 Hev1)
      as [Hle1 [Hh1 [gl [gr [gm [Hgn [Hrhs [Hlhs Hmm]]]]]]]].
    assert (Hacc1 : if ttc_needs_lhs_transpose caps then exists acc_nm, acc_ref = accum_var_ref 0 acc_nm
                    else exists t_acc, acc_ref = tile_var_ref t_acc (tile_var_name t_acc) /\ (t_acc < tid1)%nat).
    { destruct (ttc_needs_lhs_transpose caps); [exact Hacc|destruct Hacc as [t [-> Ht]]; exists t; split; [reflexivity|lia]]. }
    destruct (IH false tid1 s2 tid2 tst_m tst1 Hm Hn (fun ko lk Hin => Hks ko lk (or_intror Hin))
                (eq_trans (f_equal (fun f => f _) Hh1) Hlh)
                (eq_trans (f_equal (fun f => f _) Hh1) Hrh) Hacc1 E2 Hev2)
      as [Hle2 [Hh2 Hrel2]].
    repeat split; [lia|congruence|].
    econstructor; [exact Hrhs | exact Hlhs | exact Hmm | exact Hgn | exact Hrel2].
Qed.

Local Lemma eval_contraction_tile_rel :
  forall caps hw d in_dt out_dt hbm0 m_off len_m n_off len_n ks tid s tid' tst0 tst1,
    (0 < len_m)%nat -> (0 < len_n)%nat ->
    (forall ko lk, In (ko, lk) ks -> (0 < lk)%nat) ->
    tes_hbm tst0 (tile_hbm_name (cld_lhs_buf d)) = hbm0 (tile_hbm_name (cld_lhs_buf d)) ->
    tes_hbm tst0 (tile_hbm_name (cld_rhs_buf d)) = hbm0 (tile_hbm_name (cld_rhs_buf d)) ->
    emit_contraction_tile caps d in_dt out_dt m_off len_m n_off len_n ks tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) -> tes_hbm tst1 nm = tes_hbm tst0 nm) /\
    (forall i j, ((i < m_off)%nat \/ (m_off + len_m <= i)%nat \/ (j < n_off)%nat \/ (n_off + len_n <= j)%nat) ->
       tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j = tes_hbm tst0 (tile_hbm_name (cld_out_buf d)) i j) /\
    exists acc0 acc1,
      contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n true ks acc0 acc1 /\
      forall i j, (m_off <= i < m_off + len_m)%nat -> (n_off <= j < n_off + len_n)%nat ->
        match out_dt with
        | TileBF16 =>
            thw_uop hw (TileUnaryCast TileBF16) (acc1 (i - m_off)%nat (j - n_off)%nat) =
            Some (tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j)
        | _ =>
            tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j = acc1 (i - m_off)%nat (j - n_off)%nat
        end.
Proof.
  intros caps hw d in_dt out_dt hbm0 m_off len_m n_off len_n ks tid s tid' tst0 tst1
    Hm Hn Hks Hlh Hrh Hemit Hev.
  unfold emit_contraction_tile in Hemit.
  destruct (ttc_needs_lhs_transpose caps) eqn:Etrn.
  - (* Trainium *)
    destruct (emit_contraction_k_chunks caps d in_dt (accum_var_ref 0 (tile_accum_name tid))
                m_off len_m n_off len_n true ks (S tid)) as [sk tk] eqn:Ek.
    assert (Hacc : if ttc_needs_lhs_transpose caps then exists acc_nm, accum_var_ref 0 (tile_accum_name tid) = accum_var_ref 0 acc_nm
                   else exists t_acc, accum_var_ref 0 (tile_accum_name tid) = tile_var_ref t_acc (tile_var_name t_acc) /\ (t_acc < S tid)%nat)
      by (rewrite Etrn; eexists; reflexivity).
    destruct out_dt; injection Hemit as <- <-;
      inversion Hev as [|? ? ? s_al ? Hal Hr_al]; subst; inversion Hal; subst;
      apply eval_tile_stmts_app in Hr_al as [tst_k [Hev_k Hev_ep]];
      destruct (eval_contraction_k_chunks_rel_ok caps hw d in_dt hbm0 _ m_off len_m n_off len_n true ks (S tid) sk tk _ tst_k
                  Hm Hn Hks Hlh Hrh Hacc Ek Hev_k) as [_ [Hhk Hrelk]].
    + (* TileF32 *)
      step_noop Hev_ep; step_stmt Hev_ep s2 H2; step_stmt Hev_ep s3 H3; step_noop Hev_ep; step_nil Hev_ep.
      inversion H2; subst.
      match goal with Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hw; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hw; injection Hw as <- end.
      destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hm Hn H3) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne); cbn [tes_hbm sbuf_set]; rewrite Hhk; reflexivity.
      * intros i j Hij; rewrite (Hout i j Hij); cbn [tes_hbm sbuf_set]; rewrite Hhk; reflexivity.
      * eexists; eexists; split; [exact Hrelk|].
        intros i j Hi Hj; rewrite (Hin i j Hi Hj); unfold accum_var_ref; cbn [tes_sbuf sbuf_set read_buf_grid tr_id]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt (i - m_off)%nat len_m) ltac:(lia)), (proj2 (Nat.ltb_lt (j - n_off)%nat len_n) ltac:(lia)), !Nat.sub_0_r; cbn [andb]; reflexivity.
    + (* TileBF16 *)
      step_noop Hev_ep; step_stmt Hev_ep s2 H2; step_noop Hev_ep; step_stmt Hev_ep s4 H4;
      step_stmt Hev_ep s5 H5; step_noop Hev_ep; step_noop Hev_ep; step_nil Hev_ep.
      inversion H2; subst.
      match goal with Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hw; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hw; injection Hw as <- end.
      destruct (eval_sbuf_unary_step _ _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [_ [_ Hu4]]]]].
      destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hm Hn H5) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne), Hh4; cbn [tes_hbm sbuf_set]; rewrite Hhk; reflexivity.
      * intros i j Hij; rewrite (Hout i j Hij), Hh4; cbn [tes_hbm sbuf_set]; rewrite Hhk; reflexivity.
      * eexists; eexists; split; [exact Hrelk|].
        intros i j Hi Hj; rewrite (Hin i j Hi Hj).
        specialize (Hu4 (i - m_off)%nat (j - n_off)%nat ltac:(lia) ltac:(lia)).
        unfold accum_var_ref in *; cbn [tes_sbuf sbuf_set read_buf_grid tr_id] in Hu4 |- *; unfold grid_map_set in Hu4; rewrite String.eqb_refl in Hu4.
        cbn [Nat.leb Nat.add] in Hu4; rewrite (proj2 (Nat.ltb_lt (i - m_off)%nat len_m) ltac:(lia)), (proj2 (Nat.ltb_lt (j - n_off)%nat len_n) ltac:(lia)), !Nat.sub_0_r in Hu4; cbn [andb] in Hu4; exact Hu4.
    + (* TileF8E4M3 *)
      step_noop Hev_ep; step_stmt Hev_ep s2 H2; step_stmt Hev_ep s3 H3; step_noop Hev_ep; step_nil Hev_ep.
      inversion H2; subst.
      match goal with Hw : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_write in Hw; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hw; injection Hw as <- end.
      destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hm Hn H3) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne); cbn [tes_hbm sbuf_set]; rewrite Hhk; reflexivity.
      * intros i j Hij; rewrite (Hout i j Hij); cbn [tes_hbm sbuf_set]; rewrite Hhk; reflexivity.
      * eexists; eexists; split; [exact Hrelk|].
        intros i j Hi Hj; rewrite (Hin i j Hi Hj); unfold accum_var_ref; cbn [tes_sbuf sbuf_set read_buf_grid tr_id]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite (proj2 (Nat.ltb_lt (i - m_off)%nat len_m) ltac:(lia)), (proj2 (Nat.ltb_lt (j - n_off)%nat len_n) ltac:(lia)), !Nat.sub_0_r; cbn [andb]; reflexivity.
  - (* TPU *)
    destruct (emit_contraction_k_chunks caps d in_dt (tile_var_ref tid (tile_var_name tid))
                m_off len_m n_off len_n true ks (S tid)) as [sk tk] eqn:Ek.
    assert (Hacc : if ttc_needs_lhs_transpose caps then exists acc_nm, tile_var_ref tid (tile_var_name tid) = accum_var_ref 0 acc_nm
                   else exists t_acc, tile_var_ref tid (tile_var_name tid) = tile_var_ref t_acc (tile_var_name t_acc) /\ (t_acc < S tid)%nat)
      by (rewrite Etrn; exists tid; split; [reflexivity|lia]).
    destruct out_dt; injection Hemit as <- <-;
      inversion Hev as [|? ? ? s_al ? Hal Hr_al]; subst; inversion Hal; subst;
      apply eval_tile_stmts_app in Hr_al as [tst_k [Hev_k Hev_ep]];
      destruct (eval_contraction_k_chunks_rel_ok caps hw d in_dt hbm0 _ m_off len_m n_off len_n true ks (S tid) sk tk
                  (sbuf_set tst0 (tile_var_name tid) tile_grid_zero) tst_k
                  Hm Hn Hks Hlh Hrh Hacc Ek Hev_k) as [_ [Hhk Hrelk]].
    + (* TileF32 *)
      step_stmt Hev_ep s1 H1; step_noop Hev_ep; step_nil Hev_ep.
      destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hm Hn H1) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne), Hhk; reflexivity.
      * intros i j Hij; rewrite (Hout i j Hij), Hhk; reflexivity.
      * eexists; eexists; split; [exact Hrelk|].
        intros i j Hi Hj; rewrite (Hin i j Hi Hj); unfold tile_var_ref; cbn [read_buf_grid tr_id]; reflexivity.
    + (* TileBF16 *)
      step_noop Hev_ep; step_stmt Hev_ep s2 H2; step_stmt Hev_ep s3 H3; step_noop Hev_ep; step_noop Hev_ep; step_nil Hev_ep.
      destruct (eval_sbuf_unary_step _ _ _ _ _ _ _ _ _ H2) as [Hh2 [_ [_ [_ [_ Hu2]]]]].
      destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hm Hn H3) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne), Hh2, Hhk; reflexivity.
      * intros i j Hij; rewrite (Hout i j Hij), Hh2, Hhk; reflexivity.
      * eexists; eexists; split; [exact Hrelk|].
        intros i j Hi Hj; rewrite (Hin i j Hi Hj); unfold tile_var_ref; cbn [read_buf_grid tr_id]; exact (Hu2 (i - m_off)%nat (j - n_off)%nat ltac:(lia) ltac:(lia)).
    + (* TileF8E4M3 *)
      step_stmt Hev_ep s1 H1; step_noop Hev_ep; step_nil Hev_ep.
      destruct (eval_hbm_store_window _ _ _ _ _ _ _ _ _ _ Hm Hn H1) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne), Hhk; reflexivity.
      * intros i j Hij; rewrite (Hout i j Hij), Hhk; reflexivity.
      * eexists; eexists; split; [exact Hrelk|].
        intros i j Hi Hj; rewrite (Hin i j Hi Hj); unfold tile_var_ref; cbn [read_buf_grid tr_id]; reflexivity.
Qed.

Local Lemma eval_contraction_n_chunks_rel :
  forall caps hw d in_dt out_dt hbm0 m_off len_m n_lo ns ks tid s tid' tst0 tst1,
    (0 < len_m)%nat ->
    chunks_ordered_from n_lo ns ->
    (forall no ln, In (no, ln) ns -> (no + ln <= cld_n d)%nat) ->
    (forall ko lk, In (ko, lk) ks -> (0 < lk)%nat) ->
    cld_out_buf d <> cld_lhs_buf d ->
    cld_out_buf d <> cld_rhs_buf d ->
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    emit_contraction_n_chunks caps d in_dt out_dt m_off len_m ns ks tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall i j, ((i < m_off)%nat \/ (m_off + len_m <= i)%nat \/ (j < n_lo)%nat \/ (cld_n d <= j)%nat) ->
       tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j = tes_hbm tst0 (tile_hbm_name (cld_out_buf d)) i j) /\
    forall n_off len_n, In (n_off, len_n) ns ->
      exists acc0 acc1,
        contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n true ks acc0 acc1 /\
        forall i j, (m_off <= i < m_off + len_m)%nat -> (n_off <= j < n_off + len_n)%nat ->
          match out_dt with
          | TileBF16 =>
              thw_uop hw (TileUnaryCast TileBF16) (acc1 (i - m_off)%nat (j - n_off)%nat) =
              Some (tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j)
          | _ =>
              tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j = acc1 (i - m_off)%nat (j - n_off)%nat
          end.
Proof.
  intros caps hw d in_dt out_dt hbm0 m_off len_m n_lo ns; revert n_lo.
  induction ns as [|[n_off len_n] rest IH];
    intros n_lo ks tid s tid' tst0 tst1 Hm Hord Hbd Hks Hnl Hnr Hoth Hemit Hev; cbn in Hemit, Hord.
  - injection Hemit as Hs Htid; subst s tid'; inversion Hev; subst;
    split; [exact Hoth | split; [intros ? ? _; reflexivity | intros ? ? Hin; inversion Hin]].
  - destruct Hord as [Hln [Hle Hord_r]].
    assert (Hbd1 : (n_off + len_n <= cld_n d)%nat) by (apply Hbd; left; reflexivity).
    destruct (emit_contraction_tile caps d in_dt out_dt m_off len_m n_off len_n ks tid) as [s1 tid1] eqn:E1.
    destruct (emit_contraction_n_chunks caps d in_dt out_dt m_off len_m rest ks tid1) as [s2 tid2] eqn:E2.
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hlh : tes_hbm tst0 (tile_hbm_name (cld_lhs_buf d)) = hbm0 (tile_hbm_name (cld_lhs_buf d)))
      by (apply Hoth; intro Hq; apply Hnl; symmetry; apply tile_hbm_name_inj; exact Hq).
    assert (Hrh : tes_hbm tst0 (tile_hbm_name (cld_rhs_buf d)) = hbm0 (tile_hbm_name (cld_rhs_buf d)))
      by (apply Hoth; intro Hq; apply Hnr; symmetry; apply tile_hbm_name_inj; exact Hq).
    destruct (eval_contraction_tile_rel caps hw d in_dt out_dt hbm0 m_off len_m n_off len_n ks tid s1 tid1 tst0 tst_m
                Hm Hln Hks Hlh Hrh E1 Hev1) as [Ho1 [Hout1 [acc0 [acc1 [Hrk1 Hval1]]]]].
    assert (Ho_m : forall nm, nm <> tile_hbm_name (cld_out_buf d) -> tes_hbm tst_m nm = hbm0 nm)
      by (intros nm Hne; rewrite Ho1 by exact Hne; apply Hoth; exact Hne).
    destruct (IH (n_off + len_n)%nat ks tid1 s2 tid2 tst_m tst1 Hm Hord_r
                (fun no ln Hin => Hbd no ln (or_intror Hin)) Hks Hnl Hnr Ho_m E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    repeat split; [exact Ho2| |].
    + intros i j Hij; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros no ln [Heq|Hin]; [inversion Heq; subst no ln|exact (Hwin2 no ln Hin)].
      exists acc0, acc1; split; [exact Hrk1|].
      intros i j Hi Hj; rewrite Hout2 by lia; exact (Hval1 i j Hi Hj).
Qed.

Local Lemma eval_contraction_m_chunks_rel :
  forall caps hw d in_dt out_dt hbm0 m_lo ms ns ks tid s tid' tst0 tst1,
    chunks_ordered_from m_lo ms ->
    chunks_ordered_from 0%nat ns ->
    (forall mo lm, In (mo, lm) ms -> (mo + lm <= cld_m d)%nat) ->
    (forall no ln, In (no, ln) ns -> (no + ln <= cld_n d)%nat) ->
    (forall ko lk, In (ko, lk) ks -> (0 < lk)%nat) ->
    cld_out_buf d <> cld_lhs_buf d ->
    cld_out_buf d <> cld_rhs_buf d ->
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    emit_contraction_m_chunks caps d in_dt out_dt ms ns ks tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (cld_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall i j, ((i < m_lo)%nat \/ (cld_m d <= i)%nat \/ (cld_n d <= j)%nat) ->
       tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j = tes_hbm tst0 (tile_hbm_name (cld_out_buf d)) i j) /\
    forall m_off len_m n_off len_n, In (m_off, len_m) ms -> In (n_off, len_n) ns ->
      exists acc0 acc1,
        contraction_k_chunks_rel caps hw d in_dt hbm0 m_off len_m n_off len_n true ks acc0 acc1 /\
        forall i j, (m_off <= i < m_off + len_m)%nat -> (n_off <= j < n_off + len_n)%nat ->
          match out_dt with
          | TileBF16 =>
              thw_uop hw (TileUnaryCast TileBF16) (acc1 (i - m_off)%nat (j - n_off)%nat) =
              Some (tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j)
          | _ =>
              tes_hbm tst1 (tile_hbm_name (cld_out_buf d)) i j = acc1 (i - m_off)%nat (j - n_off)%nat
          end.
Proof.
  intros caps hw d in_dt out_dt hbm0 m_lo ms; revert m_lo.
  induction ms as [|[m_off len_m] rest IH];
    intros m_lo ns ks tid s tid' tst0 tst1 Hord_m Hord_n Hbd_m Hbd_n Hks Hnl Hnr Hoth Hemit Hev;
    cbn in Hemit, Hord_m.
  - injection Hemit as Hs Htid; subst s tid'; inversion Hev; subst;
    split; [exact Hoth | split; [intros ? ? _; reflexivity | intros ? ? ? ? Hin; inversion Hin]].
  - destruct Hord_m as [Hlm [Hle Hord_mr]].
    assert (Hbd1 : (m_off + len_m <= cld_m d)%nat) by (apply Hbd_m; left; reflexivity).
    destruct (emit_contraction_n_chunks caps d in_dt out_dt m_off len_m ns ks tid) as [s1 tid1] eqn:E1.
    destruct (emit_contraction_m_chunks caps d in_dt out_dt rest ns ks tid1) as [s2 tid2] eqn:E2.
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    destruct (eval_contraction_n_chunks_rel caps hw d in_dt out_dt hbm0 m_off len_m 0%nat ns ks tid s1 tid1 tst0 tst_m
                Hlm Hord_n Hbd_n Hks Hnl Hnr Hoth E1 Hev1) as [Ho1 [Hout1 Hwin1]].
    destruct (IH (m_off + len_m)%nat ns ks tid1 s2 tid2 tst_m tst1 Hord_mr Hord_n
                (fun mo lm Hin => Hbd_m mo lm (or_intror Hin)) Hbd_n Hks Hnl Hnr Ho1 E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    repeat split; [exact Ho2| |].
    + intros i j Hij; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros mo lm no ln [Heq|Hin] Hn_in; [inversion Heq; subst mo lm|exact (Hwin2 mo lm no ln Hin Hn_in)].
      destruct (Hwin1 no ln Hn_in) as [acc0 [acc1 [Hrk1 Hval1]]].
      exists acc0, acc1; split; [exact Hrk1|].
      intros i j Hi Hj; rewrite Hout2 by lia; exact (Hval1 i j Hi Hj).
Qed.

Local Lemma recognize_contraction_leaf_props : forall senv lo hi step iv body d,
  recognize_contraction_leaf TilePolicyBounded senv lo hi step iv body = Some d ->
  (0 < cld_m d /\ 0 < cld_n d /\ 0 < cld_k d)%nat /\
  cld_out_buf d <> cld_lhs_buf d /\
  cld_out_buf d <> cld_rhs_buf d.
Proof.
  intros senv lo hi step iv body d Hrec.
  unfold recognize_contraction_leaf in Hrec.
  destruct (check_unit_for_bounds senv lo hi step) as [mz|] eqn:Em; [|discriminate].
  pose proof (check_unit_for_bounds_pos _ _ _ _ _ Em) as Hmp.
  destruct (mz <? tile_index_bound); [|cbn in Hrec; discriminate]; cbn [negb] in Hrec.
  destruct body as [|i0 r0]; [discriminate|].
  destruct i0; try discriminate.
  destruct arguments, initial, results, types; try discriminate.
  destruct r0 as [k0 [|? ?]|? ?]; try discriminate; destruct k0; try discriminate.
  destruct (check_unit_for_bounds _ lower upper step0) as [nz|] eqn:En; [|discriminate].
  pose proof (check_unit_for_bounds_pos _ _ _ _ _ En) as Hnp.
  destruct ((nz <? tile_index_bound) && (mz * nz <? tile_index_bound)); [|cbn in Hrec; discriminate]; cbn [negb] in Hrec.
  destruct (split_straight_region body) as [pre_n tail_n].
  destruct (run_straight_instrs false _ pre_n) as [senv_pre|]; [|discriminate].
  destruct tail_n as [|ik post_n]; [discriminate|].
  destruct ik; try discriminate.
  destruct arguments as [|? [|? ?]], initial as [|? [|? ?]], results as [|? [|? ?]], types as [|[| |[]|] [|? ?]]; try discriminate.
  destruct (se_lookup_float senv_pre _); [|discriminate].
  destruct (is_fp32_zero _); [|cbn in Hrec; discriminate]; cbn [negb] in Hrec.
  destruct (check_unit_for_bounds senv_pre lower0 upper0 step1) as [kz|] eqn:Ek; [|discriminate].
  pose proof (check_unit_for_bounds_pos _ _ _ _ _ Ek) as Hkp.
  destruct ((kz <? tile_index_bound) && (mz * kz <? tile_index_bound) && (kz * nz <? tile_index_bound)); [|cbn in Hrec; discriminate]; cbn [negb] in Hrec.
  destruct (split_straight_region body0) as [k_in k_tl]; destruct k_tl as [kk [|? [|? ?]]|? ?]; try discriminate; destruct kk; try discriminate.
  destruct (run_straight_instrs false _ k_in); [|discriminate].
  destruct (se_lookup_float _ _); [|discriminate].
  destruct (match_mac_expr _ _) as [[oa ob]|]; [|discriminate].
  destruct (match_contraction_operands _ _ _ _ _ _ oa ob) as [[[[lb rb] inf] ltr]|]; [|discriminate].
  destruct (split_straight_region post_n) as [p_in p_tl]; destruct p_tl as [kp [|? ?]|? ?]; try discriminate; destruct kp; try discriminate.
  destruct (run_straight_instrs true _ p_in); [|discriminate].
  destruct (se_stores _) as [|st [|? ?]]; try discriminate.
  destruct (index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) _); [|discriminate].
  destruct (match_contraction_epilogue _ (ss_val st)) as [ofmt|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) lb) as [lp|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) rb) as [rp|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st)) as [op|]; [|discriminate].
  match goal with Hrec : (if ?cond then _ else _) = Some _ |- _ => destruct cond eqn:Echk; [|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[_ Hnl] Hnr].
  apply Bool.negb_true_iff in Hnl, Hnr; apply Nat.eqb_neq in Hnl, Hnr.
  injection Hrec as <-; cbn; repeat split; try lia; assumption.
Qed.

(** Genuine operational soundness of Leaf 2 contraction lowering:
    connects [eval_tile_stmts hw tst0 stmts tst1] on the ACTUAL emitted statements [stmts]
    directly to HBM framing and [contraction_k_chunks_rel] over the ACTUAL [tes_hbm tst0] words! *)
Theorem lower_contraction_leaf_sound :
  forall caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1,
    lower_contraction_leaf caps TilePolicyBounded senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat -> (0 < ttc_tile_k caps)%nat ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    contraction_bounded_hbm_spec caps hw d (tes_hbm tst0) (tes_hbm tst1).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1 Hlow Htp Htf Htk Hev.
  unfold lower_contraction_leaf in Hlow.
  destruct (recognize_contraction_leaf TilePolicyBounded senv lo hi step iv body) as [d0|] eqn:Erec; [|discriminate].
  destruct (floating_format_to_tile_dtype (cld_in_fmt d0)) as [in_dt|] eqn:Ein; [|discriminate].
  destruct (floating_format_to_tile_dtype (cld_out_fmt d0)) as [out_dt|] eqn:Eout; [|discriminate].
  destruct (emit_contraction_m_chunks caps d0 in_dt out_dt
              (tile_peel_chunks (cld_m d0) (ttc_tile_p caps))
              (tile_peel_chunks (cld_n d0) (ttc_tile_f caps))
              (tile_peel_chunks (cld_k d0) (ttc_tile_k caps)) tid) as [s0 t0] eqn:Em.
  injection Hlow as <- <- <- <-.
  destruct (recognize_contraction_leaf_props _ _ _ _ _ _ _ Erec) as [[Hpm [Hpn Hpk]] [Hnl Hnr]].
  destruct (eval_contraction_m_chunks_rel caps hw d0 in_dt out_dt (tes_hbm tst0) 0%nat
              (tile_peel_chunks (cld_m d0) (ttc_tile_p caps))
              (tile_peel_chunks (cld_n d0) (ttc_tile_f caps))
              (tile_peel_chunks (cld_k d0) (ttc_tile_k caps)) tid s0 t0 tst0 tst1
              (tile_peel_chunks_ordered_from (cld_m d0) (ttc_tile_p caps) Htp)
              (tile_peel_chunks_ordered_from (cld_n d0) (ttc_tile_f caps) Htf)
              (fun mo lm Hin => proj2 (tile_peel_chunks_bounds (cld_m d0) (ttc_tile_p caps) mo lm Htp Hin))
              (fun no ln Hin => proj2 (tile_peel_chunks_bounds (cld_n d0) (ttc_tile_f caps) no ln Htf Hin))
              (fun ko lk Hin => ltac:(pose proof (proj1 (tile_peel_chunks_bounds (cld_k d0) (ttc_tile_k caps) ko lk Htk Hin)); lia))
              Hnl Hnr (fun _ _ => eq_refl) Em Hev)
    as [Hoth [Hout Hwin]].
  repeat split; try exact Hpm; try exact Hpn; try exact Hpk; try exact Hnl; try exact Hnr; try exact Hoth.
  - intros i j Hij; apply Hout; lia.
  - exists in_dt, out_dt; split; [exact Ein|split; [exact Eout|exact Hwin]].
Qed.

(** Chained BF16 [MmaEnvelope] error bound directly over the ACTUAL executed K-chunk trace
    [contraction_k_chunks_rel] and ACTUAL HBM words in [hbm0] (Trainium and TPU)! *)
Theorem contraction_k_chunks_rel_bf16_chained :
  forall caps params hw d hbm0 m_off len_m n_off len_n is_first ks acc0 acc1 i_rel j_rel,
    contraction_k_chunks_rel caps hw d TileBF16 hbm0 m_off len_m n_off len_n is_first ks acc0 acc1 ->
    bounded_tile_layout_hw_ok hw ->
    (if ttc_needs_lhs_transpose caps then tile_hw_trn_conforms params hw else tile_hw_tpu_conforms params hw) ->
    (i_rel < len_m)%nat -> (j_rel < len_n)%nat ->
    (forall k_off len_k acc_w,
       In (k_off, len_k) ks ->
       (acc_w = 0 \/ floating_raw_valid Binary32 acc_w) ->
       mma_guardb bf16_mma_normal_spec params
         (contraction_k_chunk_dot d hbm0 (m_off + i_rel)%nat (n_off + j_rel)%nat k_off len_k acc_w) = true) ->
    forall source_initial prior_error,
      (is_first = true -> source_initial = 0 /\ prior_error = 0) ->
      (is_first = false ->
         floating_raw_valid Binary32 (acc0 i_rel j_rel) /\
         exists u0,
           floating_finite_units (mma_acc_format bf16_mma_normal_spec) (acc0 i_rel j_rel) = Some u0 /\
           Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) u0 - source_initial) <= prior_error) ->
      ks <> [] ->
      exists units_final decs,
        Forall2 (fun '(k_off, len_k) dec =>
          exists unscaled_p,
            mma_unscaled_products bf16_mma_normal_spec
              (map (fun p => contraction_logical_lhs d hbm0 (m_off + i_rel)%nat (k_off + p)%nat) (seq 0 len_k))
              (map (fun p => contraction_logical_rhs d hbm0 (k_off + p)%nat (n_off + j_rel)%nat) (seq 0 len_k))
            = Some unscaled_p /\
            mma_product_units dec = mma_scale_products (mma_product_scale bf16_mma_normal_spec) unscaled_p)
          ks decs /\
        floating_raw_valid Binary32 (acc1 i_rel j_rel) /\
        floating_finite_units (mma_acc_format bf16_mma_normal_spec) (acc1 i_rel j_rel) = Some units_final /\
        Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) units_final -
                 (source_initial + fold_right (fun dec a => mma_sum (mma_product_units dec) + a) 0 decs)) <=
          prior_error + fold_right (fun dec a => mma_error params (mma_norm dec) + a) 0 decs.
Proof.
  intros caps params hw d hbm0 m_off len_m n_off len_n is_first ks acc0 acc1 i_rel j_rel Hrel.
  induction Hrel as [is_f acc | is_f k_off len_k rest acc0 g_lhs g_rhs g_mid acc_next acc1 Hrhs Hlhs Hmm Hgn Hrest IH];
    intros Hlay Hconf Hi Hj Hguard source_initial prior_error Hfst Hnfst Hne; [contradiction|].
  set (i := (m_off + i_rel)%nat).
  set (j := (n_off + j_rel)%nat).
  set (acc_in := if is_f then 0 else acc0 i_rel j_rel).
  set (dot := contraction_k_chunk_dot d hbm0 i j k_off len_k acc_in).
  assert (Hacc_ok : acc_in = 0 \/ floating_raw_valid Binary32 acc_in).
  { subst acc_in; destruct is_f; [left; reflexivity | right; exact (proj1 (Hnfst eq_refl))]. }
  assert (Hg1 : mma_guardb bf16_mma_normal_spec params dot = true)
    by (apply Hguard; [left; reflexivity | exact Hacc_ok]).
  assert (Henv : mma_output_envelope bf16_mma_normal_spec params dot (g_mid i_rel j_rel)).
  { specialize (Hlhs Hlay).
    destruct (ttc_needs_lhs_transpose caps) eqn:Etrn.
    - destruct Hconf as [nov [nacc [[Hcov Hcacc] [Hmw_ov Hmw_acc]]]].
      assert (Hdot_eq : trn_systolic_mma_dot len_k g_lhs g_rhs acc_in i_rel j_rel = dot).
      { unfold trn_systolic_mma_dot, dot, contraction_k_chunk_dot; f_equal;
          apply map_ext_in; intros p Hp; apply in_seq in Hp;
          [apply Hlhs; lia | apply Hrhs; lia]. }
      destruct is_f; cbn [negb] in Hmm.
      + apply (Hcov dot (g_mid i_rel j_rel) Hg1); split; [reflexivity|].
        pose proof (Hmw_ov len_m len_k len_n g_lhs g_rhs acc0 g_mid Hmm i_rel j_rel Hi Hj) as Hn.
        assert (Hl_eq : mma_left (trn_systolic_mma_dot len_k g_lhs g_rhs (acc0 i_rel j_rel) i_rel j_rel) = mma_left dot)
          by (rewrite <- Hdot_eq; reflexivity).
        assert (Hr_eq : mma_right (trn_systolic_mma_dot len_k g_lhs g_rhs (acc0 i_rel j_rel) i_rel j_rel) = mma_right dot)
          by (rewrite <- Hdot_eq; reflexivity).
        rewrite Hl_eq, Hr_eq in Hn; exact Hn.
      + apply (Hcacc dot (g_mid i_rel j_rel) Hg1).
        pose proof (Hmw_acc len_m len_k len_n g_lhs g_rhs acc0 g_mid Hmm i_rel j_rel Hi Hj) as Hn.
        replace (acc0 i_rel j_rel) with acc_in in Hn by reflexivity.
        rewrite Hdot_eq in Hn; exact Hn.
    - destruct Hconf as [nov [nacc [[Hcov Hcacc] [Hmw_ov Hmw_acc]]]].
      assert (Hdot_eq : tpu_mxu_mma_dot len_k (fun p => g_lhs i_rel p) (fun p => g_rhs p j_rel) acc_in = dot).
      { unfold tpu_mxu_mma_dot, dot, contraction_k_chunk_dot; f_equal;
          apply map_ext_in; intros p Hp; apply in_seq in Hp;
          [apply Hlhs; lia | apply Hrhs; lia]. }
      destruct is_f; cbn [negb] in Hmm.
      + apply (Hcov dot (g_mid i_rel j_rel) Hg1); split; [reflexivity|].
        pose proof (Hmw_ov len_m len_k len_n g_lhs g_rhs acc0 g_mid Hmm i_rel j_rel Hi Hj) as Hn.
        assert (Hl_eq : mma_left (tpu_mxu_mma_dot len_k (fun p => g_lhs i_rel p) (fun p => g_rhs p j_rel) (acc0 i_rel j_rel)) = mma_left dot)
          by (rewrite <- Hdot_eq; reflexivity).
        assert (Hr_eq : mma_right (tpu_mxu_mma_dot len_k (fun p => g_lhs i_rel p) (fun p => g_rhs p j_rel) (acc0 i_rel j_rel)) = mma_right dot)
          by (rewrite <- Hdot_eq; reflexivity).
        rewrite Hl_eq, Hr_eq in Hn; exact Hn.
      + apply (Hcacc dot (g_mid i_rel j_rel) Hg1).
        pose proof (Hmw_acc len_m len_k len_n g_lhs g_rhs acc0 g_mid Hmm i_rel j_rel Hi Hj) as Hn.
        replace (acc0 i_rel j_rel) with acc_in in Hn by reflexivity.
        rewrite Hdot_eq in Hn; exact Hn. }
  destruct Henv as [dec1 [u1 [Hdec1 [Hval1 [Hfin1 Herr1]]]]].
  assert (Hprods1 : exists unscaled_p,
    mma_unscaled_products bf16_mma_normal_spec
      (map (fun p => contraction_logical_lhs d hbm0 i (k_off + p)%nat) (seq 0 len_k))
      (map (fun p => contraction_logical_rhs d hbm0 (k_off + p)%nat j) (seq 0 len_k)) = Some unscaled_p /\
    mma_product_units dec1 = mma_scale_products (mma_product_scale bf16_mma_normal_spec) unscaled_p /\
    exists u_init,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) acc_in = Some u_init /\
      mma_initial_units dec1 = mma_scale (mma_seed_scale bf16_mma_normal_spec) u_init).
  { unfold decode_mma_dot in Hdec1.
    destruct (Nat.eqb _ _ && Nat.eqb _ _ && mma_acc_operandb _ _); [|discriminate].
    destruct (floating_finite_units (mma_acc_format bf16_mma_normal_spec) (mma_accumulator dot)) as [ui|] eqn:Eui; [|discriminate].
    destruct (mma_unscaled_products bf16_mma_normal_spec (mma_left dot) (mma_right dot)) as [up|] eqn:Eup; [|discriminate].
    injection Hdec1 as <-; exists up; split; [exact Eup|split; [reflexivity|exists ui; split; [exact Eui|reflexivity]]]. }
  destruct Hprods1 as [up1 [Hup1 [Hp1 [u_init [Hui Hinit_eq]]]]].
  assert (Hstep_err : Z.abs (mma_scale (mma_seed_scale bf16_mma_normal_spec) u1 -
                              (source_initial + mma_sum (mma_product_units dec1))) <=
                      prior_error + mma_error params (mma_norm dec1)).
  { apply (mma_chained_error bf16_mma_normal_spec params dot dec1 (g_mid i_rel j_rel) u1 source_initial prior_error
             Hdec1 (ex_intro _ dec1 (ex_intro _ u1 (conj Hdec1 (conj Hval1 (conj Hfin1 Herr1))))) Hfin1).
    destruct is_f.
    - destruct (Hfst eq_refl) as [-> ->].
      subst acc_in; change (floating_finite_units (mma_acc_format bf16_mma_normal_spec) 0) with (Some 0) in Hui.
      injection Hui as <-; rewrite Hinit_eq; unfold mma_scale; rewrite Z.mul_0_r; cbn; lia.
    - destruct (Hnfst eq_refl) as [_ [u0 [Hu0 Hpr0]]].
      subst acc_in; rewrite Hu0 in Hui; injection Hui as <-; rewrite Hinit_eq; exact Hpr0. }
  destruct rest as [|[ko2 lk2] rest2].
  - inversion Hrest; subst.
    exists u1, [dec1]; split.
    + constructor; [exists up1; split; [exact Hup1|exact Hp1] | constructor].
    + rewrite (Hgn i_rel j_rel Hi Hj); split; [exact Hval1 | split; [exact Hfin1 |]].
      cbn [fold_right]; lia.
  - destruct (IH Hlay Hconf Hi Hj
                (fun ko lk aw Hin Haw => Hguard ko lk aw (or_intror Hin) Haw)
                (source_initial + mma_sum (mma_product_units dec1))
                (prior_error + mma_error params (mma_norm dec1))
                (fun H => ltac:(discriminate))
                (fun _ => conj (eq_rect_r (floating_raw_valid Binary32) Hval1 (Hgn i_rel j_rel Hi Hj))
                            (ex_intro _ u1 (conj (eq_rect_r (fun z => floating_finite_units (mma_acc_format bf16_mma_normal_spec) z = Some u1) Hfin1 (Hgn i_rel j_rel Hi Hj)) Hstep_err)))
                ltac:(discriminate))
      as [u_fin [decs_r [Hfa_r [Hv_fin [Hf_fin He_fin]]]]].
    exists u_fin, (dec1 :: decs_r); split.
    + constructor; [exists up1; split; [exact Hup1|exact Hp1] | exact Hfa_r].
    + split; [exact Hv_fin | split; [exact Hf_fin |]].
      cbn [fold_right]; lia.
Qed.

(** FP8 E4M3FN operational envelope theorem over an actual single-K-chunk execution of
    [contraction_k_chunks_rel] on the ACTUAL HBM words in [hbm0]! *)
Theorem contraction_k_chunks_rel_fp8_envelope :
  forall caps spec params native hw d hbm0 m_off len_m n_off len_n k_off len_k acc0 acc1 i_rel j_rel,
    contraction_k_chunks_rel caps hw d TileF8E4M3 hbm0 m_off len_m n_off len_n true [(k_off, len_k)] acc0 acc1 ->
    bounded_tile_layout_hw_ok hw ->
    fp8_mma_numerical_conformance spec params e4m3_mma_cap_parameters native ->
    (forall m k n gl gr ga go,
       thw_matmul hw TileF8E4M3 false m k n gl gr ga false = Some go ->
       forall r c, (r < m)%nat -> (c < n)%nat ->
         native (if ttc_needs_lhs_transpose caps then trn_systolic_mma_dot k gl gr 0 r c
                 else tpu_mxu_mma_dot k (fun p => gl r p) (fun p => gr p c) 0) (go r c)) ->
    (i_rel < len_m)%nat -> (j_rel < len_n)%nat ->
    let dot := contraction_k_chunk_dot d hbm0 (m_off + i_rel)%nat (n_off + j_rel)%nat k_off len_k 0 in
    mma_guardb spec params dot = true ->
    fp8_mma_output_envelope spec params e4m3_mma_cap_parameters dot (acc1 i_rel j_rel).
Proof.
  intros caps spec params native hw d hbm0 m_off len_m n_off len_n k_off len_k acc0 acc1 i_rel j_rel
    Hrel Hlay Hconf Hmw Hi Hj dot Hguard.
  inversion Hrel as [|? ? ? ? ? gl gr gm an ? Hrhs Hlhs Hmm Hgn Hrest]; subst.
  inversion Hrest; subst.
  rewrite (Hgn i_rel j_rel Hi Hj).
  apply (Hconf dot (gm i_rel j_rel) Hguard).
  pose proof (Hmw len_m len_k len_n gl gr acc0 gm Hmm i_rel j_rel Hi Hj) as Hn.
  specialize (Hlhs Hlay).
  assert (Hdot_eq : (if ttc_needs_lhs_transpose caps then trn_systolic_mma_dot len_k gl gr 0 i_rel j_rel
                     else tpu_mxu_mma_dot len_k (fun p => gl i_rel p) (fun p => gr p j_rel) 0) = dot).
  { destruct (ttc_needs_lhs_transpose caps); unfold trn_systolic_mma_dot, tpu_mxu_mma_dot, dot, contraction_k_chunk_dot;
      f_equal; apply map_ext_in; intros p Hp; apply in_seq in Hp; [apply Hlhs; lia | apply Hrhs; lia | apply Hlhs; lia | apply Hrhs; lia]. }
  rewrite Hdot_eq in Hn; exact Hn.
Qed.

(** * Section 2e: Leaf 3 — Row-Reduction Tile Leaf ([RrkRmsNorm] & [RrkOnlineSoftmax]) *)

Inductive row_reduce_kind : Type :=
| RrkRmsNorm
| RrkOnlineSoftmax.

Record row_reduce_leaf_desc : Type := mk_row_reduce_leaf_desc {
  rrd_kind : row_reduce_kind;
  rrd_rows : nat;
  rrd_cols : nat;
  rrd_in_buf : nat;
  rrd_out_buf : nat;
  rrd_weight_buf : option nat;
  rrd_eps_raw : Z;
}.

(** Strictly positive finite binary32 constant check (used for RMSNorm [eps > 0]). *)
Definition fp32_pos_finiteb (raw : Z) : bool :=
  floating_raw_validb Binary32 raw &&
  match floating_compute_decode Binary32 raw with
  | S754_finite false _ _ => true
  | _ => false
  end.

Definition is_2d_fp32_load (iv_r iv_c : nat) (cols_z : Z) (e : bound_scalar_expr)
    : option nat :=
  match e with
  | SELoad b Binary32 idx =>
      if index_expr_no_divrem idx &&
         affine_matches idx (0, [(AtomVar iv_r, cols_z); (AtomVar iv_c, 1)]) then
        Some b
      else None
  | _ => None
  end.

Definition is_col_fp32_load (iv_c : nat) (e : bound_scalar_expr) : option nat :=
  match e with
  | SELoad b Binary32 idx =>
      if index_expr_no_divrem idx && affine_matches idx (0, [(AtomVar iv_c, 1)]) then
        Some b
      else None
  | _ => None
  end.

(** Strict sum-of-squares combiner recognizer:
    matches ONLY [acc + x * x], [x * x + acc], or [fma(x, x, acc)] where [x = in[r*C + c]].
    Fails closed on plain sum [acc + x] or any other combiner! *)
Definition match_sum_sq_step (acc_id iv_r iv_c : nat) (cols_z : Z) (e : bound_scalar_expr)
    : option nat :=
  let match_sq x1 x2 :=
    match is_2d_fp32_load iv_r iv_c cols_z x1, is_2d_fp32_load iv_r iv_c cols_z x2 with
    | Some b1, Some b2 => if Nat.eqb b1 b2 then Some b1 else None
    | _, _ => None
    end in
  match e with
  | SEFma x1 x2 (SECarry cid) =>
      if Nat.eqb cid acc_id then match_sq x1 x2 else None
  | SEBinary BinAdd (SECarry cid) (SEBinary BinMul x1 x2) =>
      if Nat.eqb cid acc_id then match_sq x1 x2 else None
  | SEBinary BinAdd (SEBinary BinMul x1 x2) (SECarry cid) =>
      if Nat.eqb cid acc_id then match_sq x1 x2 else None
  | _ => None
  end.

(** Check whether an FP32 constant raw bit pattern equals [1 / cols] or [cols] (within FP32 rounding). *)
Definition fp32_is_inv_cols (cols : nat) (raw : Z) : bool :=
  floating_raw_validb Binary32 raw &&
  match floating_compute_decode Binary32 raw with
  | S754_finite false m e =>
      (* Check |m * 2^e * cols - 1| <= 1e-6: exact integer check without clamping *)
      if (0 <=? e)%Z then
        Z.eqb (Z.pos m * Z.shiftl 1 e * Z.of_nat cols) 1
      else if (-60 <=? e)%Z then
        let den := Z.shiftl 1 (- e) in
        let prod := Z.pos m * Z.of_nat cols in
        (Z.abs (prod - den) * 1000000 <=? den)
      else false
  | _ => false
  end.

Definition fp32_is_cols (cols : nat) (raw : Z) : bool :=
  floating_raw_validb Binary32 raw &&
  match floating_compute_decode Binary32 raw with
  | S754_finite false m e =>
      if (0 <=? e)%Z && (e <=? 24)%Z then
        Z.eqb (Z.pos m * Z.shiftl 1 e) (Z.of_nat cols)
      else if (-23 <=? e)%Z && (e <? 0)%Z then
        Z.eqb (Z.pos m) (Z.of_nat cols * Z.shiftl 1 (- e))
      else false
  | _ => false
  end.

(** Match [ss * (1/C)] or [ss / C] inside RMSNorm denominator. *)
Definition match_mean_ss (ss_id cols : nat) (e : bound_scalar_expr) : bool :=
  match e with
  | SEBinary BinMul (SECarry cid) (SEConstF Binary32 c)
  | SEBinary BinMul (SEConstF Binary32 c) (SECarry cid) =>
      Nat.eqb cid ss_id && fp32_is_inv_cols cols c
  | SEBinary BinDiv (SECarry cid) (SEConstF Binary32 c) =>
      Nat.eqb cid ss_id && fp32_is_cols cols c
  | _ => false
  end.

(** Match [rsqrt(mean_ss + eps)] (after [normalize_scalar_expr_for TilePolicyBounded])
    and return the positive finite [eps] raw word. *)
Definition match_rmsnorm_inv_rms (ss_id cols : nat) (e : bound_scalar_expr) : option Z :=
  match normalize_scalar_expr_for TilePolicyBounded e with
  | SEUnary UnaryRsqrt (SEBinary BinAdd a b) =>
      match a, b with
      | SEConstF Binary32 eps, m | m, SEConstF Binary32 eps =>
          if match_mean_ss ss_id cols m && fp32_pos_finiteb eps then Some eps else None
      | _, _ => None
      end
  | _ => None
  end.

(** Match RMSNorm normalize expression: [x * inv_rms] or [x * inv_rms * w[c]] (any association). *)
Definition match_rmsnorm_apply (in_buf inv_rms_id iv_r iv_c : nat) (cols_z : Z)
    (e : bound_scalar_expr) : option (option nat) :=
  let is_x u :=
    match is_2d_fp32_load iv_r iv_c cols_z u with
    | Some b => Nat.eqb b in_buf
    | None => false
    end in
  let is_inv u :=
    match u with SECarry cid => Nat.eqb cid inv_rms_id | _ => false end in
  let is_x_inv u :=
    match u with
    | SEBinary BinMul a b => (is_x a && is_inv b) || (is_x b && is_inv a)
    | _ => false
    end in
  if is_x_inv e then Some None
  else
    match e with
    | SEBinary BinMul a b =>
        if is_x_inv a then
          match is_col_fp32_load iv_c b with Some wb => Some (Some wb) | None => None end
        else if is_x_inv b then
          match is_col_fp32_load iv_c a with Some wb => Some (Some wb) | None => None end
        else None
    | _ => None
    end.

(** Recognize an RMSNorm row-reduction loop inside [for r in 0..R]. *)
Definition recognize_rmsnorm_body (senv_r : sym_env) (bufs : list param_buf_info)
    (iv_r rows cols : nat) (body_r : structured_region) : option row_reduce_leaf_desc :=
  let cols_z := Z.of_nat cols in
  let '(pre1, tail1) := split_straight_region body_r in
  match run_straight_instrs false senv_r pre1 with
  | None => None
  | Some se1 =>
      match tail1 with
      | RegionDo (ForInstruction lo1 hi1 step1 iv_c1 [ss_arg] [ss_init] [ss_res]
                    [FloatingType Binary32] body_ss) rest1 =>
          match se_lookup_float se1 ss_init with
          | Some init_e =>
              if negb (is_fp32_zero init_e) then None else
              match check_unit_for_bounds se1 lo1 hi1 step1 with
              | Some c1_z =>
                  if negb (Z.eqb c1_z cols_z) then None else
                  let '(ss_instrs, ss_tail) := split_straight_region body_ss in
                  match ss_tail with
                  | RegionEnd YieldExit [ss_next] =>
                      let se_ss0 := se_bind_float (se_bind_idx se1 iv_c1 (IdxVar iv_c1))
                                      ss_arg (SECarry ss_arg) in
                      match run_straight_instrs false se_ss0 ss_instrs with
                      | None => None
                      | Some se_ss1 =>
                          match se_lookup_float se_ss1 ss_next with
                          | None => None
                          | Some ss_e =>
                              match match_sum_sq_step ss_arg iv_r iv_c1 cols_z ss_e with
                              | None => None
                              | Some in_buf =>
                                  let se_mid0 := se_bind_float se1 ss_res (SECarry ss_res) in
                                  let '(mid_instrs, tail2) := split_straight_region rest1 in
                                  match run_straight_instrs false se_mid0 mid_instrs with
                                  | None => None
                                  | Some se_mid1 =>
                                      match tail2 with
                                      | RegionDo (ForInstruction lo2 hi2 step2 iv_c2 [] [] [] [] body_ap)
                                          (RegionEnd YieldExit []) =>
                                          match check_unit_for_bounds se_mid1 lo2 hi2 step2 with
                                          | Some c2_z =>
                                              if negb (Z.eqb c2_z cols_z) then None else
                                              (* Find the inv_rms binding in se_mid1 *)
                                              match find (fun p =>
                                                      match match_rmsnorm_inv_rms ss_res cols (snd p) with
                                                      | Some _ => true | None => false
                                                      end) (se_float se_mid1) with
                                              | None => None
                                              | Some (inv_id, inv_e) =>
                                                  match match_rmsnorm_inv_rms ss_res cols inv_e with
                                                  | None => None
                                                  | Some eps_raw =>
                                                      let '(ap_instrs, ap_tail) := split_straight_region body_ap in
                                                      match ap_tail with
                                                      | RegionEnd YieldExit [] =>
                                                          let se_ap0 := se_bind_float (se_bind_idx se_mid1 iv_c2 (IdxVar iv_c2))
                                                                          inv_id (SECarry inv_id) in
                                                          match run_straight_instrs true se_ap0 ap_instrs with
                                                          | None => None
                                                          | Some se_ap1 =>
                                                              match se_stores se_ap1 with
                                                              | [st] =>
                                                                  if index_expr_no_divrem (ss_idx st) &&
                                                                     affine_matches (ss_idx st) (0, [(AtomVar iv_r, cols_z); (AtomVar iv_c2, 1)]) then
                                                                    match match_rmsnorm_apply in_buf inv_id iv_r iv_c2 cols_z (ss_val st) with
                                                                    | None => None
                                                                    | Some w_opt =>
                                                                        let out_buf := ss_buf_pos st in
                                                                        match lookup_param_buf_by_pos bufs in_buf,
                                                                              lookup_param_buf_by_pos bufs out_buf with
                                                                        | Some ip, Some op =>
                                                                            let w_ok :=
                                                                              match w_opt with
                                                                              | None => true
                                                                              | Some wb =>
                                                                                  negb (Nat.eqb out_buf wb) &&
                                                                                  match lookup_param_buf_by_pos bufs wb with
                                                                                  | Some wp =>
                                                                                      floating_format_eqb (pbi_format wp) Binary32 &&
                                                                                      Nat.eqb cols (Z.to_nat (pbi_extent wp))
                                                                                  | None => false
                                                                                  end
                                                                              end in
                                                                            if floating_format_eqb (pbi_format ip) Binary32 &&
                                                                               floating_format_eqb (pbi_format op) Binary32 &&
                                                                               floating_format_eqb (ss_buf_fmt st) Binary32 &&
                                                                               Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent ip)) &&
                                                                               Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent op)) &&
                                                                               negb (Nat.eqb out_buf in_buf) &&
                                                                               w_ok &&
                                                                               match fp32_raw_to_bounded_tile_scalar eps_raw with
                                                                               | Some _ => true | None => false
                                                                               end then
                                                                              Some (mk_row_reduce_leaf_desc RrkRmsNorm rows cols in_buf out_buf w_opt eps_raw)
                                                                            else None
                                                                        | _, _ => None
                                                                        end
                                                                    end
                                                                  else None
                                                              | _ => None
                                                              end
                                                          end
                                                      | _ => None
                                                      end
                                                  end
                                              end
                                          | None => None
                                          end
                                      | _ => None
                                      end
                                  end
                              end
                          end
                      end
                  | _ => None
                  end
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  end.

(** Strict OnlineSoftmax step recognizers:
    1. Row max: [BinMax(acc, x)] or [BinMax(x, acc)] after bounded normalization;
    2. Shifted exp sum: [acc + exp(x - m)] or [exp(x - m) + acc];
    3. Normalize: [exp(x - m) / s] or [exp(x - m) * recip(s)] or [exp(x - m) * inv_s]. *)
Definition match_row_max_step (acc_id iv_r iv_c : nat) (cols_z : Z) (e : bound_scalar_expr)
    : option nat :=
  match normalize_scalar_expr_for TilePolicyBounded e with
  | SEBinary BinMax (SECarry cid) x | SEBinary BinMax x (SECarry cid) =>
      if Nat.eqb cid acc_id then is_2d_fp32_load iv_r iv_c cols_z x else None
  | _ => None
  end.

Definition is_shifted_exp (in_buf max_id iv_r iv_c : nat) (cols_z : Z)
    (e : bound_scalar_expr) : bool :=
  match normalize_scalar_expr_for TilePolicyBounded e with
  | SEUnary UnaryExp (SEBinary BinSub x (SECarry mid)) =>
      Nat.eqb mid max_id &&
      match is_2d_fp32_load iv_r iv_c cols_z x with
      | Some b => Nat.eqb b in_buf
      | None => false
      end
  | _ => false
  end.

Definition match_shifted_exp_sum_step (sum_id in_buf max_id iv_r iv_c : nat) (cols_z : Z)
    (e : bound_scalar_expr) : bool :=
  match e with
  | SEBinary BinAdd (SECarry cid) ex | SEBinary BinAdd ex (SECarry cid) =>
      Nat.eqb cid sum_id && is_shifted_exp in_buf max_id iv_r iv_c cols_z ex
  | _ => false
  end.

Definition match_softmax_norm_apply (in_buf max_id sum_id iv_r iv_c : nat) (cols_z : Z)
    (e : bound_scalar_expr) : bool :=
  match normalize_scalar_expr_for TilePolicyBounded e with
  | SEBinary BinDiv ex (SECarry sid) =>
      Nat.eqb sid sum_id && is_shifted_exp in_buf max_id iv_r iv_c cols_z ex
  | SEBinary BinMul ex (SEUnary UnaryRecip (SECarry sid))
  | SEBinary BinMul (SEUnary UnaryRecip (SECarry sid)) ex =>
      Nat.eqb sid sum_id && is_shifted_exp in_buf max_id iv_r iv_c cols_z ex
  | _ => false
  end.

Definition recognize_softmax_body (senv_r : sym_env) (bufs : list param_buf_info)
    (iv_r rows cols : nat) (body_r : structured_region) : option row_reduce_leaf_desc :=
  let cols_z := Z.of_nat cols in
  let '(pre1, tail1) := split_straight_region body_r in
  match run_straight_instrs false senv_r pre1 with
  | None => None
  | Some se1 =>
      match tail1 with
      | RegionDo (ForInstruction lo1 hi1 step1 iv_c1 [m_arg] [m_init] [m_res]
                    [FloatingType Binary32] body_m) rest1 =>
          match se_lookup_float se1 m_init with
          | Some m_init_e =>
              if negb (is_fp32_const fp32_neg_inf m_init_e) then None else
              match check_unit_for_bounds se1 lo1 hi1 step1 with
              | Some c1_z =>
                  if negb (Z.eqb c1_z cols_z) then None else
                  let '(m_instrs, m_tail) := split_straight_region body_m in
                  match m_tail with
                  | RegionEnd YieldExit [m_next] =>
                      let se_m0 := se_bind_float (se_bind_idx se1 iv_c1 (IdxVar iv_c1)) m_arg (SECarry m_arg) in
                      match run_straight_instrs false se_m0 m_instrs with
                      | None => None
                      | Some se_m1 =>
                          match se_lookup_float se_m1 m_next with
                          | None => None
                          | Some m_e =>
                              match match_row_max_step m_arg iv_r iv_c1 cols_z m_e with
                              | None => None
                              | Some in_buf =>
                                  let se2_0 := se_bind_float se1 m_res (SECarry m_res) in
                                  let '(pre2, tail2) := split_straight_region rest1 in
                                  match run_straight_instrs false se2_0 pre2 with
                                  | None => None
                                  | Some se2 =>
                                      match tail2 with
                                      | RegionDo (ForInstruction lo2 hi2 step2 iv_c2 [s_arg] [s_init] [s_res]
                                                    [FloatingType Binary32] body_s) rest2 =>
                                          match se_lookup_float se2 s_init with
                                          | Some s_init_e =>
                                              if negb (is_fp32_zero s_init_e) then None else
                                              match check_unit_for_bounds se2 lo2 hi2 step2 with
                                              | Some c2_z =>
                                                  if negb (Z.eqb c2_z cols_z) then None else
                                                  let '(s_instrs, s_tail) := split_straight_region body_s in
                                                  match s_tail with
                                                  | RegionEnd YieldExit [s_next] =>
                                                      let se_s0 := se_bind_float (se_bind_idx se2 iv_c2 (IdxVar iv_c2))
                                                                     s_arg (SECarry s_arg) in
                                                      match run_straight_instrs false se_s0 s_instrs with
                                                      | None => None
                                                      | Some se_s1 =>
                                                          match se_lookup_float se_s1 s_next with
                                                          | None => None
                                                          | Some s_e =>
                                                              if negb (match_shifted_exp_sum_step s_arg in_buf m_res iv_r iv_c2 cols_z s_e) then None else
                                                              let se3_0 := se_bind_float se2 s_res (SECarry s_res) in
                                                              let '(pre3, tail3) := split_straight_region rest2 in
                                                              match run_straight_instrs false se3_0 pre3 with
                                                              | None => None
                                                              | Some se3 =>
                                                                  match tail3 with
                                                                  | RegionDo (ForInstruction lo3 hi3 step3 iv_c3 [] [] [] [] body_ap)
                                                                      (RegionEnd YieldExit []) =>
                                                                      match check_unit_for_bounds se3 lo3 hi3 step3 with
                                                                      | Some c3_z =>
                                                                          if negb (Z.eqb c3_z cols_z) then None else
                                                                          let '(ap_instrs, ap_tail) := split_straight_region body_ap in
                                                                          match ap_tail with
                                                                          | RegionEnd YieldExit [] =>
                                                                              let se_ap0 := se_bind_idx se3 iv_c3 (IdxVar iv_c3) in
                                                                              match run_straight_instrs true se_ap0 ap_instrs with
                                                                              | None => None
                                                                              | Some se_ap1 =>
                                                                                  match se_stores se_ap1 with
                                                                                  | [st] =>
                                                                                      if index_expr_no_divrem (ss_idx st) &&
                                                                                         affine_matches (ss_idx st) (0, [(AtomVar iv_r, cols_z); (AtomVar iv_c3, 1)]) &&
                                                                                         match_softmax_norm_apply in_buf m_res s_res iv_r iv_c3 cols_z (ss_val st) then
                                                                                        let out_buf := ss_buf_pos st in
                                                                                        match lookup_param_buf_by_pos bufs in_buf,
                                                                                              lookup_param_buf_by_pos bufs out_buf with
                                                                                        | Some ip, Some op =>
                                                                                            if floating_format_eqb (pbi_format ip) Binary32 &&
                                                                                               floating_format_eqb (pbi_format op) Binary32 &&
                                                                                               floating_format_eqb (ss_buf_fmt st) Binary32 &&
                                                                                               Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent ip)) &&
                                                                                               Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent op)) &&
                                                                                               negb (Nat.eqb out_buf in_buf) then
                                                                                              Some (mk_row_reduce_leaf_desc RrkOnlineSoftmax rows cols in_buf out_buf None 0)
                                                                                            else None
                                                                                        | _, _ => None
                                                                                        end
                                                                                      else None
                                                                                  | _ => None
                                                                                  end
                                                                              end
                                                                          | _ => None
                                                                          end
                                                                      | None => None
                                                                      end
                                                                  | _ => None
                                                                  end
                                                              end
                                                          end
                                                      end
                                                  | _ => None
                                                  end
                                              | None => None
                                              end
                                          | None => None
                                          end
                                      | _ => None
                                      end
                                  end
                              end
                          end
                      end
                  | _ => None
                  end
              | None => None
              end
          | None => None
          end
      | _ => None
      end
  end.

(** Extract column bound [C] from the first inner [ForInstruction] of a row-reduction body. *)
Definition extract_row_reduce_cols (senv_r : sym_env) (body_r : structured_region) : option Z :=
  let '(pre, tail) := split_straight_region body_r in
  match run_straight_instrs false senv_r pre with
  | None => None
  | Some se1 =>
      match tail with
      | RegionDo (ForInstruction lo hi step _ [_] [_] [_] [FloatingType Binary32] _) _ =>
          check_unit_for_bounds se1 lo hi step
      | _ => None
      end
  end.

Definition recognize_row_reduce_leaf (pol : tile_numerical_policy) (senv : sym_env)
    (lo hi step iv_r : nat) (body_r : structured_region) : option row_reduce_leaf_desc :=
  match pol with
  | TilePolicyExact => None
  | TilePolicyBounded =>
      match check_unit_for_bounds senv lo hi step with
      | None => None
      | Some r_z =>
          if negb (r_z <? tile_index_bound) then None else
          let senv_r := se_bind_idx (se_keep_mem_independent senv) iv_r (IdxVar iv_r) in
          match extract_row_reduce_cols senv_r body_r with
          | None => None
          | Some c_z =>
              if negb ((c_z <? tile_index_bound) && (r_z * c_z <? tile_index_bound) && (c_z <=? 1000000)) then None else
              let rows := Z.to_nat r_z in
              let cols := Z.to_nat c_z in
              match recognize_rmsnorm_body senv_r (se_bufs senv) iv_r rows cols body_r with
              | Some d => Some d
              | None => recognize_softmax_body senv_r (se_bufs senv) iv_r rows cols body_r
              end
          end
      end
  end.

Definition row_reduce_leaf_shape_specs (d : row_reduce_leaf_desc) : list tile_hbm_shape_spec :=
  let base :=
    [mk_tile_hbm_shape_spec (rrd_out_buf d) (rrd_rows d) (rrd_cols d) true;
     mk_tile_hbm_shape_spec (rrd_in_buf d) (rrd_rows d) (rrd_cols d) false] in
  match rrd_weight_buf d with
  | Some wb => base ++ [mk_tile_hbm_shape_spec wb 1%nat (rrd_cols d) false]
  | None => base
  end.

(** Emit one row chunk [(r_off, len_r)] for [RrkRmsNorm] or [RrkOnlineSoftmax]. *)
Definition emit_row_reduce_chunk (d : row_reduce_leaf_desc) (r_off len_r tid : nat)
    : option (list tile_stmt * nat) :=
  let cols := rrd_cols d in
  let in_src := mk_tile_ref (TbrHbm (rrd_in_buf d) (tile_hbm_name (rrd_in_buf d)))
                  [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                   TisRange (TixConst 0) (TixConst (Z.of_nat cols))] in
  let out_dst := mk_tile_ref (TbrHbm (rrd_out_buf d) (tile_hbm_name (rrd_out_buf d)))
                   [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                    TisRange (TixConst 0) (TixConst (Z.of_nat cols))] in
  match rrd_kind d with
  | RrkRmsNorm =>
      match fp32_raw_to_bounded_tile_scalar (rrd_eps_raw d) with
      | None => None
      | Some eps_sc =>
          let t_x := tid in
          let r_x := tile_var_ref t_x (tile_var_name t_x) in
          let t_sq := S t_x in
          let r_sq := tile_var_ref t_sq (tile_var_name t_sq) in
          let t_ss := S t_sq in
          let r_ss := tile_var_ref t_ss (tile_var_name t_ss) in
          let t_den := S t_ss in
          let r_den := tile_var_ref t_den (tile_var_name t_den) in
          let t_inv := S t_den in
          let r_inv := tile_var_ref t_inv (tile_var_name t_inv) in
          let t_norm := S t_inv in
          let r_norm := tile_var_ref t_norm (tile_var_name t_norm) in
          let prefix :=
            [TsAllocTile t_x (tile_var_name t_x) len_r [cols] TileF32 false;
             TsHbmLoad r_x in_src len_r cols false;
             TsAllocTile t_sq (tile_var_name t_sq) len_r [cols] TileF32 false;
             TsAllocTile t_ss (tile_var_name t_ss) len_r [1%nat] TileF32 false;
             TsElemUnaryExact r_sq r_x TileUnarySquare false (Some (len_r, cols));
             TsRowReduce r_ss r_sq TileRedAdd 1%nat len_r cols;
             TsFreeTile t_sq;
             TsAllocTile t_den (tile_var_name t_den) len_r [1%nat] TileF32 false;
             TsElemScalar r_den r_ss TileBinMul (TscRatio 1 (Z.of_nat cols))
               (Some (TileBinAdd, eps_sc)) false (Some (len_r, 1%nat));
             TsFreeTile t_ss;
             TsAllocTile t_inv (tile_var_name t_inv) len_r [1%nat] TileF32 false;
             TsElemLut r_inv r_den TileLutRsqrt None
               (Some (TscRatio 1 1000000, TscInt 1000000)) false (Some (len_r, 1%nat));
             TsFreeTile t_den;
             TsAllocTile t_norm (tile_var_name t_norm) len_r [cols] TileF32 false;
             TsElemScalar r_norm r_x TileBinMul (TscRef r_inv) None false (Some (len_r, cols));
             TsFreeTile t_inv;
             TsFreeTile t_x] in
          match rrd_weight_buf d with
          | None =>
              Some (prefix ++ [TsHbmStore out_dst r_norm len_r cols; TsFreeTile t_norm], S t_norm)
          | Some wb =>
              let w_src := mk_tile_ref (TbrHbm wb (tile_hbm_name wb))
                             [TisRange (TixConst 0) (TixConst 1);
                              TisRange (TixConst 0) (TixConst (Z.of_nat cols))] in
              let t_wr := S t_norm in
              let r_wr := tile_var_ref t_wr (tile_var_name t_wr) in
              let t_wb := S t_wr in
              let r_wb := tile_var_ref t_wb (tile_var_name t_wb) in
              let t_out := S t_wb in
              let r_out := tile_var_ref t_out (tile_var_name t_out) in
              Some (prefix ++
                    [TsAllocTile t_wr (tile_var_name t_wr) 1%nat [cols] TileF32 false;
                     TsHbmLoad r_wr w_src 1%nat cols false;
                     TsAllocTile t_wb (tile_var_name t_wb) len_r [cols] TileF32 false;
                     TsBroadcastRow r_wb r_wr len_r cols TileF32;
                     TsFreeTile t_wr;
                     TsAllocTile t_out (tile_var_name t_out) len_r [cols] TileF32 false;
                     TsElemBinary r_out r_norm r_wb TileBinMul (Some (len_r, cols));
                     TsFreeTile t_wb;
                     TsFreeTile t_norm;
                     TsHbmStore out_dst r_out len_r cols;
                     TsFreeTile t_out], S t_out)
          end
      end
  | RrkOnlineSoftmax =>
      let t_x := tid in
      let r_x := tile_var_ref t_x (tile_var_name t_x) in
      let t_m := S t_x in
      let r_m := tile_var_ref t_m (tile_var_name t_m) in
      let t_sh := S t_m in
      let r_sh := tile_var_ref t_sh (tile_var_name t_sh) in
      let t_ex := S t_sh in
      let r_ex := tile_var_ref t_ex (tile_var_name t_ex) in
      let t_s := S t_ex in
      let r_s := tile_var_ref t_s (tile_var_name t_s) in
      let t_inv := S t_s in
      let r_inv := tile_var_ref t_inv (tile_var_name t_inv) in
      let t_out := S t_inv in
      let r_out := tile_var_ref t_out (tile_var_name t_out) in
      Some ([TsAllocTile t_x (tile_var_name t_x) len_r [cols] TileF32 false;
             TsHbmLoad r_x in_src len_r cols false;
             TsAllocTile t_m (tile_var_name t_m) len_r [1%nat] TileF32 false;
             TsRowReduce r_m r_x TileRedMax 1%nat len_r cols;
             TsAllocTile t_sh (tile_var_name t_sh) len_r [cols] TileF32 false;
             TsElemScalar r_sh r_x TileBinSub (TscRef r_m) None false (Some (len_r, cols));
             TsFreeTile t_m;
             TsFreeTile t_x;
             TsAllocTile t_ex (tile_var_name t_ex) len_r [cols] TileF32 false;
             TsElemLut r_ex r_sh TileLutExp None None false (Some (len_r, cols));
             TsFreeTile t_sh;
             TsAllocTile t_s (tile_var_name t_s) len_r [1%nat] TileF32 false;
             TsRowReduce r_s r_ex TileRedAdd 1%nat len_r cols;
             TsAllocTile t_inv (tile_var_name t_inv) len_r [1%nat] TileF32 false;
             TsElemLut r_inv r_s TileLutRecip None
               (Some (TscInt 1, TscInt 1000000)) false (Some (len_r, 1%nat));
             TsFreeTile t_s;
             TsAllocTile t_out (tile_var_name t_out) len_r [cols] TileF32 false;
             TsElemScalar r_out r_ex TileBinMul (TscRef r_inv) None false (Some (len_r, cols));
             TsFreeTile t_inv;
             TsFreeTile t_ex;
             TsHbmStore out_dst r_out len_r cols;
             TsFreeTile t_out], S t_out)
  end.

Fixpoint emit_row_reduce_chunks (d : row_reduce_leaf_desc) (rs : list (nat * nat)) (tid : nat)
    : option (list tile_stmt * nat) :=
  match rs with
  | [] => Some ([], tid)
  | (r_off, len_r) :: rest =>
      match emit_row_reduce_chunk d r_off len_r tid with
      | None => None
      | Some (s1, tid1) =>
          match emit_row_reduce_chunks d rest tid1 with
          | None => None
          | Some (s2, tid2) => Some (s1 ++ s2, tid2)
          end
      end
  end.

Definition lower_row_reduce_leaf (caps : tile_target_caps) (pol : tile_numerical_policy)
    (senv : sym_env) (tid : nat) (lo hi step iv : nat) (body : structured_region)
    : option (list tile_stmt * row_reduce_leaf_desc * nat * list tile_hbm_shape_spec) :=
  match recognize_row_reduce_leaf pol senv lo hi step iv body with
  | None => None
  | Some d =>
      if Nat.leb (rrd_cols d) (ttc_tile_f caps) then
        let rs := tile_peel_chunks (rrd_rows d) (ttc_tile_p caps) in
        match emit_row_reduce_chunks d rs tid with
        | None => None
        | Some (stmts, tid') => Some (stmts, d, tid', row_reduce_leaf_shape_specs d)
        end
      else None
  end.

(** ** Leaf 3 Theorems: Exact Rejection, Policy Legality, and LUT Domain Discharge Soundness *)

Theorem lower_row_reduce_leaf_rejects_exact : forall caps senv tid lo hi step iv body,
  lower_row_reduce_leaf caps TilePolicyExact senv tid lo hi step iv body = None.
Proof. intros; reflexivity. Qed.

Theorem lower_row_reduce_leaf_policy_ok : forall caps pol senv tid lo hi step iv body stmts d tid' specs,
  lower_row_reduce_leaf caps pol senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros caps [] senv tid lo hi step iv body stmts d tid' specs H;
    [discriminate | reflexivity].
Qed.

(** ** Genuine Operational Soundness of Leaf 3 Row-Reduction Lowering *)

(** Per-row RMSNorm operational specification over the ACTUAL input/output HBM rows. *)
Definition row_reduce_rmsnorm_row_spec (hw : tile_hw_ops) (d : row_reduce_leaf_desc)
    (hbm0 hbm1 : string -> tile_grid) (r : nat) : Prop :=
  exists eps_sc s_inv_c s_eps (sq_row norm_row : nat -> Z) ss mean den inv,
    fp32_raw_to_bounded_tile_scalar (rrd_eps_raw d) = Some eps_sc /\
    thw_eval_ratio hw 1 (Z.of_nat (rrd_cols d)) = Some s_inv_c /\
    eval_const_tile_scalar hw eps_sc = Some s_eps /\
    (forall j, (j < rrd_cols d)%nat ->
       thw_uop hw TileUnarySquare (hbm0 (tile_hbm_name (rrd_in_buf d)) r j) = Some (sq_row j)) /\
    eval_reduce_list (thw_red_step hw TileRedAdd) (map sq_row (seq 0 (rrd_cols d))) = Some ss /\
    thw_bin_op hw TileBinMul ss s_inv_c = Some mean /\
    thw_bin_op hw TileBinAdd mean s_eps = Some den /\
    thw_lut_op hw TileLutRsqrt None den = Some inv /\
    (forall c, (c < rrd_cols d)%nat ->
       thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (rrd_in_buf d)) r c) inv = Some (norm_row c)) /\
    match rrd_weight_buf d with
    | None =>
        forall c, (c < rrd_cols d)%nat ->
          hbm1 (tile_hbm_name (rrd_out_buf d)) r c = norm_row c
    | Some wb =>
        bounded_tile_layout_hw_ok hw ->
        forall c, (c < rrd_cols d)%nat ->
          thw_bin_op hw TileBinMul (norm_row c) (hbm0 (tile_hbm_name wb) 0%nat c) =
          Some (hbm1 (tile_hbm_name (rrd_out_buf d)) r c)
    end.

(** Per-row OnlineSoftmax operational specification over the ACTUAL input/output HBM rows. *)
Definition row_reduce_softmax_row_spec (hw : tile_hw_ops) (d : row_reduce_leaf_desc)
    (hbm0 hbm1 : string -> tile_grid) (r : nat) : Prop :=
  exists m_val s_val inv_val (sh_row ex_row : nat -> Z),
    eval_reduce_list (thw_red_step hw TileRedMax)
      (map (fun j => hbm0 (tile_hbm_name (rrd_in_buf d)) r j) (seq 0 (rrd_cols d))) = Some m_val /\
    (forall j, (j < rrd_cols d)%nat ->
       thw_bin_op hw TileBinSub (hbm0 (tile_hbm_name (rrd_in_buf d)) r j) m_val = Some (sh_row j)) /\
    (forall j, (j < rrd_cols d)%nat ->
       thw_lut_op hw TileLutExp None (sh_row j) = Some (ex_row j)) /\
    eval_reduce_list (thw_red_step hw TileRedAdd) (map ex_row (seq 0 (rrd_cols d))) = Some s_val /\
    thw_lut_op hw TileLutRecip None s_val = Some inv_val /\
    (forall c, (c < rrd_cols d)%nat ->
       thw_bin_op hw TileBinMul (ex_row c) inv_val =
       Some (hbm1 (tile_hbm_name (rrd_out_buf d)) r c)).

(** Unified operational HBM specification for Leaf 3 ([RrkRmsNorm] & [RrkOnlineSoftmax]),
    including HBM framing, per-row ACTUAL output semantics, and instantiated LUT domain discharge! *)
Definition row_reduce_bounded_hbm_spec (hw : tile_hw_ops) (d : row_reduce_leaf_desc)
    (hbm0 hbm1 : string -> tile_grid) : Prop :=
  (0 < rrd_rows d /\ 0 < rrd_cols d)%nat /\
  (Z.of_nat (rrd_cols d) <= 1000000)%Z /\
  (forall nm, nm <> tile_hbm_name (rrd_out_buf d) -> hbm1 nm = hbm0 nm) /\
  (forall r c, ((rrd_rows d <= r)%nat \/ (rrd_cols d <= c)%nat) ->
     hbm1 (tile_hbm_name (rrd_out_buf d)) r c = hbm0 (tile_hbm_name (rrd_out_buf d)) r c) /\
  (forall r, (r < rrd_rows d)%nat ->
     match rrd_kind d with
     | RrkRmsNorm => row_reduce_rmsnorm_row_spec hw d hbm0 hbm1 r
     | RrkOnlineSoftmax => row_reduce_softmax_row_spec hw d hbm0 hbm1 r
     end) /\
  (* Instantiated Trainium & TPU LUT domain discharge at [rrd_cols d] *)
  (forall env scale B eps_scaled xs,
     0 < scale -> 0 <= B -> 0 < eps_scaled -> xs <> [] ->
     0 < tde_lo_den env -> 0 < tde_hi_den env ->
     tde_lo_num env * (scale * scale) <= eps_scaled * tde_lo_den env ->
     (B * B + eps_scaled) * tde_hi_den env <= tde_hi_num env * (scale * scale) ->
     Forall (fun x => Z.abs x <= B) xs ->
     trn_in_domain_q env (trn_sum_squares xs + Z.of_nat (length xs) * eps_scaled)
       (Z.of_nat (length xs) * (scale * scale))) /\
  (forall scale B eps_scaled xs,
     0 < scale -> 0 <= B -> 0 < eps_scaled -> xs <> [] ->
     scale * scale <= eps_scaled * 1000000 ->
     B * B + eps_scaled <= 1000000 * (scale * scale) ->
     Forall (fun x => Z.abs x <= B) xs ->
     tpu_in_domain_q (tpu_vpu_params TpuVpuRsqrt)
       (tpu_sum_squares xs + Z.of_nat (length xs) * eps_scaled)
       (Z.of_nat (length xs) * (scale * scale))) /\
  (forall scale terms,
     0 < scale -> length terms = rrd_cols d ->
     Forall (fun t => 0 <= t <= scale) terms ->
     Exists (fun t => t = scale) terms ->
     trn_in_domain_q (trn1_lut_params TrnActRecipVector) (fold_right Z.add 0 terms) scale /\
     tpu_in_domain_q (tpu_vpu_params TpuVpuRecip) (fold_right Z.add 0 terms) scale).

Local Lemma eval_row_reduce_chunk_spec :
  forall hw d hbm0 r_off len_r tid s tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < rrd_cols d)%nat ->
    tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) = hbm0 (tile_hbm_name (rrd_in_buf d)) ->
    (forall wb, rrd_weight_buf d = Some wb -> tes_hbm tst0 (tile_hbm_name wb) = hbm0 (tile_hbm_name wb)) ->
    emit_row_reduce_chunk d r_off len_r tid = Some (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) -> tes_hbm tst1 nm = tes_hbm tst0 nm) /\
    (forall r c, ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (rrd_cols d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c = tes_hbm tst0 (tile_hbm_name (rrd_out_buf d)) r c) /\
    (forall r, (r_off <= r < r_off + len_r)%nat ->
       match rrd_kind d with
       | RrkRmsNorm => row_reduce_rmsnorm_row_spec hw d hbm0 (tes_hbm tst1) r
       | RrkOnlineSoftmax => row_reduce_softmax_row_spec hw d hbm0 (tes_hbm tst1) r
       end).
Proof.
  intros hw d hbm0 r_off len_r tid s tid' tst0 tst1 Hlr Hcols Hin_h Hw_h Hemit Hev.
  unfold emit_row_reduce_chunk in Hemit.
  destruct (rrd_kind d) eqn:Ek.
  - (* RrkRmsNorm *)
    destruct (fp32_raw_to_bounded_tile_scalar (rrd_eps_raw d)) as [eps_sc|] eqn:Eeps; [|discriminate].
    destruct (fp32_raw_to_bounded_tile_scalar_valid _ _ Eeps) as [_ [Heps_sc Heps_form]].
    assert (Heps_nr : match eps_sc with TscRef _ => False | _ => True end).
    { destruct Heps_form as [[sg [_ He]] | [sg [m [e [_ [_ He]]]]]]; rewrite He; [exact I | destruct (0 <=? e)%Z; exact I]. }
    set (pref :=
      [TsAllocTile tid (tile_var_name tid) len_r [rrd_cols d] TileF32 false;
       TsHbmLoad (tile_var_ref tid (tile_var_name tid))
         (mk_tile_ref (TbrHbm (rrd_in_buf d) (tile_hbm_name (rrd_in_buf d)))
            [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
             TisRange (TixConst 0) (TixConst (Z.of_nat (rrd_cols d)))]) len_r (rrd_cols d) false;
       TsAllocTile (S tid) (tile_var_name (S tid)) len_r [rrd_cols d] TileF32 false;
       TsAllocTile (S (S tid)) (tile_var_name (S (S tid))) len_r [1%nat] TileF32 false;
       TsElemUnaryExact (tile_var_ref (S tid) (tile_var_name (S tid)))
         (tile_var_ref tid (tile_var_name tid)) TileUnarySquare false (Some (len_r, rrd_cols d));
       TsRowReduce (tile_var_ref (S (S tid)) (tile_var_name (S (S tid))))
         (tile_var_ref (S tid) (tile_var_name (S tid))) TileRedAdd 1%nat len_r (rrd_cols d);
       TsFreeTile (S tid);
       TsAllocTile (S (S (S tid))) (tile_var_name (S (S (S tid)))) len_r [1%nat] TileF32 false;
       TsElemScalar (tile_var_ref (S (S (S tid))) (tile_var_name (S (S (S tid)))))
         (tile_var_ref (S (S tid)) (tile_var_name (S (S tid)))) TileBinMul
         (TscRatio 1 (Z.of_nat (rrd_cols d))) (Some (TileBinAdd, eps_sc)) false (Some (len_r, 1%nat));
       TsFreeTile (S (S tid));
       TsAllocTile (S (S (S (S tid)))) (tile_var_name (S (S (S (S tid))))) len_r [1%nat] TileF32 false;
       TsElemLut (tile_var_ref (S (S (S (S tid)))) (tile_var_name (S (S (S (S tid))))))
         (tile_var_ref (S (S (S tid))) (tile_var_name (S (S (S tid))))) TileLutRsqrt None
         (Some (TscRatio 1 1000000, TscInt 1000000)) false (Some (len_r, 1%nat));
       TsFreeTile (S (S (S tid)));
       TsAllocTile (S (S (S (S (S tid))))) (tile_var_name (S (S (S (S (S tid)))))) len_r [rrd_cols d] TileF32 false;
       TsElemScalar (tile_var_ref (S (S (S (S (S tid))))) (tile_var_name (S (S (S (S (S tid)))))))
         (tile_var_ref tid (tile_var_name tid)) TileBinMul
         (TscRef (tile_var_ref (S (S (S (S tid)))) (tile_var_name (S (S (S (S tid)))))))
         None false (Some (len_r, rrd_cols d));
       TsFreeTile (S (S (S (S tid))));
       TsFreeTile tid]).
    assert (Hpre : forall tst_p,
      eval_tile_stmts hw tst0 pref tst_p ->
      tes_hbm tst_p = tes_hbm tst0 /\
      exists s_inv_c s_eps,
        thw_eval_ratio hw 1 (Z.of_nat (rrd_cols d)) = Some s_inv_c /\
        eval_const_tile_scalar hw eps_sc = Some s_eps /\
        forall i, (i < len_r)%nat ->
          exists (sq_row : nat -> Z) ss mean den inv,
            (forall j, (j < rrd_cols d)%nat ->
               thw_uop hw TileUnarySquare (hbm0 (tile_hbm_name (rrd_in_buf d)) (r_off + i)%nat j) = Some (sq_row j)) /\
            eval_reduce_list (thw_red_step hw TileRedAdd) (map sq_row (seq 0 (rrd_cols d))) = Some ss /\
            thw_bin_op hw TileBinMul ss s_inv_c = Some mean /\
            thw_bin_op hw TileBinAdd mean s_eps = Some den /\
            thw_lut_op hw TileLutRsqrt None den = Some inv /\
            (forall c, (c < rrd_cols d)%nat ->
               thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (rrd_in_buf d)) (r_off + i)%nat c) inv =
               Some (tes_sbuf tst_p (tile_var_name (S (S (S (S (S tid)))))) i c))).
    { intros tst_p Hp; unfold pref in Hp.
      step_noop Hp; step_stmt Hp s2 H2; step_noop Hp; step_noop Hp;
      step_stmt Hp s5 H5; step_stmt Hp s6 H6; step_noop Hp; step_noop Hp;
      step_stmt Hp s9 H9; step_noop Hp; step_noop Hp; step_stmt Hp s12 H12;
      step_noop Hp; step_noop Hp; step_stmt Hp s15 H15; step_noop Hp; step_noop Hp; step_nil Hp.
      destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r (rrd_cols d) _ _ _ Hlr Hcols H2) as [Hh2 [Hfr2 Hv2]].
      destruct (eval_sbuf_unary_step _ _ _ _ _ _ _ _ _ H5) as [Hh5 [_ [_ [_ [Hfr5 Hu5]]]]].
      destruct (eval_sbuf_row_reduce_step _ _ _ _ _ _ _ _ H6) as [Hh6 [_ [_ [_ [Hfr6 Hr6_v]]]]].
      eapply eval_sbuf_elem_scalar2_const in H9; [|intro; reflexivity|exact (Heps_sc hw)|exact I|exact Heps_nr].
      destruct H9 as [Hh9 [_ [_ [_ [Hfr9 [v0 [v1 [Ev0 [Ev1 Hsc9]]]]]]]]].
      destruct (eval_sbuf_lut_step _ _ _ _ _ _ _ _ _ _ _ H12) as [Hh12 [_ [_ [_ [Hfr12 [sv12 [Hsv12 Hlut12]]]]]]].
      cbn [eval_tile_scalar_opt] in Hsv12; injection Hsv12 as <-.
      destruct (eval_sbuf_elem_scalar1_ref _ _ _ _ _ _ _ _ _ _ H15) as [Hh15 [_ [_ [_ [Hfr15 Hsc15]]]]].
      split; [congruence|].
      exists v0, v1; split; [exact Ev0|split; [exact Ev1|]].
      intros i Hi.
      destruct (Hsc9 i 0%nat Hi ltac:(lia)) as [mean [Hm9 Hd9]].
      exists (fun j => tes_sbuf s5 (tile_var_name (S tid)) i j),
             (tes_sbuf s6 (tile_var_name (S (S tid))) i 0%nat),
             mean,
             (tes_sbuf s9 (tile_var_name (S (S (S tid)))) i 0%nat),
             (tes_sbuf s12 (tile_var_name (S (S (S (S tid))))) i 0%nat).
      repeat split.
      - intros j Hj; specialize (Hu5 i j Hi Hj); rewrite (Hv2 i j Hi Hj), Hin_h in Hu5; exact Hu5.
      - exact (Hr6_v i Hi).
      - exact Hm9.
      - exact Hd9.
      - exact (Hlut12 i 0%nat Hi ltac:(lia)).
      - intros c Hc; specialize (Hsc15 i c Hi Hc).
        rewrite (Hfr12 tid ltac:(lia)), (Hfr9 tid ltac:(lia)), (Hfr6 tid ltac:(lia)), (Hfr5 tid ltac:(lia)),
                (Hv2 i c Hi Hc), Hin_h in Hsc15; exact Hsc15. }
    destruct (rrd_weight_buf d) as [wb|] eqn:Ewb; injection Hemit as <- <-;
      apply (proj1 (eval_tile_stmts_app hw tst0 pref _ tst1)) in Hev as [tst_p [Hev_p Hev_t]];
      destruct (Hpre tst_p Hev_p) as [Hhp [s_inv_c [s_eps [Hic [Hes Hrow_p]]]]].
    + (* With weight buffer [wb] *)
      step_noop Hev_t; step_stmt Hev_t s2 H2; step_noop Hev_t; step_stmt Hev_t s4 H4;
      step_noop Hev_t; step_noop Hev_t; step_stmt Hev_t s7 H7; step_noop Hev_t;
      step_noop Hev_t; step_stmt Hev_t s10 H10; step_noop Hev_t; step_nil Hev_t.
      destruct (eval_hbm_load_nopad_exact _ _ _ 0%nat 0%nat 1%nat (rrd_cols d) _ _ _ ltac:(lia) Hcols H2) as [Hh2 [Hfr2 Hv2]].
      destruct (eval_sbuf_bcast_row_step _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [_ [Hfr4 Hb4]]]]].
      destruct (eval_sbuf_binary_step _ _ _ _ _ _ _ _ _ H7) as [Hh7 [_ [_ [_ [Hfr7 Hbin7]]]]].
      destruct (eval_hbm_store_window _ _ _ r_off len_r 0%nat (rrd_cols d) _ _ _ Hlr Hcols H10) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne), Hh7, Hh4, Hh2, Hhp; reflexivity.
      * intros r c Hrc; rewrite (Hout r c ltac:(lia)), Hh7, Hh4, Hh2, Hhp; reflexivity.
      * intros r Hr; unfold row_reduce_rmsnorm_row_spec; rewrite Ewb.
        destruct (Hrow_p (r - r_off)%nat ltac:(lia)) as [sq_r [ss [mean [den [inv [Hsq [Hss [Hm [Hd [Hinv Hnm]]]]]]]]]].
        exists eps_sc, s_inv_c, s_eps, sq_r, (fun c => tes_sbuf tst_p (tile_var_name (S (S (S (S (S tid)))))) (r - r_off)%nat c),
               ss, mean, den, inv.
        repeat split; try assumption.
        -- intros j Hj; specialize (Hsq j Hj); replace (r_off + (r - r_off))%nat with r in Hsq by lia; exact Hsq.
        -- intros c Hc; specialize (Hnm c Hc); replace (r_off + (r - r_off))%nat with r in Hnm by lia; exact Hnm.
        -- intros [_ Hhbc] c Hc.
           rewrite (Hin r c Hr ltac:(lia)); replace (c - 0)%nat with c by lia.
           specialize (Hbin7 (r - r_off)%nat c ltac:(lia) Hc).
           rewrite (Hfr4 (S (S (S (S (S tid))))) ltac:(lia)), (Hfr2 (S (S (S (S (S tid))))) ltac:(lia)) in Hbin7.
           rewrite (Hb4 (r - r_off)%nat c ltac:(lia) Hc), (Hhbc len_r (rrd_cols d) _ (r - r_off)%nat c ltac:(lia) Hc),
                   (Hv2 0%nat c ltac:(lia) Hc), Hhp, (Hw_h wb eq_refl) in Hbin7.
           exact Hbin7.
    + (* Without weight buffer *)
      step_stmt Hev_t s1 H1; step_noop Hev_t; step_nil Hev_t.
      destruct (eval_hbm_store_window _ _ _ r_off len_r 0%nat (rrd_cols d) _ _ _ Hlr Hcols H1) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
      repeat split.
      * intros nm Hne; rewrite (Ho nm Hne), Hhp; reflexivity.
      * intros r c Hrc; rewrite (Hout r c ltac:(lia)), Hhp; reflexivity.
      * intros r Hr; unfold row_reduce_rmsnorm_row_spec; rewrite Ewb.
        destruct (Hrow_p (r - r_off)%nat ltac:(lia)) as [sq_r [ss [mean [den [inv [Hsq [Hss [Hm [Hd [Hinv Hnm]]]]]]]]]].
        exists eps_sc, s_inv_c, s_eps, sq_r, (fun c => tes_sbuf tst_p (tile_var_name (S (S (S (S (S tid)))))) (r - r_off)%nat c),
               ss, mean, den, inv.
        repeat split; try assumption.
        -- intros j Hj; specialize (Hsq j Hj); replace (r_off + (r - r_off))%nat with r in Hsq by lia; exact Hsq.
        -- intros c Hc; specialize (Hnm c Hc); replace (r_off + (r - r_off))%nat with r in Hnm by lia; exact Hnm.
        -- intros c Hc; rewrite (Hin r c Hr ltac:(lia)); replace (c - 0)%nat with c by lia; reflexivity.
  - (* RrkOnlineSoftmax *)
    injection Hemit as <- <-.
    step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
    step_noop Hev; step_stmt Hev s6 H6; step_noop Hev; step_noop Hev; step_noop Hev;
    step_stmt Hev s10 H10; step_noop Hev; step_noop Hev; step_stmt Hev s13 H13;
    step_noop Hev; step_stmt Hev s15 H15; step_noop Hev; step_noop Hev;
    step_stmt Hev s18 H18; step_noop Hev; step_noop Hev; step_stmt Hev s21 H21;
    step_noop Hev; step_nil Hev.
    destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r (rrd_cols d) _ _ _ Hlr Hcols H2) as [Hh2 [Hfr2 Hv2]].
    destruct (eval_sbuf_row_reduce_step _ _ _ _ _ _ _ _ H4) as [Hh4 [_ [_ [_ [Hfr4 Hred4]]]]].
    destruct (eval_sbuf_elem_scalar1_ref _ _ _ _ _ _ _ _ _ _ H6) as [Hh6 [_ [_ [_ [Hfr6 Hsc6]]]]].
    destruct (eval_sbuf_lut_step _ _ _ _ _ _ _ _ _ _ _ H10) as [Hh10 [_ [_ [_ [Hfr10 [sv10 [Hsv10 Hlut10]]]]]]].
    cbn [eval_tile_scalar_opt] in Hsv10; injection Hsv10 as <-.
    destruct (eval_sbuf_row_reduce_step _ _ _ _ _ _ _ _ H13) as [Hh13 [_ [_ [_ [Hfr13 Hred13]]]]].
    destruct (eval_sbuf_lut_step _ _ _ _ _ _ _ _ _ _ _ H15) as [Hh15 [_ [_ [_ [Hfr15 [sv15 [Hsv15 Hlut15]]]]]]].
    cbn [eval_tile_scalar_opt] in Hsv15; injection Hsv15 as <-.
    destruct (eval_sbuf_elem_scalar1_ref _ _ _ _ _ _ _ _ _ _ H18) as [Hh18 [_ [_ [_ [Hfr18 Hsc18]]]]].
    destruct (eval_hbm_store_window _ _ _ r_off len_r 0%nat (rrd_cols d) _ _ _ Hlr Hcols H21) as [_ [_ [_ [_ [Ho [Hout Hin]]]]]].
    repeat split.
    + intros nm Hne; rewrite (Ho nm Hne), Hh18, Hh15, Hh13, Hh10, Hh6, Hh4, Hh2; reflexivity.
    + intros r c Hrc; rewrite (Hout r c ltac:(lia)), Hh18, Hh15, Hh13, Hh10, Hh6, Hh4, Hh2; reflexivity.
    + intros r Hr; unfold row_reduce_softmax_row_spec.
      set (i := (r - r_off)%nat).
      assert (Hi : (i < len_r)%nat) by lia.
      assert (Hr_eq : (r_off + i)%nat = r) by lia.
      exists (tes_sbuf s4 (tile_var_name (S tid)) i 0%nat),
             (tes_sbuf s13 (tile_var_name (S (S (S (S tid))))) i 0%nat),
             (tes_sbuf s15 (tile_var_name (S (S (S (S (S tid)))))) i 0%nat),
             (fun j => tes_sbuf s6 (tile_var_name (S (S tid))) i j),
             (fun j => tes_sbuf s10 (tile_var_name (S (S (S tid)))) i j).
      repeat split.
      * rewrite <- (Hred4 i Hi); f_equal; apply map_ext_in; intros j Hj; apply in_seq in Hj.
        rewrite (Hv2 i j Hi ltac:(lia)), Hin_h, Hr_eq; reflexivity.
      * intros j Hj; specialize (Hsc6 i j Hi Hj); rewrite (Hfr4 tid ltac:(lia)), (Hv2 i j Hi Hj), Hin_h, Hr_eq in Hsc6; exact Hsc6.
      * intros j Hj; exact (Hlut10 i j Hi Hj).
      * exact (Hred13 i Hi).
      * exact (Hlut15 i 0%nat Hi ltac:(lia)).
      * intros c Hc; rewrite (Hin r c Hr ltac:(lia)); replace (c - 0)%nat with c by lia.
        specialize (Hsc18 i c Hi Hc).
        rewrite (Hfr15 (S (S (S tid))) ltac:(lia)), (Hfr13 (S (S (S tid))) ltac:(lia)) in Hsc18; exact Hsc18.
Qed.

Local Lemma eval_row_reduce_chunks_spec :
  forall hw d hbm0 r_lo rs tid s tid' tst0 tst1,
    chunks_ordered_from r_lo rs ->
    (forall ro lr, In (ro, lr) rs -> (ro + lr <= rrd_rows d)%nat) ->
    (0 < rrd_cols d)%nat ->
    rrd_out_buf d <> rrd_in_buf d ->
    (forall wb, rrd_weight_buf d = Some wb -> rrd_out_buf d <> wb) ->
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    emit_row_reduce_chunks d rs tid = Some (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (rrd_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_lo)%nat \/ (rrd_rows d <= r)%nat \/ (rrd_cols d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (rrd_out_buf d)) r c = tes_hbm tst0 (tile_hbm_name (rrd_out_buf d)) r c) /\
    (forall ro lr, In (ro, lr) rs ->
       forall r, (ro <= r < ro + lr)%nat ->
         match rrd_kind d with
         | RrkRmsNorm => row_reduce_rmsnorm_row_spec hw d hbm0 (tes_hbm tst1) r
         | RrkOnlineSoftmax => row_reduce_softmax_row_spec hw d hbm0 (tes_hbm tst1) r
         end).
Proof.
  intros hw d hbm0 r_lo rs; revert r_lo.
  induction rs as [|[r_off len_r] rest IH];
    intros r_lo tid s tid' tst0 tst1 Hord Hbd Hcols Hni Hnw Hoth Hemit Hev; cbn in Hemit, Hord.
  - injection Hemit as Hs Htid; subst s tid'; inversion Hev; subst;
    split; [exact Hoth | split; [intros ? ? _; reflexivity | intros ? ? Hin; inversion Hin]].
  - destruct Hord as [Hlr [Hle Hord_r]].
    assert (Hbd1 : (r_off + len_r <= rrd_rows d)%nat) by (apply Hbd; left; reflexivity).
    destruct (emit_row_reduce_chunk d r_off len_r tid) as [[s1 tid1]|] eqn:E1; [|discriminate].
    destruct (emit_row_reduce_chunks d rest tid1) as [[s2 tid2]|] eqn:E2; [|discriminate].
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    assert (Hin_h : tes_hbm tst0 (tile_hbm_name (rrd_in_buf d)) = hbm0 (tile_hbm_name (rrd_in_buf d)))
      by (apply Hoth; intro Hq; apply Hni; symmetry; apply tile_hbm_name_inj; exact Hq).
    assert (Hw_h : forall wb, rrd_weight_buf d = Some wb -> tes_hbm tst0 (tile_hbm_name wb) = hbm0 (tile_hbm_name wb))
      by (intros wb Ewb; apply Hoth; intro Hq; apply (Hnw wb Ewb); symmetry; apply tile_hbm_name_inj; exact Hq).
    destruct (eval_row_reduce_chunk_spec hw d hbm0 r_off len_r tid s1 tid1 tst0 tst_m Hlr Hcols Hin_h Hw_h E1 Hev1)
      as [Ho1 [Hout1 Hrow1]].
    assert (Ho_m : forall nm, nm <> tile_hbm_name (rrd_out_buf d) -> tes_hbm tst_m nm = hbm0 nm)
      by (intros nm Hne; rewrite Ho1 by exact Hne; apply Hoth; exact Hne).
    destruct (IH (r_off + len_r)%nat tid1 s2 tid2 tst_m tst1 Hord_r
                (fun ro lr Hin => Hbd ro lr (or_intror Hin)) Hcols Hni Hnw Ho_m E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    split; [exact Ho2 | split].
    + intros r c Hrc; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros ro lr [Heq|Hin] r Hr; [inversion Heq; subst ro lr|exact (Hwin2 ro lr Hin r Hr)].
      specialize (Hrow1 r Hr).
      destruct (rrd_kind d); [|].
      * destruct Hrow1 as [esc [sic [se [sqr [nr [ss [mn [dn [iv [He1 [He2 [He3 [Hsq [Hss [Hm [Hd [Hiv [Hnr Hw]]]]]]]]]]]]]]]]]].
        exists esc, sic, se, sqr, nr, ss, mn, dn, iv; repeat split; try assumption.
        destruct (rrd_weight_buf d) as [wb|];
          [intros Hlay c Hc; rewrite Hout2 by lia; exact (Hw Hlay c Hc)
          |intros c Hc; rewrite Hout2 by lia; exact (Hw c Hc)].
      * destruct Hrow1 as [mv [sv [iv [shr [exr [Hm [Hsh [Hex [Hs [Hiv Hout_v]]]]]]]]]].
        exists mv, sv, iv, shr, exr; repeat split; try assumption.
        intros c Hc; rewrite Hout2 by lia; exact (Hout_v c Hc).
Qed.

Local Lemma recognize_row_reduce_leaf_props : forall senv lo hi step iv body d,
  recognize_row_reduce_leaf TilePolicyBounded senv lo hi step iv body = Some d ->
  (0 < rrd_rows d /\ 0 < rrd_cols d)%nat /\
  (Z.of_nat (rrd_cols d) <= 1000000)%Z /\
  rrd_out_buf d <> rrd_in_buf d /\
  (forall wb, rrd_weight_buf d = Some wb -> rrd_out_buf d <> wb).
Proof.
  intros senv lo hi step iv body d Erec.
  unfold recognize_row_reduce_leaf in Erec.
  destruct (check_unit_for_bounds senv lo hi step) as [rz|] eqn:Erz; [|discriminate].
  pose proof (check_unit_for_bounds_pos _ _ _ _ _ Erz) as Hrp.
  destruct (rz <? tile_index_bound); [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  destruct (extract_row_reduce_cols _ body) as [cz|] eqn:Ecz; [|discriminate].
  assert (Hcp : 0 < cz).
  { unfold extract_row_reduce_cols in Ecz.
    destruct (split_straight_region body) as [p t]; destruct (run_straight_instrs false _ p); [|discriminate].
    destruct t as [|i0 _]; [discriminate|]; destruct i0; try discriminate.
    destruct arguments as [|? [|? ?]], initial as [|? [|? ?]], results as [|? [|? ?]], types as [|[| |[]|] [|? ?]]; try discriminate.
    eapply check_unit_for_bounds_pos; exact Ecz. }
  destruct ((cz <? tile_index_bound) && (rz * cz <? tile_index_bound) && (cz <=? 1000000)) eqn:Eb;
    [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  repeat rewrite Bool.andb_true_iff in Eb; destruct Eb as [[_ _] Hcle]; apply Z.leb_le in Hcle.
  destruct (recognize_rmsnorm_body _ _ _ _ _ _) as [d1|] eqn:Erm.
  - injection Erec as <-.
    unfold recognize_rmsnorm_body in Erm.
    destruct (split_straight_region body) as [pre1 tail1];
      destruct (run_straight_instrs false _ pre1) as [se1|]; try discriminate;
      destruct tail1 as [|i1 rest1]; try discriminate;
      destruct i1; try discriminate;
      destruct arguments as [|? [|? ?]], initial as [|? [|? ?]], results as [|? [|? ?]], types as [|[| |[]|] [|? ?]]; try discriminate;
      repeat match goal with
      | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
      | H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?; try discriminate
      end;
      injection Erm as <-; cbn [rrd_rows rrd_cols rrd_in_buf rrd_out_buf rrd_weight_buf].
    repeat match goal with H : (?a && ?b) = true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
    match goal with Hni : negb (Nat.eqb _ _) = true |- _ => apply Bool.negb_true_iff in Hni; apply Nat.eqb_neq in Hni end.
    repeat split; try lia; try assumption.
    intros wb Ewb; subst.
    match goal with
    | Hw : context [negb (Nat.eqb _ wb)] |- _ =>
        cbv beta iota in Hw;
        apply Bool.andb_true_iff in Hw as [Hnw _];
        apply Bool.negb_true_iff in Hnw; apply Nat.eqb_neq in Hnw; exact Hnw
    end.
  - unfold recognize_softmax_body in Erec.
    destruct (split_straight_region body) as [pre1 tail1];
      destruct (run_straight_instrs false _ pre1) as [se1|]; try discriminate;
      destruct tail1 as [|i1 rest1]; try discriminate;
      destruct i1; try discriminate;
      destruct arguments as [|? [|? ?]], initial as [|? [|? ?]], results as [|? [|? ?]], types as [|[| |[]|] [|? ?]]; try discriminate;
      repeat match goal with
      | H : match ?x with _ => _ end = Some _ |- _ => destruct x eqn:?; try discriminate
      | H : (if ?c then _ else _) = Some _ |- _ => destruct c eqn:?; try discriminate
      end;
      injection Erec as <-; cbn [rrd_rows rrd_cols rrd_in_buf rrd_out_buf rrd_weight_buf].
    repeat match goal with H : (?a && ?b) = true |- _ => apply Bool.andb_true_iff in H as [? ?] end.
    match goal with Hni : negb (Nat.eqb _ _) = true |- _ => apply Bool.negb_true_iff in Hni; apply Nat.eqb_neq in Hni end.
    repeat split; try lia; try assumption; intros wb Hwb; discriminate.
Qed.

(** Genuine operational soundness of Leaf 3 row-reduction lowering:
    steps through the ACTUAL statements emitted by [emit_row_reduce_chunk] (including
    [TsElemUnaryExact TileUnarySquare] + [TsRowReduce] for [RrkRmsNorm] and max/exp/sum/recip
    for [RrkOnlineSoftmax]) to prove HBM framing, exact per-row output semantics over
    [tes_hbm tst0] -> [tes_hbm tst1], and Trainium/TPU LUT domain discharge at [rrd_cols d]! *)
Theorem lower_row_reduce_leaf_sound :
  forall caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1,
    lower_row_reduce_leaf caps TilePolicyBounded senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    (0 < ttc_tile_p caps)%nat ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    row_reduce_bounded_hbm_spec hw d (tes_hbm tst0) (tes_hbm tst1).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1 Hlow Htp Hev.
  unfold lower_row_reduce_leaf in Hlow.
  destruct (recognize_row_reduce_leaf TilePolicyBounded senv lo hi step iv body) as [d0|] eqn:Erec; [|discriminate].
  destruct (rrd_cols d0 <=? ttc_tile_f caps)%nat; [|discriminate].
  destruct (emit_row_reduce_chunks d0 (tile_peel_chunks (rrd_rows d0) (ttc_tile_p caps)) tid)
    as [[s0 t0]|] eqn:Eem; [|discriminate].
  injection Hlow as <- <- <- <-.
  destruct (recognize_row_reduce_leaf_props _ _ _ _ _ _ _ Erec) as [[Hrp Hcp] [Hcle [Hni Hnw]]].
  destruct (eval_row_reduce_chunks_spec hw d0 (tes_hbm tst0) 0%nat
              (tile_peel_chunks (rrd_rows d0) (ttc_tile_p caps)) tid s0 t0 tst0 tst1
              (tile_peel_chunks_ordered_from (rrd_rows d0) (ttc_tile_p caps) Htp)
              (fun ro lr Hin => proj2 (tile_peel_chunks_bounds (rrd_rows d0) (ttc_tile_p caps) ro lr Htp Hin))
              Hcp Hni Hnw (fun _ _ => eq_refl) Eem Hev)
    as [Hoth [Hout Hwin]].
  split; [split; [exact Hrp | exact Hcp]|].
  split; [exact Hcle|].
  split; [exact Hoth|].
  split; [intros r c Hrc; apply Hout; lia|].
  split; [intros r Hr;
    destruct (tile_peel_chunks_complete (rrd_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hin Hrg]]];
    exact (Hwin ro lr Hin r Hrg)|].
  split; [exact trn_rmsnorm_denom_in_rsqrt_domain|].
  split; [exact tpu_rmsnorm_denom_in_tpu_vpu_rsqrt_domain|].
  intros scale terms Hsc Hlen Hall Hex;
  split;
    [apply trn_softmax_sum_in_trn1_reciprocal_domain; try assumption; lia
    |apply tpu_softmax_sum_in_tpu_vpu_reciprocal_domain; try assumption; lia].
Qed.

(** * Section 2f: Leaf 4 — Affine-Scan Tile Leaf ([h_t = a_t * h_{t-1} + b_t]) *)

Record affine_scan_leaf_desc : Type := mk_affine_scan_leaf_desc {
  asd_rows : nat;
  asd_steps : nat;
  asd_iv_r : nat;
  asd_iv_t : nat;
  asd_carry_id : nat;
  asd_a_buf : nat;
  asd_b_buf : nat;
  asd_init_buf : nat;
  asd_out_buf : nat;
}.

(** Strictly match an affine recurrence step [h_next = a * h + b] (any commutativity or FMA form),
    where [a = A[r*T + t]] and [b = B[r*T + t]] are FP32 loads and [h = SECarry carry_id].
    Fails closed on any unrecognized accumulator expression! *)
Definition match_affine_scan_step (carry_id iv_r iv_t : nat) (steps_z : Z)
    (e : bound_scalar_expr) : option (nat * nat) :=
  let match_mul_h m :=
    match m with
    | SEBinary BinMul a (SECarry cid) | SEBinary BinMul (SECarry cid) a =>
        if Nat.eqb cid carry_id then is_2d_fp32_load iv_r iv_t steps_z a else None
    | _ => None
    end in
  match e with
  | SEFma a (SECarry cid) b | SEFma (SECarry cid) a b =>
      if Nat.eqb cid carry_id then
        match is_2d_fp32_load iv_r iv_t steps_z a, is_2d_fp32_load iv_r iv_t steps_z b with
        | Some ab, Some bb => Some (ab, bb)
        | _, _ => None
        end
      else None
  | SEBinary BinAdd x y =>
      match match_mul_h x, is_2d_fp32_load iv_r iv_t steps_z y with
      | Some ab, Some bb => Some (ab, bb)
      | _, _ =>
          match match_mul_h y, is_2d_fp32_load iv_r iv_t steps_z x with
          | Some ab, Some bb => Some (ab, bb)
          | _, _ => None
          end
      end
  | _ => None
  end.

Definition recognize_affine_scan_leaf (pol : tile_numerical_policy) (senv : sym_env)
    (lo hi step iv_r : nat) (body_r : structured_region) : option affine_scan_leaf_desc :=
  match pol with
  | TilePolicyExact => None
  | TilePolicyBounded =>
      match check_unit_for_bounds senv lo hi step with
      | None => None
      | Some r_z =>
          if negb (r_z <? tile_index_bound) then None else
          let senv_r := se_bind_idx (se_keep_mem_independent senv) iv_r (IdxVar iv_r) in
          let '(pre_r, tail_r) := split_straight_region body_r in
          match run_straight_instrs false senv_r pre_r with
          | None => None
          | Some se1 =>
              match tail_r with
              | RegionDo (ForInstruction lo_t hi_t step_t iv_t [h_arg] [h_init] [_]
                            [FloatingType Binary32] body_t) (RegionEnd YieldExit []) =>
                  match se_lookup_float se1 h_init with
                  | Some (SELoad init_buf Binary32 init_idx) =>
                      if negb (index_expr_no_divrem init_idx &&
                               affine_matches init_idx (0, [(AtomVar iv_r, 1)])) then None else
                      match check_unit_for_bounds se1 lo_t hi_t step_t with
                      | None => None
                      | Some t_z =>
                          if negb ((t_z <? tile_index_bound) && (r_z * t_z <? tile_index_bound)) then None else
                          let '(t_instrs, t_tail) := split_straight_region body_t in
                          match t_tail with
                          | RegionEnd YieldExit [h_next_id] =>
                              let se_t0 := se_bind_float (se_bind_idx se1 iv_t (IdxVar iv_t))
                                             h_arg (SECarry h_arg) in
                              match run_straight_instrs true se_t0 t_instrs with
                              | None => None
                              | Some se_t1 =>
                                  match se_lookup_float se_t1 h_next_id, se_stores se_t1 with
                                  | Some step_e, [st] =>
                                      if index_expr_no_divrem (ss_idx st) &&
                                         affine_matches (ss_idx st) (0, [(AtomVar iv_r, t_z); (AtomVar iv_t, 1)]) &&
                                         bound_scalar_expr_eqb (ss_val st) step_e then
                                        match match_affine_scan_step h_arg iv_r iv_t t_z step_e with
                                        | None => None
                                        | Some (a_buf, b_buf) =>
                                            let out_buf := ss_buf_pos st in
                                            let rows := Z.to_nat r_z in
                                            let steps := Z.to_nat t_z in
                                            let bufs := se_bufs senv in
                                            match lookup_param_buf_by_pos bufs a_buf,
                                                  lookup_param_buf_by_pos bufs b_buf,
                                                  lookup_param_buf_by_pos bufs init_buf,
                                                  lookup_param_buf_by_pos bufs out_buf with
                                            | Some ap, Some bp, Some ip, Some op =>
                                                if floating_format_eqb (pbi_format ap) Binary32 &&
                                                   floating_format_eqb (pbi_format bp) Binary32 &&
                                                   floating_format_eqb (pbi_format ip) Binary32 &&
                                                   floating_format_eqb (pbi_format op) Binary32 &&
                                                   floating_format_eqb (ss_buf_fmt st) Binary32 &&
                                                   Nat.eqb (rows * steps)%nat (Z.to_nat (pbi_extent ap)) &&
                                                   Nat.eqb (rows * steps)%nat (Z.to_nat (pbi_extent bp)) &&
                                                   Nat.eqb rows (Z.to_nat (pbi_extent ip)) &&
                                                   Nat.eqb (rows * steps)%nat (Z.to_nat (pbi_extent op)) &&
                                                   negb (Nat.eqb out_buf a_buf) &&
                                                   negb (Nat.eqb out_buf b_buf) &&
                                                   negb (Nat.eqb out_buf init_buf) then
                                                  Some (mk_affine_scan_leaf_desc rows steps iv_r iv_t h_arg
                                                          a_buf b_buf init_buf out_buf)
                                                else None
                                            | _, _, _, _ => None
                                            end
                                        end
                                      else None
                                  | _, _ => None
                                  end
                              end
                          | _ => None
                          end
                      end
                  | _ => None
                  end
              | _ => None
              end
          end
      end
  end.

Definition affine_scan_leaf_shape_specs (d : affine_scan_leaf_desc) : list tile_hbm_shape_spec :=
  [mk_tile_hbm_shape_spec (asd_out_buf d) (asd_rows d) (asd_steps d) true;
   mk_tile_hbm_shape_spec (asd_a_buf d) (asd_rows d) (asd_steps d) false;
   mk_tile_hbm_shape_spec (asd_b_buf d) (asd_rows d) (asd_steps d) false;
   mk_tile_hbm_shape_spec (asd_init_buf d) (asd_rows d) 1%nat false].

(** Emit one row chunk [(r_off, len_r)] for AffineScan:
    - Trainium ([ttc_allow_scoped_allocs caps = true]): emits native [TsAffineScan];
    - TPU ([ttc_allow_scoped_allocs caps = false]): emits sequential [TsFor] recurrence
      using [TsElemBinary TileBinMul] + [TsElemBinary TileBinAdd] + [TsElemUnaryExact TileUnaryCopy]
      so TPU [allocate_tile_program] succeeds cleanly. *)
Definition emit_affine_scan_chunk (caps : tile_target_caps) (d : affine_scan_leaf_desc)
    (r_off len_r tid : nat) : list tile_stmt * nat :=
  let steps := asd_steps d in
  let init_src := mk_tile_ref (TbrHbm (asd_init_buf d) (tile_hbm_name (asd_init_buf d)))
                    [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                     TisRange (TixConst 0) (TixConst 1)] in
  if ttc_allow_scoped_allocs caps then
    (* Trainium native TsAffineScan *)
    let a_src := mk_tile_ref (TbrHbm (asd_a_buf d) (tile_hbm_name (asd_a_buf d)))
                   [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                    TisRange (TixConst 0) (TixConst (Z.of_nat steps))] in
    let b_src := mk_tile_ref (TbrHbm (asd_b_buf d) (tile_hbm_name (asd_b_buf d)))
                   [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                    TisRange (TixConst 0) (TixConst (Z.of_nat steps))] in
    let out_dst := mk_tile_ref (TbrHbm (asd_out_buf d) (tile_hbm_name (asd_out_buf d)))
                     [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
                      TisRange (TixConst 0) (TixConst (Z.of_nat steps))] in
    let t_a := tid in
    let r_a := tile_var_ref t_a (tile_var_name t_a) in
    let t_b := S t_a in
    let r_b := tile_var_ref t_b (tile_var_name t_b) in
    let t_i := S t_b in
    let r_i := tile_var_ref t_i (tile_var_name t_i) in
    let t_o := S t_i in
    let r_o := tile_var_ref t_o (tile_var_name t_o) in
    ([TsAllocTile t_a (tile_var_name t_a) len_r [steps] TileF32 false;
      TsHbmLoad r_a a_src len_r steps false;
      TsAllocTile t_b (tile_var_name t_b) len_r [steps] TileF32 false;
      TsHbmLoad r_b b_src len_r steps false;
      TsAllocTile t_i (tile_var_name t_i) len_r [1%nat] TileF32 false;
      TsHbmLoad r_i init_src len_r 1%nat false;
      TsAllocTile t_o (tile_var_name t_o) len_r [steps] TileF32 false;
      TsAffineScan r_o r_a r_b r_i TileBinMul TileBinAdd len_r steps;
      TsFreeTile t_i;
      TsFreeTile t_b;
      TsFreeTile t_a;
      TsHbmStore out_dst r_o len_r steps;
      TsFreeTile t_o], S t_o)
  else
    (* TPU sequential TsFor recurrence *)
    let t_h := tid in
    let r_h := tile_var_ref t_h (tile_var_name t_h) in
    let t_at := S t_h in
    let r_at := tile_var_ref t_at (tile_var_name t_at) in
    let t_bt := S t_at in
    let r_bt := tile_var_ref t_bt (tile_var_name t_bt) in
    let t_mul := S t_bt in
    let r_mul := tile_var_ref t_mul (tile_var_name t_mul) in
    let t_nxt := S t_mul in
    let r_nxt := tile_var_ref t_nxt (tile_var_name t_nxt) in
    let iv_nm := tile_iv_name t_nxt in
    let t_range := TisRange (TixVar iv_nm) (TixAdd (TixVar iv_nm) (TixConst 1)) in
    let r_range := TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r))) in
    let a_step := mk_tile_ref (TbrHbm (asd_a_buf d) (tile_hbm_name (asd_a_buf d))) [r_range; t_range] in
    let b_step := mk_tile_ref (TbrHbm (asd_b_buf d) (tile_hbm_name (asd_b_buf d))) [r_range; t_range] in
    let o_step := mk_tile_ref (TbrHbm (asd_out_buf d) (tile_hbm_name (asd_out_buf d))) [r_range; t_range] in
    ([TsAllocTile t_h (tile_var_name t_h) len_r [1%nat] TileF32 false;
      TsAllocTile t_at (tile_var_name t_at) len_r [1%nat] TileF32 false;
      TsAllocTile t_bt (tile_var_name t_bt) len_r [1%nat] TileF32 false;
      TsAllocTile t_mul (tile_var_name t_mul) len_r [1%nat] TileF32 false;
      TsAllocTile t_nxt (tile_var_name t_nxt) len_r [1%nat] TileF32 false;
      TsHbmLoad r_h init_src len_r 1%nat false;
      TsFor iv_nm (TixConst 0) (TixConst (Z.of_nat steps)) (TixConst 1) TlkSequential
        [TsHbmLoad r_at a_step len_r 1%nat false;
         TsHbmLoad r_bt b_step len_r 1%nat false;
         TsElemBinary r_mul r_at r_h TileBinMul (Some (len_r, 1%nat));
         TsElemBinary r_nxt r_mul r_bt TileBinAdd (Some (len_r, 1%nat));
         TsElemUnaryExact r_h r_nxt TileUnaryCopy false (Some (len_r, 1%nat));
         TsHbmStore o_step r_h len_r 1%nat];
      TsFreeTile t_nxt;
      TsFreeTile t_mul;
      TsFreeTile t_bt;
      TsFreeTile t_at;
      TsFreeTile t_h], S t_nxt).

Fixpoint emit_affine_scan_chunks (caps : tile_target_caps) (d : affine_scan_leaf_desc)
    (rs : list (nat * nat)) (tid : nat) : list tile_stmt * nat :=
  match rs with
  | [] => ([], tid)
  | (r_off, len_r) :: rest =>
      let '(s1, tid1) := emit_affine_scan_chunk caps d r_off len_r tid in
      let '(s2, tid2) := emit_affine_scan_chunks caps d rest tid1 in
      (s1 ++ s2, tid2)
  end.

Definition lower_affine_scan_leaf (caps : tile_target_caps) (pol : tile_numerical_policy)
    (senv : sym_env) (tid : nat) (lo hi step iv : nat) (body : structured_region)
    : option (list tile_stmt * affine_scan_leaf_desc * nat * list tile_hbm_shape_spec) :=
  match recognize_affine_scan_leaf pol senv lo hi step iv body with
  | None => None
  | Some d =>
      if Nat.leb (asd_steps d) (ttc_tile_f caps) then
        let rs := tile_peel_chunks (asd_rows d) (ttc_tile_p caps) in
        let '(stmts, tid') := emit_affine_scan_chunks caps d rs tid in
        Some (stmts, d, tid', affine_scan_leaf_shape_specs d)
      else None
  end.

(** ** Leaf 4 Theorems: Exact Rejection, Policy Legality, and Recurrence Correspondence *)

Theorem lower_affine_scan_leaf_rejects_exact : forall caps senv tid lo hi step iv body,
  lower_affine_scan_leaf caps TilePolicyExact senv tid lo hi step iv body = None.
Proof. intros; reflexivity. Qed.

Theorem lower_affine_scan_leaf_policy_ok : forall caps pol senv tid lo hi step iv body stmts d tid' specs,
  lower_affine_scan_leaf caps pol senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
  tile_stmts_policy_okb pol stmts = true.
Proof.
  intros caps [] senv tid lo hi step iv body stmts d tid' specs H;
    [discriminate | reflexivity].
Qed.

(** Canonical linear recurrence specification:
    [h_{r,0} = a_{r,0} * init_r + b_{r,0}] and [h_{r,t+1} = a_{r,t+1} * h_{r,t} + b_{r,t+1}]. *)
Definition affine_scan_recurrence_spec (hw : tile_hw_ops)
    (g_a g_b g_init g_out : tile_grid) (p f : nat) : Prop :=
  (forall r, (r < p)%nat -> (0 < f)%nat ->
     exists prod,
       thw_bin_op hw TileBinMul (g_a r 0%nat) (g_init r 0%nat) = Some prod /\
       thw_bin_op hw TileBinAdd prod (g_b r 0%nat) = Some (g_out r 0%nat)) /\
  (forall r t, (r < p)%nat -> (S t < f)%nat ->
     exists prod,
       thw_bin_op hw TileBinMul (g_a r (S t)) (g_out r t) = Some prod /\
       thw_bin_op hw TileBinAdd prod (g_b r (S t)) = Some (g_out r (S t))).

(** Operational HBM specification for Leaf 4 affine-scan lowering on BOTH Trainium
    ([TsAffineScan]) and TPU (sequential [TsFor] recurrence). *)
Definition affine_scan_hbm_recurrence (hw : tile_hw_ops) (d : affine_scan_leaf_desc)
    (hbm0 hbm1 : string -> tile_grid) : Prop :=
  affine_scan_recurrence_spec hw
    (hbm0 (tile_hbm_name (asd_a_buf d)))
    (hbm0 (tile_hbm_name (asd_b_buf d)))
    (hbm0 (tile_hbm_name (asd_init_buf d)))
    (hbm1 (tile_hbm_name (asd_out_buf d)))
    (asd_rows d) (asd_steps d).

Definition affine_scan_bounded_hbm_spec (caps : tile_target_caps) (hw : tile_hw_ops)
    (d : affine_scan_leaf_desc) (hbm0 hbm1 : string -> tile_grid) : Prop :=
  (0 < asd_rows d /\ 0 < asd_steps d)%nat /\
  (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> hbm1 nm = hbm0 nm) /\
  (forall r c, ((asd_rows d <= r)%nat \/ (asd_steps d <= c)%nat) ->
     hbm1 (tile_hbm_name (asd_out_buf d)) r c = hbm0 (tile_hbm_name (asd_out_buf d)) r c) /\
  (if ttc_allow_scoped_allocs caps then
     (forall p0 f0 ga gb gi go,
        thw_affine_scan hw TileBinMul TileBinAdd p0 f0 ga gb gi = Some go ->
        affine_scan_recurrence_spec hw ga gb gi go p0 f0) ->
     affine_scan_hbm_recurrence hw d hbm0 hbm1
   else
     (forall x, thw_uop hw TileUnaryCopy x = Some x) ->
     affine_scan_hbm_recurrence hw d hbm0 hbm1).

Local Lemma eval_hbm_load_var_col : forall hw tst dst_tid r0 p_len iv_nm k bid hbm_nm tst',
  (0 < p_len)%nat ->
  tes_env tst iv_nm = Some (Z.of_nat k) ->
  eval_tile_stmt hw tst
    (TsHbmLoad (tile_var_ref dst_tid (tile_var_name dst_tid))
       (mk_tile_ref (TbrHbm bid hbm_nm)
          [TisRange (TixConst (Z.of_nat r0)) (TixConst (Z.of_nat (r0 + p_len)));
           TisRange (TixVar iv_nm) (TixAdd (TixVar iv_nm) (TixConst 1))])
       p_len 1%nat false) tst' ->
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_hbm tst' = tes_hbm tst /\
  (forall t, t <> dst_tid -> tes_sbuf tst' (tile_var_name t) = tes_sbuf tst (tile_var_name t)) /\
  (forall i, (i < p_len)%nat ->
     tes_sbuf tst' (tile_var_name dst_tid) i 0%nat = tes_hbm tst hbm_nm (r0 + i)%nat k).
Proof.
  intros hw tst dst_tid r0 p_len iv_nm k bid hbm_nm tst' Hp Hiv Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all eval_slice_axis eval_tix] in Hrd;
      rewrite Hiv in Hrd;
      assert (Hr_le : (0 <=? Z.of_nat r0) && (Z.of_nat r0 <=? Z.of_nat (r0 + p_len)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      assert (Hc_le : (0 <=? Z.of_nat k) && (Z.of_nat k <=? Z.of_nat k + 1) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      rewrite Hr_le, Hc_le in Hrd;
      cbn [slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd;
      rewrite !Nat2Z.id in Hrd;
      replace (Z.to_nat (Z.of_nat (r0 + p_len) - Z.of_nat r0)) with p_len in Hrd by lia;
      replace (Z.to_nat (Z.of_nat k + 1 - Z.of_nat k)) with 1%nat in Hrd by lia;
      injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      injection Hwr as <-
  end.
  repeat split.
  - intros t Hne; cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
    destruct (String.eqb_spec (tile_var_name t) (tile_var_name dst_tid)) as [E|];
      [exfalso; apply Hne; apply tile_var_name_inj; exact E | reflexivity].
  - intros i Hi; cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
    cbn [Nat.leb Nat.add]; rewrite !Nat.sub_0_r, (proj2 (Nat.ltb_lt i p_len) Hi), (proj2 (Nat.ltb_lt 0%nat 1%nat) ltac:(lia)); cbn [andb];
      rewrite Nat.add_0_r; reflexivity.
Qed.

Local Lemma eval_hbm_store_var_col : forall hw tst src_tid r0 p_len iv_nm k bid hbm_nm tst',
  (0 < p_len)%nat ->
  tes_env tst iv_nm = Some (Z.of_nat k) ->
  eval_tile_stmt hw tst
    (TsHbmStore
       (mk_tile_ref (TbrHbm bid hbm_nm)
          [TisRange (TixConst (Z.of_nat r0)) (TixConst (Z.of_nat (r0 + p_len)));
           TisRange (TixVar iv_nm) (TixAdd (TixVar iv_nm) (TixConst 1))])
       (tile_var_ref src_tid (tile_var_name src_tid)) p_len 1%nat) tst' ->
  tes_env tst' = tes_env tst /\
  tes_pid tst' = tes_pid tst /\
  tes_sbuf tst' = tes_sbuf tst /\
  (forall nm, nm <> hbm_nm -> tes_hbm tst' nm = tes_hbm tst nm) /\
  (forall r c, ((r < r0)%nat \/ (r0 + p_len <= r)%nat \/ c <> k) ->
     tes_hbm tst' hbm_nm r c = tes_hbm tst hbm_nm r c) /\
  (forall r, (r0 <= r < r0 + p_len)%nat ->
     tes_hbm tst' hbm_nm r k = tes_sbuf tst (tile_var_name src_tid) (r - r0)%nat 0%nat).
Proof.
  intros hw tst src_tid r0 p_len iv_nm k bid hbm_nm tst' Hp Hiv Hst; inversion Hst; subst.
  match goal with
  | Hrd : eval_ref_read _ _ = Some _, Hwr : eval_ref_write _ _ _ _ = Some _ |- _ =>
      unfold eval_ref_read in Hrd; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hrd; injection Hrd as <-;
      unfold eval_ref_write in Hwr; cbn [tr_slices eval_slices_all eval_slice_axis eval_tix] in Hwr;
      rewrite Hiv in Hwr;
      assert (Hr_le : (0 <=? Z.of_nat r0) && (Z.of_nat r0 <=? Z.of_nat (r0 + p_len)) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      assert (Hc_le : (0 <=? Z.of_nat k) && (Z.of_nat k <=? Z.of_nat k + 1) = true)
        by (apply Bool.andb_true_iff; split; apply Z.leb_le; lia);
      rewrite Hr_le, Hc_le in Hwr;
      cbn [slices_2d_window slices_2d_window_strided tr_id] in Hwr;
      rewrite !Nat2Z.id in Hwr;
      replace (Z.to_nat (Z.of_nat (r0 + p_len) - Z.of_nat r0)) with p_len in Hwr by lia;
      replace (Z.to_nat (Z.of_nat k + 1 - Z.of_nat k)) with 1%nat in Hwr by lia;
      injection Hwr as <-
  end.
  repeat split.
  - intros nm Hne; cbn [tes_hbm hbm_set]; unfold grid_map_set.
    destruct (String.eqb_spec nm hbm_nm); [congruence | reflexivity].
  - intros r c Hout; cbn [tes_hbm hbm_set]; unfold grid_map_set; rewrite String.eqb_refl.
    assert (Hf : (((r0 <=? r)%nat && (r <? r0 + p_len)%nat) && ((k <=? c)%nat && (c <? k + 1)%nat)) = false).
    { destruct Hout as [H1|[H2|H3]];
        [rewrite (proj2 (Nat.leb_gt r0 r) H1); reflexivity
        |rewrite (proj2 (Nat.ltb_ge r (r0 + p_len)) H2), Bool.andb_false_r; reflexivity
        |destruct (Nat.lt_ge_cases c k) as [Hlt|Hge];
           [rewrite (proj2 (Nat.leb_gt k c) Hlt), Bool.andb_false_r; reflexivity
           |rewrite (proj2 (Nat.ltb_ge c (k + 1)) ltac:(lia)), !Bool.andb_false_r; reflexivity]]. }
    rewrite Hf; reflexivity.
  - intros r Hr; cbn [tes_hbm hbm_set]; unfold grid_map_set; rewrite String.eqb_refl.
    assert (Ht : (((r0 <=? r)%nat && (r <? r0 + p_len)%nat) && ((k <=? k)%nat && (k <? k + 1)%nat)) = true)
      by (repeat rewrite Bool.andb_true_iff; repeat split; [apply Nat.leb_le|apply Nat.ltb_lt|apply Nat.leb_le|apply Nat.ltb_lt]; lia).
    rewrite Ht, Nat.sub_diag; reflexivity.
Qed.

Local Lemma eval_affine_scan_tpu_loop :
  forall hw d hbm0 r_off len_r tid k rem tst0 tst1,
    (0 < len_r)%nat ->
    asd_out_buf d <> asd_a_buf d ->
    asd_out_buf d <> asd_b_buf d ->
    (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    (forall i, (i < len_r)%nat ->
       (k = 0%nat -> tes_sbuf tst0 (tile_var_name tid) i 0%nat = hbm0 (tile_hbm_name (asd_init_buf d)) (r_off + i)%nat 0%nat) /\
       (forall t, k = S t -> tes_sbuf tst0 (tile_var_name tid) i 0%nat = tes_hbm tst0 (tile_hbm_name (asd_out_buf d)) (r_off + i)%nat t)) ->
    eval_tile_for_iter hw (tile_iv_name (S (S (S (S tid))))) 0 1 k rem
      [TsHbmLoad (tile_var_ref (S tid) (tile_var_name (S tid)))
         (mk_tile_ref (TbrHbm (asd_a_buf d) (tile_hbm_name (asd_a_buf d)))
            [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
             TisRange (TixVar (tile_iv_name (S (S (S (S tid))))))
               (TixAdd (TixVar (tile_iv_name (S (S (S (S tid)))))) (TixConst 1))]) len_r 1%nat false;
       TsHbmLoad (tile_var_ref (S (S tid)) (tile_var_name (S (S tid))))
         (mk_tile_ref (TbrHbm (asd_b_buf d) (tile_hbm_name (asd_b_buf d)))
            [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
             TisRange (TixVar (tile_iv_name (S (S (S (S tid))))))
               (TixAdd (TixVar (tile_iv_name (S (S (S (S tid)))))) (TixConst 1))]) len_r 1%nat false;
       TsElemBinary (tile_var_ref (S (S (S tid))) (tile_var_name (S (S (S tid)))))
         (tile_var_ref (S tid) (tile_var_name (S tid)))
         (tile_var_ref tid (tile_var_name tid)) TileBinMul (Some (len_r, 1%nat));
       TsElemBinary (tile_var_ref (S (S (S (S tid)))) (tile_var_name (S (S (S (S tid))))))
         (tile_var_ref (S (S (S tid))) (tile_var_name (S (S (S tid)))))
         (tile_var_ref (S (S tid)) (tile_var_name (S (S tid)))) TileBinAdd (Some (len_r, 1%nat));
       TsElemUnaryExact (tile_var_ref tid (tile_var_name tid))
         (tile_var_ref (S (S (S (S tid)))) (tile_var_name (S (S (S (S tid)))))) TileUnaryCopy false (Some (len_r, 1%nat));
       TsHbmStore
         (mk_tile_ref (TbrHbm (asd_out_buf d) (tile_hbm_name (asd_out_buf d)))
            [TisRange (TixConst (Z.of_nat r_off)) (TixConst (Z.of_nat (r_off + len_r)));
             TisRange (TixVar (tile_iv_name (S (S (S (S tid))))))
               (TixAdd (TixVar (tile_iv_name (S (S (S (S tid)))))) (TixConst 1))])
         (tile_var_ref tid (tile_var_name tid)) len_r 1%nat]
      tst0 tst1 ->
    (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (c < k)%nat \/ (k + rem <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r c = tes_hbm tst0 (tile_hbm_name (asd_out_buf d)) r c) /\
    ((forall x, thw_uop hw TileUnaryCopy x = Some x) ->
     (forall r, (r_off <= r < r_off + len_r)%nat ->
        (k = 0%nat -> (0 < rem)%nat ->
           exists prod,
             thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r 0%nat)
               (hbm0 (tile_hbm_name (asd_init_buf d)) r 0%nat) = Some prod /\
             thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r 0%nat) =
               Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r 0%nat)) /\
        (forall t, (k <= S t < k + rem)%nat ->
           exists prod,
             thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r (S t))
               (if Nat.ltb t k then tes_hbm tst0 (tile_hbm_name (asd_out_buf d)) r t
                else tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r t) = Some prod /\
             thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r (S t)) =
               Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r (S t))))).
Proof.
  intros hw d hbm0 r_off len_r tid k rem; revert k.
  induction rem as [|rem' IH]; intros k tst0 tst1 Hlr Hna Hnb Hoth Hprev Hev.
  - inversion Hev; subst;
    split; [exact Hoth | split; [intros ? ? _; reflexivity | intros _ r Hr; split; [intros _ H0; lia | intros t Ht; lia]]].
  - inversion Hev as [|? ? ? ? ? ? ? s6 ? Hbody Hnext]; subst.
    inversion Hbody as [|? ? ? s1 ? H1 Hr1]; subst.
    inversion Hr1 as [|? ? ? s2 ? H2 Hr2]; subst.
    inversion Hr2 as [|? ? ? s3 ? H3 Hr3]; subst.
    inversion Hr3 as [|? ? ? s4 ? H4 Hr4]; subst.
    inversion Hr4 as [|? ? ? s5 ? H5 Hr5]; subst.
    inversion Hr5 as [|? ? ? s6' ? H6 Hr6]; subst; inversion Hr6; subst.
    assert (Hiv0 : tes_env (state_env_set tst0 (tile_iv_name (S (S (S (S tid))))) (0 + Z.of_nat k * 1))
                     (tile_iv_name (S (S (S (S tid))))) = Some (Z.of_nat k)).
    { cbn [tes_env state_env_set]; unfold env_set; rewrite String.eqb_refl; f_equal; lia. }
    destruct (eval_hbm_load_var_col _ _ _ _ _ _ k _ _ _ Hlr Hiv0 H1) as [He1 [_ [Hh1 [Hfr1 Hv1]]]].
    cbn [tes_hbm tes_sbuf state_env_set] in Hh1, Hfr1, Hv1.
    assert (Hiv1 : tes_env s1 (tile_iv_name (S (S (S (S tid))))) = Some (Z.of_nat k)) by congruence.
    destruct (eval_hbm_load_var_col _ _ _ _ _ _ k _ _ _ Hlr Hiv1 H2) as [He2 [_ [Hh2 [Hfr2 Hv2]]]].
    destruct (eval_sbuf_binary_step _ _ _ _ _ _ _ _ _ H3) as [Hh3 [He3 [_ [_ [Hfr3 Hb3]]]]].
    destruct (eval_sbuf_binary_step _ _ _ _ _ _ _ _ _ H4) as [Hh4 [He4 [_ [_ [Hfr4 Hb4]]]]].
    destruct (eval_sbuf_unary_step _ _ _ _ _ _ _ _ _ H5) as [Hh5 [He5 [_ [_ [Hfr5 Hu5]]]]].
    assert (Hiv5 : tes_env s5 (tile_iv_name (S (S (S (S tid))))) = Some (Z.of_nat k)) by congruence.
    destruct (eval_hbm_store_var_col _ _ _ _ _ _ k _ _ _ Hlr Hiv5 H6) as [_ [_ [Hs6 [Ho6 [Hout6 Hin6]]]]].
    assert (Ha_h : tes_hbm tst0 (tile_hbm_name (asd_a_buf d)) = hbm0 (tile_hbm_name (asd_a_buf d)))
      by (apply Hoth; intro Hq; apply Hna; symmetry; apply tile_hbm_name_inj; exact Hq).
    assert (Hb_h : tes_hbm tst0 (tile_hbm_name (asd_b_buf d)) = hbm0 (tile_hbm_name (asd_b_buf d)))
      by (apply Hoth; intro Hq; apply Hnb; symmetry; apply tile_hbm_name_inj; exact Hq).
    assert (Ho_st1 : forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm s6 nm = hbm0 nm)
      by (intros nm Hne; rewrite (Ho6 nm Hne), Hh5, Hh4, Hh3, Hh2, Hh1; apply Hoth; exact Hne).
    assert (Hprev_next : forall i, (i < len_r)%nat ->
      (S k = 0%nat -> tes_sbuf s6 (tile_var_name tid) i 0%nat = hbm0 (tile_hbm_name (asd_init_buf d)) (r_off + i)%nat 0%nat) /\
      (forall t, S k = S t -> tes_sbuf s6 (tile_var_name tid) i 0%nat = tes_hbm s6 (tile_hbm_name (asd_out_buf d)) (r_off + i)%nat t)).
    { intros i Hi; split; [discriminate|intros t Ht; injection Ht as <-].
      rewrite (Hin6 (r_off + i)%nat ltac:(lia)), Hs6; replace (r_off + i - r_off)%nat with i by lia; reflexivity. }
    destruct (IH (S k) s6 tst1 Hlr Hna Hnb Ho_st1 Hprev_next ltac:(assumption))
      as [Ho_end [Hout_end Hrec_end]].
    split; [exact Ho_end | split].
    + intros r c Hrc; rewrite Hout_end by lia; rewrite Hout6 by lia; rewrite Hh5, Hh4, Hh3, Hh2, Hh1; reflexivity.
    + intros Hcopy r Hr.
      set (i := (r - r_off)%nat).
      assert (Hi : (i < len_r)%nat) by lia.
      assert (Hr_eq : (r_off + i)%nat = r) by lia.
      assert (Hstep_k : exists prod,
        thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r k)
          (tes_sbuf tst0 (tile_var_name tid) i 0%nat) = Some prod /\
        thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r k) =
          Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r k)).
      { specialize (Hb3 i 0%nat Hi ltac:(lia)).
        rewrite (Hfr2 (S tid) ltac:(lia)), (Hv1 i Hi), Ha_h, Hr_eq,
                (Hfr2 tid ltac:(lia)), (Hfr1 tid ltac:(lia)) in Hb3.
        specialize (Hb4 i 0%nat Hi ltac:(lia)).
        rewrite (Hfr3 (S (S tid)) ltac:(lia)), (Hv2 i Hi), Hh1, Hb_h, Hr_eq in Hb4.
        specialize (Hu5 i 0%nat Hi ltac:(lia)).
        rewrite Hcopy in Hu5; injection Hu5 as Hu5_eq.
        rewrite (Hout_end r k ltac:(lia)), (Hin6 r Hr); fold i; rewrite <- Hu5_eq.
        exists (tes_sbuf s3 (tile_var_name (S (S (S tid)))) i 0%nat); split; [exact Hb3 | exact Hb4]. }
      split.
      * intros -> _.
        destruct Hstep_k as [prod [Hm Ha]]; destruct (Hprev i Hi) as [Hp0 _].
        rewrite (Hp0 eq_refl), Hr_eq in Hm; exists prod; split; [exact Hm | exact Ha].
      * intros t Ht.
        destruct (Nat.eq_dec (S t) k) as [Heqk|Hnek].
        -- subst k.
           destruct Hstep_k as [prod [Hm Ha]]; destruct (Hprev i Hi) as [_ Hpt].
           rewrite (Hpt t eq_refl), Hr_eq in Hm.
           rewrite (proj2 (Nat.ltb_lt t (S t)) ltac:(lia)); exists prod; split; [exact Hm | exact Ha].
        -- destruct (proj2 (Hrec_end Hcopy r Hr) t ltac:(lia)) as [prod [Hm Ha]].
           destruct (Nat.eq_dec t k) as [->|Hntk].
           ++ rewrite (proj2 (Nat.ltb_lt k (S k)) ltac:(lia)) in Hm.
              rewrite (proj2 (Nat.ltb_ge k k) ltac:(lia)).
              rewrite <- (Hout_end r k ltac:(lia)) in Hm; exists prod; split; [exact Hm | exact Ha].
           ++ rewrite (proj2 (Nat.ltb_ge t (S k)) ltac:(lia)) in Hm.
              rewrite (proj2 (Nat.ltb_ge t k) ltac:(lia)); exists prod; split; [exact Hm | exact Ha].
Qed.

Local Lemma eval_affine_scan_chunk_spec :
  forall caps hw d hbm0 r_off len_r tid s tid' tst0 tst1,
    (0 < len_r)%nat -> (0 < asd_steps d)%nat ->
    asd_out_buf d <> asd_a_buf d ->
    asd_out_buf d <> asd_b_buf d ->
    asd_out_buf d <> asd_init_buf d ->
    (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    emit_affine_scan_chunk caps d r_off len_r tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_off)%nat \/ (r_off + len_r <= r)%nat \/ (asd_steps d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r c = tes_hbm tst0 (tile_hbm_name (asd_out_buf d)) r c) /\
    (if ttc_allow_scoped_allocs caps then
       (forall p0 f0 ga gb gi go,
          thw_affine_scan hw TileBinMul TileBinAdd p0 f0 ga gb gi = Some go ->
          affine_scan_recurrence_spec hw ga gb gi go p0 f0) ->
       (forall r, (r_off <= r < r_off + len_r)%nat ->
          exists prod,
            thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r 0%nat)
              (hbm0 (tile_hbm_name (asd_init_buf d)) r 0%nat) = Some prod /\
            thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r 0%nat) =
              Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r 0%nat)) /\
       (forall r t, (r_off <= r < r_off + len_r)%nat -> (S t < asd_steps d)%nat ->
          exists prod,
            thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r (S t))
              (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r t) = Some prod /\
            thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r (S t)) =
              Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r (S t)))
     else
       (forall x, thw_uop hw TileUnaryCopy x = Some x) ->
       (forall r, (r_off <= r < r_off + len_r)%nat ->
          exists prod,
            thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r 0%nat)
              (hbm0 (tile_hbm_name (asd_init_buf d)) r 0%nat) = Some prod /\
            thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r 0%nat) =
              Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r 0%nat)) /\
       (forall r t, (r_off <= r < r_off + len_r)%nat -> (S t < asd_steps d)%nat ->
          exists prod,
            thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r (S t))
              (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r t) = Some prod /\
            thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r (S t)) =
              Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r (S t)))).
Proof.
  intros caps hw d hbm0 r_off len_r tid s tid' tst0 tst1 Hlr Hst Hna Hnb Hni Hoth Hemit Hev.
  assert (Ha_h : tes_hbm tst0 (tile_hbm_name (asd_a_buf d)) = hbm0 (tile_hbm_name (asd_a_buf d)))
    by (apply Hoth; intro Hq; apply Hna; symmetry; apply tile_hbm_name_inj; exact Hq).
  assert (Hb_h : tes_hbm tst0 (tile_hbm_name (asd_b_buf d)) = hbm0 (tile_hbm_name (asd_b_buf d)))
    by (apply Hoth; intro Hq; apply Hnb; symmetry; apply tile_hbm_name_inj; exact Hq).
  assert (Hi_h : tes_hbm tst0 (tile_hbm_name (asd_init_buf d)) = hbm0 (tile_hbm_name (asd_init_buf d)))
    by (apply Hoth; intro Hq; apply Hni; symmetry; apply tile_hbm_name_inj; exact Hq).
  unfold emit_affine_scan_chunk in Hemit.
  destruct (ttc_allow_scoped_allocs caps).
  - (* Trainium TsAffineScan *)
    injection Hemit as <- <-.
    step_noop Hev; step_stmt Hev s2 H2; step_noop Hev; step_stmt Hev s4 H4;
    step_noop Hev; step_stmt Hev s6 H6; step_noop Hev; step_stmt Hev s8 H8;
    step_noop Hev; step_noop Hev; step_noop Hev; step_stmt Hev s12 H12;
    step_noop Hev; step_nil Hev.
    destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r (asd_steps d) _ _ _ Hlr Hst H2) as [Hh2 [Hfr2 Hv2]].
    destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r (asd_steps d) _ _ _ Hlr Hst H4) as [Hh4 [Hfr4 Hv4]].
    destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r 1%nat _ _ _ Hlr ltac:(lia) H6) as [Hh6 [Hfr6 Hv6]].
    inversion H8; subst.
    match goal with
    | Hra : eval_ref_read _ _ = Some ?ga,
      Hrb : eval_ref_read _ _ = Some ?gb,
      Hri : eval_ref_read _ _ = Some ?gi,
      Hsc : thw_affine_scan _ _ _ _ _ _ _ _ = Some ?go,
      Hwo : eval_ref_write _ _ _ _ = Some _ |- _ =>
        unfold eval_ref_read in Hra, Hrb, Hri; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided read_buf_grid tr_id] in Hra, Hrb, Hri;
        injection Hra as <-; injection Hrb as <-; injection Hri as <-;
        unfold eval_ref_write in Hwo; cbn [tr_slices eval_slices_all slices_2d_window slices_2d_window_strided tr_id] in Hwo; injection Hwo as <-
    end.
    destruct (eval_hbm_store_window _ _ _ r_off len_r 0%nat (asd_steps d) _ _ _ Hlr Hst H12) as [_ [_ [_ [_ [Ho12 [Hout12 Hin12]]]]]].
    split; [|split].
    + intros nm Hne; rewrite (Ho12 nm Hne); cbn [tes_hbm sbuf_set]; rewrite Hh6, Hh4, Hh2; apply Hoth; exact Hne.
    + intros r c Hrc; rewrite (Hout12 r c ltac:(lia)); cbn [tes_hbm sbuf_set]; rewrite Hh6, Hh4, Hh2; reflexivity.
    + intros Hspec;
      match goal with Hsc : thw_affine_scan _ _ _ _ _ _ _ _ = Some _ |- _ =>
        destruct (Hspec _ _ _ _ _ _ Hsc) as [Hs0 Hss] end; split.
      * intros r Hr; destruct (Hs0 (r - r_off)%nat ltac:(lia) Hst) as [prod [Hm Ha]].
        rewrite (Hfr6 tid ltac:(lia)), (Hfr4 tid ltac:(lia)), (Hv2 (r - r_off)%nat 0%nat ltac:(lia) Hst), Ha_h,
                (Hv6 (r - r_off)%nat 0%nat ltac:(lia) ltac:(lia)), Hh4, Hh2, Hi_h in Hm.
        rewrite (Hfr6 (S tid) ltac:(lia)), (Hv4 (r - r_off)%nat 0%nat ltac:(lia) Hst), Hh2, Hb_h in Ha.
        replace (r_off + (r - r_off))%nat with r in Hm, Ha by lia.
        rewrite (Hin12 r 0%nat Hr ltac:(lia)); cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite !Nat.sub_0_r, (proj2 (Nat.ltb_lt (r - r_off)%nat len_r) ltac:(lia)), (proj2 (Nat.ltb_lt 0%nat (asd_steps d)) Hst); cbn [andb].
        exists prod; split; [exact Hm | exact Ha].
      * intros r t Hr Ht; destruct (Hss (r - r_off)%nat t ltac:(lia) Ht) as [prod [Hm Ha]].
        rewrite (Hfr6 tid ltac:(lia)), (Hfr4 tid ltac:(lia)), (Hv2 (r - r_off)%nat (S t) ltac:(lia) Ht), Ha_h in Hm.
        rewrite (Hfr6 (S tid) ltac:(lia)), (Hv4 (r - r_off)%nat (S t) ltac:(lia) Ht), Hh2, Hb_h in Ha.
        replace (r_off + (r - r_off))%nat with r in Hm, Ha by lia.
        rewrite (Hin12 r t Hr ltac:(lia)), (Hin12 r (S t) Hr ltac:(lia)); cbn [tes_sbuf sbuf_set]; unfold grid_map_set; rewrite String.eqb_refl.
        cbn [Nat.leb Nat.add]; rewrite !Nat.sub_0_r, (proj2 (Nat.ltb_lt (r - r_off)%nat len_r) ltac:(lia)),
          (proj2 (Nat.ltb_lt t (asd_steps d)) ltac:(lia)), (proj2 (Nat.ltb_lt (S t) (asd_steps d)) Ht); cbn [andb].
        exists prod; split; [exact Hm | exact Ha].
  - (* TPU TsFor recurrence *)
    injection Hemit as <- <-.
    step_noop Hev; step_noop Hev; step_noop Hev; step_noop Hev; step_noop Hev;
    step_stmt Hev s6 H6; step_stmt Hev s7 H7;
    step_noop Hev; step_noop Hev; step_noop Hev; step_noop Hev; step_noop Hev; step_nil Hev.
    destruct (eval_hbm_load_nopad_exact _ _ _ r_off 0%nat len_r 1%nat _ _ _ Hlr ltac:(lia) H6) as [Hh6 [Hfr6 Hv6]].
    inversion H7; subst.
    match goal with
    | Hlo : eval_tix _ _ (TixConst 0) = Some _,
      Hhi : eval_tix _ _ (TixConst (Z.of_nat (asd_steps d))) = Some _,
      Hst0 : eval_tix _ _ (TixConst 1) = Some _,
      Hiter : eval_tile_for_iter _ _ _ _ _ _ _ _ _ |- _ =>
        cbn [eval_tix] in Hlo, Hhi, Hst0; injection Hlo as <-; injection Hhi as <-; injection Hst0 as <-;
        assert (Htc : tile_for_trip_count 0 (Z.of_nat (asd_steps d)) 1 = asd_steps d) by
          (unfold tile_for_trip_count; destruct (Z.of_nat (asd_steps d) <=? 0) eqn:E;
            [apply Z.leb_le in E; lia|replace (Z.of_nat (asd_steps d) - 0 + 1 - 1) with (Z.of_nat (asd_steps d)) by lia; rewrite Z.div_1_r, Nat2Z.id; reflexivity]);
        rewrite Htc in Hiter
    end.
    assert (Ho6 : forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm s6 nm = hbm0 nm)
      by (intros nm Hne; rewrite Hh6; apply Hoth; exact Hne).
    assert (Hpr6 : forall i, (i < len_r)%nat ->
      (0%nat = 0%nat -> tes_sbuf s6 (tile_var_name tid) i 0%nat = hbm0 (tile_hbm_name (asd_init_buf d)) (r_off + i)%nat 0%nat) /\
      (forall t, 0%nat = S t -> tes_sbuf s6 (tile_var_name tid) i 0%nat = tes_hbm s6 (tile_hbm_name (asd_out_buf d)) (r_off + i)%nat t)).
    { intros i Hi; split; [intros _; rewrite (Hv6 i 0%nat Hi ltac:(lia)), Hi_h; reflexivity | intros t Ht; discriminate]. }
    match goal with Hiter : eval_tile_for_iter _ _ _ _ _ _ _ _ _ |- _ =>
      destruct (eval_affine_scan_tpu_loop hw d hbm0 r_off len_r tid 0%nat (asd_steps d) s6 _ Hlr Hna Hnb Ho6 Hpr6 Hiter)
        as [Ho_end [Hout_end Hrec_end]] end.
    split; [exact Ho_end | split].
    + intros r c Hrc; rewrite Hout_end by lia; rewrite Hh6; reflexivity.
    + intros Hcopy; split.
      * intros r Hr; exact (proj1 (Hrec_end Hcopy r Hr) eq_refl Hst).
      * intros r t Hr Ht; pose proof (proj2 (Hrec_end Hcopy r Hr) t ltac:(lia)) as Hst_t; cbn [Nat.ltb] in Hst_t; exact Hst_t.
Qed.

Local Lemma eval_affine_scan_chunks_spec :
  forall caps hw d hbm0 r_lo rs tid s tid' tst0 tst1,
    chunks_ordered_from r_lo rs ->
    (forall ro lr, In (ro, lr) rs -> (ro + lr <= asd_rows d)%nat) ->
    (0 < asd_steps d)%nat ->
    asd_out_buf d <> asd_a_buf d ->
    asd_out_buf d <> asd_b_buf d ->
    asd_out_buf d <> asd_init_buf d ->
    (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm tst0 nm = hbm0 nm) ->
    emit_affine_scan_chunks caps d rs tid = (s, tid') ->
    eval_tile_stmts hw tst0 s tst1 ->
    (forall nm, nm <> tile_hbm_name (asd_out_buf d) -> tes_hbm tst1 nm = hbm0 nm) /\
    (forall r c, ((r < r_lo)%nat \/ (asd_rows d <= r)%nat \/ (asd_steps d <= c)%nat) ->
       tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r c = tes_hbm tst0 (tile_hbm_name (asd_out_buf d)) r c) /\
    (forall ro lr, In (ro, lr) rs ->
       (if ttc_allow_scoped_allocs caps then
          (forall p0 f0 ga gb gi go,
             thw_affine_scan hw TileBinMul TileBinAdd p0 f0 ga gb gi = Some go ->
             affine_scan_recurrence_spec hw ga gb gi go p0 f0)
        else
          (forall x, thw_uop hw TileUnaryCopy x = Some x)) ->
       (forall r, (ro <= r < ro + lr)%nat ->
          exists prod,
            thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r 0%nat)
              (hbm0 (tile_hbm_name (asd_init_buf d)) r 0%nat) = Some prod /\
            thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r 0%nat) =
              Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r 0%nat)) /\
       (forall r t, (ro <= r < ro + lr)%nat -> (S t < asd_steps d)%nat ->
          exists prod,
            thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r (S t))
              (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r t) = Some prod /\
            thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r (S t)) =
              Some (tes_hbm tst1 (tile_hbm_name (asd_out_buf d)) r (S t)))).
Proof.
  intros caps hw d hbm0 r_lo rs; revert r_lo.
  induction rs as [|[r_off len_r] rest IH];
    intros r_lo tid s tid' tst0 tst1 Hord Hbd Hst Hna Hnb Hni Hoth Hemit Hev; cbn in Hemit, Hord.
  - injection Hemit as Hs Htid; subst s tid'; inversion Hev; subst;
    split; [exact Hoth | split; [intros ? ? _; reflexivity | intros ? ? Hin; inversion Hin]].
  - destruct Hord as [Hlr [Hle Hord_r]].
    assert (Hbd1 : (r_off + len_r <= asd_rows d)%nat) by (apply Hbd; left; reflexivity).
    destruct (emit_affine_scan_chunk caps d r_off len_r tid) as [s1 tid1] eqn:E1.
    destruct (emit_affine_scan_chunks caps d rest tid1) as [s2 tid2] eqn:E2.
    injection Hemit as <- <-.
    apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
    destruct (eval_affine_scan_chunk_spec caps hw d hbm0 r_off len_r tid s1 tid1 tst0 tst_m Hlr Hst Hna Hnb Hni Hoth E1 Hev1)
      as [Ho1 [Hout1 Hrec1]].
    destruct (IH (r_off + len_r)%nat tid1 s2 tid2 tst_m tst1 Hord_r
                (fun ro lr Hin => Hbd ro lr (or_intror Hin)) Hst Hna Hnb Hni Ho1 E2 Hev2)
      as [Ho2 [Hout2 Hwin2]].
    split; [exact Ho2 | split].
    + intros r c Hrc; rewrite Hout2 by lia; rewrite Hout1 by lia; reflexivity.
    + intros ro lr [Heq|Hin] Hhw; [inversion Heq; subst ro lr|exact (Hwin2 ro lr Hin Hhw)].
      assert (Hrec1' :
        (forall r, (r_off <= r < r_off + len_r)%nat ->
           exists prod,
             thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r 0%nat)
               (hbm0 (tile_hbm_name (asd_init_buf d)) r 0%nat) = Some prod /\
             thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r 0%nat) =
               Some (tes_hbm tst_m (tile_hbm_name (asd_out_buf d)) r 0%nat)) /\
        (forall r t, (r_off <= r < r_off + len_r)%nat -> (S t < asd_steps d)%nat ->
           exists prod,
             thw_bin_op hw TileBinMul (hbm0 (tile_hbm_name (asd_a_buf d)) r (S t))
               (tes_hbm tst_m (tile_hbm_name (asd_out_buf d)) r t) = Some prod /\
             thw_bin_op hw TileBinAdd prod (hbm0 (tile_hbm_name (asd_b_buf d)) r (S t)) =
               Some (tes_hbm tst_m (tile_hbm_name (asd_out_buf d)) r (S t))))
        by (destruct (ttc_allow_scoped_allocs caps); exact (Hrec1 Hhw)).
      destruct Hrec1' as [H0 Hs]; split.
      * intros r Hr; rewrite Hout2 by lia; exact (H0 r Hr).
      * intros r t Hr Ht; rewrite !Hout2 by lia; exact (Hs r t Hr Ht).
Qed.

Local Lemma recognize_affine_scan_leaf_props : forall senv lo hi step iv body d,
  recognize_affine_scan_leaf TilePolicyBounded senv lo hi step iv body = Some d ->
  (0 < asd_rows d /\ 0 < asd_steps d)%nat /\
  asd_out_buf d <> asd_a_buf d /\
  asd_out_buf d <> asd_b_buf d /\
  asd_out_buf d <> asd_init_buf d.
Proof.
  intros senv lo hi step iv body d Erec.
  unfold recognize_affine_scan_leaf in Erec.
  destruct (check_unit_for_bounds senv lo hi step) as [rz|] eqn:Erz; [|discriminate].
  pose proof (check_unit_for_bounds_pos _ _ _ _ _ Erz) as Hrp.
  destruct (rz <? tile_index_bound); [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  destruct (split_straight_region body) as [pre_r tail_r].
  destruct (run_straight_instrs false _ pre_r) as [se1|]; [|discriminate].
  destruct tail_r as [|i0 r0]; [discriminate|]; destruct i0; try discriminate.
  destruct arguments as [|? [|? ?]], initial as [|? [|? ?]], results as [|? [|? ?]], types as [|[| |[]|] [|? ?]]; try discriminate.
  destruct r0 as [k0 [|? ?]|? ?]; try discriminate; destruct k0; try discriminate.
  destruct (se_lookup_float se1 _) as [ie|]; [|discriminate]; destruct ie; try discriminate; destruct fmt; try discriminate.
  destruct (index_expr_no_divrem _ && affine_matches _ _); [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  destruct (check_unit_for_bounds se1 lower upper step0) as [tz|] eqn:Etz; [|discriminate].
  pose proof (check_unit_for_bounds_pos _ _ _ _ _ Etz) as Htp.
  destruct ((tz <? tile_index_bound) && (rz * tz <? tile_index_bound)); [|cbn in Erec; discriminate]; cbn [negb] in Erec.
  destruct (split_straight_region body0) as [ti tt]; destruct tt as [kt [|? [|? ?]]|? ?]; try discriminate; destruct kt; try discriminate.
  destruct (run_straight_instrs true _ ti) as [set1|]; [|discriminate].
  destruct (se_lookup_float set1 _) as [ste|]; [|discriminate].
  destruct (se_stores set1) as [|st [|? ?]]; try discriminate.
  destruct (index_expr_no_divrem (ss_idx st) && affine_matches (ss_idx st) _ && bound_scalar_expr_eqb (ss_val st) ste); [|discriminate].
  destruct (match_affine_scan_step _ _ _ _ ste) as [[ab bb]|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) ab) as [ap|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) bb) as [bp|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) buf_pos) as [ip|]; [|discriminate].
  destruct (lookup_param_buf_by_pos (se_bufs senv) (ss_buf_pos st)) as [op|]; [|discriminate].
  match goal with Erec : (if ?cond then _ else _) = Some _ |- _ => destruct cond eqn:Echk; [|discriminate] end.
  repeat rewrite Bool.andb_true_iff in Echk; destruct Echk as [[[ _ Hna] Hnb] Hni].
  apply Bool.negb_true_iff in Hna, Hnb, Hni; apply Nat.eqb_neq in Hna, Hnb, Hni.
  injection Erec as <-; cbn; repeat split; try lia; assumption.
Qed.

(** Genuine operational soundness of Leaf 4 affine-scan lowering:
    connects [eval_tile_stmts hw tst0 stmts tst1] on the ACTUAL emitted statements
    to HBM framing and the exact carried recurrence [h_{r,t} = a_{r,t} * h_{r,t-1} + b_{r,t}]
    over the ACTUAL [tes_hbm tst0] and [tes_hbm tst1] on BOTH Trainium and TPU! *)
Theorem lower_affine_scan_leaf_sound :
  forall caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1,
    lower_affine_scan_leaf caps TilePolicyBounded senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
    (0 < ttc_tile_p caps)%nat ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    affine_scan_bounded_hbm_spec caps hw d (tes_hbm tst0) (tes_hbm tst1).
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs hw tst0 tst1 Hlow Htp Hev.
  unfold lower_affine_scan_leaf in Hlow.
  destruct (recognize_affine_scan_leaf TilePolicyBounded senv lo hi step iv body) as [d0|] eqn:Erec; [|discriminate].
  destruct (asd_steps d0 <=? ttc_tile_f caps)%nat; [|discriminate].
  destruct (emit_affine_scan_chunks caps d0 (tile_peel_chunks (asd_rows d0) (ttc_tile_p caps)) tid)
    as [s0 t0] eqn:Eem.
  injection Hlow as <- <- <- <-.
  destruct (recognize_affine_scan_leaf_props _ _ _ _ _ _ _ Erec) as [[Hrp Hsp] [Hna [Hnb Hni]]].
  destruct (eval_affine_scan_chunks_spec caps hw d0 (tes_hbm tst0) 0%nat
              (tile_peel_chunks (asd_rows d0) (ttc_tile_p caps)) tid s0 t0 tst0 tst1
              (tile_peel_chunks_ordered_from (asd_rows d0) (ttc_tile_p caps) Htp)
              (fun ro lr Hin => proj2 (tile_peel_chunks_bounds (asd_rows d0) (ttc_tile_p caps) ro lr Htp Hin))
              Hsp Hna Hnb Hni (fun _ _ => eq_refl) Eem Hev)
    as [Hoth [Hout Hwin]].
  split; [split; [exact Hrp | exact Hsp] | split; [exact Hoth | split]].
  - intros r c Hrc; apply Hout; lia.
  - destruct (ttc_allow_scoped_allocs caps) eqn:Esc; intros Hhw; split;
      [intros r Hr _; destruct (tile_peel_chunks_complete (asd_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hin Hrg]]];
       exact (proj1 (Hwin ro lr Hin Hhw) r Hrg)
      |intros r t Hr Ht; destruct (tile_peel_chunks_complete (asd_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hin Hrg]]];
       exact (proj2 (Hwin ro lr Hin Hhw) r t Hrg Ht)
      |intros r Hr _; destruct (tile_peel_chunks_complete (asd_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hin Hrg]]];
       exact (proj1 (Hwin ro lr Hin Hhw) r Hrg)
      |intros r t Hr Ht; destruct (tile_peel_chunks_complete (asd_rows d0) (ttc_tile_p caps) r Htp Hr) as [ro [lr [Hin Hrg]]];
       exact (proj2 (Hwin ro lr Hin Hhw) r t Hrg Ht)].
Qed.

(** * Section 3: Compositional Outer Structural Recursion, TPU Hoisting, and Master Refinement Theorems *)

Inductive lowered_region_cert : Type :=
| LrcEmpty
| LrcSeq (c1 c2 : lowered_region_cert)
| LrcFor (iv : string) (lo hi step : tix_expr) (body_cert : lowered_region_cert)
| LrcIf (cond : tile_cond) (then_cert else_cert : lowered_region_cert)
| LrcElemwise (d : elemwise_leaf_desc)
| LrcContraction (d : contraction_leaf_desc)
| LrcRowReduce (d : row_reduce_leaf_desc)
| LrcAffineScan (d : affine_scan_leaf_desc).

(** Structural depth bound for [structured_region] (ensures clean structural fuel). *)
Fixpoint region_depth (r : structured_region) : nat :=
  match r with
  | RegionEnd _ _ => 1%nat
  | RegionDo instr next =>
      let di :=
        match instr with
        | IfInstruction _ _ _ y n => S (Nat.max (region_depth y) (region_depth n))
        | ForInstruction _ _ _ _ _ _ _ _ b => S (region_depth b)
        | _ => 1%nat
        end in
      S (di + region_depth next)
  end.

(** Translate a pure integer [index_expr] to [tix_expr] (used for outer [IfInstruction] guards).
    Rejects unsigned [IdxDivU] and [IdxRemU] because modular unsigned division does not
    coincide with signed [TixFloorDiv] without non-negativity side conditions. *)
Fixpoint index_expr_to_tix (e : index_expr) : option tix_expr :=
  match e with
  | IdxConst z => Some (TixConst z)
  | IdxVar v => Some (TixVar (tile_iv_name v))
  | IdxAdd a b =>
      match index_expr_to_tix a, index_expr_to_tix b with
      | Some ta, Some tb => Some (TixAdd ta tb)
      | _, _ => None
      end
  | IdxSub a b =>
      match index_expr_to_tix a, index_expr_to_tix b with
      | Some ta, Some tb => Some (TixSub ta tb)
      | _, _ => None
      end
  | IdxMul a b =>
      match index_expr_to_tix a, index_expr_to_tix b with
      | Some ta, Some tb => Some (TixMul ta tb)
      | _, _ => None
      end
  | IdxDivU _ _ => None
  | IdxRemU _ _ => None
  end.

(** Translate a pure integer comparison/boolean [bound_bool_expr] to [tile_cond].
    Accepts ONLY signed/equality predicates ([Eq], [Ne], [SLt], [SLe], [SGt], [SGe])
    and rejects unsigned predicates ([ULt], [ULe], [UGt], [UGe]). *)
Fixpoint bound_bool_to_tile_cond (b : bound_bool_expr) : option tile_cond :=
  match b with
  | BECmpI p a c =>
      let op_opt :=
        match p with
        | Eq => Some TcmpEq | Ne => Some TcmpNe
        | SLt => Some TcmpLt | SLe => Some TcmpLe
        | SGt => Some TcmpGt | SGe => Some TcmpGe
        | ULt | ULe | UGt | UGe => None
        end in
      match op_opt, index_expr_to_tix a, index_expr_to_tix c with
      | Some op, Some ta, Some tc => Some (TcondCmp op ta tc)
      | _, _, _ => None
      end
  | BEAnd x y =>
      match bound_bool_to_tile_cond x, bound_bool_to_tile_cond y with
      | Some tx, Some ty => Some (TcondAnd tx ty)
      | _, _ => None
      end
  | BEOr x y =>
      match bound_bool_to_tile_cond x, bound_bool_to_tile_cond y with
      | Some tx, Some ty => Some (TcondOr tx ty)
      | _, _ => None
      end
  | _ => None
  end.

Local Lemma signed_bits_normalize_in_range : forall iw z,
  (- tile_index_bound <= z < tile_index_bound)%Z ->
  signed_bits iw Index (normalize_bits iw Index z) = z.
Proof.
  intros iw z Hz.
  pose proof (tile_index_bound_le_half iw) as Hh.
  assert (Htb : (0 < tile_index_bound)%Z) by (unfold tile_index_bound; cbn; lia).
  assert (Hmod : scalar_modulus iw Index = 2 * scalar_half iw Index)
    by (destruct iw; cbn; lia).
  unfold signed_bits, normalize_bits.
  destruct (Z_le_gt_dec 0 z) as [Hnn|Hneg].
  - rewrite (Z.mod_small z (scalar_modulus iw Index)) by lia.
    rewrite (Z.mod_small z (scalar_modulus iw Index)) by lia.
    destruct (z >=? scalar_half iw Index) eqn:E; [apply Z.geb_le in E; lia | reflexivity].
  - assert (Hrm : z mod scalar_modulus iw Index = z + scalar_modulus iw Index).
    { rewrite <- (Z.mod_add z 1 (scalar_modulus iw Index)) by lia.
      replace (z + 1 * scalar_modulus iw Index) with (z + scalar_modulus iw Index) by lia.
      apply Z.mod_small; lia. }
    rewrite Hrm, (Z.mod_small (z + scalar_modulus iw Index) (scalar_modulus iw Index)) by lia.
    destruct (z + scalar_modulus iw Index >=? scalar_half iw Index) eqn:E;
      [lia | rewrite Z.geb_leb in E; apply Z.leb_gt in E; lia].
Qed.

Local Lemma normalize_bits_eq_in_signed_range : forall iw a b,
  (- tile_index_bound <= a < tile_index_bound)%Z ->
  (- tile_index_bound <= b < tile_index_bound)%Z ->
  (normalize_bits iw Index a =? normalize_bits iw Index b)%Z = (a =? b)%Z.
Proof.
  intros iw a b Ha Hb.
  destruct (Z.eqb_spec a b) as [->|Hne]; [apply Z.eqb_refl|].
  apply Z.eqb_neq; intro Heq.
  apply Hne.
  rewrite <- (signed_bits_normalize_in_range iw a Ha),
          <- (signed_bits_normalize_in_range iw b Hb), Heq; reflexivity.
Qed.

Local Lemma normalize_bits_add_hom : forall iw x y,
  normalize_bits iw Index (normalize_bits iw Index x + normalize_bits iw Index y) =
  normalize_bits iw Index (x + y).
Proof.
  intros iw x y; unfold normalize_bits; rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r; reflexivity.
Qed.

Local Lemma normalize_bits_sub_hom : forall iw x y,
  normalize_bits iw Index (normalize_bits iw Index x - normalize_bits iw Index y) =
  normalize_bits iw Index (x - y).
Proof.
  intros iw x y; unfold normalize_bits; rewrite Zminus_mod_idemp_l, Zminus_mod_idemp_r; reflexivity.
Qed.

Local Lemma normalize_bits_mul_hom : forall iw x y,
  normalize_bits iw Index (normalize_bits iw Index x * normalize_bits iw Index y) =
  normalize_bits iw Index (x * y).
Proof.
  intros iw x y; unfold normalize_bits; rewrite Zmult_mod_idemp_l, Zmult_mod_idemp_r; reflexivity.
Qed.

(** Soundness of [index_expr_to_tix]: when index variables agree between [renv] and [tenv]
    with values in [[0, tile_index_bound)], [eval_tix] computes the exact pure integer value
    [eval_index_expr env e] and [eval_index_expr_rt] computes its modular wrap
    [normalize_bits iw Index (eval_index_expr env e)] (hence exact when non-overflowing). *)
Lemma eval_index_expr_to_tix_sound :
  forall iw env tenv pid renv e te,
    index_expr_to_tix e = Some te ->
    (forall v, (0 <= env v < tile_index_bound)%Z /\
               tenv (tile_iv_name v) = Some (env v) /\
               renv v = Some (ScalarBinding (Bits Index (env v)))) ->
    eval_tix tenv pid te = Some (eval_index_expr env e) /\
    eval_index_expr_rt iw renv e = Some (normalize_bits iw Index (eval_index_expr env e)) /\
    ((- tile_index_bound <= eval_index_expr env e < tile_index_bound)%Z ->
       signed_bits iw Index (normalize_bits iw Index (eval_index_expr env e)) = eval_index_expr env e) /\
    ((0 <= eval_index_expr env e < tile_index_bound)%Z ->
       eval_index_expr_rt iw renv e = Some (eval_index_expr env e)).
Proof.
  intros iw env tenv pid renv e; induction e as [z|v|a IHa b IHb|a IHa b IHb|a IHa b IHb|a IHa d|a IHa d];
    intros te Htr Henv; cbn [index_expr_to_tix] in Htr; try discriminate.
  - injection Htr as <-; cbn [eval_tix eval_index_expr eval_index_expr_rt].
    split; [reflexivity | split; [reflexivity | split;
      [intro Hr; apply signed_bits_normalize_in_range; exact Hr
      | intro Hr; f_equal; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw z Hr)))))]]].
  - injection Htr as <-; cbn [eval_tix eval_index_expr eval_index_expr_rt].
    destruct (Henv v) as [Hbd [Ht Hr]].
    destruct (small_nonneg_index_props iw (env v) Hbd) as [_ [_ [Hwf [Hnrm Hsgn]]]].
    rewrite Ht, Hr, (proj2 (value_wfb_spec iw _) Hwf), Hnrm.
    split; [reflexivity | split; [reflexivity | split;
      [intros _; exact Hsgn | intros _; reflexivity]]].
  - destruct (index_expr_to_tix a) as [ta|] eqn:Ea; [|discriminate].
    destruct (index_expr_to_tix b) as [tb|] eqn:Eb; [|discriminate].
    injection Htr as <-; cbn [eval_tix eval_index_expr eval_index_expr_rt].
    destruct (IHa ta eq_refl Henv) as [Hta [Hra _]].
    destruct (IHb tb eq_refl Henv) as [Htb [Hrb _]].
    rewrite Hta, Htb, Hra, Hrb, normalize_bits_add_hom.
    split; [reflexivity | split; [reflexivity | split;
      [intro Hr; apply signed_bits_normalize_in_range; exact Hr
      | intro Hr; f_equal; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hr)))))]]].
  - destruct (index_expr_to_tix a) as [ta|] eqn:Ea; [|discriminate].
    destruct (index_expr_to_tix b) as [tb|] eqn:Eb; [|discriminate].
    injection Htr as <-; cbn [eval_tix eval_index_expr eval_index_expr_rt].
    destruct (IHa ta eq_refl Henv) as [Hta [Hra _]].
    destruct (IHb tb eq_refl Henv) as [Htb [Hrb _]].
    rewrite Hta, Htb, Hra, Hrb, normalize_bits_sub_hom.
    split; [reflexivity | split; [reflexivity | split;
      [intro Hr; apply signed_bits_normalize_in_range; exact Hr
      | intro Hr; f_equal; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hr)))))]]].
  - destruct (index_expr_to_tix a) as [ta|] eqn:Ea; [|discriminate].
    destruct (index_expr_to_tix b) as [tb|] eqn:Eb; [|discriminate].
    injection Htr as <-; cbn [eval_tix eval_index_expr eval_index_expr_rt].
    destruct (IHa ta eq_refl Henv) as [Hta [Hra _]].
    destruct (IHb tb eq_refl Henv) as [Htb [Hrb _]].
    rewrite Hta, Htb, Hra, Hrb, normalize_bits_mul_hom.
    split; [reflexivity | split; [reflexivity | split;
      [intro Hr; apply signed_bits_normalize_in_range; exact Hr
      | intro Hr; f_equal; exact (proj1 (proj2 (proj2 (proj2 (small_nonneg_index_props iw _ Hr)))))]]].
Qed.

(** Non-overflowing signed-range predicate for integer comparisons inside [bound_bool_expr]. *)
Fixpoint bound_bool_signed_no_overflow (env : nat -> Z) (b : bound_bool_expr) : Prop :=
  match b with
  | BECmpI _ a c =>
      (- tile_index_bound <= eval_index_expr env a < tile_index_bound)%Z /\
      (- tile_index_bound <= eval_index_expr env c < tile_index_bound)%Z
  | BEAnd x y | BEOr x y =>
      bound_bool_signed_no_overflow env x /\ bound_bool_signed_no_overflow env y
  | BENot x => bound_bool_signed_no_overflow env x
  | BECmpF _ _ _ => True
  end.

(** Soundness of [bound_bool_to_tile_cond]: when index variables lie in [[0, tile_index_bound)]
    with non-overflowing signed comparison operands, [eval_tcond] matches [eval_bound_bool_expr]. *)
Theorem eval_bound_bool_to_tile_cond_sound :
  forall params iw cfg ctx env tenv pid renv mem b tc,
    bound_bool_to_tile_cond b = Some tc ->
    (forall v, (0 <= env v < tile_index_bound)%Z /\
               tenv (tile_iv_name v) = Some (env v) /\
               renv v = Some (ScalarBinding (Bits Index (env v)))) ->
    bound_bool_signed_no_overflow env b ->
    eval_tcond tenv pid tc = eval_bound_bool_expr params iw cfg ctx renv mem b.
Proof.
  intros params iw cfg ctx env tenv pid renv mem b;
    induction b as [p a c|p a c|x IHx y IHy|x IHx y IHy|x IHx];
    intros tc Htr Henv Hnov; cbn [bound_bool_to_tile_cond] in Htr; try discriminate.
  - destruct (index_expr_to_tix a) as [ta|] eqn:Ea;
    destruct (index_expr_to_tix c) as [tc'|] eqn:Ec;
    destruct p; try discriminate;
    injection Htr as <-;
    destruct Hnov as [Hna Hnc];
    destruct (eval_index_expr_to_tix_sound iw env tenv pid renv a ta Ea Henv) as [Hta [Hra [Hsa _]]];
    destruct (eval_index_expr_to_tix_sound iw env tenv pid renv c tc' Ec Henv) as [Htc [Hrc [Hsc _]]];
    cbn [eval_tcond eval_tcmp eval_bound_bool_expr compare_bits];
    rewrite Hta, Htc, Hra, Hrc;
    try rewrite (Hsa Hna), (Hsc Hnc);
    try rewrite (normalize_bits_eq_in_signed_range iw _ _ Hna Hnc);
    reflexivity.
  - destruct (bound_bool_to_tile_cond x) as [tx|] eqn:Ex; [|discriminate].
    destruct (bound_bool_to_tile_cond y) as [ty|] eqn:Ey; [|discriminate].
    injection Htr as <-; destruct Hnov as [Hnx Hny].
    cbn [eval_tcond eval_bound_bool_expr].
    rewrite (IHx tx eq_refl Henv Hnx), (IHy ty eq_refl Henv Hny); reflexivity.
  - destruct (bound_bool_to_tile_cond x) as [tx|] eqn:Ex; [|discriminate].
    destruct (bound_bool_to_tile_cond y) as [ty|] eqn:Ey; [|discriminate].
    injection Htr as <-; destruct Hnov as [Hnx Hny].
    cbn [eval_tcond eval_bound_bool_expr].
    rewrite (IHx tx eq_refl Henv Hnx), (IHy ty eq_refl Henv Hny); reflexivity.
Qed.

(** Compositional structural region lowerer:
    - Processes straight-line scalar prefixes via [run_straight_instrs false];
    - Dispatches leaf loops to the 4 proved primitive leaf lowerers
      (Contraction -> RowReduce -> AffineScan -> Elementwise);
    - Supports outer structural [ForInstruction] loops, [IfInstruction] guards
      (on Trainium where [ttc_allow_scoped_allocs = true]), and arbitrary
      sequential stage composition while threading fresh [tid] counters! *)
Fixpoint lower_region_to_tile (fuel : nat) (caps : tile_target_caps)
    (pol : tile_numerical_policy) (expected : region_exit)
    (senv : sym_env) (tid : nat) (r : structured_region)
    : option (list tile_stmt * lowered_region_cert * nat * list tile_hbm_shape_spec) :=
  match fuel with
  | O => None
  | S fuel' =>
      let '(pre, tail) := split_straight_region r in
      match run_straight_instrs false senv pre with
      | None => None
      | Some senv1 =>
          match tail with
          | RegionEnd k [] =>
              if exit_eqb k expected then Some ([], LrcEmpty, tid, []) else None
          | RegionDo (ForInstruction lo hi step iv [] [] [] [] body) rest =>
              let leaf_opt :=
                match lower_contraction_leaf caps pol senv1 tid lo hi step iv body with
                | Some (s1, d, tid1, sp1) => Some (s1, LrcContraction d, tid1, sp1)
                | None =>
                    match lower_row_reduce_leaf caps pol senv1 tid lo hi step iv body with
                    | Some (s1, d, tid1, sp1) => Some (s1, LrcRowReduce d, tid1, sp1)
                    | None =>
                        match lower_affine_scan_leaf caps pol senv1 tid lo hi step iv body with
                        | Some (s1, d, tid1, sp1) => Some (s1, LrcAffineScan d, tid1, sp1)
                        | None =>
                            match lower_elemwise_leaf caps pol senv1 tid lo hi step iv body with
                            | Some (s1, d, tid1, sp1) => Some (s1, LrcElemwise d, tid1, sp1)
                            | None =>
                                (* Outer structural ForInstruction loop (bounded mode) *)
                                match pol with
                                | TilePolicyExact => None
                                | TilePolicyBounded =>
                                    match check_unit_for_bounds senv1 lo hi step with
                                    | Some n_z =>
                                        if negb (n_z <? tile_index_bound) then None else
                                        let senv_b := se_bind_idx (se_keep_mem_independent senv1) iv (IdxVar iv) in
                                        match lower_region_to_tile fuel' caps pol YieldExit senv_b tid body with
                                        | Some (sb, cb, tid1, spb) =>
                                            let iv_nm := tile_iv_name iv in
                                            Some ([TsFor iv_nm (TixConst 0) (TixConst n_z) (TixConst 1) TlkSequential sb],
                                                  LrcFor iv_nm (TixConst 0) (TixConst n_z) (TixConst 1) cb,
                                                  tid1, spb)
                                        | None => None
                                        end
                                    | None => None
                                    end
                                end
                            end
                        end
                    end
                end in
              match leaf_opt with
              | None => None
              | Some (s1, c1, tid1, sp1) =>
                  match rest with
                  | RegionEnd k [] =>
                      if exit_eqb k expected then Some (s1, c1, tid1, sp1) else None
                  | _ =>
                      match lower_region_to_tile fuel' caps pol expected (se_keep_mem_independent senv1) tid1 rest with
                      | Some (s2, c2, tid2, sp2) =>
                          Some (s1 ++ s2, LrcSeq c1 c2, tid2, sp1 ++ sp2)
                      | None => None
                      end
                  end
              end
          | RegionDo (IfInstruction cond_id [] [] yes_r no_r) rest =>
              match pol with
              | TilePolicyExact => None
              | TilePolicyBounded =>
                  if negb (ttc_allow_scoped_allocs caps) then None else
                  match se_lookup_bool senv1 cond_id with
                  | None => None
                  | Some be =>
                      match bound_bool_to_tile_cond be with
                      | None => None
                      | Some tcond =>
                          let senv_br := se_keep_mem_independent senv1 in
                          match lower_region_to_tile fuel' caps pol YieldExit senv_br tid yes_r with
                          | None => None
                          | Some (sy, cy, tid1, spy) =>
                              match lower_region_to_tile fuel' caps pol YieldExit senv_br tid1 no_r with
                              | None => None
                              | Some (sn, cn, tid2, spn) =>
                                  let s1 := [TsIf tcond sy sn] in
                                  let c1 := LrcIf tcond cy cn in
                                  let sp1 := spy ++ spn in
                                  match rest with
                                  | RegionEnd k [] =>
                                      if exit_eqb k expected then Some (s1, c1, tid2, sp1) else None
                                  | _ =>
                                      match lower_region_to_tile fuel' caps pol expected senv_br tid2 rest with
                                      | Some (s2, c2, tid3, sp2) =>
                                          Some (s1 ++ s2, LrcSeq c1 c2, tid3, sp1 ++ sp2)
                                      | None => None
                                      end
                                  end
                              end
                          end
                      end
                  end
              end
          | _ => None
          end
      end
  end.

(** ** 3a. TPU Top-Level Allocation Hoisting (Fail-Closed & Generally Semantically Sound) *)

Fixpoint split_allocs_frees_stmt (st : tile_stmt) {struct st}
    : option (list tile_stmt * list tile_stmt * list tile_stmt) :=
  let fix split_list (xs : list tile_stmt) {struct xs}
      : option (list tile_stmt * list tile_stmt * list tile_stmt) :=
    match xs with
    | [] => Some ([], [], [])
    | s :: rest =>
        match split_allocs_frees_stmt s, split_list rest with
        | Some (a1, c1, f1), Some (a2, c2, f2) =>
            Some (a1 ++ a2, c1 ++ c2, f1 ++ f2)
        | _, _ => None
        end
    end in
  match st with
  | TsAllocTile tid nm p f dt zeroed =>
      Some ([TsAllocTile tid nm p f dt zeroed],
            if zeroed then [TsZeroTile tid nm] else [],
            [])
  | TsFreeTile _ => Some ([], [], [st])
  | TsAllocAccum _ _ _ _ => None
  | TsFor iv lo hi step kind body =>
      match split_list body with
      | Some (al, core, fr) => Some (al, [TsFor iv lo hi step kind core], fr)
      | None => None
      end
  | TsIf cond tb eb =>
      match split_list tb, split_list eb with
      | Some (a1, c1, f1), Some (a2, c2, f2) =>
          Some (a1 ++ a2, [TsIf cond c1 c2], f1 ++ f2)
      | _, _ => None
      end
  | _ => Some ([], [st], [])
  end.

Fixpoint split_allocs_frees_stmts (stmts : list tile_stmt)
    : option (list tile_stmt * list tile_stmt * list tile_stmt) :=
  match stmts with
  | [] => Some ([], [], [])
  | s :: rest =>
      match split_allocs_frees_stmt s, split_allocs_frees_stmts rest with
      | Some (a1, c1, f1), Some (a2, c2, f2) =>
          Some (a1 ++ a2, c1 ++ c2, f1 ++ f2)
      | _, _ => None
      end
  end.

(** Hoist all [TsAllocTile] to the top of [tp_body] and all [TsFreeTile] to the
    bottom (for TPU where [ttc_allow_scoped_allocs = false]).
    - Fails closed ([None]) whenever [TsAllocAccum] appears.
    - For every [TsAllocTile tid nm p f dt true] (including inside [TsFor]/[TsIf]),
      hoists [TsAllocTile tid nm p f dt true] to the top AND leaves [TsZeroTile tid nm]
      in-place inside the body so per-iteration / per-branch zeroing semantics are preserved! *)
Definition hoist_allocs_for_tpu (stmts : list tile_stmt) : option (list tile_stmt) :=
  match split_allocs_frees_stmts stmts with
  | Some (allocs, core, frees) => Some (allocs ++ core ++ frees)
  | None => None
  end.

Local Lemma split_allocs_frees_stmt_for_eq : forall iv lo hi step kind body,
  split_allocs_frees_stmt (TsFor iv lo hi step kind body) =
  match split_allocs_frees_stmts body with
  | Some (al, core, fr) => Some (al, [TsFor iv lo hi step kind core], fr)
  | None => None
  end.
Proof.
  intros iv lo hi step kind body.
  cbn [split_allocs_frees_stmt].
  assert (Hlist : forall xs,
    (fix split_list (ys : list tile_stmt) : option (list tile_stmt * list tile_stmt * list tile_stmt) :=
       match ys with
       | [] => Some ([], [], [])
       | s :: rest =>
           match split_allocs_frees_stmt s, split_list rest with
           | Some (a1, c1, f1), Some (a2, c2, f2) => Some (a1 ++ a2, c1 ++ c2, f1 ++ f2)
           | _, _ => None
           end
       end) xs = split_allocs_frees_stmts xs).
  { induction xs as [|s r IH]; [reflexivity|cbn; rewrite IH; reflexivity]. }
  rewrite Hlist; reflexivity.
Qed.

Local Lemma split_allocs_frees_stmt_if_eq : forall cond tb eb,
  split_allocs_frees_stmt (TsIf cond tb eb) =
  match split_allocs_frees_stmts tb, split_allocs_frees_stmts eb with
  | Some (a1, c1, f1), Some (a2, c2, f2) =>
      Some (a1 ++ a2, [TsIf cond c1 c2], f1 ++ f2)
  | _, _ => None
  end.
Proof.
  intros cond tb eb.
  cbn [split_allocs_frees_stmt].
  assert (Hlist : forall xs,
    (fix split_list (ys : list tile_stmt) : option (list tile_stmt * list tile_stmt * list tile_stmt) :=
       match ys with
       | [] => Some ([], [], [])
       | s :: rest =>
           match split_allocs_frees_stmt s, split_list rest with
           | Some (a1, c1, f1), Some (a2, c2, f2) => Some (a1 ++ a2, c1 ++ c2, f1 ++ f2)
           | _, _ => None
           end
       end) xs = split_allocs_frees_stmts xs).
  { induction xs as [|s r IH]; [reflexivity|cbn; rewrite IH; reflexivity]. }
  rewrite !Hlist; reflexivity.
Qed.

Local Fixpoint split_allocs_frees_stmt_exact_ok (st : tile_stmt) {struct st} :
  forall al core fr,
    tile_stmt_exact_okb st = true ->
    split_allocs_frees_stmt st = Some (al, core, fr) ->
    tile_stmts_policy_okb TilePolicyExact al = true /\
    tile_stmts_policy_okb TilePolicyExact core = true /\
    tile_stmts_policy_okb TilePolicyExact fr = true.
Proof.
  destruct st; intros al core fr Hok Hsp;
    try (cbn [split_allocs_frees_stmt] in Hsp;
         try discriminate;
         injection Hsp as <- <- <-; cbn [tile_stmts_policy_okb forallb];
         rewrite ?Hok; repeat split; reflexivity).
  - (* TsAllocTile *)
    cbn [split_allocs_frees_stmt] in Hsp; injection Hsp as <- <- <-.
    destruct zeroed; repeat split; reflexivity.
  - (* TsFor *)
    rewrite split_allocs_frees_stmt_for_eq in Hsp.
    cbn [tile_stmt_exact_okb] in Hok.
    assert (Hlist : forall xs a c f,
      forallb tile_stmt_exact_okb xs = true ->
      split_allocs_frees_stmts xs = Some (a, c, f) ->
      tile_stmts_policy_okb TilePolicyExact a = true /\
      tile_stmts_policy_okb TilePolicyExact c = true /\
      tile_stmts_policy_okb TilePolicyExact f = true).
    { induction xs as [|x r IHx]; intros a c f Hfb Hs; cbn [split_allocs_frees_stmts forallb] in *.
      - injection Hs as <- <- <-; repeat split; reflexivity.
      - apply Bool.andb_true_iff in Hfb as [H1 H2].
        destruct (split_allocs_frees_stmt x) as [[[a1 c1] f1]|] eqn:Ex; [|discriminate].
        destruct (split_allocs_frees_stmts r) as [[[a2 c2] f2]|] eqn:Er; [|discriminate].
        injection Hs as <- <- <-.
        destruct (split_allocs_frees_stmt_exact_ok x a1 c1 f1 H1 Ex) as [Ha1 [Hc1 Hf1]].
        destruct (IHx a2 c2 f2 H2 eq_refl) as [Ha2 [Hc2 Hf2]].
        rewrite !tile_stmts_policy_okb_app, Ha1, Ha2, Hc1, Hc2, Hf1, Hf2; repeat split; reflexivity. }
    destruct (split_allocs_frees_stmts body) as [[[al' core'] fr']|] eqn:Ef; [|discriminate].
    injection Hsp as <- <- <-.
    destruct (Hlist body al' core' fr' Hok Ef) as [Ha [Hc Hf]].
    split; [exact Ha|split; [cbn [tile_stmts_policy_okb forallb tile_stmt_exact_okb] in Hc |- *; rewrite Hc; reflexivity|exact Hf]].
  - (* TsIf *)
    rewrite split_allocs_frees_stmt_if_eq in Hsp.
    cbn [tile_stmt_exact_okb] in Hok; apply Bool.andb_true_iff in Hok as [Htb Heb].
    assert (Hlist : forall xs a c f,
      forallb tile_stmt_exact_okb xs = true ->
      split_allocs_frees_stmts xs = Some (a, c, f) ->
      tile_stmts_policy_okb TilePolicyExact a = true /\
      tile_stmts_policy_okb TilePolicyExact c = true /\
      tile_stmts_policy_okb TilePolicyExact f = true).
    { induction xs as [|x r IHx]; intros a c f Hfb Hs; cbn [split_allocs_frees_stmts forallb] in *.
      - injection Hs as <- <- <-; repeat split; reflexivity.
      - apply Bool.andb_true_iff in Hfb as [H1 H2].
        destruct (split_allocs_frees_stmt x) as [[[a1 c1] f1]|] eqn:Ex; [|discriminate].
        destruct (split_allocs_frees_stmts r) as [[[a2 c2] f2]|] eqn:Er; [|discriminate].
        injection Hs as <- <- <-.
        destruct (split_allocs_frees_stmt_exact_ok x a1 c1 f1 H1 Ex) as [Ha1 [Hc1 Hf1]].
        destruct (IHx a2 c2 f2 H2 eq_refl) as [Ha2 [Hc2 Hf2]].
        rewrite !tile_stmts_policy_okb_app, Ha1, Ha2, Hc1, Hc2, Hf1, Hf2; repeat split; reflexivity. }
    destruct (split_allocs_frees_stmts then_b) as [[[a1 c1] f1]|] eqn:Et; [|discriminate].
    destruct (split_allocs_frees_stmts else_b) as [[[a2 c2] f2]|] eqn:Ee; [|discriminate].
    injection Hsp as <- <- <-.
    destruct (Hlist then_b a1 c1 f1 Htb Et) as [Ha1 [Hc1 Hf1]].
    destruct (Hlist else_b a2 c2 f2 Heb Ee) as [Ha2 [Hc2 Hf2]].
    split; [rewrite tile_stmts_policy_okb_app, Ha1, Ha2; reflexivity|
            split; [cbn [tile_stmts_policy_okb forallb tile_stmt_exact_okb] in Hc1, Hc2 |- *; rewrite Hc1, Hc2; reflexivity|
                    rewrite tile_stmts_policy_okb_app, Hf1, Hf2; reflexivity]].
Qed.

Lemma hoist_allocs_for_tpu_policy_ok : forall pol stmts hoisted,
  hoist_allocs_for_tpu stmts = Some hoisted ->
  tile_stmts_policy_okb pol stmts = true ->
  tile_stmts_policy_okb pol hoisted = true.
Proof.
  intros [] stmts hoisted Hho Hok; [|reflexivity].
  unfold hoist_allocs_for_tpu in Hho.
  destruct (split_allocs_frees_stmts stmts) as [[[al core] fr]|] eqn:Esp; [|discriminate].
  injection Hho as <-.
  assert (Hlist : forall xs a c f,
    tile_stmts_policy_okb TilePolicyExact xs = true ->
    split_allocs_frees_stmts xs = Some (a, c, f) ->
    tile_stmts_policy_okb TilePolicyExact a = true /\
    tile_stmts_policy_okb TilePolicyExact c = true /\
    tile_stmts_policy_okb TilePolicyExact f = true).
  { induction xs as [|x r IH]; intros a c f Hx Hs; cbn [split_allocs_frees_stmts tile_stmts_policy_okb forallb] in Hx, Hs.
    - injection Hs as <- <- <-; repeat split; reflexivity.
    - apply Bool.andb_true_iff in Hx as [H1 H2].
      destruct (split_allocs_frees_stmt x) as [[[a1 c1] f1]|] eqn:Ex; [|discriminate].
      destruct (split_allocs_frees_stmts r) as [[[a2 c2] f2]|] eqn:Er; [|discriminate].
      injection Hs as <- <- <-.
      destruct (split_allocs_frees_stmt_exact_ok x a1 c1 f1 H1 Ex) as [Ha1 [Hc1 Hf1]].
      destruct (IH a2 c2 f2 H2 eq_refl) as [Ha2 [Hc2 Hf2]].
      rewrite !tile_stmts_policy_okb_app, Ha1, Ha2, Hc1, Hc2, Hf1, Hf2; repeat split; reflexivity. }
  destruct (Hlist stmts al core fr Hok Esp) as [Ha [Hc Hf]].
  rewrite !tile_stmts_policy_okb_app, Ha, Hc, Hf; reflexivity.
Qed.

Local Definition is_alloc_tile_stmtb (s : tile_stmt) : bool :=
  match s with TsAllocTile _ _ _ _ _ _ => true | _ => false end.

Local Definition is_free_tile_stmtb (s : tile_stmt) : bool :=
  match s with TsFreeTile _ => true | _ => false end.

Local Fixpoint split_allocs_frees_stmt_sem (st : tile_stmt) {struct st} :
  forall al core fr,
    split_allocs_frees_stmt st = Some (al, core, fr) ->
    forallb is_alloc_tile_stmtb al = true /\
    forallb is_free_tile_stmtb fr = true /\
    forall hw tst0 tst1,
      eval_tile_stmts hw tst0 core tst1 <-> eval_tile_stmt hw tst0 st tst1.
Proof.
  destruct st; intros al core fr Hsp;
    try solve [
      cbn [split_allocs_frees_stmt] in Hsp;
      (discriminate ||
       (injection Hsp as <- <- <-;
        split; [reflexivity|split; [reflexivity|
          intros hw tst0 tst1; split;
          [intro Hev; inversion Hev as [|? ? ? s1 ? H1 Hr]; subst; inversion Hr; subst; exact H1
          |intro H1; econstructor; [exact H1 | constructor]]]]))].
  - (* TsAllocTile *)
    cbn [split_allocs_frees_stmt] in Hsp; injection Hsp as <- <- <-.
    destruct zeroed; split; try reflexivity; split; try reflexivity; intros hw tst0 tst1; split.
    + intro Hev; inversion Hev as [|? ? ? s1 ? H1 Hr]; subst; inversion Hr; subst; inversion H1; subst; constructor.
    + intro H1; inversion H1; subst; econstructor; [constructor|constructor].
    + intro Hev; inversion Hev; subst; constructor.
    + intro H1; inversion H1; subst; constructor.
  - (* TsFreeTile *)
    cbn [split_allocs_frees_stmt] in Hsp; injection Hsp as <- <- <-.
    split; [reflexivity|split; [reflexivity|intros hw tst0 tst1; split]].
    + intro Hev; inversion Hev; subst; constructor.
    + intro H1; inversion H1; subst; constructor.
  - (* TsFor *)
    rewrite split_allocs_frees_stmt_for_eq in Hsp.
    assert (Hlist : forall xs a c f,
      split_allocs_frees_stmts xs = Some (a, c, f) ->
      forallb is_alloc_tile_stmtb a = true /\
      forallb is_free_tile_stmtb f = true /\
      forall hw tst0 tst1,
        eval_tile_stmts hw tst0 c tst1 <-> eval_tile_stmts hw tst0 xs tst1).
    { induction xs as [|x r IHx]; intros a c f Hs; cbn [split_allocs_frees_stmts] in Hs.
      - injection Hs as <- <- <-; split; [reflexivity|split; [reflexivity|intros; tauto]].
      - destruct (split_allocs_frees_stmt x) as [[[a1 c1] f1]|] eqn:Ex; [|discriminate].
        destruct (split_allocs_frees_stmts r) as [[[a2 c2] f2]|] eqn:Er; [|discriminate].
        injection Hs as <- <- <-.
        destruct (split_allocs_frees_stmt_sem x a1 c1 f1 Ex) as [Ha1 [Hf1 Hev1]].
        destruct (IHx a2 c2 f2 eq_refl) as [Ha2 [Hf2 Hev2]].
        rewrite !forallb_app, Ha1, Ha2, Hf1, Hf2; split; [reflexivity|split; [reflexivity|]].
        intros hw tst0 tst1; rewrite eval_tile_stmts_app; split.
        + intros [sm [H1 H2]]; econstructor; [apply (proj1 (Hev1 hw tst0 sm)); exact H1 | apply (proj1 (Hev2 hw sm tst1)); exact H2].
        + intro H; inversion H as [|? ? ? sm ? H1 H2]; subst.
          exists sm; split; [apply (proj2 (Hev1 hw tst0 sm)); exact H1 | apply (proj2 (Hev2 hw sm tst1)); exact H2]. }
    destruct (split_allocs_frees_stmts body) as [[[al' core'] fr']|] eqn:Ef; [|discriminate].
    injection Hsp as <- <- <-.
    destruct (Hlist body al' core' fr' Ef) as [Ha [Hf Hevb]].
    split; [exact Ha|split; [exact Hf|]].
    assert (Hiter : forall hw iv0 l s k rem st0 st1,
      eval_tile_for_iter hw iv0 l s k rem core' st0 st1 <->
      eval_tile_for_iter hw iv0 l s k rem body st0 st1).
    { intros hw iv0 l s k rem; revert k; induction rem as [|rem' IHr]; intros k st0 st1; split; intro H;
        inversion H; subst; try constructor.
      - econstructor; [apply (proj1 (Hevb hw _ _)); eassumption | apply (proj1 (IHr (S k) _ _)); eassumption].
      - econstructor; [apply (proj2 (Hevb hw _ _)); eassumption | apply (proj2 (IHr (S k) _ _)); eassumption]. }
    intros hw tst0 tst1; split.
    + intro Hev; inversion Hev as [|? ? ? s1 ? H1 Hr]; subst; inversion Hr; subst.
      inversion H1; subst; eapply EvalFor; try eassumption; apply (proj1 (Hiter hw _ _ _ _ _ _ _)); assumption.
    + intro H1; inversion H1; subst; eapply EvalStmtsCons; [eapply EvalFor; try eassumption; apply (proj2 (Hiter hw _ _ _ _ _ _ _)); eassumption | constructor].
  - (* TsIf *)
    rewrite split_allocs_frees_stmt_if_eq in Hsp.
    assert (Hlist : forall xs a c f,
      split_allocs_frees_stmts xs = Some (a, c, f) ->
      forallb is_alloc_tile_stmtb a = true /\
      forallb is_free_tile_stmtb f = true /\
      forall hw tst0 tst1,
        eval_tile_stmts hw tst0 c tst1 <-> eval_tile_stmts hw tst0 xs tst1).
    { induction xs as [|x r IHx]; intros a c f Hs; cbn [split_allocs_frees_stmts] in Hs.
      - injection Hs as <- <- <-; split; [reflexivity|split; [reflexivity|intros; tauto]].
      - destruct (split_allocs_frees_stmt x) as [[[a1 c1] f1]|] eqn:Ex; [|discriminate].
        destruct (split_allocs_frees_stmts r) as [[[a2 c2] f2]|] eqn:Er; [|discriminate].
        injection Hs as <- <- <-.
        destruct (split_allocs_frees_stmt_sem x a1 c1 f1 Ex) as [Ha1 [Hf1 Hev1]].
        destruct (IHx a2 c2 f2 eq_refl) as [Ha2 [Hf2 Hev2]].
        rewrite !forallb_app, Ha1, Ha2, Hf1, Hf2; split; [reflexivity|split; [reflexivity|]].
        intros hw tst0 tst1; rewrite eval_tile_stmts_app; split.
        + intros [sm [H1 H2]]; econstructor; [apply (proj1 (Hev1 hw tst0 sm)); exact H1 | apply (proj1 (Hev2 hw sm tst1)); exact H2].
        + intro H; inversion H as [|? ? ? sm ? H1 H2]; subst.
          exists sm; split; [apply (proj2 (Hev1 hw tst0 sm)); exact H1 | apply (proj2 (Hev2 hw sm tst1)); exact H2]. }
    destruct (split_allocs_frees_stmts then_b) as [[[a1 c1] f1]|] eqn:Et; [|discriminate].
    destruct (split_allocs_frees_stmts else_b) as [[[a2 c2] f2]|] eqn:Ee; [|discriminate].
    injection Hsp as <- <- <-.
    destruct (Hlist then_b a1 c1 f1 Et) as [Ha1 [Hf1 Hev1]].
    destruct (Hlist else_b a2 c2 f2 Ee) as [Ha2 [Hf2 Hev2]].
    rewrite !forallb_app, Ha1, Ha2, Hf1, Hf2; split; [reflexivity|split; [reflexivity|]].
    intros hw tst0 tst1; split.
    + intro Hev; inversion Hev as [|? ? ? s1 ? H1 Hr]; subst; inversion Hr; subst.
      inversion H1; subst;
        [apply EvalIfTrue; [assumption | apply (proj1 (Hev1 hw _ _)); assumption]
        |apply EvalIfFalse; [assumption | apply (proj1 (Hev2 hw _ _)); assumption]].
    + intro H1; inversion H1; subst;
        [eapply EvalStmtsCons; [apply EvalIfTrue; [assumption | apply (proj2 (Hev1 hw _ _)); eassumption] | constructor]
        |eapply EvalStmtsCons; [apply EvalIfFalse; [assumption | apply (proj2 (Hev2 hw _ _)); eassumption] | constructor]].
Qed.

Local Lemma split_allocs_frees_stmts_sem : forall stmts al core fr,
  split_allocs_frees_stmts stmts = Some (al, core, fr) ->
  forallb is_alloc_tile_stmtb al = true /\
  forallb is_free_tile_stmtb fr = true /\
  forall hw tst0 tst1,
    eval_tile_stmts hw tst0 core tst1 <-> eval_tile_stmts hw tst0 stmts tst1.
Proof.
  induction stmts as [|s rest IH]; intros al core fr Hs; cbn [split_allocs_frees_stmts] in Hs.
  - injection Hs as <- <- <-; split; [reflexivity|split; [reflexivity|intros; tauto]].
  - destruct (split_allocs_frees_stmt s) as [[[a1 c1] f1]|] eqn:Es; [|discriminate].
    destruct (split_allocs_frees_stmts rest) as [[[a2 c2] f2]|] eqn:Er; [|discriminate].
    injection Hs as <- <- <-.
    destruct (split_allocs_frees_stmt_sem s a1 c1 f1 Es) as [Ha1 [Hf1 Hev1]].
    destruct (IH a2 c2 f2 eq_refl) as [Ha2 [Hf2 Hev2]].
    rewrite !forallb_app, Ha1, Ha2, Hf1, Hf2; split; [reflexivity|split; [reflexivity|]].
    intros hw tst0 tst1; rewrite eval_tile_stmts_app; split.
    + intros [sm [H1 H2]]; econstructor; [apply (proj1 (Hev1 hw tst0 sm)); exact H1 | apply (proj1 (Hev2 hw sm tst1)); exact H2].
    + intro H; inversion H as [|? ? ? sm ? H1 H2]; subst.
      exists sm; split; [apply (proj2 (Hev1 hw tst0 sm)); exact H1 | apply (proj2 (Hev2 hw sm tst1)); exact H2].
Qed.

Local Lemma eval_allocs_total_det : forall hw al tst0,
  forallb is_alloc_tile_stmtb al = true ->
  exists tst_a,
    eval_tile_stmts hw tst0 al tst_a /\
    (forall tst_b, eval_tile_stmts hw tst0 al tst_b -> tst_b = tst_a) /\
    tes_env tst_a = tes_env tst0 /\
    tes_pid tst_a = tes_pid tst0 /\
    tes_hbm tst_a = tes_hbm tst0 /\
    tes_psum tst_a = tes_psum tst0 /\
    (forall nm, (forall tid p f dt, ~ In (TsAllocTile tid nm p f dt true) al) ->
       tes_sbuf tst_a nm = tes_sbuf tst0 nm).
Proof.
  intros hw al; induction al as [|s rest IH]; intros tst0 Hall; cbn [forallb] in Hall.
  - exists tst0; split; [constructor | split; [intros ? H; inversion H; reflexivity |
      split; [reflexivity | split; [reflexivity | split; [reflexivity | split; [reflexivity | intros; reflexivity]]]]]].
  - apply Bool.andb_true_iff in Hall as [Hs Hr].
    destruct s; cbn [is_alloc_tile_stmtb] in Hs; try discriminate.
    destruct zeroed.
    + destruct (IH (sbuf_set tst0 name tile_grid_zero) Hr)
        as [tst_a [Heva [Hdet [Henv [Hpid [Hhbm [Hpsum Hsbuf]]]]]]].
      exists tst_a; split; [|split; [|split; [|split; [|split; [|split]]]]].
      * eapply EvalStmtsCons; [constructor | exact Heva].
      * intros tst_b Hevb; inversion Hevb as [|? ? ? s1 ? H1 H2]; subst; inversion H1; subst.
        exact (Hdet tst_b H2).
      * exact Henv.
      * exact Hpid.
      * exact Hhbm.
      * exact Hpsum.
      * intros nm Hnin; rewrite Hsbuf by (intros t p f d Hin; apply (Hnin t p f d); right; exact Hin).
        cbn [tes_sbuf sbuf_set]; unfold grid_map_set.
        destruct (String.eqb_spec nm name) as [->|Hne];
          [exfalso; apply (Hnin tid p_dim f_dims dt); left; reflexivity | reflexivity].
    + destruct (IH tst0 Hr)
        as [tst_a [Heva [Hdet [Henv [Hpid [Hhbm [Hpsum Hsbuf]]]]]]].
      exists tst_a; split; [|split; [|split; [|split; [|split; [|split]]]]].
      * eapply EvalStmtsCons; [constructor | exact Heva].
      * intros tst_b Hevb; inversion Hevb as [|? ? ? s1 ? H1 H2]; subst; inversion H1; subst.
        exact (Hdet tst_b H2).
      * exact Henv.
      * exact Hpid.
      * exact Hhbm.
      * exact Hpsum.
      * intros nm Hnin; apply Hsbuf; intros t p f d Hin; apply (Hnin t p f d); right; exact Hin.
Qed.

Local Lemma eval_frees_iff_eq : forall hw fr tst0 tst1,
  forallb is_free_tile_stmtb fr = true ->
  eval_tile_stmts hw tst0 fr tst1 <-> tst1 = tst0.
Proof.
  intros hw fr; induction fr as [|s rest IH]; intros tst0 tst1 Hfr; cbn [forallb] in Hfr.
  - split; [intro H; inversion H; reflexivity | intros ->; constructor].
  - apply Bool.andb_true_iff in Hfr as [Hs Hr].
    destruct s; cbn [is_free_tile_stmtb] in Hs; try discriminate.
    split.
    + intro H; inversion H as [|? ? ? s1 ? H1 H2]; subst; inversion H1; subst.
      exact (proj1 (IH _ _ Hr) H2).
    + intros ->; eapply EvalStmtsCons; [constructor | apply (proj2 (IH tst0 tst0 Hr)); reflexivity].
Qed.

(** General bidirectional semantic equivalence for [hoist_allocs_for_tpu] across ALL policies,
    [zeroed = true], [TsFor], and [TsIf]:
    running the hoisted program from [tst0] is semantically equivalent to running the original
    [stmts] from [tst_a], where [tst_a] has identical [tes_env], [tes_pid], [tes_hbm], [tes_psum],
    and agrees on every [sbuf] tile not hoisted with [zeroed = true]! *)
Theorem hoist_allocs_for_tpu_sem : forall hw stmts hoisted tst0,
  hoist_allocs_for_tpu stmts = Some hoisted ->
  exists tst_a,
    tes_env tst_a = tes_env tst0 /\
    tes_pid tst_a = tes_pid tst0 /\
    tes_hbm tst_a = tes_hbm tst0 /\
    tes_psum tst_a = tes_psum tst0 /\
    (forall nm, (forall tid p f dt, ~ In (TsAllocTile tid nm p f dt true) hoisted) ->
       tes_sbuf tst_a nm = tes_sbuf tst0 nm) /\
    (forall tst1,
       eval_tile_stmts hw tst0 hoisted tst1 <-> eval_tile_stmts hw tst_a stmts tst1).
Proof.
  intros hw stmts hoisted tst0 Hho.
  unfold hoist_allocs_for_tpu in Hho.
  destruct (split_allocs_frees_stmts stmts) as [[[al core] fr]|] eqn:Esp; [|discriminate].
  injection Hho as <-.
  destruct (split_allocs_frees_stmts_sem stmts al core fr Esp) as [Hal [Hfr Hcore]].
  destruct (eval_allocs_total_det hw al tst0 Hal)
    as [tst_a [Hev_al [Hdet [Henv [Hpid [Hhbm [Hpsum Hsbuf]]]]]]].
  exists tst_a; split; [exact Henv | split; [exact Hpid | split; [exact Hhbm | split; [exact Hpsum | split]]]].
  - intros nm Hnin; apply Hsbuf; intros t p f d Hin; apply (Hnin t p f d); apply in_app_iff; left; exact Hin.
  - intro tst1; split.
    + intro Hev.
      apply eval_tile_stmts_app in Hev as [sm1 [H1 Hr]].
      apply eval_tile_stmts_app in Hr as [sm2 [H2 H3]].
      pose proof (Hdet sm1 H1) as ->.
      pose proof (proj1 (eval_frees_iff_eq hw fr sm2 tst1 Hfr) H3) as ->.
      exact (proj1 (Hcore hw tst_a sm2) H2).
    + intro Hev.
      apply eval_tile_stmts_app; exists tst_a; split; [exact Hev_al|].
      apply eval_tile_stmts_app; exists tst1; split;
        [exact (proj2 (Hcore hw tst_a tst1) Hev) | apply (proj2 (eval_frees_iff_eq hw fr tst1 tst1 Hfr)); reflexivity].
Qed.

(** Under [TilePolicyExact], every [TsAllocTile] emitted by [lower_region_to_tile]
    has [zeroed = false], and no [TsFor], [TsIf], or [TsAllocAccum] is emitted — so
    [hoist_allocs_for_tpu] always succeeds and is a strict 1-to-1 operational equivalence
    with identical initial state [tst0] under [tile_hw_exact_ieee]! *)
Definition tile_stmt_exact_flatb (st : tile_stmt) : bool :=
  match st with
  | TsAllocTile _ _ _ _ _ zeroed => negb zeroed
  | TsFreeTile _ => true
  | TsAllocAccum _ _ _ _ | TsFor _ _ _ _ _ _ | TsIf _ _ _ => false
  | _ => tile_stmt_exact_okb st
  end.

Definition tile_stmts_exact_flatb (stmts : list tile_stmt) : bool :=
  forallb tile_stmt_exact_flatb stmts.

Local Lemma tile_stmts_exact_flatb_app : forall s1 s2,
  tile_stmts_exact_flatb (s1 ++ s2) = tile_stmts_exact_flatb s1 && tile_stmts_exact_flatb s2.
Proof. intros s1 s2; unfold tile_stmts_exact_flatb; apply forallb_app. Qed.

Local Lemma eval_all_noops_eq : forall hw xs tst0 tst1,
  forallb (fun s => match s with
                    | TsAllocTile _ _ _ _ _ false | TsFreeTile _ | TsAllocAccum _ _ _ _ => true
                    | _ => false
                    end) xs = true ->
  eval_tile_stmts hw tst0 xs tst1 ->
  tst1 = tst0.
Proof.
  intros hw xs; induction xs as [|s rest IH]; intros tst0 tst1 Hfb Hev;
    [inversion Hev; reflexivity|].
  cbn in Hfb; apply Bool.andb_true_iff in Hfb as [Hs Hr].
  inversion Hev as [|? ? ? s1 ? H1 H2]; subst.
  destruct s; try discriminate;
    try (destruct zeroed; [discriminate|]);
    inversion H1; subst; exact (IH _ _ Hr H2).
Qed.

Local Lemma split_allocs_frees_flat_noops : forall stmts,
  tile_stmts_exact_flatb stmts = true ->
  exists al core fr,
    split_allocs_frees_stmts stmts = Some (al, core, fr) /\
    forallb (fun s => match s with TsAllocTile _ _ _ _ _ false => true | _ => false end) al = true /\
    forallb (fun s => match s with TsFreeTile _ => true | _ => false end) fr = true.
Proof.
  induction stmts as [|s rest IH]; intros Hfl; cbn [forallb split_allocs_frees_stmts] in *.
  - exists [], [], []; repeat split; reflexivity.
  - apply Bool.andb_true_iff in Hfl as [Hs Hr].
    destruct (IH Hr) as [a2 [c2 [f2 [Er [Ha2 Hf2]]]]].
    rewrite Er.
    destruct s; cbn [tile_stmt_exact_flatb split_allocs_frees_stmt] in *; try discriminate;
      try (eexists; eexists; eexists; split; [reflexivity | split; [exact Ha2 | exact Hf2]]).
    + destruct zeroed; [discriminate|].
      exists (TsAllocTile tid name p_dim f_dims dt false :: a2), c2, f2.
      cbn; rewrite Ha2, Hf2; repeat split; reflexivity.
Qed.

Lemma hoist_allocs_for_tpu_exact_equiv : forall stmts hoisted tst0 tst1,
  tile_stmts_exact_flatb stmts = true ->
  hoist_allocs_for_tpu stmts = Some hoisted ->
  eval_tile_stmts tile_hw_exact_ieee tst0 hoisted tst1 ->
  eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1.
Proof.
  intros stmts hoisted tst0 tst1 Hfl Hho Hev.
  unfold hoist_allocs_for_tpu in Hho.
  destruct (split_allocs_frees_flat_noops stmts Hfl) as [al [core [fr [Esp [Hal Hfr]]]]].
  rewrite Esp in Hho; injection Hho as <-.
  destruct (split_allocs_frees_stmts_sem stmts al core fr Esp) as [_ [_ Hcore]].
  apply eval_tile_stmts_app in Hev as [sm1 [Hev_al Hev_r]].
  apply eval_tile_stmts_app in Hev_r as [sm2 [Hev_c Hev_fr]].
  assert (Hsm1 : sm1 = tst0).
  { eapply eval_all_noops_eq; [|exact Hev_al].
    rewrite forallb_forall in Hal |- *; intros s Hin; specialize (Hal s Hin); destruct s; try discriminate; destruct zeroed; try discriminate; reflexivity. }
  assert (Hsm2 : tst1 = sm2).
  { eapply eval_all_noops_eq; [|exact Hev_fr].
    rewrite forallb_forall in Hfr |- *; intros s Hin; specialize (Hfr s Hin); destruct s; try discriminate; reflexivity. }
  subst sm1 tst1; exact (proj1 (Hcore tile_hw_exact_ieee tst0 sm2) Hev_c).
Qed.

(** ** 3b. HBM Declaration Builder and Consistency Soundness *)

Definition spec_shape_compatible (s1 s2 : tile_hbm_shape_spec) : bool :=
  if Nat.eqb (thss_buf_pos s1) (thss_buf_pos s2) then
    Nat.eqb (thss_rows s1) (thss_rows s2) && Nat.eqb (thss_cols s1) (thss_cols s2)
  else true.

Fixpoint specs_consistentb (specs : list tile_hbm_shape_spec) : bool :=
  match specs with
  | [] => true
  | s :: rest => forallb (spec_shape_compatible s) rest && specs_consistentb rest
  end.

Definition lookup_spec_for_buf (specs : list tile_hbm_shape_spec) (pos : nat)
    : option tile_hbm_shape_spec :=
  find (fun sp => Nat.eqb (thss_buf_pos sp) pos) specs.

Fixpoint build_hbm_decls_aux (bufs : list param_buf_info) (specs : list tile_hbm_shape_spec)
    : option (list tile_hbm_decl) :=
  match bufs with
  | [] => Some []
  | pbi :: rest =>
      let '(rows, cols) :=
        match lookup_spec_for_buf specs (pbi_pos pbi) with
        | Some sp => (thss_rows sp, thss_cols sp)
        | None => (Z.to_nat (pbi_extent pbi), 1%nat)
        end in
      let is_out := existsb (fun sp => Nat.eqb (thss_buf_pos sp) (pbi_pos pbi) && thss_is_output sp) specs in
      if Nat.ltb 0%nat rows && Nat.ltb 0%nat cols &&
         Nat.eqb (rows * cols)%nat (Z.to_nat (pbi_extent pbi)) then
        match floating_format_to_tile_dtype (pbi_format pbi) with
        | None => None
        | Some dt =>
            match build_hbm_decls_aux rest specs with
            | None => None
            | Some ds =>
                Some (mk_tile_hbm_decl (pbi_pos pbi) (tile_hbm_name (pbi_pos pbi))
                        [TixConst (Z.of_nat rows); TixConst (Z.of_nat cols)]
                        [rows; cols] dt is_out false :: ds)
            end
        end
      else None
  end.

Definition build_hbm_decls (bufs : list param_buf_info) (specs : list tile_hbm_shape_spec)
    : option (list tile_hbm_decl) :=
  if specs_consistentb specs &&
     forallb (fun sp =>
       match lookup_param_buf_by_pos bufs (thss_buf_pos sp) with
       | Some _ => true | None => false
       end) specs then
    build_hbm_decls_aux bufs specs
  else None.

Local Lemma specs_consistentb_pair : forall specs s1 s2,
  specs_consistentb specs = true ->
  In s1 specs -> In s2 specs ->
  thss_buf_pos s1 = thss_buf_pos s2 ->
  thss_rows s1 = thss_rows s2 /\ thss_cols s1 = thss_cols s2.
Proof.
  induction specs as [|s rest IH]; intros s1 s2 Hc H1 H2 Hp; [inversion H1|].
  cbn in Hc; apply Bool.andb_true_iff in Hc as [Hall Hrc].
  rewrite forallb_forall in Hall.
  destruct H1 as [<-|H1], H2 as [<-|H2].
  - split; reflexivity.
  - specialize (Hall s2 H2); unfold spec_shape_compatible in Hall; rewrite Hp, Nat.eqb_refl in Hall.
    apply Bool.andb_true_iff in Hall as [Hr Hc]; apply Nat.eqb_eq in Hr, Hc; auto.
  - specialize (Hall s1 H1); unfold spec_shape_compatible in Hall; rewrite <- Hp, Nat.eqb_refl in Hall.
    apply Bool.andb_true_iff in Hall as [Hr Hc]; apply Nat.eqb_eq in Hr, Hc; auto.
  - exact (IH s1 s2 Hrc H1 H2 Hp).
Qed.

Lemma build_hbm_decls_matches_specs : forall bufs specs decls,
  build_hbm_decls bufs specs = Some decls ->
  hbm_decls_match_specs decls specs.
Proof.
  intros bufs specs decls Hb sp Hsp.
  unfold build_hbm_decls in Hb.
  destruct (specs_consistentb specs && forallb _ specs) eqn:Ec; [|discriminate].
  apply Bool.andb_true_iff in Ec as [Hcon Hall].
  rewrite forallb_forall in Hall; specialize (Hall sp Hsp).
  destruct (lookup_param_buf_by_pos bufs (thss_buf_pos sp)) as [pbi|] eqn:Epbi; [|discriminate].
  destruct (lookup_param_buf_by_pos_in bufs (thss_buf_pos sp) pbi Epbi) as [Hpbi_in Hpbi_pos].
  assert (Hfind : forall bs ds,
    build_hbm_decls_aux bs specs = Some ds ->
    In pbi bs ->
    exists d, In d ds /\
      thd_buf_id d = thss_buf_pos sp /\
      thd_name d = tile_hbm_name (thss_buf_pos sp) /\
      hbm_decl_shape d = (thss_rows sp, thss_cols sp)).
  { clear -Hcon Hsp Hpbi_pos.
    induction bs as [|b rest IH]; intros ds Haux Hin; [inversion Hin|].
    cbn [build_hbm_decls_aux] in Haux.
    destruct (lookup_spec_for_buf specs (pbi_pos b)) as [sp0|] eqn:Elu.
    - destruct (0 <? thss_rows sp0)%nat; destruct (0 <? thss_cols sp0)%nat;
        destruct ((thss_rows sp0 * thss_cols sp0)%nat =? Z.to_nat (pbi_extent b))%nat;
        cbn [andb] in Haux; try discriminate.
      destruct (floating_format_to_tile_dtype (pbi_format b)) as [dt|]; [|discriminate].
      destruct (build_hbm_decls_aux rest specs) as [ds'|] eqn:Erest; [|discriminate].
      injection Haux as <-.
      destruct Hin as [<-|Hr].
      + unfold lookup_spec_for_buf in Elu; apply find_some in Elu as [Hsp0_in Hsp0_pos];
          apply Nat.eqb_eq in Hsp0_pos.
        destruct (specs_consistentb_pair specs sp0 sp Hcon Hsp0_in Hsp (eq_trans Hsp0_pos Hpbi_pos)) as [Hr_eq Hc_eq].
        eexists; split; [left; reflexivity|].
        cbn [thd_buf_id thd_name hbm_decl_shape thd_static_shape].
        rewrite Hpbi_pos, Hr_eq, Hc_eq; repeat split; reflexivity.
      + destruct (IH ds' eq_refl Hr) as [d [Hd Hrest]]; exists d; split; [right; exact Hd|exact Hrest].
    - destruct (0 <? Z.to_nat (pbi_extent b))%nat; destruct ((Z.to_nat (pbi_extent b) * 1)%nat =? Z.to_nat (pbi_extent b))%nat;
        cbn [andb] in Haux; try discriminate.
      destruct (floating_format_to_tile_dtype (pbi_format b)) as [dt|]; [|discriminate].
      destruct (build_hbm_decls_aux rest specs) as [ds'|] eqn:Erest; [|discriminate].
      injection Haux as <-.
      destruct Hin as [<-|Hr].
      + exfalso; unfold lookup_spec_for_buf in Elu.
        pose proof (find_none _ _ Elu sp Hsp) as Hnf; rewrite Hpbi_pos, Nat.eqb_refl in Hnf; discriminate.
      + destruct (IH ds' eq_refl Hr) as [d [Hd Hrest]]; exists d; split; [right; exact Hd|exact Hrest]. }
  exact (Hfind bufs decls Hb Hpbi_in).
Qed.

(** ** 3c. Top-Level Certified Lowering Entrypoints *)

Definition lower_normalized_to_tile_certified (arch : string) (pol : tile_numerical_policy)
    (fn : decoded_function) : option (tile_program * lowered_region_cert) :=
  match tile_target_caps_of_arch arch with
  | None => None
  | Some caps =>
      match decoded_function_returns fn with
      | [] =>
          let params := decoded_function_parameters fn in
          let bufs := extract_param_bufs params in
          let body := decoded_body (decoded_function_region fn) in
          let fuel := S (region_depth body) in
          match lower_region_to_tile fuel caps pol ReturnExit (empty_sym_env params) 0%nat body with
          | None => None
          | Some (stmts, cert, _, specs) =>
              match build_hbm_decls bufs specs with
              | None => None
              | Some decls =>
                  let final_body_opt :=
                    if ttc_allow_scoped_allocs caps then Some stmts
                    else hoist_allocs_for_tpu stmts in
                  match final_body_opt with
                  | None => None
                  | Some final_body =>
                      let ret_names := map thd_name (filter thd_is_output decls) in
                      let arg_bufs := map pbi_pos bufs in
                      let wr_bufs := map thd_buf_id (filter thd_is_output decls) in
                      let tp :=
                        mk_tile_program (decoded_function_symbol fn) arch decls [] ret_names
                          arg_bufs wr_bufs [] 1%Z false final_body in
                      Some (tp, cert)
                  end
              end
          end
      | _ :: _ => None
      end
  end.

Definition lower_normalized_to_tile (arch : string) (pol : tile_numerical_policy)
    (fn : decoded_function) : option tile_program :=
  option_map fst (lower_normalized_to_tile_certified arch pol fn).

(** ** 3d. Policy Soundness, Exact Flatness, and Compositional Exact Refinement *)

Theorem lower_normalized_to_tile_rejects_cuda : forall pol fn,
  lower_normalized_to_tile "sm_80"%string pol fn = None /\
  lower_normalized_to_tile "sm_90a"%string pol fn = None.
Proof. intros pol fn; split; reflexivity. Qed.

Local Lemma emit_dag_input_load_exact_flat : forall r_off len_r c_off len_c b fmt lk tid stmts tref tids tid',
  emit_dag_input_load r_off len_r c_off len_c b fmt lk tid = Some (stmts, tref, tids, tid') ->
  tile_stmts_exact_flatb stmts = true.
Proof.
  intros r_off len_r c_off len_c b fmt lk tid stmts tref tids tid' H.
  unfold emit_dag_input_load in H; destruct (floating_format_to_tile_dtype fmt); [|discriminate].
  destruct lk; repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
    injection H as <- _ _ _; reflexivity.
Qed.

Local Lemma emit_dag_input_loads_exact_flat : forall r_off len_r c_off len_c loads tid stmts env tids tid',
  emit_dag_input_loads r_off len_r c_off len_c loads tid = Some (stmts, env, tids, tid') ->
  tile_stmts_exact_flatb stmts = true.
Proof.
  intros r_off len_r c_off len_c loads; induction loads as [|[[b fmt] lk] rest IH];
    intros tid stmts env tids tid' H; cbn in H; [injection H as <- _ _ _; reflexivity|].
  destruct (emit_dag_input_load _ _ _ _ _ _ _ _) as [[[[s1 ?] ?] tid1]|] eqn:E1; [|discriminate].
  destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[s2 ?] ?] tid2]|] eqn:E2; [|discriminate].
  injection H as <- _ _ _; rewrite tile_stmts_exact_flatb_app,
    (emit_dag_input_load_exact_flat _ _ _ _ _ _ _ _ _ _ _ _ E1), (IH _ _ _ _ _ E2); reflexivity.
Qed.

Local Lemma compile_dag_expr_exact_flat : forall is_2d iv_r iv_c cols_z len_r len_c lenv e tid stmts out tids tid',
  compile_dag_expr TilePolicyExact is_2d iv_r iv_c cols_z len_r len_c lenv e tid = Some (stmts, out, tids, tid') ->
  tile_stmts_exact_flatb stmts = true.
Proof.
  intros is_2d iv_r iv_c cols_z len_r len_c lenv e;
    induction e as [fmt raw | pos fmt | sid | buf fmt idx | src dst sat x IHx |
                    op x IHx | op a IHa b IHb | a IHa b IHb c IHc | k y IHy n IHn |
                    alg x IHx | alg x IHx | alg a IHa b IHb | alg a IHa b IHb];
    intros tid stmts out tids tid' H; cbn [compile_dag_expr] in H; try discriminate.
  - destruct fmt; try discriminate.
    destruct (fp32_raw_to_exact_tile_scalar raw) as [sc|] eqn:Esc; [|discriminate].
    destruct (fp32_raw_to_exact_tile_scalar_sound raw sc Esc) as [_ [Hsc _]].
    injection H as <- _ _ _; cbn [tile_stmts_exact_flatb forallb tile_stmt_exact_flatb tile_stmt_exact_okb];
      rewrite Hsc; reflexivity.
  - destruct (classify_load_index _ _ _ _ _); [|discriminate].
    destruct (lookup_load_tile _ _ _ _); [|discriminate].
    injection H as <- _ _ _; reflexivity.
  - destruct (floating_format_eqb src Binary32 && floating_format_eqb dst Binary32 && negb sat); [|discriminate].
    destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ x tid) as [[[[sx ?] ?] ?]|] eqn:Ex; [|discriminate].
    injection H as <- _ _ _; rewrite tile_stmts_exact_flatb_app, (IHx _ _ _ _ _ Ex); reflexivity.
  - destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ x tid) as [[[[sx ?] ?] ?]|] eqn:Ex; [|discriminate].
    destruct op; try discriminate; injection H as <- _ _ _;
      rewrite tile_stmts_exact_flatb_app, (IHx _ _ _ _ _ Ex); reflexivity.
  - destruct op; try discriminate;
      destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ a tid) as [[[[sa ?] ?] tid1]|] eqn:Ea; try discriminate;
      destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ b tid1) as [[[[sb ?] ?] tid2]|] eqn:Eb; try discriminate;
      injection H as <- _ _ _;
      rewrite !tile_stmts_exact_flatb_app, (IHa _ _ _ _ _ Ea), (IHb _ _ _ _ _ Eb); reflexivity.
Qed.

Local Lemma lower_elemwise_leaf_exact_flat : forall caps senv tid lo hi step iv body stmts d tid' specs,
  lower_elemwise_leaf caps TilePolicyExact senv tid lo hi step iv body = Some (stmts, d, tid', specs) ->
  tile_stmts_exact_flatb stmts = true.
Proof.
  intros caps senv tid lo hi step iv body stmts d tid' specs H.
  unfold lower_elemwise_leaf in H; destruct (recognize_elemwise_leaf TilePolicyExact _ _ _ _ _ _) as [d0|]; [|discriminate].
  assert (Hch : forall ro lr co lc t s t', emit_elemwise_chunk TilePolicyExact d0 ro lr co lc t = Some (s, t') -> tile_stmts_exact_flatb s = true).
  { intros ro lr co lc t s t' Hc; unfold emit_elemwise_chunk in Hc.
    destruct (emit_dag_input_loads _ _ _ _ _ _) as [[[[s1 ?] ?] ?]|] eqn:E1; [|discriminate].
    destruct (compile_dag_expr TilePolicyExact _ _ _ _ _ _ _ _ _) as [[[[s2 ?] ?] ?]|] eqn:E2; [|discriminate].
    injection Hc as <- _.
    rewrite !tile_stmts_exact_flatb_app, (emit_dag_input_loads_exact_flat _ _ _ _ _ _ _ _ _ _ E1),
      (compile_dag_expr_exact_flat _ _ _ _ _ _ _ _ _ _ _ _ _ E2).
    assert (Hfr : forall xs, forallb tile_stmt_exact_flatb (map TsFreeTile xs) = true)
      by (induction xs; cbn; auto).
    cbn [app tile_stmts_exact_flatb forallb tile_stmt_exact_flatb tile_stmt_exact_okb]; rewrite Hfr; reflexivity. }
  assert (Hcol : forall ro lr cs t s t', emit_elemwise_col_chunks TilePolicyExact d0 ro lr cs t = Some (s, t') -> tile_stmts_exact_flatb s = true).
  { intros ro lr cs; induction cs as [|[co lc] r IH]; intros t s t' Hc; cbn in Hc; [injection Hc as <- _; reflexivity|].
    destruct (emit_elemwise_chunk _ _ _ _ _ _ _) as [[s1 t1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_col_chunks _ _ _ _ _ _) as [[s2 t2]|] eqn:E2; [|discriminate].
    injection Hc as <- _; rewrite tile_stmts_exact_flatb_app, (Hch _ _ _ _ _ _ _ E1), (IH _ _ _ E2); reflexivity. }
  assert (Hrow : forall rs cs t s t', emit_elemwise_row_chunks TilePolicyExact d0 rs cs t = Some (s, t') -> tile_stmts_exact_flatb s = true).
  { intros rs cs; induction rs as [|[ro lr] r IH]; intros t s t' Hr; cbn in Hr; [injection Hr as <- _; reflexivity|].
    destruct (emit_elemwise_col_chunks TilePolicyExact d0 ro lr cs t) as [[s1 t1]|] eqn:E1; [|discriminate].
    destruct (emit_elemwise_row_chunks TilePolicyExact d0 r cs t1) as [[s2 t2]|] eqn:E2; [|discriminate].
    injection Hr as <- _; rewrite tile_stmts_exact_flatb_app, (Hcol _ _ _ _ _ _ E1), (IH _ _ _ E2); reflexivity. }
  destruct (emit_elemwise_row_chunks TilePolicyExact d0 _ _ tid) as [[s0 t0]|] eqn:Er; [|discriminate].
  injection H as <- _ _ _; exact (Hrow _ _ _ _ _ Er).
Qed.

Local Lemma lower_region_to_tile_policy_ok :
  forall fuel caps pol expected senv tid r stmts cert tid' specs,
    lower_region_to_tile fuel caps pol expected senv tid r = Some (stmts, cert, tid', specs) ->
    tile_stmts_policy_okb pol stmts = true /\
    (pol = TilePolicyExact -> tile_stmts_exact_flatb stmts = true).
Proof.
  induction fuel as [|fuel IH];
    intros caps pol expected senv tid r stmts cert tid' specs H; cbn [lower_region_to_tile] in H; [discriminate|].
  destruct (split_straight_region r) as [pre tail].
  destruct (run_straight_instrs false senv pre) as [senv1|]; [|discriminate].
  destruct pol; [|split; [reflexivity|discriminate]].
  (* TilePolicyExact *)
  destruct tail as [k ids | instr rest]; [destruct ids; [destruct (exit_eqb k expected); [injection H as <- _ _ _; split; reflexivity|discriminate]|discriminate]|].
  destruct instr; try discriminate.
  - destruct results, types; discriminate.
  - destruct arguments, initial, results, types; try discriminate.
    rewrite lower_contraction_leaf_rejects_exact, lower_row_reduce_leaf_rejects_exact,
            lower_affine_scan_leaf_rejects_exact in H.
    destruct (lower_elemwise_leaf caps TilePolicyExact senv1 tid lower upper step induction body)
      as [[[[s1 d1] tid1] sp1]|] eqn:Eel; [|discriminate].
    pose proof (lower_elemwise_leaf_policy_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Eel) as Hp1.
    pose proof (lower_elemwise_leaf_exact_flat _ _ _ _ _ _ _ _ _ _ _ _ Eel) as Hf1.
    destruct rest as [kr [|? ?] | ir rr].
    + destruct (exit_eqb kr expected); [injection H as <- _ _ _; split; [exact Hp1|intros _; exact Hf1]|discriminate].
    + destruct (lower_region_to_tile fuel caps TilePolicyExact expected (se_keep_mem_independent senv1) tid1 (RegionEnd kr (_ :: _)))
        as [[[[s2 c2] tid2] sp2]|] eqn:Er; [|discriminate].
      injection H as <- _ _ _; destruct (IH _ _ _ _ _ _ _ _ _ _ Er) as [Hp2 Hf2].
      rewrite tile_stmts_policy_okb_app, tile_stmts_exact_flatb_app, Hp1, Hp2, Hf1, (Hf2 eq_refl); split; [reflexivity|intros _; reflexivity].
    + destruct (lower_region_to_tile fuel caps TilePolicyExact expected (se_keep_mem_independent senv1) tid1 (RegionDo ir rr))
        as [[[[s2 c2] tid2] sp2]|] eqn:Er; [|discriminate].
      injection H as <- _ _ _; destruct (IH _ _ _ _ _ _ _ _ _ _ Er) as [Hp2 Hf2].
      rewrite tile_stmts_policy_okb_app, tile_stmts_exact_flatb_app, Hp1, Hp2, Hf1, (Hf2 eq_refl); split; [reflexivity|intros _; reflexivity].
Qed.

Theorem lower_normalized_to_tile_policy_ok : forall arch pol fn tp,
  lower_normalized_to_tile arch pol fn = Some tp ->
  tile_program_policy_okb pol tp = true.
Proof.
  intros arch pol fn tp H.
  unfold lower_normalized_to_tile, lower_normalized_to_tile_certified in H.
  destruct (tile_target_caps_of_arch arch) as [caps|]; [|discriminate].
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile _ caps pol ReturnExit _ 0%nat _) as [[[[stmts cert] tid'] specs]|] eqn:Elr; [|discriminate].
  destruct (build_hbm_decls _ specs) as [decls|]; [|discriminate].
  destruct (if ttc_allow_scoped_allocs caps then Some stmts else hoist_allocs_for_tpu stmts)
    as [final_body|] eqn:Efb; [|discriminate].
  cbn [option_map] in H; injection H as <-.
  unfold tile_program_policy_okb; cbn [tp_body].
  destruct (lower_region_to_tile_policy_ok _ _ _ _ _ _ _ _ _ _ _ Elr) as [Hp _].
  destruct (ttc_allow_scoped_allocs caps);
    [injection Efb as <-; exact Hp | eapply hoist_allocs_for_tpu_policy_ok; [exact Efb | exact Hp]].
Qed.

(** Compositional region-level exact soundness: proves by structural induction
    over [lower_region_to_tile] that sequential composition of arbitrary exact
    elementwise stages preserves [hbm_mem_state_rel] bit-for-bit! *)
Local Lemma lower_region_to_tile_exact_sound :
  forall fuel caps expected senv tid r stmts cert tid' specs
         iw cfg ctx sfuel renv0 renv mem0 mem1 decls tst0 tst1,
    lower_region_to_tile fuel caps TilePolicyExact expected senv tid r = Some (stmts, cert, tid', specs) ->
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat ->
    se_stores senv = [] ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0) decls (se_bufs senv) ->
    hbm_decls_match_specs decls specs ->
    sym_env_matches iw cfg (execution_access_context ctx) renv0 renv mem0 mem0 senv ->
    eval_region_in_context sfuel iw cfg ctx expected [] r renv mem0 = Returned ([], mem1) ->
    eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1 ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem1 (tes_hbm tst1) decls (se_bufs senv).
Proof.
  induction fuel as [|fuel IH];
    intros caps expected senv tid r stmts cert tid' specs
      iw cfg ctx sfuel renv0 renv mem0 mem1 decls tst0 tst1
      Hlow Htp Htf Hst0 Hrel0 Hms Hm Hsrc Htile; cbn [lower_region_to_tile] in Hlow; [discriminate|].
  destruct (split_straight_region r) as [pre tail] eqn:Esp.
  destruct (run_straight_instrs false senv pre) as [senv1|] eqn:Epre; [|discriminate].
  rewrite (split_straight_region_reconstruct r pre tail Esp) in Hsrc.
  destruct (run_straight_instrs_readonly_sound pre tail sfuel iw cfg ctx expected []
              renv0 renv mem0 senv senv1 ([], mem1) Epre Hst0 Hm Hsrc)
    as [sfuel1 [renv1 [Hle1 [Hm1 [Hst1 Htail_ev]]]]].
  assert (Hbufs_eq : se_bufs senv1 = se_bufs senv)
    by (rewrite (sem_bufs_eq _ _ _ _ _ _ _ _ Hm1), (sem_bufs_eq _ _ _ _ _ _ _ _ Hm);
        clear -Epre; revert senv Epre; induction pre as [|i r0 IHp]; intros s H; cbn in H;
          [injection H as <-; reflexivity|];
        destruct (step_straight_instr false s i) as [sm|] eqn:Es; [|discriminate];
        assert (Hp : se_params sm = se_params s);
        [clear -Es; destruct i; cbn [step_straight_instr] in Es; try discriminate;
         [unfold step_scalar_instr in Es; destruct (scalar_instruction operation), (scalar_result operation) as [[| | | |]|], operands as [|? [|? [|? ?]]]; try discriminate; repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c; try discriminate | H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end; injection Es as <-; reflexivity
         |destruct indices as [|i0 [|? ?]]; try discriminate; destruct (lookup_param_buf_by_ssa (se_bufs s) view), (se_lookup_idx s i0); try discriminate; injection Es as <-; reflexivity
         |destruct indices as [|? [|? ?]]; discriminate
         |unfold step_float_instr in Es; destruct operation, operands as [|? [|? [|? [|? ?]]]]; try discriminate; repeat match goal with H : match ?x with _ => _ end = Some _ |- _ => destruct x; try discriminate end; injection Es as <-; reflexivity]
        |rewrite (IHp sm H), Hp; reflexivity]).
  rewrite <- Hbufs_eq in Hrel0 |- *.
  destruct tail as [k ids | instr rest].
  - destruct ids; [|discriminate].
    destruct (exit_eqb k expected) eqn:Ek; [|discriminate].
    injection Hlow as <- _ _ _.
    inversion Htile; subst.
    destruct sfuel1 as [|sf2]; cbn [eval_region_in_context] in Htail_ev;
      destruct (check_execution_context iw ctx) as [[]|?| |?|?]; cbn [bind_execution] in Htail_ev; try discriminate.
    rewrite Ek in Htail_ev; cbn [check_runtime_region_result check_typed_region_result lookup_bindings bind_execution runtime_arguments_check] in Htail_ev.
    injection Htail_ev as <-; exact Hrel0.
  - destruct instr; try discriminate.
    + destruct results, types; discriminate.
    + destruct arguments, initial, results, types; try discriminate.
      rewrite lower_contraction_leaf_rejects_exact, lower_row_reduce_leaf_rejects_exact,
              lower_affine_scan_leaf_rejects_exact in Hlow.
      destruct (lower_elemwise_leaf caps TilePolicyExact senv1 tid lower upper step induction body)
        as [[[[s1 d1] tid1] sp1]|] eqn:Eel; [|discriminate].
      destruct sfuel1 as [|sf2]; cbn [eval_region_in_context] in Htail_ev;
        destruct (check_execution_context iw ctx) as [[]|?| |?|?]; cbn [bind_execution] in Htail_ev; try discriminate.
      destruct (eval_instruction_in_context iw cfg ctx sf2 (eval_region_in_context sf2 iw cfg ctx)
                  (ForInstruction lower upper step induction [] [] [] [] body) renv1 mem0)
        as [[renv_mid mem_mid]| | | |] eqn:Efor_ev; cbn [bind_execution] in Htail_ev; try discriminate.
      (* Check if rest is RegionEnd k [] or a continuation *)
      destruct rest as [kr [|? ?] | ir rr].
      * destruct (exit_eqb kr expected) eqn:Ekr; [|discriminate].
        injection Hlow as <- _ _ <-.
        destruct (lower_elemwise_leaf_exact_sound caps senv1 tid lower upper step induction body
                    s1 d1 tid1 sp1 iw cfg ctx sf2 renv0 renv1 renv_mid mem0 mem_mid decls tst0 tst1
                    Eel Htp Htf Hrel0 Hms Hm1 Efor_ev Htile) as [Hrenv_eq Hrel_mid].
        destruct sf2 as [|sf3]; cbn [eval_region_in_context] in Htail_ev;
          destruct (check_execution_context iw ctx) as [[]|?| |?|?]; cbn [bind_execution] in Htail_ev; try discriminate.
        rewrite Ekr in Htail_ev; cbn [check_runtime_region_result check_typed_region_result lookup_bindings bind_execution runtime_arguments_check] in Htail_ev.
        injection Htail_ev as <-; exact Hrel_mid.
      * (* Non-empty RegionEnd impossible because eval_region_in_context returns [] *)
        destruct (lower_region_to_tile fuel caps TilePolicyExact expected (se_keep_mem_independent senv1) tid1 (RegionEnd kr (_ :: _)))
          as [[[[s2 c2] tid2] sp2]|] eqn:Er; [|discriminate].
        injection Hlow as <- _ _ <-.
        apply hbm_decls_match_specs_app in Hms as [Hms1 Hms2].
        apply eval_tile_stmts_app in Htile as [tst_mid [Ht1 Ht2]].
        destruct (lower_elemwise_leaf_exact_sound caps senv1 tid lower upper step induction body
                    s1 d1 tid1 sp1 iw cfg ctx sf2 renv0 renv1 renv_mid mem0 mem_mid decls tst0 tst_mid
                    Eel Htp Htf Hrel0 Hms1 Hm1 Efor_ev Ht1) as [Hrenv_eq Hrel_mid].
        subst renv_mid.
        pose proof (sym_env_matches_keep_mem_independent iw cfg (execution_access_context ctx)
                      renv0 renv1 mem0 mem0 mem_mid senv1 Hm1) as Hm_mid.
        exact (IH caps expected (se_keep_mem_independent senv1) tid1 (RegionEnd kr (_ :: _)) s2 c2 tid2 sp2
                 iw cfg ctx sf2 renv0 renv1 mem_mid mem1 decls tst_mid tst1
                 Er Htp Htf eq_refl Hrel_mid Hms2 Hm_mid Htail_ev Ht2).
      * (* Sequential stage composition: Leaf 1 followed by RegionDo ir rr! *)
        destruct (lower_region_to_tile fuel caps TilePolicyExact expected (se_keep_mem_independent senv1) tid1 (RegionDo ir rr))
          as [[[[s2 c2] tid2] sp2]|] eqn:Er; [|discriminate].
        injection Hlow as <- _ _ <-.
        apply hbm_decls_match_specs_app in Hms as [Hms1 Hms2].
        apply eval_tile_stmts_app in Htile as [tst_mid [Ht1 Ht2]].
        destruct (lower_elemwise_leaf_exact_sound caps senv1 tid lower upper step induction body
                    s1 d1 tid1 sp1 iw cfg ctx sf2 renv0 renv1 renv_mid mem0 mem_mid decls tst0 tst_mid
                    Eel Htp Htf Hrel0 Hms1 Hm1 Efor_ev Ht1) as [Hrenv_eq Hrel_mid].
        subst renv_mid.
        pose proof (sym_env_matches_keep_mem_independent iw cfg (execution_access_context ctx)
                      renv0 renv1 mem0 mem0 mem_mid senv1 Hm1) as Hm_mid.
        exact (IH caps expected (se_keep_mem_independent senv1) tid1 (RegionDo ir rr) s2 c2 tid2 sp2
                 iw cfg ctx sf2 renv0 renv1 mem_mid mem1 decls tst_mid tst1
                 Er Htp Htf eq_refl Hrel_mid Hms2 Hm_mid Htail_ev Ht2).
Qed.

(** ** Master Compositional Exact Refinement Theorem
    For ANY supported tile architecture ([nc_v2], [nc_v3], [tpu_v5e], [tpu_v6e]),
    if [lower_normalized_to_tile arch TilePolicyExact fn = Some tp], then
    executing [tp_body tp] under [tile_hw_exact_ieee] preserves [hbm_mem_state_rel]
    bit-for-bit against [StructuredIR.eval_region_in_context] across EVERY buffer
    and EVERY coordinate (including multi-stage fused compositions and TPU
    hoisted allocations)! *)
Theorem lower_normalized_to_tile_exact_refines :
  forall arch fn tp iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1,
    lower_normalized_to_tile arch TilePolicyExact fn = Some tp ->
    params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
      (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
    eval_region_in_context fuel iw cfg ctx ReturnExit []
      (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], mem1) ->
    eval_tile_stmts tile_hw_exact_ieee tst0 (tp_body tp) tst1 ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem1 (tes_hbm tst1)
      (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)).
Proof.
  intros arch fn tp iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1 Hlow Hpwt Hrel0 Hsrc Htile.
  unfold lower_normalized_to_tile, lower_normalized_to_tile_certified in Hlow.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile (S (region_depth (decoded_body (decoded_function_region fn))))
              caps TilePolicyExact ReturnExit (empty_sym_env (decoded_function_parameters fn))
              0%nat (decoded_body (decoded_function_region fn)))
    as [[[[stmts cert] tid'] specs]|] eqn:Elr; [|discriminate].
  destruct (build_hbm_decls (extract_param_bufs (decoded_function_parameters fn)) specs)
    as [decls|] eqn:Ebd; [|discriminate].
  destruct (if ttc_allow_scoped_allocs caps then Some stmts else hoist_allocs_for_tpu stmts)
    as [final_body|] eqn:Efb; [|discriminate].
  cbn [option_map] in Hlow; injection Hlow as <-.
  cbn [tp_hbm_decls tp_body] in Hrel0, Htile |- *.
  assert (Hcaps_pos : (0 < ttc_tile_p caps)%nat /\ (0 < ttc_tile_f caps)%nat).
  { unfold tile_target_caps_of_arch in Ecaps.
    repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
      try discriminate; injection Ecaps as <-; cbn; lia. }
  destruct Hcaps_pos as [Htp Htf].
  destruct (lower_region_to_tile_policy_ok _ _ _ _ _ _ _ _ _ _ _ Elr) as [_ Hfl].
  specialize (Hfl eq_refl).
  assert (Htile_raw : eval_tile_stmts tile_hw_exact_ieee tst0 stmts tst1).
  { destruct (ttc_allow_scoped_allocs caps);
      [injection Efb as <-; exact Htile | eapply hoist_allocs_for_tpu_exact_equiv; [exact Hfl | exact Efb | exact Htile]]. }
  pose proof (build_hbm_decls_matches_specs _ _ _ Ebd) as Hms.
  pose proof (sym_env_matches_empty iw cfg (execution_access_context ctx)
                (decoded_function_parameters fn) renv0 mem0 Hpwt) as Hm0.
  exact (lower_region_to_tile_exact_sound _ caps ReturnExit
           (empty_sym_env (decoded_function_parameters fn)) 0%nat
           (decoded_body (decoded_function_region fn)) stmts cert tid' specs
           iw cfg ctx fuel renv0 renv0 mem0 mem1 decls tst0 tst1
           Elr Htp Htf eq_refl Hrel0 Hms Hm0 Hsrc Htile_raw).
Qed.

(** ** 3e. Compositional Bounded Operational HBM Relation & Master Refinement Theorems *)

(** Big-step compositional operational HBM state relation over [lowered_region_cert]:
    genuinely relates the ACTUAL initial HBM [hbm0 = tes_hbm tst0] to the ACTUAL final
    HBM [hbm1 = tes_hbm tst1] across EVERY construct in the compositional lowering tree
    ([LrcEmpty], [LrcSeq], [LrcFor], [LrcIf], [LrcElemwise], [LrcContraction],
    [LrcRowReduce], [LrcAffineScan])! *)
Inductive cert_bounded_hbm_step (caps : tile_target_caps) (hw : tile_hw_ops)
    : lowered_region_cert -> (string -> tile_grid) -> (string -> tile_grid) -> Prop :=
| CbhsEmpty : forall hbm,
    cert_bounded_hbm_step caps hw LrcEmpty hbm hbm
| CbhsSeq : forall c1 c2 hbm0 hbm_mid hbm1,
    cert_bounded_hbm_step caps hw c1 hbm0 hbm_mid ->
    cert_bounded_hbm_step caps hw c2 hbm_mid hbm1 ->
    cert_bounded_hbm_step caps hw (LrcSeq c1 c2) hbm0 hbm1
| CbhsFor : forall iv lo hi step c_body env pid l h s hbm0 hbm1,
    eval_tix env pid lo = Some l ->
    eval_tix env pid hi = Some h ->
    eval_tix env pid step = Some s ->
    (0 < s)%Z ->
    cert_bounded_for_iter caps hw c_body (tile_for_trip_count l h s) hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcFor iv lo hi step c_body) hbm0 hbm1
| CbhsIfTrue : forall cond c_then c_else env pid hbm0 hbm1,
    eval_tcond env pid cond = Some true ->
    cert_bounded_hbm_step caps hw c_then hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcIf cond c_then c_else) hbm0 hbm1
| CbhsIfFalse : forall cond c_then c_else env pid hbm0 hbm1,
    eval_tcond env pid cond = Some false ->
    cert_bounded_hbm_step caps hw c_else hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcIf cond c_then c_else) hbm0 hbm1
| CbhsElemwise : forall d hbm0 hbm1,
    elemwise_bounded_hbm_spec hw d hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcElemwise d) hbm0 hbm1
| CbhsContraction : forall d hbm0 hbm1,
    contraction_bounded_hbm_spec caps hw d hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcContraction d) hbm0 hbm1
| CbhsRowReduce : forall d hbm0 hbm1,
    row_reduce_bounded_hbm_spec hw d hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcRowReduce d) hbm0 hbm1
| CbhsAffineScan : forall d hbm0 hbm1,
    affine_scan_bounded_hbm_spec caps hw d hbm0 hbm1 ->
    cert_bounded_hbm_step caps hw (LrcAffineScan d) hbm0 hbm1

with cert_bounded_for_iter (caps : tile_target_caps) (hw : tile_hw_ops)
    : lowered_region_cert -> nat -> (string -> tile_grid) -> (string -> tile_grid) -> Prop :=
| CbfiDone : forall c hbm,
    cert_bounded_for_iter caps hw c 0%nat hbm hbm
| CbfiStep : forall c rem hbm0 hbm_mid hbm1,
    cert_bounded_hbm_step caps hw c hbm0 hbm_mid ->
    cert_bounded_for_iter caps hw c rem hbm_mid hbm1 ->
    cert_bounded_for_iter caps hw c (S rem) hbm0 hbm1.

(** Compositional region-level bounded soundness:
    proves by structural induction over [lower_region_to_tile] that executing the ACTUAL
    emitted [stmts] under ANY hardware model [hw] from [tst0] to [tst1] satisfies
    [cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1)]! *)
Theorem lower_region_to_tile_bounded_sound :
  forall fuel caps expected senv tid r stmts cert tid' specs hw tst0 tst1,
    lower_region_to_tile fuel caps TilePolicyBounded expected senv tid r = Some (stmts, cert, tid', specs) ->
    (0 < ttc_tile_p caps)%nat -> (0 < ttc_tile_f caps)%nat -> (0 < ttc_tile_k caps)%nat ->
    eval_tile_stmts hw tst0 stmts tst1 ->
    cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1).
Proof.
  induction fuel as [|fuel IH];
    intros caps expected senv tid r stmts cert tid' specs hw tst0 tst1 H Htp Htf Htk Hev;
    cbn [lower_region_to_tile] in H; [discriminate|].
  destruct (split_straight_region r) as [pre tail].
  destruct (run_straight_instrs false senv pre) as [senv1|]; [|discriminate].
  assert (Hcont : forall s1 c1 tid1 sp1 rest,
    (forall st_a st_b, eval_tile_stmts hw st_a s1 st_b ->
       cert_bounded_hbm_step caps hw c1 (tes_hbm st_a) (tes_hbm st_b)) ->
    match rest with
    | RegionEnd k [] => if exit_eqb k expected then Some (s1, c1, tid1, sp1) else None
    | _ =>
        match lower_region_to_tile fuel caps TilePolicyBounded expected (se_keep_mem_independent senv1) tid1 rest with
        | Some (s2, c2, tid2, sp2) => Some (s1 ++ s2, LrcSeq c1 c2, tid2, sp1 ++ sp2)
        | None => None
        end
    end = Some (stmts, cert, tid', specs) ->
    cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1)).
  { intros s1 c1 tid1 sp1 rest Hc1 Hr.
    destruct rest as [k [|? ?] | ir rr].
    - destruct (exit_eqb k expected); [injection Hr as <- <- _ _; exact (Hc1 tst0 tst1 Hev)|discriminate].
    - destruct (lower_region_to_tile fuel caps TilePolicyBounded expected (se_keep_mem_independent senv1) tid1 (RegionEnd k (_ :: _)))
        as [[[[s2 c2] tid2] sp2]|] eqn:E2; [|discriminate].
      injection Hr as <- <- _ _.
      apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
      eapply CbhsSeq; [exact (Hc1 tst0 tst_m Hev1) | eapply IH; [exact E2 | exact Htp | exact Htf | exact Htk | exact Hev2]].
    - destruct (lower_region_to_tile fuel caps TilePolicyBounded expected (se_keep_mem_independent senv1) tid1 (RegionDo ir rr))
        as [[[[s2 c2] tid2] sp2]|] eqn:E2; [|discriminate].
      injection Hr as <- <- _ _.
      apply eval_tile_stmts_app in Hev as [tst_m [Hev1 Hev2]].
      eapply CbhsSeq; [exact (Hc1 tst0 tst_m Hev1) | eapply IH; [exact E2 | exact Htp | exact Htf | exact Htk | exact Hev2]]. }
  destruct tail as [k ids | instr rest].
  - destruct ids; [destruct (exit_eqb k expected); [injection H as <- <- _ _; inversion Hev; subst; constructor|discriminate]|discriminate].
  - destruct instr; try discriminate.
    + (* IfInstruction *)
      destruct results, types; try discriminate.
      destruct (ttc_allow_scoped_allocs caps); [cbn [negb] in H | cbn [negb] in H; discriminate].
      destruct (se_lookup_bool senv1 condition) as [be|]; [|discriminate].
      destruct (bound_bool_to_tile_cond be) as [tcond|]; [|discriminate].
      destruct (lower_region_to_tile fuel caps TilePolicyBounded YieldExit (se_keep_mem_independent senv1) tid yes)
        as [[[[sy cy] tid1] spy]|] eqn:Ey; [|discriminate].
      destruct (lower_region_to_tile fuel caps TilePolicyBounded YieldExit (se_keep_mem_independent senv1) tid1 no)
        as [[[[sn cn] tid2] spn]|] eqn:En; [|discriminate].
      eapply (Hcont [TsIf tcond sy sn] (LrcIf tcond cy cn) tid2 (spy ++ spn) rest); [|exact H].
      intros st_a st_b Hev_if.
      inversion Hev_if as [|? ? ? s1 ? Hif Hr]; subst; inversion Hr; subst.
      inversion Hif; subst.
      * eapply CbhsIfTrue; [eassumption | eapply IH; [exact Ey | exact Htp | exact Htf | exact Htk | eassumption]].
      * eapply CbhsIfFalse; [eassumption | eapply IH; [exact En | exact Htp | exact Htf | exact Htk | eassumption]].
    + (* ForInstruction *)
      destruct arguments, initial, results, types; try discriminate.
      destruct (lower_contraction_leaf caps TilePolicyBounded senv1 tid lower upper step induction body)
        as [[[[s1 d1] tid1] sp1]|] eqn:Ec.
      * eapply (Hcont s1 (LrcContraction d1) tid1 sp1 rest); [|exact H].
        intros st_a st_b Hev1; apply CbhsContraction.
        exact (lower_contraction_leaf_sound caps senv1 tid lower upper step induction body s1 d1 tid1 sp1 hw st_a st_b
                 Ec Htp Htf Htk Hev1).
      * destruct (lower_row_reduce_leaf caps TilePolicyBounded senv1 tid lower upper step induction body)
          as [[[[s1 d1] tid1] sp1]|] eqn:Err.
        -- eapply (Hcont s1 (LrcRowReduce d1) tid1 sp1 rest); [|exact H].
           intros st_a st_b Hev1; apply CbhsRowReduce.
           exact (lower_row_reduce_leaf_sound caps senv1 tid lower upper step induction body s1 d1 tid1 sp1 hw st_a st_b
                    Err Htp Hev1).
        -- destruct (lower_affine_scan_leaf caps TilePolicyBounded senv1 tid lower upper step induction body)
             as [[[[s1 d1] tid1] sp1]|] eqn:Eas.
           ++ eapply (Hcont s1 (LrcAffineScan d1) tid1 sp1 rest); [|exact H].
              intros st_a st_b Hev1; apply CbhsAffineScan.
              exact (lower_affine_scan_leaf_sound caps senv1 tid lower upper step induction body s1 d1 tid1 sp1 hw st_a st_b
                       Eas Htp Hev1).
           ++ destruct (lower_elemwise_leaf caps TilePolicyBounded senv1 tid lower upper step induction body)
                as [[[[s1 d1] tid1] sp1]|] eqn:Eel.
              ** eapply (Hcont s1 (LrcElemwise d1) tid1 sp1 rest); [|exact H].
                 intros st_a st_b Hev1; apply CbhsElemwise.
                 exact (lower_elemwise_leaf_bounded_sound caps senv1 tid lower upper step induction body s1 d1 tid1 sp1 hw st_a st_b
                          Eel Htp Htf Hev1).
              ** destruct (check_unit_for_bounds senv1 lower upper step) as [nz|]; [|discriminate].
                 destruct (nz <? tile_index_bound); [cbn [negb] in H | cbn [negb] in H; discriminate].
                 destruct (lower_region_to_tile fuel caps TilePolicyBounded YieldExit
                             (se_bind_idx (se_keep_mem_independent senv1) induction (IdxVar induction)) tid body)
                   as [[[[sb cb] tid1] spb]|] eqn:Eb; [|discriminate].
                 eapply (Hcont _ (LrcFor _ _ _ _ cb) tid1 spb rest); [|exact H].
                 intros st_a st_b Hev_for.
                 inversion Hev_for as [|? ? ? s1 ? Hfor Hr]; subst; inversion Hr; subst.
                 inversion Hfor; subst.
                 eapply CbhsFor; try eassumption.
                 assert (Hiter : forall iv0 l0 s0 k0 rem st_x st_y,
                   eval_tile_for_iter hw iv0 l0 s0 k0 rem sb st_x st_y ->
                   cert_bounded_for_iter caps hw cb rem (tes_hbm st_x) (tes_hbm st_y)).
                 { intros iv0 l0 s0 k0 rem; revert k0; induction rem as [|rem' IHr]; intros k0 st_x st_y Hi;
                     inversion Hi; subst; [constructor|].
                   eapply CbfiStep;
                     [exact (IH _ _ _ _ _ _ _ _ _ hw (state_env_set st_x iv0 (l0 + Z.of_nat k0 * s0)) st1 Eb Htp Htf Htk ltac:(assumption))
                     |exact (IHr (S k0) st1 st_y ltac:(assumption))]. }
                 eapply Hiter; eassumption.
Qed.

(** Top-level bounded-mode operational soundness theorem (including TPU allocation hoisting!):
    for ANY supported tile architecture, ANY hardware model [hw], and ANY execution of
    [tp_body tp] from [tst0] to [tst1], the ACTUAL HBM transition [tes_hbm tst0 -> tes_hbm tst1]
    satisfies [cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1)]! *)
Theorem lower_normalized_to_tile_bounded_sound :
  forall arch hw fn tp cert tst0 tst1,
    lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp, cert) ->
    eval_tile_stmts hw tst0 (tp_body tp) tst1 ->
    exists caps,
      tile_target_caps_of_arch arch = Some caps /\
      cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1).
Proof.
  intros arch hw fn tp cert tst0 tst1 Hlow Hev.
  unfold lower_normalized_to_tile_certified in Hlow.
  destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ecaps; [|discriminate].
  destruct (decoded_function_returns fn); [|discriminate].
  destruct (lower_region_to_tile (S (region_depth (decoded_body (decoded_function_region fn))))
              caps TilePolicyBounded ReturnExit (empty_sym_env (decoded_function_parameters fn))
              0%nat (decoded_body (decoded_function_region fn)))
    as [[[[stmts cert0] tid'] specs]|] eqn:Elr; [|discriminate].
  destruct (build_hbm_decls (extract_param_bufs (decoded_function_parameters fn)) specs)
    as [decls|] eqn:Ebd; [|discriminate].
  destruct (if ttc_allow_scoped_allocs caps then Some stmts else hoist_allocs_for_tpu stmts)
    as [final_body|] eqn:Efb; [|discriminate].
  injection Hlow as <- <-; cbn [tp_body] in Hev.
  assert (Hcaps_pos : (0 < ttc_tile_p caps)%nat /\ (0 < ttc_tile_f caps)%nat /\ (0 < ttc_tile_k caps)%nat).
  { unfold tile_target_caps_of_arch in Ecaps.
    repeat match goal with H : (if ?c then _ else _) = Some _ |- _ => destruct c end;
      try discriminate; injection Ecaps as <-; cbn; lia. }
  destruct Hcaps_pos as [Htp [Htf Htk]].
  exists caps; split; [reflexivity|].
  destruct (ttc_allow_scoped_allocs caps).
  - injection Efb as <-.
    exact (lower_region_to_tile_bounded_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Elr Htp Htf Htk Hev).
  - destruct (hoist_allocs_for_tpu_sem hw stmts final_body tst0 Efb)
      as [tst_a [_ [_ [Hhbm_a [_ [_ Hiff]]]]]].
    rewrite <- Hhbm_a.
    exact (lower_region_to_tile_bounded_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Elr Htp Htf Htk (proj1 (Hiff tst1) Hev)).
Qed.

(** Source-memory bridge for bounded-mode execution: ties [tes_hbm tst0] directly to the
    initial source [byte_memory] [mem0] via [hbm_mem_state_rel] and [tes_hbm tst1] directly
    to [cert_bounded_hbm_step] on the executed [tp_body tp]. *)
Theorem lower_normalized_to_tile_bounded_mem_bridge :
  forall arch hw fn tp cert iw cfg ctx renv0 mem0 tst0 tst1,
    lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp, cert) ->
    hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
      (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
    eval_tile_stmts hw tst0 (tp_body tp) tst1 ->
    exists caps,
      tile_target_caps_of_arch arch = Some caps /\
      Forall2 (hbm_buf_corresponds iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0))
        (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) /\
      cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1).
Proof.
  intros arch hw fn tp cert iw cfg ctx renv0 mem0 tst0 tst1 Hlow Hrel0 Hev.
  destruct (lower_normalized_to_tile_bounded_sound arch hw fn tp cert tst0 tst1 Hlow Hev)
    as [caps [Ecaps Hstep]].
  exists caps; split; [exact Ecaps | split; [exact (hmsr_corresponds _ _ _ _ _ _ _ _ Hrel0) | exact Hstep]].
Qed.

(** Unified compositional refinement relation connecting a source [decoded_function]
    to its lowered [tile_program] under policy [pol] and hardware model [hw]. *)
Definition tile_program_refines_source (arch : string) (hw : tile_hw_ops)
    (pol : tile_numerical_policy) (fn : decoded_function) (tp : tile_program) : Prop :=
  match pol with
  | TilePolicyExact =>
      hw = tile_hw_exact_ieee ->
      forall iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1,
        params_well_typed_in_renv iw (decoded_function_parameters fn) renv0 ->
        hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem0 (tes_hbm tst0)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn)) ->
        eval_region_in_context fuel iw cfg ctx ReturnExit []
          (decoded_body (decoded_function_region fn)) renv0 mem0 = Returned ([], mem1) ->
        eval_tile_stmts hw tst0 (tp_body tp) tst1 ->
        hbm_mem_state_rel iw cfg (execution_access_context ctx) renv0 mem1 (tes_hbm tst1)
          (tp_hbm_decls tp) (extract_param_bufs (decoded_function_parameters fn))
  | TilePolicyBounded =>
      exists caps cert,
        tile_target_caps_of_arch arch = Some caps /\
        lower_normalized_to_tile_certified arch TilePolicyBounded fn = Some (tp, cert) /\
        forall tst0 tst1,
          eval_tile_stmts hw tst0 (tp_body tp) tst1 ->
          cert_bounded_hbm_step caps hw cert (tes_hbm tst0) (tes_hbm tst1)
  end.

(** ** Master Compositional Lowering Refinement Theorem *)
Theorem lower_normalized_to_tile_refines :
  forall arch hw pol fn tp,
    lower_normalized_to_tile arch pol fn = Some tp ->
    tile_program_policy_okb pol tp = true /\
    (exists caps, tile_target_caps_of_arch arch = Some caps) /\
    tile_program_refines_source arch hw pol fn tp.
Proof.
  intros arch hw pol fn tp Hlow.
  split; [exact (lower_normalized_to_tile_policy_ok arch pol fn tp Hlow)|].
  split.
  - unfold lower_normalized_to_tile, lower_normalized_to_tile_certified in Hlow.
    destruct (tile_target_caps_of_arch arch) as [caps|] eqn:Ec; [exists caps; reflexivity|discriminate].
  - destruct pol; cbn [tile_program_refines_source].
    + intro Heq; subst hw; intros iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1 Hpwt Hrel0 Hsrc Htile.
      exact (lower_normalized_to_tile_exact_refines arch fn tp iw cfg ctx fuel renv0 mem0 mem1 tst0 tst1
               Hlow Hpwt Hrel0 Hsrc Htile).
    + unfold lower_normalized_to_tile in Hlow.
      destruct (lower_normalized_to_tile_certified arch TilePolicyBounded fn) as [[tp0 cert]|] eqn:Ecert;
        cbn [option_map] in Hlow; [|discriminate].
      injection Hlow as <-.
      assert (Hcaps : exists caps, tile_target_caps_of_arch arch = Some caps).
      { unfold lower_normalized_to_tile_certified in Ecert.
        destruct (tile_target_caps_of_arch arch) as [caps|]; [exists caps; reflexivity | discriminate]. }
      destruct Hcaps as [caps Ecaps].
      exists caps, cert; split; [exact Ecaps | split; [reflexivity|]].
      intros tst0 tst1 Hev.
      destruct (lower_normalized_to_tile_bounded_sound arch hw fn tp0 cert tst0 tst1 Ecert Hev)
        as [caps' [Ecaps' Hstep]].
      rewrite Ecaps in Ecaps'; injection Ecaps' as <-; exact Hstep.
Qed.

(** * Section 4: Concrete [vm_compute] Positive & Negative Controls *)

Local Definition mk_1d_buf_ty (fmt : floating_format) (ext : Z) : runtime_type :=
  FloatingMemrefType fmt
    {| constraint_element := floating_format_storage fmt;
       constraint_space := GlobalSpace;
       constraint_offset := Some 0;
       constraint_extents := [Some ext];
       constraint_strides := [Some 1];
       constraint_identity := true |}.

Local Definition mk_test_fn (name : string) (params : list (nat * runtime_type))
    (body : structured_region) : decoded_function :=
  {| decoded_function_symbol := name;
     decoded_function_role := ReferenceFunction;
     decoded_function_parameters := params;
     decoded_function_returns := [];
     decoded_function_attributions := [];
     decoded_function_properties :=
       {| property_visibility := None;
          property_known_block := None;
          property_known_grid := None |};
     decoded_function_region :=
       {| decoded_argument_ids := map fst params;
          decoded_argument_types := map snd params;
          decoded_local_environment := fun _ => None;
          decoded_body := body |} |}.

Local Definition op_idx_const (z : Z) : scalar_operation :=
  {| scalar_instruction := Constant z;
     scalar_operands := [];
     scalar_result := Index;
     scalar_properties := [] |}.

Local Definition op_idx_bin (op : binary_opcode) : scalar_operation :=
  {| scalar_instruction := Binary op;
     scalar_operands := [Index; Index];
     scalar_result := Index;
     scalar_properties := [] |}.

Local Definition lower_and_alloc_ok (arch : string) (pol : tile_numerical_policy)
    (fn : decoded_function) : bool :=
  match lower_normalized_to_tile arch pol fn with
  | None => false
  | Some tp =>
      tile_program_policy_okb pol tp &&
      match allocate_tile_program arch tp with
      | Some _ => true
      | None => false
      end
  end.

(** (a) Concrete Exact FP32 Elementwise DAG: [c[i] = a[i] * b[i] + a[i]] for [N = 256]. *)
Local Definition fn_exact_elemwise_dag : decoded_function :=
  mk_test_fn "exact_elemwise_dag"%string
    [(0%nat, mk_1d_buf_ty Binary32 256);
     (1%nat, mk_1d_buf_ty Binary32 256);
     (2%nat, mk_1d_buf_ty Binary32 256)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 256) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [14%nat; 15%nat])
       (RegionDo (FloatingInstruction 17%nat (FloatBinary Binary32 NearestEven ComputeAdd) [16%nat; 14%nat])
       (RegionDo (StoreInstruction 2%nat 17%nat [13%nat])
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

(** (b1) Concrete BF16 Contraction [C = A @ B] ([64 x 64] @ [64 x 64], logical [[m, k]] LHS). *)
Local Definition fn_bf16_matmul_mk : decoded_function :=
  mk_test_fn "bf16_matmul_mk"%string
    [(0%nat, mk_1d_buf_ty BFloat16 4096);
     (1%nat, mk_1d_buf_ty BFloat16 4096);
     (2%nat, mk_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (op_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (op_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (op_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (op_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (op_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

(** (b2) Concrete Pre-Transposed BF16 Contraction [C = A^T @ B] ([64 x 64] pre-transposed [[k, m]] LHS).
    On Trainium ([nc_v2]), [TsTranspose] MUST be completely ELIDED! *)
Local Definition fn_bf16_matmul_km_pretransposed : decoded_function :=
  mk_test_fn "bf16_matmul_km"%string
    [(0%nat, mk_1d_buf_ty BFloat16 4096);
     (1%nat, mk_1d_buf_ty BFloat16 4096);
     (2%nat, mk_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (op_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (op_idx_bin Add) [26%nat; 20%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (op_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (op_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (op_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

(** (c1) Concrete RowReduce [RmsNorm] ([64 x 64] with 1D weight [w[c]], [inv_C = 1/64], [eps = 1e-5]). *)
Local Definition fp32_inv_64 : Z := 1015021568.  (* 0x3c800000 = 1/64 *)
Local Definition fp32_1em5 : Z := 925353388.     (* 0x3727c5ac ~= 1e-5 *)

Local Definition fn_rmsnorm : decoded_function :=
  mk_test_fn "rmsnorm_64x64"%string
    [(0%nat, mk_1d_buf_ty Binary32 4096);
     (1%nat, mk_1d_buf_ty Binary32 64);
     (2%nat, mk_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (op_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 27%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 28%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 fp32_inv_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (op_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (LoadInstruction 41%nat 1%nat [37%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (FloatingInstruction 43%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [42%nat; 41%nat])
          (RegionDo (StoreInstruction 2%nat 43%nat [39%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit []))))).

(** (c2) Concrete RowReduce [OnlineSoftmax] ([64 x 64]). *)
Local Definition fn_online_softmax : decoded_function :=
  mk_test_fn "softmax_64x64"%string
    [(0%nat, mk_1d_buf_ty Binary32 4096);
     (1%nat, mk_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_neg_inf) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (op_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatCompare Binary32 FloatOrderedGreater) [27%nat; 23%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatSelect Binary32) [28%nat; 27%nat; 23%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 31%nat [32%nat] [30%nat] [33%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 34%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 35%nat (op_idx_bin Add) [34%nat; 31%nat])
          (RegionDo (LoadInstruction 36%nat 0%nat [35%nat])
          (RegionDo (FloatingInstruction 37%nat (FloatBinary Binary32 NearestEven ComputeSubtract) [36%nat; 24%nat])
          (RegionDo (FloatingInstruction 38%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [37%nat])
          (RegionDo (FloatingInstruction 39%nat (FloatBinary Binary32 NearestEven ComputeAdd) [32%nat; 38%nat])
          (RegionEnd YieldExit [39%nat]))))))))
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 40%nat [] [] [] []
          (RegionDo (ScalarInstruction 41%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 42%nat (op_idx_bin Add) [41%nat; 40%nat])
          (RegionDo (LoadInstruction 43%nat 0%nat [42%nat])
          (RegionDo (FloatingInstruction 44%nat (FloatBinary Binary32 NearestEven ComputeSubtract) [43%nat; 24%nat])
          (RegionDo (FloatingInstruction 45%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [44%nat])
          (RegionDo (FloatingInstruction 46%nat (FloatBinary Binary32 NearestEven ComputeDivide) [45%nat; 33%nat])
          (RegionDo (StoreInstruction 1%nat 46%nat [42%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

(** (d) Concrete [AffineScan] ([h_t = a_t * h_{t-1} + b_t], [R = 32, T = 16]). *)
Local Definition fn_affine_scan : decoded_function :=
  mk_test_fn "affine_scan_32x16"%string
    [(0%nat, mk_1d_buf_ty Binary32 512);
     (1%nat, mk_1d_buf_ty Binary32 512);
     (2%nat, mk_1d_buf_ty Binary32 32);
     (3%nat, mk_1d_buf_ty Binary32 512)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 32) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 16) [])
    (RegionDo (ScalarInstruction 13%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 13%nat 20%nat [] [] [] []
       (RegionDo (LoadInstruction 21%nat 2%nat [20%nat])
       (RegionDo (ForInstruction 10%nat 12%nat 13%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (op_idx_bin Mul) [20%nat; 12%nat])
          (RegionDo (ScalarInstruction 26%nat (op_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (LoadInstruction 28%nat 1%nat [26%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 23%nat])
          (RegionDo (FloatingInstruction 30%nat (FloatBinary Binary32 NearestEven ComputeAdd) [29%nat; 28%nat])
          (RegionDo (StoreInstruction 3%nat 30%nat [26%nat])
          (RegionEnd YieldExit [30%nat])))))))))
       (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])))))).

(** (e1) Compositional 2-stage Exact sequence: Stage 1 [d[i] = a[i] + b[i]], Stage 2 [e[i] = d[i] * a[i]]. *)
Local Definition fn_two_stage_exact : decoded_function :=
  mk_test_fn "two_stage_exact"%string
    [(0%nat, mk_1d_buf_ty Binary32 256);
     (1%nat, mk_1d_buf_ty Binary32 256);
     (2%nat, mk_1d_buf_ty Binary32 256);
     (3%nat, mk_1d_buf_ty Binary32 256)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 256) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeAdd) [14%nat; 15%nat])
       (RegionDo (StoreInstruction 2%nat 16%nat [13%nat])
       (RegionEnd YieldExit []))))))
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [] [] [] []
       (RegionDo (LoadInstruction 24%nat 2%nat [23%nat])
       (RegionDo (LoadInstruction 25%nat 0%nat [23%nat])
       (RegionDo (FloatingInstruction 26%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 25%nat])
       (RegionDo (StoreInstruction 3%nat 26%nat [23%nat])
       (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit [])))))).

(** (e2) Compositional 2-stage Bounded sequence: Stage 1 Elemwise [y = x + x] + Stage 2 BF16 Contraction [C = A @ B]. *)
Local Definition fn_two_stage_elemwise_contraction : decoded_function :=
  mk_test_fn "two_stage_ew_mm"%string
    [(0%nat, mk_1d_buf_ty BFloat16 4096);
     (1%nat, mk_1d_buf_ty BFloat16 4096);
     (2%nat, mk_1d_buf_ty Binary32 4096);
     (3%nat, mk_1d_buf_ty Binary32 64);
     (4%nat, mk_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 3%nat [13%nat])
       (RegionDo (FloatingInstruction 15%nat (FloatBinary Binary32 NearestEven ComputeAdd) [14%nat; 14%nat])
       (RegionDo (StoreInstruction 4%nat 15%nat [13%nat])
       (RegionEnd YieldExit [])))))
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (op_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (op_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (op_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (op_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (op_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [])))))).

(** Negative control fixtures:
    - [fn_neg_bindiv]: FP32 division [a[i] / b[i]] (must fail under [TilePolicyExact])
    - [fn_neg_narrow_cast]: FP32 -> BF16 cast (must fail under [TilePolicyExact])
    - [fn_neg_plain_sum_norm]: plain sum-normalization [acc + x] instead of sum-of-squares [acc + x * x]
      (must fail closed [None] even under [TilePolicyBounded]!) *)
Local Definition fn_neg_bindiv : decoded_function :=
  mk_test_fn "neg_bindiv"%string
    [(0%nat, mk_1d_buf_ty Binary32 64);
     (1%nat, mk_1d_buf_ty Binary32 64);
     (2%nat, mk_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeDivide) [14%nat; 15%nat])
       (RegionDo (StoreInstruction 2%nat 16%nat [13%nat])
       (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit []))))).

Local Definition fn_neg_narrow_cast : decoded_function :=
  mk_test_fn "neg_narrow_cast"%string
    [(0%nat, mk_1d_buf_ty Binary32 64);
     (1%nat, mk_1d_buf_ty BFloat16 64)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (FloatingInstruction 15%nat (FloatConvert Binary32 BFloat16 NearestEven false) [14%nat])
       (RegionDo (StoreInstruction 1%nat 15%nat [13%nat])
       (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit []))))).

Local Definition fn_neg_plain_sum_norm : decoded_function :=
  mk_test_fn "neg_plain_sum_norm"%string
    [(0%nat, mk_1d_buf_ty Binary32 4096);
     (1%nat, mk_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (op_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (* Plain sum acc + x instead of sum-of-squares acc + x * x! *)
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 27%nat])
          (RegionEnd YieldExit [29%nat]))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 fp32_inv_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (op_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (StoreInstruction 1%nat 42%nat [39%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit []))))).

(** (c1') Concrete RowReduce [RmsNorm] using [ss / 64.0] (MEDIUM-1 positive control). *)
Local Definition fp32_64 : Z := floating_compute_from_integer Binary32 NearestEven 64.

Local Definition fn_rmsnorm_div_cols : decoded_function :=
  mk_test_fn "rmsnorm_div_cols_64x64"%string
    [(0%nat, mk_1d_buf_ty Binary32 4096);
     (1%nat, mk_1d_buf_ty Binary32 64);
     (2%nat, mk_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (op_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (op_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (op_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (op_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 27%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 28%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 fp32_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeDivide) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (op_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (op_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (LoadInstruction 41%nat 1%nat [37%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (FloatingInstruction 43%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [42%nat; 41%nat])
          (RegionDo (StoreInstruction 2%nat 43%nat [39%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit []))))).

(** Positive control suite: ALL workloads lower cleanly AND pass [allocate_tile_program]
    on BOTH Trainium ([nc_v2]) and TPU ([tpu_v5e]), pre-transposed [A^T @ B]
    elides [TsTranspose] on Trainium, [fp32_is_cols 64 64.0 = true] and [ss / 64.0]
    RMSNorm lowers cleanly, and [hoist_allocs_for_tpu] preserves [TsZeroTile] in [TsFor]! *)
Theorem compositional_lowering_positive_controls :
  (* (a) Exact FP32 Elementwise DAG on nc_v2 & tpu_v5e *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyExact fn_exact_elemwise_dag = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyExact fn_exact_elemwise_dag = true /\
  (* (b1) BF16 Contraction A @ B on nc_v2 & tpu_v5e *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_bf16_matmul_mk = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_bf16_matmul_mk = true /\
  (* (b2) Pre-transposed BF16 Contraction A^T @ B on nc_v2 & tpu_v5e + transpose elision on nc_v2 *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_bf16_matmul_km_pretransposed = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_bf16_matmul_km_pretransposed = true /\
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyBounded fn_bf16_matmul_km_pretransposed with
   | Some tp => negb (tile_stmts_has_transposeb (tp_body tp))
   | None => false
   end) = true /\
  (* (c1) RowReduce RmsNorm on nc_v2 & tpu_v5e (both ss * (1/64) and ss / 64.0!) *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_rmsnorm = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_rmsnorm = true /\
  fp32_is_cols 64%nat (floating_compute_from_integer Binary32 NearestEven 64) = true /\
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_rmsnorm_div_cols = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_rmsnorm_div_cols = true /\
  (* (c2) RowReduce OnlineSoftmax on nc_v2 & tpu_v5e *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_online_softmax = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_online_softmax = true /\
  (* (d) AffineScan on nc_v2 & tpu_v5e *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_affine_scan = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_affine_scan = true /\
  (* (e1) Compositional 2-stage Exact sequence (Elemwise + Elemwise) on nc_v2 & tpu_v5e *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyExact fn_two_stage_exact = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyExact fn_two_stage_exact = true /\
  (* (e2) Compositional 2-stage Bounded sequence (Elemwise + Contraction) on nc_v2 & tpu_v5e *)
  lower_and_alloc_ok "nc_v2"%string TilePolicyBounded fn_two_stage_elemwise_contraction = true /\
  lower_and_alloc_ok "tpu_v5e"%string TilePolicyBounded fn_two_stage_elemwise_contraction = true /\
  (* (f) HIGH-2 positive control: hoisting TsAllocTile ... true inside TsFor leaves TsZeroTile *)
  hoist_allocs_for_tpu
    [TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
       [TsAllocTile 0%nat "t0"%string 64%nat [64%nat] TileF32 true; TsFreeTile 0%nat]] =
  Some [TsAllocTile 0%nat "t0"%string 64%nat [64%nat] TileF32 true;
        TsFor "i"%string (TixConst 0) (TixConst 4) (TixConst 1) TlkSequential
          [TsZeroTile 0%nat "t0"%string];
        TsFreeTile 0%nat].
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** Negative control suite: CUDA rejected; Contraction/RowReduce/AffineScan/BinDiv/narrowing-cast
    rejected under [TilePolicyExact]; unrecognized plain sum-normalization rejected even under
    [TilePolicyBounded]; out-of-range FP32 constants fail closed; [TsAllocAccum] fails closed
    in [hoist_allocs_for_tpu]; unsigned predicates and [IdxDivU] fail closed! *)
Theorem compositional_lowering_negative_controls :
  lower_normalized_to_tile "sm_80"%string TilePolicyExact fn_exact_elemwise_dag = None /\
  lower_normalized_to_tile "sm_90a"%string TilePolicyBounded fn_bf16_matmul_mk = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyExact fn_bf16_matmul_mk = None /\
  lower_normalized_to_tile "tpu_v5e"%string TilePolicyExact fn_bf16_matmul_mk = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyExact fn_rmsnorm = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyExact fn_online_softmax = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyExact fn_affine_scan = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyExact fn_neg_bindiv = None /\
  lower_normalized_to_tile "tpu_v5e"%string TilePolicyExact fn_neg_bindiv = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyExact fn_neg_narrow_cast = None /\
  lower_normalized_to_tile "nc_v2"%string TilePolicyBounded fn_neg_plain_sum_norm = None /\
  lower_normalized_to_tile "tpu_v5e"%string TilePolicyBounded fn_neg_plain_sum_norm = None /\
  (* HIGH-1: FP32 constant with e > 24 (e.g. 2^60 = 0x5d800000) or e < -126 (e.g. 2^-120 = 0x03800000) fails closed *)
  fp32_raw_to_bounded_tile_scalar 1568669696 = None /\
  fp32_raw_to_bounded_tile_scalar 58720256 = None /\
  (* HIGH-2: TsAllocAccum fails closed in hoist_allocs_for_tpu *)
  hoist_allocs_for_tpu [TsAllocAccum 0%Z "acc0"%string 64%nat 64%nat] = None /\
  (* HIGH-4: unsigned predicates and IdxDivU fail closed *)
  bound_bool_to_tile_cond (BECmpI ULt (IdxVar 0%nat) (IdxConst 10)) = None /\
  index_expr_to_tix (IdxDivU (IdxVar 0%nat) 4) = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
