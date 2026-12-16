(** Checked decoded source shape of a blockwise-scaled FP8 (E4M3FN/E5M2) contraction tile (#1549).

    for row < rows { a_base = row*K; out_base = row*8;
      for col < 8 { b_base = col*K;
        acc = for blk < NB iter_args(acc = +0) {
          k0 = blk*32; ka = a_base+k0; kb = b_base+k0; sv = s[blk];
          p = +0 + extf(a[ka])*extf(b[kb]); then 31 times: ka += 1, kb += 1,
          p = p + extf(a[ka])*extf(b[kb]);
          yield acc + p*sv };
        out[out_base+col] = acc } }

    with K = 32*NB, FP8 (E4M3FN or E5M2) operands widened exactly to FP32 and every
    multiply and add a strict FP32 instruction. Parsing only proposes the
    decomposition; each fact is a boolean check of the decoded body. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR
  FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.target Require Import Baseline Capabilities.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import BFloatDotRecipe.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition fp8_block_pass_name := "contraction.fp8_block_mma_gemm".

(** The E4M3 block tile needs the FP8 warpgroup instruction (capability_fp8_wgmma): 64 rows. *)
Definition fp8_block_target target : option Z :=
  if target_capableb capability_fp8_wgmma target then Some 64 else None.

Definition fp8_block_threads := 128.
Definition fp8_block_terms := 32%nat.
Definition fp8_block_columns := 8.

Definition fp8_formatb (f : floating_format) : bool :=
  match f with
  | Float8E4M3FN | Float8E5M2 => true
  | _ => false
  end.

Definition fp8_format_pairs : list (floating_format * floating_format) :=
  [(Float8E4M3FN, Float8E4M3FN); (Float8E5M2, Float8E5M2);
   (Float8E4M3FN, Float8E5M2); (Float8E5M2, Float8E4M3FN)].

Definition fp8_widen_op_for (f : floating_format) := FloatConvert f Binary32 NearestEven false.
Definition fp8_widen_op := fp8_widen_op_for Float8E4M3FN.
Definition fp8_fmul_op := FloatBinary Binary32 NearestEven ComputeMultiply.
Definition fp8_fadd_op := FloatBinary Binary32 NearestEven ComputeAdd.

Definition fp8_term_core_for (fa fb : floating_format) a b ai bi av bv x y product next carry :=
  [LoadInstruction av a [ai]; LoadInstruction bv b [bi];
   FloatingInstruction x (fp8_widen_op_for fa) [av]; FloatingInstruction y (fp8_widen_op_for fb) [bv];
   FloatingInstruction product fp8_fmul_op [x; y];
   FloatingInstruction next fp8_fadd_op [carry; product]].

Definition fp8_term_core := fp8_term_core_for Float8E4M3FN Float8E4M3FN.

(** The remaining terms of a block: each advances both indices by one. *)
Fixpoint fp8_terms_check_forb (fa fb : floating_format) (count : nat) a b one ai bi carry
    (body : list structured_instruction) : option (nat * list structured_instruction) :=
  match count with
  | O => Some (carry, body)
  | S count =>
    match body with
    | ScalarInstruction ai2 o1 x1 :: ScalarInstruction bi2 o2 x2 :: LoadInstruction av l1 i1 ::
      LoadInstruction bv l2 i2 :: FloatingInstruction x f1 y1 :: FloatingInstruction y f2 y2 ::
      FloatingInstruction product f3 y3 :: FloatingInstruction next f4 y4 :: rest =>
        if tc_instructions_equalb
            (map tc_erase [ScalarInstruction ai2 o1 x1; ScalarInstruction bi2 o2 x2; LoadInstruction av l1 i1;
              LoadInstruction bv l2 i2; FloatingInstruction x f1 y1; FloatingInstruction y f2 y2;
              FloatingInstruction product f3 y3; FloatingInstruction next f4 y4])
            ([ScalarInstruction ai2 (tc_index_op Add) [ai; one]; ScalarInstruction bi2 (tc_index_op Add) [bi; one]] ++
             fp8_term_core_for fa fb a b ai2 bi2 av bv x y product next carry)
        then fp8_terms_check_forb fa fb count a b one ai2 bi2 next rest else None
    | _ => None
    end
  end.

Definition fp8_terms_checkb := fp8_terms_check_forb Float8E4M3FN Float8E4M3FN.

Definition fp8_block_body_forb (fa fb : floating_format) syntax a b s a_base b_base c32 seed :=
  match wf_arguments syntax, wf_yields syntax, wf_body syntax with
  | [carry], [yielded],
    ScalarInstruction k0 o0 x0 :: ScalarInstruction ka o1 x1 :: ScalarInstruction kb o2 x2 ::
    LoadInstruction sv l3 i3 :: LoadInstruction av l4 i4 :: LoadInstruction bv l5 i5 ::
    FloatingInstruction x f6 y6 :: FloatingInstruction y f7 y7 ::
    FloatingInstruction product f8 y8 :: FloatingInstruction first f9 y9 :: rest =>
    let index := wf_induction syntax in
    tc_instructions_equalb
      (map tc_erase [ScalarInstruction k0 o0 x0; ScalarInstruction ka o1 x1; ScalarInstruction kb o2 x2;
        LoadInstruction sv l3 i3; LoadInstruction av l4 i4; LoadInstruction bv l5 i5;
        FloatingInstruction x f6 y6; FloatingInstruction y f7 y7;
        FloatingInstruction product f8 y8; FloatingInstruction first f9 y9])
      ([ScalarInstruction k0 (tc_index_op Mul) [index; c32];
        ScalarInstruction ka (tc_index_op Add) [a_base; k0];
        ScalarInstruction kb (tc_index_op Add) [b_base; k0];
        LoadInstruction sv s [index]] ++ fp8_term_core_for fa fb a b ka kb av bv x y product first seed) &&
    match fp8_terms_check_forb fa fb (fp8_block_terms - 1) a b (wf_one syntax) ka kb first rest with
    | Some (partial, [FloatingInstruction scaled f10 y10; FloatingInstruction next f11 y11]) =>
        Nat.eqb yielded next &&
        tc_instructions_equalb [FloatingInstruction scaled f10 y10; FloatingInstruction next f11 y11]
          [FloatingInstruction scaled fp8_fmul_op [partial; sv];
           FloatingInstruction next fp8_fadd_op [carry; scaled]]
    | _ => false
    end
  | _, _, _ => false
  end.

Definition fp8_block_bodyb := fp8_block_body_forb Float8E4M3FN Float8E4M3FN.

Definition fp8_block_form_forb (fa fb : floating_format) rows (blocks : nat) origin :=
  fp8_formatb fa && fp8_formatb fb &&
  match subgroup_origin_index origin, subgroup_origin_parameters origin,
        wf_describe (subgroup_origin_body origin) with
  | Index64, [(a, a_type); (b, b_type); (s, s_type); (out, out_type); (bound, ScalarType Index)], Some syntax =>
    match wf_row_prefix syntax, wf_column_prefix syntax, wf_tail syntax,
          wf_initial syntax, wf_results syntax, wf_types syntax, wf_body syntax with
    | [ScalarInstruction a_base _ [_; kdim]; ScalarInstruction out_base _ _],
      [ScalarInstruction b_base _ _], [ScalarInstruction oi _ _],
      [seed], [result], [FloatingType Binary32], ScalarInstruction _ _ [_; c32] :: _ =>
      let root := wf_root syntax in
      let n := wf_columns syntax in
      let k := Z.of_nat blocks * 32 in
      bfloat_dot_view fa Store8 (rows * k) a_type &&
      bfloat_dot_view fb Store8 (fp8_block_columns * k) b_type &&
      bfloat_dot_view Binary32 Store32 (Z.of_nat blocks) s_type &&
      bfloat_dot_view Binary32 Store32 (rows * fp8_block_columns) out_type &&
      Nat.eqb (wf_rows syntax) bound &&
      Nat.eqb (wf_view syntax) out && Nat.eqb (wf_value syntax) result &&
      Nat.eqb (wf_index syntax) oi &&
      tc_root_constantsb root &&
      tc_constant_is root (wf_zero syntax) Index 0 &&
      tc_constant_is root (wf_one syntax) Index 1 &&
      tc_constant_is root (wf_count syntax) Index (Z.of_nat blocks) &&
      tc_constant_is root n Index fp8_block_columns &&
      tc_constant_is root kdim Index k &&
      tc_constant_is root c32 Index 32 &&
      tc_root_float_zero root seed &&
      tc_instructions_equalb (map tc_erase (wf_row_prefix syntax))
        [ScalarInstruction a_base (tc_index_op Mul) [wf_row syntax; kdim];
         ScalarInstruction out_base (tc_index_op Mul) [wf_row syntax; n]] &&
      tc_instructions_equalb (map tc_erase (wf_column_prefix syntax))
        [ScalarInstruction b_base (tc_index_op Mul) [wf_column syntax; kdim]] &&
      tc_instructions_equalb (map tc_erase (wf_tail syntax))
        [ScalarInstruction oi (tc_index_op Add) [out_base; wf_column syntax]] &&
      fp8_block_body_forb fa fb syntax a b s a_base b_base c32 seed
    | _, _, _, _, _, _, _ => false end
  | _, _, _ => false end.

Definition fp8_block_formb := fp8_block_form_forb Float8E4M3FN Float8E4M3FN.

(** The format pair and number of K-blocks (one to four) of an accepted FP8 source. *)
Definition fp8_block_formats_shape rows origin : option (floating_format * floating_format * nat) :=
  find (fun p => fp8_block_form_forb (fst (fst p)) (snd (fst p)) rows (snd p) origin)
    (flat_map (fun fmts => map (fun blocks => (fmts, blocks)) [1; 2; 3; 4]%nat) fp8_format_pairs).

(** The number of K-blocks of an accepted source: one to four, over all 4 FP8 format pairs. *)
Definition fp8_block_shape rows origin : option nat :=
  option_map snd (fp8_block_formats_shape rows origin).

Lemma fp8_block_formats_shape_sound : forall rows origin fa fb blocks,
  fp8_block_formats_shape rows origin = Some (fa, fb, blocks) ->
  fp8_formatb fa = true /\ fp8_formatb fb = true /\
  fp8_block_form_forb fa fb rows blocks origin = true /\
  fp8_block_shape rows origin = Some blocks.
Proof.
  intros rows origin fa fb blocks H.
  pose proof (find_some _ _ H) as [Hin Hcheck].
  cbn [fst snd] in Hcheck.
  unfold fp8_block_shape. rewrite H. cbn [option_map snd].
  unfold fp8_block_form_forb in Hcheck.
  destruct (fp8_formatb fa) eqn:Hfa; [|discriminate].
  destruct (fp8_formatb fb) eqn:Hfb; [|discriminate].
  repeat split; try reflexivity.
  unfold fp8_block_form_forb. rewrite Hfa, Hfb. exact Hcheck.
Qed.
