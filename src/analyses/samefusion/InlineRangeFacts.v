(** * Linear range facts for consumer indices (#1638 part 2, the range proof).
    The unguarded inline (form F3) replaces each load [x = load T[e]] of a
    consumer by the producer's body at [i := e]. It is sound when the producer
    wrote [T[e]], i.e. when [e < N] for the producer's loop bound [N].
    Here [N] is a runtime value [P * v] of one pipeline scalar [v] (for
    example [rows * 131072]); the consumer's loops are bounded by [v], by
    scaled copies [s * v], or by constants.

    A fact [(l, a, b)] about an index identity states [l <= z <= a * v + b]
    for its value [z], with [0 <= l], [0 <= a] and [a * U + b < half] for the
    contract upper bound [U] of [v]. [range_sitesb] derives facts along the
    consumer's region (constants, [addi], [muli], [divui], [remui] and loop
    inductions) and checks [a <= P] and [b < 0] at every load of [T], hence
    [z < P * v]. [range_sitesb_*] lemmas give the soundness of each step. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses.execution Require Import IterationFootprints RegionComparison.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.admission Require Import LaunchAdmission IndexQuotientAdmission IndexRemainderAdmission.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Analyses.samefusion Require Import SameIndexTransport SameIndexLoop InlineForm InlineGuardForm.
Import ListNotations.
Open Scope Z_scope.

(** [(lower, slope, offset)]. *)
Definition range_fact := (Z * Z * Z)%type.
Definition range_facts := list (nat * range_fact).
Fixpoint range_lookup (facts:range_facts) (id:nat) : option range_fact :=
  match facts with
  | [] => None
  | (key, fact) :: rest => if Nat.eqb id key then Some fact else range_lookup rest id
  end.

Section Facts.
Variables (iw:index_width) (U:Z).

Definition fact_validb (fact:range_fact) : bool :=
  let '(l, a, b) := fact in (0 <=? l) && (0 <=? a) && (a * U + b <? scalar_half iw Index).

Definition fact_holds (v:Z) (fact:range_fact) (binding:runtime_binding) : Prop :=
  let '(l, a, b) := fact in exists z, binding = ScalarBinding (Bits Index z) /\ l <= z <= a * v + b.

Definition facts_hold (v:Z) (facts:range_facts) (env:runtime_environment) : Prop :=
  forall id fact, range_lookup facts id = Some fact ->
    fact_validb fact = true /\ exists binding, env id = Some binding /\ fact_holds v fact binding.

(** ** The scalar rules *)
Definition scalar_range_canonical (facts:range_facts) (operation:scalar_operation) (operands:list nat) : option range_fact :=
  match scalar_instruction operation, operands with
  | Constant c, [] =>
      if scalar_operation_eqb operation (index_constant c) then Some (c, 0, c) else None
  | Binary Add, [x; y] =>
      if scalar_operation_eqb operation (index_arithmetic_operation IndexSum) then
        match range_lookup facts x, range_lookup facts y with
        | Some (lx, ax, bx), Some (ly, ay, by_) => Some (lx + ly, ax + ay, bx + by_)
        | _, _ => None end
      else None
  | Binary Mul, [x; y] =>
      if scalar_operation_eqb operation (index_arithmetic_operation IndexProduct) then
        match range_lookup facts x, range_lookup facts y with
        | Some (lx, ax, bx), Some (ly, ay, by_) =>
            if (ay =? 0) && (0 <=? by_) then Some (lx * ly, ax * by_, bx * by_)
            else if (ax =? 0) && (0 <=? bx) then Some (lx * ly, ay * bx, by_ * bx)
            else None
        | _, _ => None end
      else None
  | Binary DivU, [x; y] =>
      if scalar_operation_eqb operation index_quotient_operation then
        match range_lookup facts x, range_lookup facts y with
        | Some (_, ax, bx), Some (ly, ay, _) =>
            if (ay =? 0) && (0 <? ly) then Some (0, (ax + ly - 1) / ly, bx / ly) else None
        | _, _ => None end
      else None
  | Binary RemU, [x; y] =>
      if scalar_operation_eqb operation index_remainder_operation then
        match range_lookup facts x, range_lookup facts y with
        | Some _, Some (ly, ay, by_) => if (ay =? 0) && (0 <? ly) then Some (0, 0, by_ - 1) else None
        | _, _ => None end
      else None
  | _, _ => None
  end.

(** Decoded [arith.addi]/[arith.muli] carry [overflowFlags] (nsw = nuw = false): erased first
    ([strip_empty_overflow_operation], same semantics). *)
Definition scalar_range (facts:range_facts) (operation:scalar_operation) (operands:list nat) : option range_fact :=
  match strip_empty_overflow_operation operation with
  | Some canonical => scalar_range_canonical facts canonical operands
  | None => None
  end.

Definition scalar_range_checked facts operation operands : option range_fact :=
  match scalar_range facts operation operands with
  | Some fact => if fact_validb fact then Some fact else None
  | None => None
  end.

Definition result_facts facts result operation operands : range_facts :=
  match scalar_range_checked facts operation operands with
  | Some fact => (result, fact) :: facts
  | None => facts
  end.

(** The induction of [scf.for lower to upper]: [lower <= i < upper]. *)
Definition loop_facts (facts:range_facts) (lower upper induction:nat) : range_facts :=
  match range_lookup facts lower, range_lookup facts upper with
  | Some (ll, _, _), Some (_, au, bu) =>
      if fact_validb (ll, au, bu - 1) then (induction, (ll, au, bu - 1)) :: facts else facts
  | _, _ => facts
  end.

Definition site_okb (P:Z) (facts:range_facts) (e:nat) : bool :=
  match range_lookup facts e with
  | Some (_, a, b) => (a <=? P) && (b <? 0)
  | None => false
  end.

Fixpoint range_sitesb (P:Z) (TB:nat) (facts:range_facts) (body:structured_region) {struct body} : bool :=
  match body with
  | RegionEnd _ _ => true
  | RegionDo instruction following =>
      match instruction with
      | ScalarInstruction result operation operands =>
          range_sitesb P TB (result_facts facts result operation operands) following
      | FloatingInstruction _ _ _ | StoreInstruction _ _ _ => range_sitesb P TB facts following
      | LoadInstruction _ view indices =>
          (if Nat.eqb view TB then match indices with [e] => site_okb P facts e | _ => false end else true) &&
          range_sitesb P TB facts following
      | IfInstruction _ _ _ yes no =>
          range_sitesb P TB facts yes && range_sitesb P TB facts no && range_sitesb P TB facts following
      | ForInstruction lower upper _ induction _ _ _ _ nested =>
          range_sitesb P TB (loop_facts facts lower upper induction) nested && range_sitesb P TB facts following
      | _ => false
      end
  end.

(** ** Soundness *)
Variable v : Z.
Hypothesis RangeV : 0 <= v <= U.

Lemma fact_value_small : forall l a b z,
  fact_validb (l, a, b) = true -> l <= z <= a * v + b -> 0 <= z < scalar_half iw Index.
Proof.
  intros l a b z Valid Range; cbn [fact_validb] in Valid.
  repeat rewrite Bool.andb_true_iff in Valid; destruct Valid as [[L A] B].
  apply Z.leb_le in L, A; apply Z.ltb_lt in B; nia.
Qed.

Lemma facts_hold_preserved : forall facts env env',
  facts_hold v facts env -> existing_bindings_preserved env env' -> facts_hold v facts env'.
Proof.
  intros facts env env' Hold Pres id fact Look; destruct (Hold id fact Look) as [Valid [b [E H]]].
  split; [exact Valid|exists b; split; [exact (Pres _ _ E)|exact H]].
Qed.

Lemma facts_hold_bind : forall facts env env' id binding fact,
  facts_hold v facts env -> bind_fresh env id binding = Returned env' ->
  fact_validb fact = true -> fact_holds v fact binding -> facts_hold v ((id, fact) :: facts) env'.
Proof.
  intros facts env env' id binding fact Hold Bind Valid Holds key found Look; cbn [range_lookup] in Look.
  destruct (bind_fresh_shape _ _ _ _ Bind) as [_ [Here Other]].
  destruct (Nat.eqb key id) eqn:K.
  - apply Nat.eqb_eq in K; subst key; injection Look as <-.
    split; [exact Valid|exists binding; split; [exact Here|exact Holds]].
  - apply Nat.eqb_neq in K; destruct (Hold key found Look) as [V [b [E H]]].
    split; [exact V|exists b; split; [rewrite Other by exact K; exact E|exact H]].
Qed.

Lemma facts_lookup_value : forall facts env id l a b,
  facts_hold v facts env -> range_lookup facts id = Some (l, a, b) ->
  exists z, env id = Some (ScalarBinding (Bits Index z)) /\ l <= z <= a * v + b /\ 0 <= z < scalar_half iw Index /\
    fact_validb (l, a, b) = true.
Proof.
  intros facts env id l a b Hold Look; destruct (Hold _ _ Look) as [Valid [binding [E [z [-> R]]]]].
  exists z; split; [exact E|split; [exact R|split; [exact (fact_value_small l a b z Valid R)|exact Valid]]].
Qed.

Lemma lookup_scalars_two : forall env x y zx zy args,
  env x = Some (ScalarBinding (Bits Index zx)) -> env y = Some (ScalarBinding (Bits Index zy)) ->
  lookup_scalars env [x; y] = Returned args -> args = [Bits Index zx; Bits Index zy].
Proof.
  intros env x y zx zy args Ex Ey L; cbn [lookup_scalars] in L; rewrite Ex, Ey in L; cbn in L.
  injection L as <-; reflexivity.
Qed.

Lemma well_formed_small : forall z, 0 <= z < scalar_half iw Index -> value_well_formed iw (Bits Index z).
Proof. intros z R; cbn [value_well_formed]; pose proof (index_half_modulus iw); lia. Qed.

Lemma scalar_range_sound : forall facts env operation operands args value fact,
  facts_hold v facts env ->
  scalar_range_checked facts operation operands = Some fact ->
  lookup_scalars env operands = Returned args ->
  eval_scalar iw operation args = Returned value ->
  fact_validb fact = true /\ fact_holds v fact (ScalarBinding value).
Proof.
  intros facts env operation operands args value fact Hold Check Args Eval.
  unfold scalar_range_checked, scalar_range in Check.
  destruct (strip_empty_overflow_operation operation) as [canonical|] eqn:Strip; [|discriminate].
  rewrite (strip_empty_overflow_operation_execution _ _ _ _ Strip) in Eval.
  clear Strip operation; rename canonical into operation.
  destruct (scalar_range_canonical facts operation operands) as [found|] eqn:Rule; [|discriminate].
  destruct (fact_validb found) eqn:Valid; [|discriminate]; injection Check as <-.
  split; [exact Valid|].
  destruct found as [[l a] b].
  pose proof Valid as Valid'; cbn [fact_validb] in Valid'.
  repeat rewrite Bool.andb_true_iff in Valid'; destruct Valid' as [[VL VA] VB].
  apply Z.leb_le in VL, VA; apply Z.ltb_lt in VB.
  unfold scalar_range_canonical in Rule.
  destruct (scalar_instruction operation) as [c|code| | | |] eqn:Instr; try discriminate.
  - (* constant *)
    destruct operands as [|? ?]; [|discriminate].
    destruct (scalar_operation_eqb operation (index_constant c)) eqn:Eq; [|discriminate].
    apply scalar_operation_eqb_spec in Eq; subst operation.
    injection Rule as <- <- <-.
    cbn [lookup_scalars] in Args; injection Args as <-.
    apply index_constant_value in Eval; subst value.
    rewrite make_bits_half by lia.
    exists c; split; [reflexivity|lia].
  - destruct code; try discriminate;
      (destruct operands as [|x [|y [|? ?]]]; try discriminate).
    + (* add *)
      destruct (scalar_operation_eqb operation (index_arithmetic_operation IndexSum)) eqn:Eq; [|discriminate].
      apply scalar_operation_eqb_spec in Eq; subst operation.
      destruct (range_lookup facts x) as [[[lx ax] bx]|] eqn:Fx; [|discriminate].
      destruct (range_lookup facts y) as [[[ly ay] by_]|] eqn:Fy; [|discriminate].
      injection Rule as <- <- <-.
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fx) as [zx [Ex [Rx [Sx Vx]]]].
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fy) as [zy [Ey [Ry [Sy Vy]]]].
      rewrite (lookup_scalars_two _ _ _ _ _ _ Ex Ey Args) in Eval.
      rewrite (index_arithmetic_eval _ _ _ _ (well_formed_small _ Sx) (well_formed_small _ Sy)) in Eval.
      injection Eval as <-; cbn [index_arithmetic_value].
      cbn [fact_validb] in Vx, Vy; repeat rewrite Bool.andb_true_iff in Vx, Vy.
      destruct Vx as [[Lx Ax] _]; destruct Vy as [[Ly Ay] _]; apply Z.leb_le in Lx, Ax, Ly, Ay.
      rewrite make_bits_half by nia.
      exists (zx + zy); split; [reflexivity|nia].
    + (* mul *)
      destruct (scalar_operation_eqb operation (index_arithmetic_operation IndexProduct)) eqn:Eq; [|discriminate].
      apply scalar_operation_eqb_spec in Eq; subst operation.
      destruct (range_lookup facts x) as [[[lx ax] bx]|] eqn:Fx; [|discriminate].
      destruct (range_lookup facts y) as [[[ly ay] by_]|] eqn:Fy; [|discriminate].
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fx) as [zx [Ex [Rx [Sx Vx]]]].
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fy) as [zy [Ey [Ry [Sy Vy]]]].
      rewrite (lookup_scalars_two _ _ _ _ _ _ Ex Ey Args) in Eval.
      rewrite (index_arithmetic_eval _ _ _ _ (well_formed_small _ Sx) (well_formed_small _ Sy)) in Eval.
      injection Eval as <-; cbn [index_arithmetic_value].
      cbn [fact_validb] in Vx, Vy; repeat rewrite Bool.andb_true_iff in Vx, Vy.
      destruct Vx as [[Lx Ax] _]; destruct Vy as [[Ly Ay] _]; apply Z.leb_le in Lx, Ax, Ly, Ay.
      destruct ((ay =? 0) && (0 <=? by_)) eqn:C1.
      * apply Bool.andb_true_iff in C1 as [C1 C2]; apply Z.eqb_eq in C1; apply Z.leb_le in C2; subst ay.
        injection Rule as <- <- <-.
        assert (Up : zx * zy <= ax * by_ * v + bx * by_).
        { apply Z.le_trans with (zx * by_); [apply Z.mul_le_mono_nonneg_l; lia|].
          replace (ax * by_ * v + bx * by_) with ((ax * v + bx) * by_) by ring.
          apply Z.mul_le_mono_nonneg_r; lia. }
        assert (Lo : lx * ly <= zx * zy) by (apply Z.mul_le_mono_nonneg; lia).
        rewrite make_bits_half by nia.
        exists (zx * zy); split; [reflexivity|lia].
      * destruct ((ax =? 0) && (0 <=? bx)) eqn:C3; [|discriminate].
        apply Bool.andb_true_iff in C3 as [C3 C4]; apply Z.eqb_eq in C3; apply Z.leb_le in C4; subst ax.
        injection Rule as <- <- <-.
        assert (Up : zx * zy <= ay * bx * v + by_ * bx).
        { apply Z.le_trans with (bx * zy); [apply Z.mul_le_mono_nonneg_r; lia|].
          replace (ay * bx * v + by_ * bx) with (bx * (ay * v + by_)) by ring.
          apply Z.mul_le_mono_nonneg_l; lia. }
        assert (Lo : lx * ly <= zx * zy) by (apply Z.mul_le_mono_nonneg; lia).
        rewrite make_bits_half by nia.
        exists (zx * zy); split; [reflexivity|lia].
    + (* divu *)
      destruct (scalar_operation_eqb operation index_quotient_operation) eqn:Eq; [|discriminate].
      apply scalar_operation_eqb_spec in Eq; subst operation.
      destruct (range_lookup facts x) as [[[lx ax] bx]|] eqn:Fx; [|discriminate].
      destruct (range_lookup facts y) as [[[ly ay] by_]|] eqn:Fy; [|discriminate].
      destruct ((ay =? 0) && (0 <? ly)) eqn:C; [|discriminate].
      apply Bool.andb_true_iff in C as [C1 C2]; apply Z.eqb_eq in C1; apply Z.ltb_lt in C2; subst ay.
      injection Rule as <- <- <-.
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fx) as [zx [Ex [Rx [Sx Vx]]]].
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fy) as [zy [Ey [Ry [Sy Vy]]]].
      rewrite (lookup_scalars_two _ _ _ _ _ _ Ex Ey Args) in Eval.
      rewrite (index_quotient_eval _ _ _ (well_formed_small _ Sx) (well_formed_small _ Sy) ltac:(lia)) in Eval.
      injection Eval as <-.
      cbn [fact_validb] in Vx; repeat rewrite Bool.andb_true_iff in Vx.
      destruct Vx as [[Lx Ax] _]; apply Z.leb_le in Lx, Ax.
      set (q := (ax + ly - 1) / ly).
      assert (Q : ax <= q * ly).
      { pose proof (Z.div_mod (ax + ly - 1) ly ltac:(lia)) as D.
        pose proof (Z.mod_pos_bound (ax + ly - 1) ly ltac:(lia)) as M.
        unfold q; nia. }
      assert (D1 : zx / zy <= zx / ly) by (apply Z.div_le_compat_l; lia).
      assert (D2 : zx / ly <= (q * v * ly + bx) / ly) by (apply Z.div_le_mono; nia).
      rewrite Z.div_add_l in D2 by lia.
      assert (D0 : 0 <= zx / zy) by (apply Z.div_pos; lia).
      rewrite make_bits_half by nia.
      exists (zx / zy); split; [reflexivity|lia].
    + (* remu *)
      destruct (scalar_operation_eqb operation index_remainder_operation) eqn:Eq; [|discriminate].
      apply scalar_operation_eqb_spec in Eq; subst operation.
      destruct (range_lookup facts x) as [[[lx ax] bx]|] eqn:Fx; [|discriminate].
      destruct (range_lookup facts y) as [[[ly ay] by_]|] eqn:Fy; [|discriminate].
      destruct ((ay =? 0) && (0 <? ly)) eqn:C; [|discriminate].
      apply Bool.andb_true_iff in C as [C1 C2]; apply Z.eqb_eq in C1; apply Z.ltb_lt in C2; subst ay.
      injection Rule as <- <- <-.
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fx) as [zx [Ex [Rx [Sx Vx]]]].
      destruct (facts_lookup_value _ _ _ _ _ _ Hold Fy) as [zy [Ey [Ry [Sy Vy]]]].
      rewrite (lookup_scalars_two _ _ _ _ _ _ Ex Ey Args) in Eval.
      rewrite (index_remainder_eval _ _ _ (well_formed_small _ Sx) (well_formed_small _ Sy) ltac:(lia)) in Eval.
      injection Eval as <-.
      pose proof (Z.mod_pos_bound zx zy ltac:(lia)) as M.
      rewrite make_bits_half by nia.
      exists (zx mod zy); split; [reflexivity|lia].
Qed.

Lemma result_facts_sound : forall facts env env' result operation operands args value,
  facts_hold v facts env ->
  lookup_scalars env operands = Returned args ->
  eval_scalar iw operation args = Returned value ->
  bind_fresh env result (ScalarBinding value) = Returned env' ->
  facts_hold v (result_facts facts result operation operands) env'.
Proof.
  intros facts env env' result operation operands args value Hold Args Eval Bind.
  unfold result_facts.
  destruct (scalar_range_checked facts operation operands) as [fact|] eqn:Check.
  - destruct (scalar_range_sound _ _ _ _ _ _ _ Hold Check Args Eval) as [Valid Holds].
    exact (facts_hold_bind _ _ _ _ _ _ Hold Bind Valid Holds).
  - exact (facts_hold_preserved _ _ _ Hold (bind_fresh_preserves_existing _ _ _ _ Bind)).
Qed.

Lemma bind_values_head : forall env id ids value values local,
  bind_runtime_values env (id :: ids) (value :: values) = Returned local ->
  exists mid, bind_fresh env id value = Returned mid /\ bind_runtime_values mid ids values = Returned local.
Proof.
  intros env id ids value values local B; cbn [bind_runtime_values] in B.
  destruct (bind_fresh env id value) as [mid|r| |r|r]; cbn [bind_execution] in B; try discriminate.
  exists mid; split; [reflexivity|exact B].
Qed.

Lemma bind_values_preserves_existing : forall ids env values local,
  bind_runtime_values env ids values = Returned local -> existing_bindings_preserved env local.
Proof.
  induction ids as [|id rest IH]; intros env [|value values] local B; cbn [bind_runtime_values] in B; try discriminate.
  - injection B as <-; intros x w E; exact E.
  - destruct (bind_fresh env id value) as [mid|r| |r|r] eqn:F; cbn [bind_execution] in B; try discriminate.
    intros x w E; eapply IH; [exact B|eapply bind_fresh_preserves_existing; [exact F|exact E]].
Qed.

(** The loop body's environment: the induction holds [i] with [lower <= i < upper]. *)
Lemma loop_facts_sound : forall facts env lower upper induction lo hi i arguments carried local,
  facts_hold v facts env ->
  lookup_scalar env lower = Returned lo -> lookup_scalar env upper = Returned hi ->
  (loop_value iw lo <= i < loop_value iw hi) ->
  bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index i) :: carried) = Returned local ->
  facts_hold v (loop_facts facts lower upper induction) local.
Proof.
  intros facts env lower upper induction lo hi i arguments carried local Hold Lo Hi Range Bind.
  destruct (bind_values_head _ _ _ _ _ _ Bind) as [mid [First Rest]].
  pose proof (bind_values_preserves_existing _ _ _ _ Rest) as PresRest.
  unfold loop_facts.
  destruct (range_lookup facts lower) as [[[ll al] bl]|] eqn:Fl;
    [|exact (facts_hold_preserved _ _ _ Hold (bind_values_preserves_existing _ _ _ _ Bind))].
  destruct (range_lookup facts upper) as [[[lu au] bu]|] eqn:Fu;
    [|exact (facts_hold_preserved _ _ _ Hold (bind_values_preserves_existing _ _ _ _ Bind))].
  destruct (fact_validb (ll, au, bu - 1)) eqn:Valid;
    [|exact (facts_hold_preserved _ _ _ Hold (bind_values_preserves_existing _ _ _ _ Bind))].
  destruct (facts_lookup_value _ _ _ _ _ _ Hold Fl) as [zl [El [Rl [Sl _]]]].
  destruct (facts_lookup_value _ _ _ _ _ _ Hold Fu) as [zu [Eu [Ru [Su _]]]].
  unfold lookup_scalar in Lo, Hi; rewrite El in Lo; rewrite Eu in Hi; injection Lo as <-; injection Hi as <-.
  cbn [loop_value] in Range; rewrite !signed_nonnegative_index in Range by lia.
  apply facts_hold_preserved with mid; [|exact PresRest].
  apply (facts_hold_bind _ _ _ _ _ _ Hold First Valid).
  rewrite make_bits_half by lia.
  exists i; split; [reflexivity|lia].
Qed.

Lemma site_okb_sound : forall P facts env e z,
  facts_hold v facts env -> site_okb P facts e = true ->
  env e = Some (ScalarBinding (Bits Index z)) -> z < P * v.
Proof.
  intros P facts env e z Hold Site E; unfold site_okb in Site.
  destruct (range_lookup facts e) as [[[l a] b]|] eqn:F; [|discriminate].
  apply Bool.andb_true_iff in Site as [A B]; apply Z.leb_le in A; apply Z.ltb_lt in B.
  destruct (facts_lookup_value _ _ _ _ _ _ Hold F) as [z' [E' [R [_ Valid]]]].
  rewrite E in E'; injection E' as <-.
  cbn [fact_validb] in Valid; repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[_ A0] _]; apply Z.leb_le in A0.
  nia.
Qed.
End Facts.
