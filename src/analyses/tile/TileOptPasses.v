(** * Composable Target-Parameterized Optimization Passes over [TileProgramIR].

    Layer 1 ([Kcert.Analyses.tile], 0 TCB). Imports ONLY [Stdlib.*] and
    [Kcert.Analyses.tile.*]. Zero axioms, zero [Admitted], zero [Reals]
    (100% [Closed under the global context]).

    Implements 9 genuinely generic IR-to-IR optimization passes plus target
    schedule passes on [tile_program -> tile_program] in dependency-safe order:
    1. [pass_unroll_unit_loops]: eliminates 0-trip loops and unrolls 1-trip
       loops with capture-respecting substitution and [TamOnLoopIv] collapse.
    2. [pass_specialize_aligned_bounds]: interval-based bound specialization,
       constant folding/propagation, and constant [TsIf] branch elimination.
    3. [pass_select_reuse_loop_order]: cost-driven [TlkParallel] loop-nest
       interchange for sibling contractions and pre-transposed RHS reuse.
    4. [pass_hoist_readonly_and_strips]: loop-invariant read-only hoisting
       (LICM) and Trainium N-D K-strip promotion (runs BEFORE unroll-and-jam
       so hoisted transposes free PSUM bank 7).
    5. [pass_unroll_and_jam]: 2D contraction superblocking with PSUM bank
       naming and operand sharing, plus 1D outer Q-unroll across multi-block
       sequential reductions.
    6. [pass_copy_slice_and_coalesce]: dtype-safe copy/slice forwarding,
       drain+copy folding, and dead-tile in-place coalescing.
    7. [pass_peephole_fuse]: capability- and policy-gated local fusion
       ([ActReduce(Square)], [ActReduce(Exp, neg_m)], [exp_scale], [rsqrt],
       VE scaled PSUM drain, and sound single causal mask).
    8. [pass_sink_allocs]: sinks loop-local SBUF/PSUM allocations into their
       innermost enclosing [TsFor] (runs BEFORE first-iter peeling).
    9. [pass_peel_first_iter]: peels iteration 0 of [TlkReduce] loops carrying
       [TamOnLoopIv] with fresh alpha-renamed tile IDs.
    10. [pass_tp_dual_engine_drain] & [pass_tp_offload_ve_to_se]: target
        schedule passes (skipping scaled drains on SE and keeping Copy/Cast on VE).
    11. [run_tile_opt_pipeline]: composed pipeline with end-to-end policy
        preservation ([run_tile_opt_pipeline_preserves_policy]) and
        [tss_sbuf_ssa_unpin] IR-invariance ([run_tile_opt_pipeline_unpin_invariant]). *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia Numbers.DecimalString.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileProgramIR.
Import ListNotations.

(** ** 1. Shared Utilities, Equality, Queries, and Exact-Policy Lemmas *)

Definition tp_with_body (tp : tile_program) (body : list tile_stmt) : tile_program :=
  mk_tile_program
    (tp_name tp) (tp_arch tp) (tp_hbm_decls tp) (tp_param_names tp)
    (tp_return_names tp) (tp_arg_bufs tp) (tp_written_bufs tp)
    (tp_discarded_bufs tp) (tp_lnc_cores tp) (tp_sbuf_ssa_unpin tp)
    body.

Definition nat_to_str (n : nat) : string :=
  DecimalString.NilZero.string_of_uint (Nat.to_uint n).

Local Lemma tp_with_body_preserves_policy :
  forall (f : list tile_stmt -> list tile_stmt) pol tp,
    (forall stmts,
       forallb tile_stmt_exact_okb stmts = true ->
       forallb tile_stmt_exact_okb (f stmts) = true) ->
    tile_program_policy_okb pol tp = true ->
    tile_program_policy_okb pol (tp_with_body tp (f (tp_body tp))) = true.
Proof.
  intros f [] tp Hf H; cbn in *; [apply Hf; exact H | reflexivity].
Qed.

Local Lemma forallb_app_true : forall {A : Type} (f : A -> bool) l1 l2,
  forallb f l1 = true ->
  forallb f l2 = true ->
  forallb f (l1 ++ l2) = true.
Proof.
  intros A f l1 l2 H1 H2.
  rewrite forallb_app, H1, H2. reflexivity.
Qed.

Local Lemma forallb_flat_map_true : forall {A B : Type} (p : B -> bool) (f : A -> list B) xs,
  (forall x, In x xs -> forallb p (f x) = true) ->
  forallb p (flat_map f xs) = true.
Proof.
  intros A B p f xs.
  induction xs as [|x rest IH]; intro H; cbn; [reflexivity|].
  apply forallb_app_true.
  - apply H. left. reflexivity.
  - apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Fixpoint flat_map_state2 {A B S1 S2 : Type}
    (f : S1 -> S2 -> A -> list B * S1 * S2) (s1 : S1) (s2 : S2) (xs : list A)
    : list B * S1 * S2 :=
  match xs with
  | [] => ([], s1, s2)
  | x :: rest =>
      let '(ys, s1', s2') := f s1 s2 x in
      let '(zs, s1'', s2'') := flat_map_state2 f s1' s2' rest in
      (ys ++ zs, s1'', s2'')
  end.

Local Lemma flat_map_state2_exact :
  forall {S1 S2 : Type} (f : S1 -> S2 -> tile_stmt -> list tile_stmt * S1 * S2)
         s1 s2 xs,
    (forall a b st,
       tile_stmt_exact_okb st = true ->
       forallb tile_stmt_exact_okb (fst (fst (f a b st))) = true) ->
    forallb tile_stmt_exact_okb xs = true ->
    forallb tile_stmt_exact_okb (fst (fst (flat_map_state2 f s1 s2 xs))) = true.
Proof.
  intros S1 S2 f s1 s2 xs Hf.
  revert s1 s2.
  induction xs as [|x rest IH]; intros a b Hok; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hx Hr].
  pose proof (Hf a b x Hx) as Hfx.
  destruct (f a b x) as [[ys a1] b1].
  pose proof (IH a1 b1 Hr) as Ihr.
  destruct (flat_map_state2 f a1 b1 rest) as [[zs a2] b2].
  cbn in *. apply forallb_app_true; assumption.
Qed.

Fixpoint flat_map_state1 {A B S : Type}
    (f : S -> A -> list B * S) (s : S) (xs : list A) : list B * S :=
  match xs with
  | [] => ([], s)
  | x :: rest =>
      let '(ys, s1) := f s x in
      let '(zs, s2) := flat_map_state1 f s1 rest in
      (ys ++ zs, s2)
  end.

Local Lemma flat_map_state1_exact :
  forall {S : Type} (f : S -> tile_stmt -> list tile_stmt * S) s xs,
    (forall a st,
       tile_stmt_exact_okb st = true ->
       forallb tile_stmt_exact_okb (fst (f a st)) = true) ->
    forallb tile_stmt_exact_okb xs = true ->
    forallb tile_stmt_exact_okb (fst (flat_map_state1 f s xs)) = true.
Proof.
  intros S f s xs Hf.
  revert s.
  induction xs as [|x rest IH]; intros a Hok; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hx Hr].
  pose proof (Hf a x Hx) as Hfx.
  destruct (f a x) as [ys a1].
  pose proof (IH a1 Hr) as Ihr.
  destruct (flat_map_state1 f a1 rest) as [zs a2].
  cbn in *. apply forallb_app_true; assumption.
Qed.

Fixpoint map_state1 {A B S : Type}
    (f : S -> A -> B * S) (s : S) (xs : list A) : list B * S :=
  match xs with
  | [] => ([], s)
  | x :: rest =>
      let '(y, s1) := f s x in
      let '(ys, s2) := map_state1 f s1 rest in
      (y :: ys, s2)
  end.

Local Lemma map_state1_exact :
  forall {S : Type} (f : S -> tile_stmt -> tile_stmt * S) s xs,
    (forall a st,
       tile_stmt_exact_okb st = true ->
       tile_stmt_exact_okb (fst (f a st)) = true) ->
    forallb tile_stmt_exact_okb xs = true ->
    forallb tile_stmt_exact_okb (fst (map_state1 f s xs)) = true.
Proof.
  intros S f s xs Hf.
  revert s.
  induction xs as [|x rest IH]; intros a Hok; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hx Hr].
  pose proof (Hf a x Hx) as Hfx.
  destruct (f a x) as [y a1].
  pose proof (IH a1 Hr) as Ihr.
  destruct (map_state1 f a1 rest) as [ys a2].
  cbn in *. rewrite Hfx, Ihr. reflexivity.
Qed.

Fixpoint tile_stmt_depth (st : tile_stmt) {struct st} : nat :=
  let fix go (xs : list tile_stmt) {struct xs} : nat :=
    match xs with
    | [] => 0%nat
    | s :: rest => Nat.max (tile_stmt_depth s) (go rest)
    end in
  match st with
  | TsFor _ _ _ _ _ body => S (go body)
  | TsIf _ tb eb => S (Nat.max (go tb) (go eb))
  | _ => 0%nat
  end.

Fixpoint tile_stmts_depth (stmts : list tile_stmt) : nat :=
  match stmts with
  | [] => 0%nat
  | s :: rest => Nat.max (tile_stmt_depth s) (tile_stmts_depth rest)
  end.

(** *** 1.1 Structural Equality Predicates *)

Fixpoint list_eqb {A : Type} (eqb : A -> A -> bool) (xs ys : list A) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => eqb x y && list_eqb eqb xr yr
  | _, _ => false
  end.

Definition tile_dtype_eqb (a b : tile_dtype) : bool :=
  match a, b with
  | TileF32, TileF32 => true
  | TileBF16, TileBF16 => true
  | TileF8E4M3, TileF8E4M3 => true
  | _, _ => false
  end.

Definition tile_bin_op_eqb (a b : tile_bin_op) : bool :=
  match a, b with
  | TileBinAdd, TileBinAdd => true
  | TileBinSub, TileBinSub => true
  | TileBinMul, TileBinMul => true
  | TileBinDiv, TileBinDiv => true
  | TileBinMax, TileBinMax => true
  | TileBinMin, TileBinMin => true
  | _, _ => false
  end.

Definition tile_slice_eqb (a b : tile_slice) : bool :=
  match a, b with
  | TisIndex e1, TisIndex e2 => tix_eqb e1 e2
  | TisRange l1 h1, TisRange l2 h2 => tix_eqb l1 l2 && tix_eqb h1 h2
  | _, _ => false
  end.

Definition tile_buf_ref_eqb (a b : tile_buf_ref) : bool :=
  match a, b with
  | TbrHbm i1 n1, TbrHbm i2 n2 => Nat.eqb i1 i2 && String.eqb n1 n2
  | TbrTile i1 n1, TbrTile i2 n2 => Nat.eqb i1 i2 && String.eqb n1 n2
  | TbrAccum b1 n1, TbrAccum b2 n2 => Z.eqb b1 b2 && String.eqb n1 n2
  | TbrScalarParam i1 n1, TbrScalarParam i2 n2 => Nat.eqb i1 i2 && String.eqb n1 n2
  | _, _ => false
  end.

Definition tile_ref_eqb (a b : tile_ref) : bool :=
  tile_buf_ref_eqb (tr_id a) (tr_id b) &&
  list_eqb tile_slice_eqb (tr_slices a) (tr_slices b).

Definition tile_scalar_eqb (a b : tile_scalar) : bool :=
  match a, b with
  | TscInt x, TscInt y => Z.eqb x y
  | TscSci m1 e1, TscSci m2 e2 => Z.eqb m1 m2 && Z.eqb e1 e2
  | TscRatio n1 d1, TscRatio n2 d2 => Z.eqb n1 n2 && Z.eqb d1 d2
  | TscRef r1, TscRef r2 => tile_ref_eqb r1 r2
  | _, _ => false
  end.

Definition str_in_list (v : string) (vs : list string) : bool :=
  existsb (String.eqb v) vs.

Definition nat_in_list (x : nat) (xs : list nat) : bool :=
  existsb (Nat.eqb x) xs.

Definition z_in_list (x : Z) (xs : list Z) : bool :=
  existsb (Z.eqb x) xs.

Fixpoint dedup_z (xs : list Z) : list Z :=
  match xs with
  | [] => []
  | x :: rest =>
      let rest' := dedup_z rest in
      if z_in_list x rest' then rest' else x :: rest'
  end.

Fixpoint dedup_nat (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest =>
      let rest' := dedup_nat rest in
      if nat_in_list x rest' then rest' else x :: rest'
  end.

Fixpoint dedup_nat_str (xs : list (nat * string)) : list (nat * string) :=
  match xs with
  | [] => []
  | (k, v) :: rest =>
      let rest' := dedup_nat_str rest in
      if existsb (fun p => Nat.eqb (fst p) k) rest' then rest' else (k, v) :: rest'
  end.

Fixpoint tix_free_vars (e : tix_expr) : list string :=
  match e with
  | TixConst _ | TixProgramId _ => []
  | TixVar v => [v]
  | TixAdd a b | TixSub a b | TixMul a b | TixFloorDiv a b | TixMin a b =>
      tix_free_vars a ++ tix_free_vars b
  end.

Fixpoint lets_free_vars (stmts : list tile_stmt) : list string :=
  match stmts with
  | [] => []
  | TsLet _ e :: rest => tix_free_vars e ++ lets_free_vars rest
  | _ :: rest => lets_free_vars rest
  end.

(** *** 1.2 Variable Dependency Queries *)

Definition tix_has_any_var (vs : list string) (e : tix_expr) : bool :=
  existsb (fun v => tix_has_var v e) vs.

Definition tile_slice_has_any_var (vs : list string) (s : tile_slice) : bool :=
  match s with
  | TisIndex e => tix_has_any_var vs e
  | TisRange lo hi => tix_has_any_var vs lo || tix_has_any_var vs hi
  end.

Definition tile_ref_has_any_var (vs : list string) (r : tile_ref) : bool :=
  existsb (tile_slice_has_any_var vs) (tr_slices r).

Definition tile_scalar_has_any_var (vs : list string) (sc : tile_scalar) : bool :=
  match sc with
  | TscRef r => tile_ref_has_any_var vs r
  | _ => false
  end.

Definition tile_scalar_opt_has_any_var (vs : list string) (o : option tile_scalar) : bool :=
  match o with
  | Some sc => tile_scalar_has_any_var vs sc
  | None => false
  end.

Fixpoint tile_cond_has_any_var (vs : list string) (c : tile_cond) : bool :=
  match c with
  | TcondCmp _ l r => tix_has_any_var vs l || tix_has_any_var vs r
  | TcondAnd a b | TcondOr a b => tile_cond_has_any_var vs a || tile_cond_has_any_var vs b
  end.

Fixpoint tile_stmt_has_any_var (vs : list string) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_has_any_var vs s || any rest
    end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsCoreBarrier _ => false
  | TsLet _ e => tix_has_any_var vs e
  | TsFor iv lo hi step _ body =>
      tix_has_any_var vs lo || tix_has_any_var vs hi || tix_has_any_var vs step ||
      (if str_in_list iv vs then false else any body)
  | TsIf c tb eb => tile_cond_has_any_var vs c || any tb || any eb
  | TsHbmLoad dst src _ _ _ | TsHbmStore dst src _ _
  | TsTranspose _ _ dst src _ _ _ _ | TsRowReduce dst src _ _ _ _
  | TsBroadcastRow dst src _ _ _ | TsElemUnaryExact dst src _ _ _ =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs src
  | TsContraction _ acc lhs rhs _ _ _ _ am _ =>
      tile_ref_has_any_var vs acc || tile_ref_has_any_var vs lhs ||
      tile_ref_has_any_var vs rhs ||
      match am with
      | TamOnLoopIv iv => str_in_list iv vs
      | _ => false
      end
  | TsAccumDrain dst _ _ _ _ sc_opt _ =>
      tile_ref_has_any_var vs dst || tile_scalar_opt_has_any_var vs sc_opt
  | TsElemBinary dst lhs rhs _ _ =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs lhs || tile_ref_has_any_var vs rhs
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs src ||
      tile_scalar_has_any_var vs c0 ||
      match op1_opt with
      | Some (_, c1) => tile_scalar_has_any_var vs c1
      | None => false
      end
  | TsFillScalar dst c0 _ =>
      tile_ref_has_any_var vs dst || tile_scalar_has_any_var vs c0
  | TsElemLut dst src _ sc_opt dom_opt _ _ =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs src ||
      tile_scalar_opt_has_any_var vs sc_opt ||
      match dom_opt with
      | Some (lo, hi) => tile_scalar_has_any_var vs lo || tile_scalar_has_any_var vs hi
      | None => false
      end
  | TsActReduce dst src _ bias_opt _ red_dst =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs src ||
      tile_ref_has_any_var vs red_dst ||
      match bias_opt with
      | Some b => tile_ref_has_any_var vs b
      | None => false
      end
  | TsCausalMask dst src _ off fv =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs src ||
      tix_has_any_var vs off || tile_scalar_has_any_var vs fv
  | TsAffineScan dst a b init _ _ _ _ =>
      tile_ref_has_any_var vs dst || tile_ref_has_any_var vs a ||
      tile_ref_has_any_var vs b || tile_ref_has_any_var vs init
  end.

Definition tile_stmts_has_any_var (vs : list string) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_has_any_var vs) stmts.

Fixpoint collect_dep_vars_stmt (acc : list string) (st : tile_stmt) {struct st}
    : list string :=
  let fix go (xs : list tile_stmt) (a : list string) {struct xs} : list string :=
    match xs with
    | [] => a
    | s :: rest => go rest (collect_dep_vars_stmt a s)
    end in
  match st with
  | TsLet v e =>
      if tix_has_any_var acc e && negb (str_in_list v acc) then v :: acc else acc
  | TsFor _ _ _ _ _ body => go body acc
  | TsIf _ tb eb => go eb (go tb acc)
  | _ => acc
  end.

Fixpoint collect_dep_vars_stmts (acc : list string) (stmts : list tile_stmt)
    : list string :=
  match stmts with
  | [] => acc
  | s :: rest => collect_dep_vars_stmts (collect_dep_vars_stmt acc s) rest
  end.

Fixpoint collect_let_vars_flat (stmts : list tile_stmt) : list string :=
  match stmts with
  | [] => []
  | TsLet v _ :: rest => v :: collect_let_vars_flat rest
  | _ :: rest => collect_let_vars_flat rest
  end.

(** *** 1.3 Tile-ID Read / Write / Alloc / Free & Accumulator Queries *)

Fixpoint tile_stmt_writes_tid (tid : nat) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_writes_tid tid s || any rest
    end in
  match st with
  | TsZeroTile t _ => Nat.eqb t tid
  | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ | TsAllocAccum _ _ _ _
  | TsLet _ _ | TsHbmStore _ _ _ _ | TsCoreBarrier _ => false
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | TsHbmLoad dst _ _ _ _ | TsAccumDrain dst _ _ _ _ _ _
  | TsTranspose _ _ dst _ _ _ _ _ | TsRowReduce dst _ _ _ _ _
  | TsBroadcastRow dst _ _ _ _ | TsElemBinary dst _ _ _ _
  | TsElemScalar dst _ _ _ _ _ _ | TsFillScalar dst _ _
  | TsElemLut dst _ _ _ _ _ _ | TsElemUnaryExact dst _ _ _ _
  | TsCausalMask dst _ _ _ _ | TsAffineScan dst _ _ _ _ _ _ _ =>
      tile_ref_uses_tid tid dst
  | TsContraction _ acc _ _ _ _ _ _ _ _ =>
      tile_ref_uses_tid tid acc
  | TsActReduce dst _ _ _ _ red_dst =>
      tile_ref_uses_tid tid dst || tile_ref_uses_tid tid red_dst
  end.

Definition tile_stmts_writes_tid (tid : nat) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_writes_tid tid) stmts.

Fixpoint tile_stmt_reads_tid (tid : nat) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_reads_tid tid s || any rest
    end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ => false
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | TsHbmLoad _ src _ _ _ | TsHbmStore _ src _ _
  | TsTranspose _ _ _ src _ _ _ _ | TsRowReduce _ src _ _ _ _
  | TsBroadcastRow _ src _ _ _ | TsElemUnaryExact _ src _ _ _ =>
      tile_ref_uses_tid tid src
  | TsContraction _ acc lhs rhs _ _ _ _ am _ =>
      tile_ref_uses_tid tid lhs || tile_ref_uses_tid tid rhs ||
      match am with
      | TamOverwrite => false
      | _ => tile_ref_uses_tid tid acc
      end
  | TsAccumDrain _ _ _ _ _ sc_opt _ =>
      tile_scalar_opt_uses_tid tid sc_opt
  | TsElemBinary _ lhs rhs _ _ =>
      tile_ref_uses_tid tid lhs || tile_ref_uses_tid tid rhs
  | TsElemScalar _ src _ c0 op1_opt _ _ =>
      tile_ref_uses_tid tid src || tile_scalar_uses_tid tid c0 ||
      match op1_opt with
      | Some (_, c1) => tile_scalar_uses_tid tid c1
      | None => false
      end
  | TsFillScalar _ c0 _ =>
      tile_scalar_uses_tid tid c0
  | TsElemLut _ src _ sc_opt dom_opt _ _ =>
      tile_ref_uses_tid tid src || tile_scalar_opt_uses_tid tid sc_opt ||
      match dom_opt with
      | Some (lo, hi) => tile_scalar_uses_tid tid lo || tile_scalar_uses_tid tid hi
      | None => false
      end
  | TsActReduce _ src _ bias_opt _ _ =>
      tile_ref_uses_tid tid src ||
      match bias_opt with
      | Some b => tile_ref_uses_tid tid b
      | None => false
      end
  | TsCausalMask _ src _ _ fv =>
      tile_ref_uses_tid tid src || tile_scalar_uses_tid tid fv
  | TsAffineScan _ a b init _ _ _ _ =>
      tile_ref_uses_tid tid a || tile_ref_uses_tid tid b || tile_ref_uses_tid tid init
  | TsCoreBarrier (Some (t, _)) => Nat.eqb t tid
  | TsCoreBarrier None => false
  end.

Definition tile_stmts_reads_tid (tid : nat) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_reads_tid tid) stmts.

Definition tile_ref_tids (r : tile_ref) : list nat :=
  match tr_id r with
  | TbrTile t _ => [t]
  | _ => []
  end.

Definition tile_scalar_tids (sc : tile_scalar) : list nat :=
  match sc with
  | TscRef r => tile_ref_tids r
  | _ => []
  end.

Definition tile_scalar_opt_tids (o : option tile_scalar) : list nat :=
  match o with
  | Some sc => tile_scalar_tids sc
  | None => []
  end.

Fixpoint tile_stmt_read_tids (st : tile_stmt) {struct st} : list nat :=
  let fix go (xs : list tile_stmt) {struct xs} : list nat :=
    match xs with
    | [] => []
    | s :: r => tile_stmt_read_tids s ++ go r
    end in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier None => []
  | TsCoreBarrier (Some (t, _)) => [t]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | TsHbmLoad _ src _ _ _ | TsHbmStore _ src _ _
  | TsTranspose _ _ _ src _ _ _ _ | TsRowReduce _ src _ _ _ _
  | TsBroadcastRow _ src _ _ _ | TsElemUnaryExact _ src _ _ _ =>
      tile_ref_tids src
  | TsContraction _ acc lhs rhs _ _ _ _ am _ =>
      tile_ref_tids lhs ++ tile_ref_tids rhs ++
      match am with TamOverwrite => [] | _ => tile_ref_tids acc end
  | TsAccumDrain _ _ _ _ _ sc_opt _ => tile_scalar_opt_tids sc_opt
  | TsElemBinary _ lhs rhs _ _ => tile_ref_tids lhs ++ tile_ref_tids rhs
  | TsElemScalar _ src _ c0 op1_opt _ _ =>
      tile_ref_tids src ++ tile_scalar_tids c0 ++
      match op1_opt with Some (_, c1) => tile_scalar_tids c1 | None => [] end
  | TsFillScalar _ c0 _ => tile_scalar_tids c0
  | TsElemLut _ src _ sc_opt dom_opt _ _ =>
      tile_ref_tids src ++ tile_scalar_opt_tids sc_opt ++
      match dom_opt with
      | Some (lo, hi) => tile_scalar_tids lo ++ tile_scalar_tids hi
      | None => []
      end
  | TsActReduce _ src _ bias_opt _ _ =>
      tile_ref_tids src ++
      match bias_opt with Some b => tile_ref_tids b | None => [] end
  | TsCausalMask _ src _ _ fv => tile_ref_tids src ++ tile_scalar_tids fv
  | TsAffineScan _ a b init _ _ _ _ =>
      tile_ref_tids a ++ tile_ref_tids b ++ tile_ref_tids init
  end.

Definition tile_stmts_read_tids (stmts : list tile_stmt) : list nat :=
  dedup_nat (flat_map tile_stmt_read_tids stmts).

Fixpoint tile_stmt_written_tids (st : tile_stmt) {struct st} : list nat :=
  let fix go (xs : list tile_stmt) {struct xs} : list nat :=
    match xs with
    | [] => []
    | s :: r => tile_stmt_written_tids s ++ go r
    end in
  match st with
  | TsZeroTile t _ => [t]
  | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ | TsAllocAccum _ _ _ _
  | TsLet _ _ | TsHbmStore _ _ _ _ | TsCoreBarrier _ => []
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | TsHbmLoad dst _ _ _ _ | TsAccumDrain dst _ _ _ _ _ _
  | TsTranspose _ _ dst _ _ _ _ _ | TsRowReduce dst _ _ _ _ _
  | TsBroadcastRow dst _ _ _ _ | TsElemBinary dst _ _ _ _
  | TsElemScalar dst _ _ _ _ _ _ | TsFillScalar dst _ _
  | TsElemLut dst _ _ _ _ _ _ | TsElemUnaryExact dst _ _ _ _
  | TsCausalMask dst _ _ _ _ | TsAffineScan dst _ _ _ _ _ _ _ =>
      tile_ref_tids dst
  | TsContraction _ acc _ _ _ _ _ _ _ _ => tile_ref_tids acc
  | TsActReduce dst _ _ _ _ red_dst => tile_ref_tids dst ++ tile_ref_tids red_dst
  end.

Definition tile_stmts_written_tids (stmts : list tile_stmt) : list nat :=
  dedup_nat (flat_map tile_stmt_written_tids stmts).

Fixpoint stmt_writes_hbm_buf (hid : nat) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmt_writes_hbm_buf hid s || any rest
    end in
  match st with
  | TsHbmStore dst _ _ _ =>
      match tr_id dst with
      | TbrHbm h _ => Nat.eqb h hid
      | _ => false
      end
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_writes_hbm_buf (hid : nat) (stmts : list tile_stmt) : bool :=
  existsb (stmt_writes_hbm_buf hid) stmts.

Definition ref_hbm_not_written_in (src : tile_ref) (stmts : list tile_stmt) : bool :=
  match tr_id src with
  | TbrHbm hid _ => negb (stmts_writes_hbm_buf hid stmts)
  | _ => true
  end.

Fixpoint stmt_hbm_loads_disjoint_from_stores (st : tile_stmt) (scope : list tile_stmt)
    {struct st} : bool :=
  let fix all_ok (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: rest => stmt_hbm_loads_disjoint_from_stores s scope && all_ok rest
    end in
  match st with
  | TsHbmLoad _ src _ _ _ => ref_hbm_not_written_in src scope
  | TsFor _ _ _ _ _ body => all_ok body
  | TsIf _ tb eb => all_ok tb && all_ok eb
  | _ => true
  end.

Definition stmts_hbm_loads_disjoint_from_stores (stmts scope : list tile_stmt) : bool :=
  forallb (fun s => stmt_hbm_loads_disjoint_from_stores s scope) stmts.

Fixpoint tile_stmt_allocs_tid (tid : nat) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_allocs_tid tid s || any rest
    end in
  match st with
  | TsAllocTile t _ _ _ _ _ => Nat.eqb t tid
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition tile_stmts_allocs_tid (tid : nat) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_allocs_tid tid) stmts.

Fixpoint tile_stmt_frees_tid (tid : nat) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_frees_tid tid s || any rest
    end in
  match st with
  | TsFreeTile t => Nat.eqb t tid
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition tile_stmts_frees_tid (tid : nat) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_frees_tid tid) stmts.

Fixpoint tile_stmt_uses_accum_bank (bank : Z) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => tile_stmt_uses_accum_bank bank s || any rest
    end in
  match st with
  | TsAllocAccum b _ _ _ => Z.eqb b bank
  | TsContraction b _ _ _ _ _ _ _ _ _ => Z.eqb b bank
  | TsAccumDrain _ b _ _ _ _ _ => Z.eqb b bank
  | TsTranspose tb _ _ _ _ _ _ _ => Z.eqb tb bank
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition tile_stmts_uses_accum_bank (bank : Z) (stmts : list tile_stmt) : bool :=
  existsb (tile_stmt_uses_accum_bank bank) stmts.

Fixpoint count_writes_tid_stmts (tid : nat) (stmts : list tile_stmt) : nat :=
  match stmts with
  | [] => 0%nat
  | s :: rest =>
      (if tile_stmt_writes_tid tid s then 1%nat else 0%nat) +
      count_writes_tid_stmts tid rest
  end.

Fixpoint collect_alloc_tids_stmt (st : tile_stmt) {struct st} : list (nat * string) :=
  let fix go (xs : list tile_stmt) {struct xs} : list (nat * string) :=
    match xs with
    | [] => []
    | s :: rest => collect_alloc_tids_stmt s ++ go rest
    end in
  match st with
  | TsAllocTile tid name _ _ _ _ => [(tid, name)]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_alloc_tids_stmts (stmts : list tile_stmt) : list (nat * string) :=
  dedup_nat_str (flat_map collect_alloc_tids_stmt stmts).

Definition block_alloc_tids (stmts : list tile_stmt) : list nat :=
  map fst (collect_alloc_tids_stmts stmts).

Definition collect_alloc_names_stmts (stmts : list tile_stmt) : list string :=
  map snd (collect_alloc_tids_stmts stmts).

(** Allocation descriptor table mapping [tid] -> [(name, p_dim, f_dims, dt, zeroed)]. *)
Definition tile_alloc_info : Type := (string * nat * list nat * tile_dtype * bool)%type.
Definition tile_alloc_env : Type := list (nat * tile_alloc_info).

Fixpoint lookup_alloc_env (env : tile_alloc_env) (tid : nat) : option tile_alloc_info :=
  match env with
  | [] => None
  | (t, info) :: rest => if Nat.eqb t tid then Some info else lookup_alloc_env rest tid
  end.

Fixpoint collect_alloc_env_stmt (st : tile_stmt) {struct st} : tile_alloc_env :=
  let fix go (xs : list tile_stmt) {struct xs} : tile_alloc_env :=
    match xs with
    | [] => []
    | s :: rest => collect_alloc_env_stmt s ++ go rest
    end in
  match st with
  | TsAllocTile tid name p fdims dt z => [(tid, (name, p, fdims, dt, z))]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_alloc_env_stmts (stmts : list tile_stmt) : tile_alloc_env :=
  flat_map collect_alloc_env_stmt stmts.

Definition tile_alloc_budget_bytes (caps : tile_target_caps)
    (p_dim : nat) (f_dims : list nat) (dt : tile_dtype) : Z :=
  let f_bytes := (Z.of_nat (tile_dims_prod f_dims) * tile_dtype_bytes dt)%Z in
  if ttc_supports_nd_tiles caps then f_bytes
  else (Z.of_nat p_dim * f_bytes)%Z.

Definition stmt_is_alloc_tid (tid : nat) (st : tile_stmt) : bool :=
  match st with
  | TsAllocTile t _ _ _ _ _ => Nat.eqb t tid
  | _ => false
  end.

Definition stmt_is_free_tid (tid : nat) (st : tile_stmt) : bool :=
  match st with
  | TsFreeTile t => Nat.eqb t tid
  | _ => false
  end.

Definition stmt_is_zero_tid (tid : nat) (st : tile_stmt) : bool :=
  match st with
  | TsZeroTile t _ => Nat.eqb t tid
  | _ => false
  end.

Definition stmt_is_alloc_accum_bank (bank : Z) (st : tile_stmt) : bool :=
  match st with
  | TsAllocAccum b _ _ _ => Z.eqb b bank
  | _ => false
  end.

Fixpoint find_flat_alloc_tid (tid : nat) (stmts : list tile_stmt) : option tile_stmt :=
  match stmts with
  | [] => None
  | (TsAllocTile t _ _ _ _ _ as s) :: rest =>
      if Nat.eqb t tid then Some s else find_flat_alloc_tid tid rest
  | _ :: rest => find_flat_alloc_tid tid rest
  end.

Fixpoint find_flat_alloc_accum (bank : Z) (stmts : list tile_stmt) : option tile_stmt :=
  match stmts with
  | [] => None
  | (TsAllocAccum b _ _ _ as s) :: rest =>
      if Z.eqb b bank then Some s else find_flat_alloc_accum bank rest
  | _ :: rest => find_flat_alloc_accum bank rest
  end.

Fixpoint stmts_has_if_stmt (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_has_if_stmt s || any rest
    end in
  match st with
  | TsIf _ _ _ => true
  | TsFor _ _ _ _ _ body => any body
  | _ => false
  end.

Definition stmts_has_if (stmts : list tile_stmt) : bool :=
  existsb stmts_has_if_stmt stmts.

(** Check that all uses of [tid] in [stmts] are unsliced (compatible with slice replacement). *)
Fixpoint tid_reads_unsliced_stmt (tid : nat) (st : tile_stmt) {struct st} : bool :=
  let fix all_ok (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: rest => tid_reads_unsliced_stmt tid s && all_ok rest
    end in
  let ok_ref (r : tile_ref) : bool :=
    if tile_ref_uses_tid tid r then
      match tr_slices r with [] => true | _ => false end
    else true in
  let ok_sc (sc : tile_scalar) : bool :=
    match sc with TscRef r => ok_ref r | _ => true end in
  let ok_sco (o : option tile_scalar) : bool :=
    match o with Some sc => ok_sc sc | None => true end in
  match st with
  | TsZeroTile t _ => negb (Nat.eqb t tid)
  | TsCoreBarrier (Some (t, _)) => negb (Nat.eqb t tid)
  | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ | TsAllocAccum _ _ _ _
  | TsLet _ _ | TsCoreBarrier None => true
  | TsFor _ _ _ _ _ body => all_ok body
  | TsIf _ tb eb => all_ok tb && all_ok eb
  | TsHbmLoad d s _ _ _ | TsHbmStore d s _ _ | TsTranspose _ _ d s _ _ _ _
  | TsRowReduce d s _ _ _ _ | TsBroadcastRow d s _ _ _ | TsElemUnaryExact d s _ _ _ =>
      ok_ref d && ok_ref s
  | TsContraction _ a l r _ _ _ _ _ _ => ok_ref a && ok_ref l && ok_ref r
  | TsAccumDrain d _ _ _ _ sco _ => ok_ref d && ok_sco sco
  | TsElemBinary d l r _ _ => ok_ref d && ok_ref l && ok_ref r
  | TsElemScalar d s _ c0 op1 _ _ =>
      ok_ref d && ok_ref s && ok_sc c0 &&
      match op1 with Some (_, c1) => ok_sc c1 | None => true end
  | TsFillScalar d c0 _ => ok_ref d && ok_sc c0
  | TsElemLut d s _ sco dom _ _ =>
      ok_ref d && ok_ref s && ok_sco sco &&
      match dom with Some (lo, hi) => ok_sc lo && ok_sc hi | None => true end
  | TsActReduce d s _ bo _ rd =>
      ok_ref d && ok_ref s && ok_ref rd &&
      match bo with Some b => ok_ref b | None => true end
  | TsCausalMask d s _ _ fv => ok_ref d && ok_ref s && ok_sc fv
  | TsAffineScan d a b i _ _ _ _ => ok_ref d && ok_ref a && ok_ref b && ok_ref i
  end.

Definition tid_reads_unsliced_stmts (tid : nat) (stmts : list tile_stmt) : bool :=
  forallb (tid_reads_unsliced_stmt tid) stmts.

Definition loop_provably_nonempty (lo hi step : tix_expr) : bool :=
  match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
  | Some l, Some h, Some s => (0 <? s)%Z && (l <? h)%Z
  | _, _, _ => false
  end.

Definition ref_is_unsliced_tid (tid : nat) (r : tile_ref) : bool :=
  match tr_id r, tr_slices r with
  | TbrTile t _, [] => Nat.eqb t tid
  | _, _ => false
  end.

Definition stmt_is_full_write_tid (tid : nat) (st : tile_stmt) : bool :=
  negb (tile_stmt_reads_tid tid st) &&
  match st with
  | TsZeroTile t _ => Nat.eqb t tid
  | TsHbmLoad dst _ _ _ _ | TsAccumDrain dst _ _ _ _ _ _
  | TsTranspose _ _ dst _ _ _ _ _ | TsRowReduce dst _ _ _ _ _
  | TsBroadcastRow dst _ _ _ _ | TsElemBinary dst _ _ _ _
  | TsElemScalar dst _ _ _ _ _ _ | TsFillScalar dst _ _
  | TsElemLut dst _ _ _ _ _ _ | TsElemUnaryExact dst _ _ _ _
  | TsCausalMask dst _ _ _ _ | TsAffineScan dst _ _ _ _ _ _ _ =>
      ref_is_unsliced_tid tid dst
  | TsContraction _ acc _ _ _ _ _ _ TamOverwrite _ =>
      ref_is_unsliced_tid tid acc
  | TsActReduce dst _ _ _ _ red_dst =>
      (ref_is_unsliced_tid tid dst && negb (tile_ref_uses_tid tid red_dst)) ||
      (ref_is_unsliced_tid tid red_dst && negb (tile_ref_uses_tid tid dst))
  | _ => false
  end.

Fixpoint stmt_check_no_carry (tid : nat) (written : bool) (st : tile_stmt)
    {struct st} : option bool :=
  let fix go (w : bool) (xs : list tile_stmt) {struct xs} : option bool :=
    match xs with
    | [] => Some w
    | s :: rest =>
        match stmt_check_no_carry tid w s with
        | None => None
        | Some w' => go w' rest
        end
    end in
  if written then Some true
  else
    match st with
    | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ | TsAllocAccum _ _ _ _
    | TsLet _ _ | TsCoreBarrier None => Some false
    | TsCoreBarrier (Some (t, _)) => if Nat.eqb t tid then None else Some false
    | TsZeroTile t _ => Some (Nat.eqb t tid)
    | TsFor _ lo hi step _ body =>
        if negb (tile_stmts_uses_tid tid body) then Some false
        else
          let nonempty := loop_provably_nonempty lo hi step in
          match go false body with
          | None => None
          | Some w_sub => Some (w_sub && nonempty)
          end
    | TsIf _ tb eb =>
        if negb (tile_stmts_uses_tid tid tb) && negb (tile_stmts_uses_tid tid eb) then
          Some false
        else
          match go false tb, go false eb with
          | Some wt, Some we => Some (wt && we)
          | _, _ => None
          end
    | _ =>
        if tile_stmt_reads_tid tid st then None
        else if tile_stmt_writes_tid tid st then
          if stmt_is_full_write_tid tid st then Some true else None
        else Some false
    end.

Fixpoint stmts_check_no_carry (tid : nat) (written : bool) (stmts : list tile_stmt)
    : option bool :=
  match stmts with
  | [] => Some written
  | s :: rest =>
      match stmt_check_no_carry tid written s with
      | None => None
      | Some w' => stmts_check_no_carry tid w' rest
      end
  end.

Definition tile_first_use_is_full_write (tid : nat) (stmts : list tile_stmt) : bool :=
  match stmts_check_no_carry tid false stmts with
  | Some _ => true
  | None => false
  end.

(** *** 1.4 Generic AST Rewriters + Exact-Policy Preservation *)

Definition replace_tid_in_ref (old_tid : nat) (new_ref : tile_ref) (r : tile_ref)
    : tile_ref :=
  match tr_id r with
  | TbrTile t _ =>
      if Nat.eqb t old_tid then
        match tr_slices r with
        | [] => new_ref
        | sls =>
            match tr_slices new_ref with
            | [] => mk_tile_ref (tr_id new_ref) sls
            | _ => r
            end
        end
      else r
  | _ => r
  end.

Definition replace_tid_in_scalar (old_tid : nat) (new_ref : tile_ref) (sc : tile_scalar)
    : tile_scalar :=
  match sc with
  | TscRef r => TscRef (replace_tid_in_ref old_tid new_ref r)
  | _ => sc
  end.

Fixpoint replace_tid_ref_stmt (old_tid : nat) (new_ref : tile_ref) (st : tile_stmt)
    {struct st} : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest => replace_tid_ref_stmt old_tid new_ref s :: go rest
    end in
  let rr := replace_tid_in_ref old_tid new_ref in
  let rs := replace_tid_in_scalar old_tid new_ref in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsLet _ _ | TsCoreBarrier _ => st
  | TsFor iv lo hi step kind body => TsFor iv lo hi step kind (go body)
  | TsIf c tb eb => TsIf c (go tb) (go eb)
  | TsHbmLoad dst src p f zp => TsHbmLoad (rr dst) (rr src) p f zp
  | TsHbmStore dst src p f => TsHbmStore (rr dst) (rr src) p f
  | TsContraction b acc lhs rhs m k n dt am dr =>
      TsContraction b (rr acc) (rr lhs) (rr rhs) m k n dt am dr
  | TsAccumDrain dst b an m n sc_opt use_se =>
      TsAccumDrain (rr dst) b an m n (option_map rs sc_opt) use_se
  | TsTranspose tb tn dst src r c dt be =>
      TsTranspose tb tn (rr dst) (rr src) r c dt be
  | TsRowReduce dst src rop ax p f =>
      TsRowReduce (rr dst) (rr src) rop ax p f
  | TsBroadcastRow dst src p f dt =>
      TsBroadcastRow (rr dst) (rr src) p f dt
  | TsElemBinary dst lhs rhs bop dims =>
      TsElemBinary (rr dst) (rr lhs) (rr rhs) bop dims
  | TsElemScalar dst src op0 c0 op1_opt use_se dims =>
      TsElemScalar (rr dst) (rr src) op0 (rs c0)
        (option_map (fun p => (fst p, rs (snd p))) op1_opt) use_se dims
  | TsFillScalar dst c0 dims =>
      TsFillScalar (rr dst) (rs c0) dims
  | TsElemLut dst src lop sc_opt dom_opt ve dims =>
      TsElemLut (rr dst) (rr src) lop (option_map rs sc_opt)
        (option_map (fun p => (rs (fst p), rs (snd p))) dom_opt) ve dims
  | TsElemUnaryExact dst src uop use_se dims =>
      TsElemUnaryExact (rr dst) (rr src) uop use_se dims
  | TsActReduce dst src act bias_opt rop red_dst =>
      TsActReduce (rr dst) (rr src) act (option_map rr bias_opt) rop (rr red_dst)
  | TsCausalMask dst src w off fv =>
      TsCausalMask (rr dst) (rr src) w off (rs fv)
  | TsAffineScan dst a b init op0 op1 p f =>
      TsAffineScan (rr dst) (rr a) (rr b) (rr init) op0 op1 p f
  end.

Definition replace_tid_ref_stmts (old_tid : nat) (new_ref : tile_ref)
    (stmts : list tile_stmt) : list tile_stmt :=
  map (replace_tid_ref_stmt old_tid new_ref) stmts.

Local Lemma replace_tid_in_scalar_exact_okb : forall old_tid new_ref sv,
  tile_scalar_val_exact_okb (replace_tid_in_scalar old_tid new_ref sv) =
  tile_scalar_val_exact_okb sv.
Proof.
  intros old_tid new_ref []; reflexivity.
Qed.

Local Fixpoint replace_tid_ref_stmt_exact (old_tid : nat) (new_ref : tile_ref)
    (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (replace_tid_ref_stmt old_tid new_ref st) =
  tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite replace_tid_ref_stmt_exact, IH. reflexivity.
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite replace_tid_ref_stmt_exact, IH. reflexivity.
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite replace_tid_ref_stmt_exact, IH. reflexivity.
  - destruct scale_opt as [sv|]; [apply replace_tid_in_scalar_exact_okb | reflexivity].
  - rewrite replace_tid_in_scalar_exact_okb.
    destruct op1_opt as [[b1 c1]|];
      [cbn; rewrite replace_tid_in_scalar_exact_okb |]; reflexivity.
  - apply replace_tid_in_scalar_exact_okb.
Qed.

Local Lemma replace_tid_ref_stmts_exact : forall old_tid new_ref stmts,
  forallb tile_stmt_exact_okb (replace_tid_ref_stmts old_tid new_ref stmts) =
  forallb tile_stmt_exact_okb stmts.
Proof.
  intros old_tid new_ref stmts. unfold replace_tid_ref_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite replace_tid_ref_stmt_exact, IH. reflexivity.
Qed.

Fixpoint replace_acc_mode_iv_stmt (iv : string) (new_am : tile_acc_mode)
    (st : tile_stmt) {struct st} : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest => replace_acc_mode_iv_stmt iv new_am s :: go rest
    end in
  match st with
  | TsContraction b acc lhs rhs m k n dt (TamOnLoopIv iv') dr =>
      if String.eqb iv' iv then
        TsContraction b acc lhs rhs m k n dt new_am dr
      else st
  | TsFor iv' lo hi step kind body =>
      if String.eqb iv' iv then st
      else TsFor iv' lo hi step kind (go body)
  | TsIf c tb eb => TsIf c (go tb) (go eb)
  | _ => st
  end.

Definition replace_acc_mode_iv (iv : string) (new_am : tile_acc_mode)
    (stmts : list tile_stmt) : list tile_stmt :=
  map (replace_acc_mode_iv_stmt iv new_am) stmts.

Local Fixpoint replace_acc_mode_iv_stmt_exact (iv : string) (new_am : tile_acc_mode)
    (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (replace_acc_mode_iv_stmt iv new_am st) =
  tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - destruct (String.eqb iv0 iv); cbn; [reflexivity|].
    induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite replace_acc_mode_iv_stmt_exact, IH. reflexivity.
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite replace_acc_mode_iv_stmt_exact, IH. reflexivity.
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite replace_acc_mode_iv_stmt_exact, IH. reflexivity.
  - destruct acc; cbn; [reflexivity | reflexivity|].
    destruct (String.eqb iv0 iv); reflexivity.
Qed.

Local Lemma replace_acc_mode_iv_exact : forall iv new_am stmts,
  forallb tile_stmt_exact_okb (replace_acc_mode_iv iv new_am stmts) =
  forallb tile_stmt_exact_okb stmts.
Proof.
  intros iv new_am stmts. unfold replace_acc_mode_iv.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite replace_acc_mode_iv_stmt_exact, IH. reflexivity.
Qed.

(** Remap PSUM banks and accumulator names (used by Unroll-and-Jam). *)
Fixpoint lookup_bank_map (bm : list (Z * (Z * string))) (b : Z) : option (Z * string) :=
  match bm with
  | [] => None
  | (ob, target) :: rest =>
      if Z.eqb ob b then Some target else lookup_bank_map rest b
  end.

Definition remap_accum_buf (bm : list (Z * (Z * string))) (br : tile_buf_ref)
    : tile_buf_ref :=
  match br with
  | TbrAccum b nm =>
      match lookup_bank_map bm b with
      | Some (nb, nnm) => TbrAccum nb nnm
      | None => TbrAccum b nm
      end
  | _ => br
  end.

Definition remap_accum_ref (bm : list (Z * (Z * string))) (r : tile_ref) : tile_ref :=
  mk_tile_ref (remap_accum_buf bm (tr_id r)) (tr_slices r).

Fixpoint remap_accum_stmt (bm : list (Z * (Z * string))) (t_bank_opt : option Z)
    (st : tile_stmt) {struct st} : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest => remap_accum_stmt bm t_bank_opt s :: go rest
    end in
  match st with
  | TsAllocAccum b nm p f =>
      match lookup_bank_map bm b with
      | Some (nb, nnm) => TsAllocAccum nb nnm p f
      | None => st
      end
  | TsContraction b acc lhs rhs m k n dt am dr =>
      let '(nb, _) := match lookup_bank_map bm b with
                      | Some p => p
                      | None => (b, ""%string)
                      end in
      TsContraction nb (remap_accum_ref bm acc) lhs rhs m k n dt am dr
  | TsAccumDrain dst b nm m n sc_opt use_se =>
      match lookup_bank_map bm b with
      | Some (nb, nnm) => TsAccumDrain dst nb nnm m n sc_opt use_se
      | None => st
      end
  | TsTranspose tb tn dst src r c dt be =>
      match t_bank_opt with
      | Some tb' => TsTranspose tb' tn dst src r c dt be
      | None => st
      end
  | TsFor iv lo hi step kind body => TsFor iv lo hi step kind (go body)
  | TsIf c tb eb => TsIf c (go tb) (go eb)
  | _ => st
  end.

Definition remap_accum_stmts (bm : list (Z * (Z * string))) (t_bank_opt : option Z)
    (stmts : list tile_stmt) : list tile_stmt :=
  map (remap_accum_stmt bm t_bank_opt) stmts.

Local Fixpoint remap_accum_stmt_exact (bm : list (Z * (Z * string)))
    (t_bank_opt : option Z) (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (remap_accum_stmt bm t_bank_opt st) =
  tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - destruct (lookup_bank_map bm bank) as [[nb nnm]|]; reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite remap_accum_stmt_exact, IH. reflexivity.
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite remap_accum_stmt_exact, IH. reflexivity.
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite remap_accum_stmt_exact, IH. reflexivity.
  - destruct (lookup_bank_map bm bank) as [[nb nnm]|]; reflexivity.
  - destruct (lookup_bank_map bm bank) as [[nb nnm]|]; reflexivity.
  - destruct t_bank_opt; reflexivity.
Qed.

Local Lemma remap_accum_stmts_exact : forall bm t_bank_opt stmts,
  forallb tile_stmt_exact_okb (remap_accum_stmts bm t_bank_opt stmts) =
  forallb tile_stmt_exact_okb stmts.
Proof.
  intros bm t_bank_opt stmts. unfold remap_accum_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite remap_accum_stmt_exact, IH. reflexivity.
Qed.

(** Map a [tix_expr -> tix_expr] transform over all expressions in a statement. *)
Definition map_tix_slice (f : tix_expr -> tix_expr) (s : tile_slice) : tile_slice :=
  match s with
  | TisIndex e => TisIndex (f e)
  | TisRange lo hi => TisRange (f lo) (f hi)
  end.

Definition map_tix_ref (f : tix_expr -> tix_expr) (r : tile_ref) : tile_ref :=
  mk_tile_ref (tr_id r) (map (map_tix_slice f) (tr_slices r)).

Definition map_tix_scalar (f : tix_expr -> tix_expr) (sc : tile_scalar) : tile_scalar :=
  match sc with
  | TscRef r => TscRef (map_tix_ref f r)
  | _ => sc
  end.

Fixpoint map_tix_cond (f : tix_expr -> tix_expr) (c : tile_cond) : tile_cond :=
  match c with
  | TcondCmp op l r => TcondCmp op (f l) (f r)
  | TcondAnd a b => TcondAnd (map_tix_cond f a) (map_tix_cond f b)
  | TcondOr a b => TcondOr (map_tix_cond f a) (map_tix_cond f b)
  end.

Definition map_tix_flat_stmt (f : tix_expr -> tix_expr) (st : tile_stmt) : tile_stmt :=
  let mr := map_tix_ref f in
  let ms := map_tix_scalar f in
  match st with
  | TsAllocTile _ _ _ _ _ _ | TsZeroTile _ _ | TsFreeTile _
  | TsAllocAccum _ _ _ _ | TsCoreBarrier _ | TsFor _ _ _ _ _ _ | TsIf _ _ _ => st
  | TsLet v e => TsLet v (f e)
  | TsHbmLoad dst src p f0 zp => TsHbmLoad (mr dst) (mr src) p f0 zp
  | TsHbmStore dst src p f0 => TsHbmStore (mr dst) (mr src) p f0
  | TsContraction b acc lhs rhs m k n dt am dr =>
      TsContraction b (mr acc) (mr lhs) (mr rhs) m k n dt am dr
  | TsAccumDrain dst b an m n sc_opt use_se =>
      TsAccumDrain (mr dst) b an m n (option_map ms sc_opt) use_se
  | TsTranspose tb tn dst src r c dt be =>
      TsTranspose tb tn (mr dst) (mr src) r c dt be
  | TsRowReduce dst src rop ax p f0 =>
      TsRowReduce (mr dst) (mr src) rop ax p f0
  | TsBroadcastRow dst src p f0 dt =>
      TsBroadcastRow (mr dst) (mr src) p f0 dt
  | TsElemBinary dst lhs rhs bop dims =>
      TsElemBinary (mr dst) (mr lhs) (mr rhs) bop dims
  | TsElemScalar dst src op0 c0 op1_opt use_se dims =>
      TsElemScalar (mr dst) (mr src) op0 (ms c0)
        (option_map (fun p => (fst p, ms (snd p))) op1_opt) use_se dims
  | TsFillScalar dst c0 dims =>
      TsFillScalar (mr dst) (ms c0) dims
  | TsElemLut dst src lop sc_opt dom_opt ve dims =>
      TsElemLut (mr dst) (mr src) lop (option_map ms sc_opt)
        (option_map (fun p => (ms (fst p), ms (snd p))) dom_opt) ve dims
  | TsElemUnaryExact dst src uop use_se dims =>
      TsElemUnaryExact (mr dst) (mr src) uop use_se dims
  | TsActReduce dst src act bias_opt rop red_dst =>
      TsActReduce (mr dst) (mr src) act (option_map mr bias_opt) rop (mr red_dst)
  | TsCausalMask dst src w off fv =>
      TsCausalMask (mr dst) (mr src) w (f off) (ms fv)
  | TsAffineScan dst a b init op0 op1 p f0 =>
      TsAffineScan (mr dst) (mr a) (mr b) (mr init) op0 op1 p f0
  end.

Local Lemma map_tix_scalar_exact_okb : forall f sv,
  tile_scalar_val_exact_okb (map_tix_scalar f sv) = tile_scalar_val_exact_okb sv.
Proof.
  intros f []; reflexivity.
Qed.

Local Lemma map_tix_flat_stmt_exact : forall f st,
  tile_stmt_exact_okb (map_tix_flat_stmt f st) = tile_stmt_exact_okb st.
Proof.
  intros f st. destruct st; cbn; try reflexivity.
  - destruct scale_opt as [sv|]; [apply map_tix_scalar_exact_okb | reflexivity].
  - rewrite map_tix_scalar_exact_okb.
    destruct op1_opt as [[b1 c1]|];
      [cbn; rewrite map_tix_scalar_exact_okb |]; reflexivity.
  - apply map_tix_scalar_exact_okb.
Qed.

(** Build a fresh alpha-renaming map for a list of [(tid, name)] pairs. *)
Fixpoint build_fresh_tid_ren (suffix : string) (next_tid : nat)
    (tids : list (nat * string)) : list (nat * (nat * string)) * nat :=
  match tids with
  | [] => ([], next_tid)
  | (tid, name) :: rest =>
      let '(ren_rest, next') := build_fresh_tid_ren suffix (S next_tid) rest in
      ((tid, (next_tid, (name ++ suffix)%string)) :: ren_rest, next')
  end.

Definition loop_trip_const (lo hi step : tix_expr) : option Z :=
  match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
  | Some l, Some h, Some s =>
      if (0 <? s)%Z then
        if (h <=? l)%Z then Some 0%Z
        else Some (((h - l + s - 1) / s)%Z)
      else None
  | _, _, _ => None
  end.

(** ** 2. Pass 1: Unit Loop Unrolling ([pass_unroll_unit_loops]) *)

Fixpoint unroll_unit_loops_stmts_fuel (fuel : nat) (stmts : list tile_stmt)
    {struct fuel} : list tile_stmt :=
  match fuel with
  | 0%nat => stmts
  | S fuel' =>
      flat_map (fun st =>
        match st with
        | TsFor iv lo hi step kind body =>
            let body' := unroll_unit_loops_stmts_fuel fuel' body in
            match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
            | Some l, Some h, Some s =>
                if (0 <? s)%Z then
                  if (h <=? l)%Z then []
                  else if (h <=? l + s)%Z then subst_tix_stmts iv (TixConst l) body'
                  else [TsFor iv lo hi step kind body']
                else [TsFor iv lo hi step kind body']
            | _, _, _ => [TsFor iv lo hi step kind body']
            end
        | TsIf c tb eb =>
            [TsIf c (unroll_unit_loops_stmts_fuel fuel' tb)
                    (unroll_unit_loops_stmts_fuel fuel' eb)]
        | _ => [st]
        end) stmts
  end.

Definition pass_unroll_unit_loops (tp : tile_program) : tile_program :=
  tp_with_body tp
    (unroll_unit_loops_stmts_fuel (S (tile_stmts_depth (tp_body tp))) (tp_body tp)).

Local Lemma unroll_unit_loops_stmts_fuel_exact : forall fuel stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (unroll_unit_loops_stmts_fuel fuel stmts) = true.
Proof.
  induction fuel as [|fuel' IH]; intros stmts Hok; cbn; [exact Hok|].
  apply forallb_flat_map_true. intros st Hin.
  rewrite forallb_forall in Hok. specialize (Hok st Hin).
  destruct st; cbn in *; try reflexivity; try (rewrite Hok; reflexivity).
  - specialize (IH body Hok).
    destruct (tix_eval_const lo) as [l|];
    destruct (tix_eval_const hi) as [h|];
    destruct (tix_eval_const step) as [s|];
      cbn; try (rewrite IH; reflexivity).
    destruct (0 <? s)%Z; [|cbn; rewrite IH; reflexivity].
    destruct (h <=? l)%Z; [reflexivity|].
    destruct (h <=? l + s)%Z; [|cbn; rewrite IH; reflexivity].
    change (forallb tile_stmt_exact_okb (subst_tix_stmts iv (TixConst l)
              (unroll_unit_loops_stmts_fuel fuel' body)))
      with (tile_stmts_policy_okb TilePolicyExact
              (subst_tix_stmts iv (TixConst l)
                (unroll_unit_loops_stmts_fuel fuel' body))).
    rewrite subst_tix_stmts_preserves_exact. exact IH.
  - apply Bool.andb_true_iff in Hok as [Ht He].
    rewrite (IH then_b Ht), (IH else_b He). reflexivity.
Qed.

Theorem pass_unroll_unit_loops_preserves_policy : forall pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_unroll_unit_loops tp) = true.
Proof.
  intros pol tp H.
  unfold pass_unroll_unit_loops.
  apply tp_with_body_preserves_policy; [|exact H].
  intro stmts. apply unroll_unit_loops_stmts_fuel_exact.
Qed.

(** ** 3. Pass 2: Aligned Bound Specialization ([pass_specialize_aligned_bounds]) *)

Definition iv_bounds_env : Type := list (string * (Z * Z * Z)).
Definition let_expr_env : Type := list (string * tix_expr).

Fixpoint lookup_iv_bounds (benv : iv_bounds_env) (v : string) : option (Z * Z * Z) :=
  match benv with
  | [] => None
  | (u, b) :: rest => if String.eqb u v then Some b else lookup_iv_bounds rest v
  end.

Fixpoint lookup_let_expr (lenv : let_expr_env) (v : string) : option tix_expr :=
  match lenv with
  | [] => None
  | (u, e) :: rest => if String.eqb u v then Some e else lookup_let_expr rest v
  end.

Definition remove_str_assoc {A : Type} (v : string) (env : list (string * A))
    : list (string * A) :=
  filter (fun p => negb (String.eqb (fst p) v)) env.

Fixpoint tix_interval (benv : iv_bounds_env) (lenv : let_expr_env) (fuel : nat)
    (e : tix_expr) {struct fuel} : option (Z * Z) :=
  match fuel with
  | 0%nat =>
      match tix_eval_const e with
      | Some z => Some (z, z)
      | None => None
      end
  | S fuel' =>
      match e with
      | TixConst z => Some (z, z)
      | TixProgramId _ => None
      | TixVar v =>
          match lookup_let_expr lenv v with
          | Some e' => tix_interval benv lenv fuel' e'
          | None =>
              match lookup_iv_bounds benv v with
              | Some (lo, hi, step) =>
                  if (0 <? step)%Z && (lo <? hi)%Z then
                    let max_v := (lo + ((hi - 1 - lo) / step) * step)%Z in
                    Some (lo, max_v)
                  else None
              | None => None
              end
          end
      | TixAdd a b =>
          match tix_interval benv lenv fuel' a, tix_interval benv lenv fuel' b with
          | Some (al, ah), Some (bl, bh) => Some ((al + bl)%Z, (ah + bh)%Z)
          | _, _ => None
          end
      | TixSub a b =>
          match tix_interval benv lenv fuel' a, tix_interval benv lenv fuel' b with
          | Some (al, ah), Some (bl, bh) => Some ((al - bh)%Z, (ah - bl)%Z)
          | _, _ => None
          end
      | TixMul a b =>
          match tix_interval benv lenv fuel' a, tix_interval benv lenv fuel' b with
          | Some (al, ah), Some (bl, bh) =>
              let p1 := (al * bl)%Z in
              let p2 := (al * bh)%Z in
              let p3 := (ah * bl)%Z in
              let p4 := (ah * bh)%Z in
              Some (Z.min (Z.min p1 p2) (Z.min p3 p4),
                    Z.max (Z.max p1 p2) (Z.max p3 p4))
          | _, _ => None
          end
      | TixFloorDiv a b =>
          match tix_interval benv lenv fuel' a, tix_interval benv lenv fuel' b with
          | Some (al, ah), Some (bl, bh) =>
              if Z.eqb bl bh && (0 <? bl)%Z then
                Some (Z.div al bl, Z.div ah bl)
              else None
          | _, _ => None
          end
      | TixMin a b =>
          match tix_interval benv lenv fuel' a, tix_interval benv lenv fuel' b with
          | Some (al, ah), Some (bl, bh) => Some (Z.min al bl, Z.min ah bh)
          | _, _ => None
          end
      end
  end.

Fixpoint simplify_tix_env (benv : iv_bounds_env) (lenv : let_expr_env)
    (e : tix_expr) {struct e} : tix_expr :=
  let e1 :=
    match e with
    | TixConst _ | TixProgramId _ => e
    | TixVar v =>
        match lookup_let_expr lenv v with
        | Some (TixConst c) => TixConst c
        | _ => e
        end
    | TixAdd a b =>
        tix_simplify (TixAdd (simplify_tix_env benv lenv a)
                             (simplify_tix_env benv lenv b))
    | TixSub a b =>
        tix_simplify (TixSub (simplify_tix_env benv lenv a)
                             (simplify_tix_env benv lenv b))
    | TixMul a b =>
        tix_simplify (TixMul (simplify_tix_env benv lenv a)
                             (simplify_tix_env benv lenv b))
    | TixFloorDiv a b =>
        tix_simplify (TixFloorDiv (simplify_tix_env benv lenv a)
                                  (simplify_tix_env benv lenv b))
    | TixMin a b =>
        let a' := simplify_tix_env benv lenv a in
        let b' := simplify_tix_env benv lenv b in
        match tix_interval benv lenv 8%nat a', tix_interval benv lenv 8%nat b' with
        | Some (_, ah), Some (bl, _) =>
            if (ah <=? bl)%Z then a'
            else
              match tix_interval benv lenv 8%nat a', tix_interval benv lenv 8%nat b' with
              | Some (al, _), Some (_, bh) =>
                  if (bh <=? al)%Z then b' else tix_simplify (TixMin a' b')
              | _, _ => tix_simplify (TixMin a' b')
              end
        | _, _ => tix_simplify (TixMin a' b')
        end
    end in
  match tix_interval benv lenv 8%nat e1 with
  | Some (lo, hi) => if Z.eqb lo hi then TixConst lo else e1
  | None => e1
  end.

Definition eval_cmp_interval (op : tile_cmp_op) (l r : Z * Z) : option bool :=
  let '(ll, lh) := l in
  let '(rl, rh) := r in
  match op with
  | TcmpLt => if (lh <? rl)%Z then Some true else if (rh <=? ll)%Z then Some false else None
  | TcmpLe => if (lh <=? rl)%Z then Some true else if (rh <? ll)%Z then Some false else None
  | TcmpGt => if (rh <? ll)%Z then Some true else if (lh <=? rl)%Z then Some false else None
  | TcmpGe => if (rh <=? ll)%Z then Some true else if (lh <? rl)%Z then Some false else None
  | TcmpEq =>
      if Z.eqb ll lh && Z.eqb rl rh && Z.eqb ll rl then Some true
      else if (lh <? rl)%Z || (rh <? ll)%Z then Some false
      else None
  | TcmpNe =>
      if (lh <? rl)%Z || (rh <? ll)%Z then Some true
      else if Z.eqb ll lh && Z.eqb rl rh && Z.eqb ll rl then Some false
      else None
  end.

Fixpoint eval_cond_env (benv : iv_bounds_env) (lenv : let_expr_env) (c : tile_cond)
    : option bool :=
  match c with
  | TcondCmp op l r =>
      let l' := simplify_tix_env benv lenv l in
      let r' := simplify_tix_env benv lenv r in
      match tix_interval benv lenv 8%nat l', tix_interval benv lenv 8%nat r' with
      | Some il, Some ir => eval_cmp_interval op il ir
      | _, _ => None
      end
  | TcondAnd a b =>
      match eval_cond_env benv lenv a, eval_cond_env benv lenv b with
      | Some false, _ | _, Some false => Some false
      | Some true, Some true => Some true
      | _, _ => None
      end
  | TcondOr a b =>
      match eval_cond_env benv lenv a, eval_cond_env benv lenv b with
      | Some true, _ | _, Some true => Some true
      | Some false, Some false => Some false
      | _, _ => None
      end
  end.

Fixpoint simplify_cond_env (benv : iv_bounds_env) (lenv : let_expr_env) (c : tile_cond)
    : tile_cond :=
  match c with
  | TcondCmp op l r =>
      TcondCmp op (simplify_tix_env benv lenv l) (simplify_tix_env benv lenv r)
  | TcondAnd a b =>
      let a' := simplify_cond_env benv lenv a in
      let b' := simplify_cond_env benv lenv b in
      match eval_cond_env benv lenv a', eval_cond_env benv lenv b' with
      | Some true, _ => b'
      | _, Some true => a'
      | _, _ => TcondAnd a' b'
      end
  | TcondOr a b =>
      let a' := simplify_cond_env benv lenv a in
      let b' := simplify_cond_env benv lenv b in
      match eval_cond_env benv lenv a', eval_cond_env benv lenv b' with
      | Some false, _ => b'
      | _, Some false => a'
      | _, _ => TcondOr a' b'
      end
  end.

Fixpoint stmts_has_acc_mode_iv_stmt (iv : string) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_has_acc_mode_iv_stmt iv s || any rest
    end in
  match st with
  | TsContraction _ _ _ _ _ _ _ _ (TamOnLoopIv iv') _ => String.eqb iv' iv
  | TsFor iv' _ _ _ _ body =>
      if String.eqb iv' iv then false else any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_has_acc_mode_iv (iv : string) (stmts : list tile_stmt) : bool :=
  existsb (stmts_has_acc_mode_iv_stmt iv) stmts.

Fixpoint collect_let_vars_stmt (st : tile_stmt) {struct st} : list string :=
  let fix go (xs : list tile_stmt) {struct xs} : list string :=
    match xs with
    | [] => []
    | s :: rest => collect_let_vars_stmt s ++ go rest
    end in
  match st with
  | TsLet v _ => [v]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_let_vars_stmts (stmts : list tile_stmt) : list string :=
  flat_map collect_let_vars_stmt stmts.

Fixpoint remove_str_assocs {A : Type} (vs : list string) (env : list (string * A))
    : list (string * A) :=
  match vs with
  | [] => env
  | v :: rest => remove_str_assocs rest (remove_str_assoc v env)
  end.

Fixpoint spec_bounds_stmts_fuel (fuel : nat) (drop_const : bool) (benv : iv_bounds_env)
    (lenv : let_expr_env) (stmts : list tile_stmt) {struct fuel} : list tile_stmt :=
  match fuel with
  | 0%nat => stmts
  | S fuel' =>
      let fix go (xs : list tile_stmt) (le : let_expr_env) {struct xs}
          : list tile_stmt :=
        match xs with
        | [] => []
        | st :: rest =>
            match st with
            | TsLet v e =>
                let e' := simplify_tix_env benv le e in
                let le' := (v, e') :: remove_str_assoc v le in
                match e' with
                | TixConst _ =>
                    if drop_const && negb (stmts_has_acc_mode_iv v rest) then
                      go rest le'
                    else
                      TsLet v e' :: go rest le'
                | _ => TsLet v e' :: go rest le'
                end
            | TsFor iv lo hi step kind body =>
                let lo' := simplify_tix_env benv le lo in
                let hi' := simplify_tix_env benv le hi in
                let step' := simplify_tix_env benv le step in
                let benv_sub := remove_str_assoc iv benv in
                let le_sub := remove_str_assoc iv le in
                let benv_in :=
                  match tix_eval_const lo', tix_eval_const hi', tix_eval_const step' with
                  | Some l, Some h, Some s =>
                      if (0 <? s)%Z && (l <? h)%Z then (iv, (l, h, s)) :: benv_sub
                      else benv_sub
                  | _, _, _ => benv_sub
                  end in
                let body' := spec_bounds_stmts_fuel fuel' true benv_in le_sub body in
                TsFor iv lo' hi' step' kind body' :: go rest le
            | TsIf c tb eb =>
                let c' := simplify_cond_env benv le c in
                match eval_cond_env benv le c' with
                | Some true =>
                    let le_after := remove_str_assocs (collect_let_vars_stmts tb) le in
                    spec_bounds_stmts_fuel fuel' false benv le tb ++ go rest le_after
                | Some false =>
                    let le_after := remove_str_assocs (collect_let_vars_stmts eb) le in
                    spec_bounds_stmts_fuel fuel' false benv le eb ++ go rest le_after
                | None =>
                    let le_after :=
                      remove_str_assocs
                        (collect_let_vars_stmts tb ++ collect_let_vars_stmts eb) le in
                    TsIf c' (spec_bounds_stmts_fuel fuel' false benv le tb)
                            (spec_bounds_stmts_fuel fuel' false benv le eb)
                      :: go rest le_after
                end
            | _ =>
                map_tix_flat_stmt (simplify_tix_env benv le) st :: go rest le
            end
        end in
      go stmts lenv
  end.

Definition pass_specialize_aligned_bounds (tp : tile_program) : tile_program :=
  tp_with_body tp
    (spec_bounds_stmts_fuel (S (tile_stmts_depth (tp_body tp))) true [] [] (tp_body tp)).

Local Lemma spec_bounds_stmts_fuel_exact : forall fuel drop_const benv lenv stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (spec_bounds_stmts_fuel fuel drop_const benv lenv stmts) = true.
Proof.
  induction fuel as [|fuel' IH]; intros drop_const benv lenv stmts Hok; cbn; [exact Hok|].
  revert lenv Hok.
  induction stmts as [|st rest IHr]; intros lenv Hok; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hst Hrest].
  destruct st;
    try (cbn [forallb]; rewrite map_tix_flat_stmt_exact, Hst; exact (IHr lenv Hrest)).
  - cbn in *. destruct (simplify_tix_env benv lenv expr); cbn;
      try exact (IHr _ Hrest).
    destruct (drop_const && negb (stmts_has_acc_mode_iv iv rest)); cbn; exact (IHr _ Hrest).
  - cbn in *. rewrite (IH true _ _ body Hst). cbn. exact (IHr lenv Hrest).
  - cbn in *. apply Bool.andb_true_iff in Hst as [Htb Heb].
    destruct (eval_cond_env benv lenv (simplify_cond_env benv lenv cond)) as [[|]|]; cbn.
    + apply forallb_app_true; [exact (IH false _ _ then_b Htb) | exact (IHr _ Hrest)].
    + apply forallb_app_true; [exact (IH false _ _ else_b Heb) | exact (IHr _ Hrest)].
    + rewrite (IH false _ _ then_b Htb), (IH false _ _ else_b Heb). cbn. exact (IHr _ Hrest).
Qed.

Theorem pass_specialize_aligned_bounds_preserves_policy : forall pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_specialize_aligned_bounds tp) = true.
Proof.
  intros pol tp H.
  unfold pass_specialize_aligned_bounds.
  apply tp_with_body_preserves_policy; [|exact H].
  intro stmts. apply spec_bounds_stmts_fuel_exact.
Qed.

(** ** 4. Pass 3: Reuse Loop Order Selection ([pass_select_reuse_loop_order]) *)

Fixpoint collect_contraction_banks_stmt (st : tile_stmt) {struct st} : list Z :=
  let fix go (xs : list tile_stmt) {struct xs} : list Z :=
    match xs with
    | [] => []
    | s :: rest => collect_contraction_banks_stmt s ++ go rest
    end in
  match st with
  | TsContraction b _ _ _ _ _ _ _ _ _ => [b]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition count_distinct_contraction_banks (stmts : list tile_stmt) : nat :=
  length (dedup_z (flat_map collect_contraction_banks_stmt stmts)).

Definition ref_tid_opt (r : tile_ref) : option nat :=
  match tr_id r with
  | TbrTile t _ => Some t
  | _ => None
  end.

Definition ref_uses_any_tid (tids : list nat) (r : tile_ref) : bool :=
  match tr_id r with
  | TbrTile t _ => nat_in_list t tids
  | _ => false
  end.

Fixpoint collect_iv_tids_pass_stmt (iv_vars : list string) (tids : list nat)
    (st : tile_stmt) {struct st} : list nat :=
  let fix go (xs : list tile_stmt) (acc : list nat) {struct xs} : list nat :=
    match xs with
    | [] => acc
    | s :: rest => go rest (collect_iv_tids_pass_stmt iv_vars acc s)
    end in
  let add_if (dst : tile_ref) (cond : bool) (acc : list nat) : list nat :=
    if cond then
      match ref_tid_opt dst with
      | Some t => if nat_in_list t acc then acc else t :: acc
      | None => acc
      end
    else acc in
  match st with
  | TsFor _ _ _ _ _ body => go body tids
  | TsIf _ tb eb => go eb (go tb tids)
  | TsHbmLoad dst src _ _ _ =>
      add_if dst (tile_ref_has_any_var iv_vars src || ref_uses_any_tid tids src) tids
  | TsTranspose _ _ dst src _ _ _ _ =>
      add_if dst (tile_ref_has_any_var iv_vars src || ref_uses_any_tid tids src) tids
  | TsElemBinary dst lhs rhs _ _ =>
      add_if dst (ref_uses_any_tid tids lhs || ref_uses_any_tid tids rhs ||
                  tile_ref_has_any_var iv_vars lhs || tile_ref_has_any_var iv_vars rhs) tids
  | TsElemScalar dst src _ c0 op1_opt _ _ =>
      add_if dst (ref_uses_any_tid tids src || tile_ref_has_any_var iv_vars src ||
                  tile_scalar_has_any_var iv_vars c0 ||
                  match c0 with TscRef r => ref_uses_any_tid tids r | _ => false end ||
                  match op1_opt with
                  | Some (_, c1) => tile_scalar_has_any_var iv_vars c1 ||
                                    match c1 with TscRef r => ref_uses_any_tid tids r | _ => false end
                  | None => false
                  end) tids
  | TsElemLut dst src _ _ _ _ _
  | TsElemUnaryExact dst src _ _ _ | TsBroadcastRow dst src _ _ _
  | TsRowReduce dst src _ _ _ _ =>
      add_if dst (ref_uses_any_tid tids src || tile_ref_has_any_var iv_vars src) tids
  | _ => tids
  end.

Definition collect_iv_tids_stmts (iv_vars : list string) (stmts : list tile_stmt)
    : list nat :=
  let pass1 := fold_left (collect_iv_tids_pass_stmt iv_vars) stmts [] in
  let pass2 := fold_left (collect_iv_tids_pass_stmt iv_vars) stmts pass1 in
  fold_left (collect_iv_tids_pass_stmt iv_vars) stmts pass2.

Fixpoint stmts_has_transpose_dep_stmt (iv_vars : list string) (iv_tids : list nat)
    (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_has_transpose_dep_stmt iv_vars iv_tids s || any rest
    end in
  match st with
  | TsTranspose _ _ _ src _ _ _ _ =>
      tile_ref_has_any_var iv_vars src || ref_uses_any_tid iv_tids src
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_has_transpose_dep (iv_vars : list string) (iv_tids : list nat)
    (stmts : list tile_stmt) : bool :=
  existsb (stmts_has_transpose_dep_stmt iv_vars iv_tids) stmts.

(** Split [outer_body] into [(pre_lets, TsFor iv2 lo2 hi2 s2 TlkParallel inner_body)]
    when [outer_body] consists strictly of [TsLet]s followed by a single parallel loop. *)
Fixpoint match_pre_lets_then_par_loop (stmts : list tile_stmt)
    : option (list tile_stmt * (string * tix_expr * tix_expr * tix_expr * list tile_stmt)) :=
  match stmts with
  | [TsFor iv2 lo2 hi2 s2 TlkParallel inner_body] =>
      Some ([], (iv2, lo2, hi2, s2, inner_body))
  | TsLet v e :: rest =>
      match match_pre_lets_then_par_loop rest with
      | Some (lets, inner) => Some (TsLet v e :: lets, inner)
      | None => None
      end
  | _ => None
  end.

(** Partition leading [TsLet]s of [inner_body] into [(iv2_only_lets, rest_inner)]
    where [iv2_only_lets] neither reference [forbidden] nor capture/shadow [no_capture]. *)
Fixpoint split_pullable_lets (forbidden no_capture : list string) (stmts : list tile_stmt)
    : list tile_stmt * list tile_stmt :=
  match stmts with
  | TsLet v e :: rest =>
      if tix_has_any_var forbidden e || str_in_list v no_capture then
        let '(pulled, kept) :=
          split_pullable_lets (v :: forbidden) (v :: tix_free_vars e ++ no_capture) rest in
        (pulled, TsLet v e :: kept)
      else
        let '(pulled, kept) := split_pullable_lets forbidden no_capture rest in
        (TsLet v e :: pulled, kept)
  | _ => ([], stmts)
  end.

Local Lemma match_pre_lets_then_par_loop_exact :
  forall stmts lets iv2 lo2 hi2 s2 inner,
    match_pre_lets_then_par_loop stmts = Some (lets, (iv2, lo2, hi2, s2, inner)) ->
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb lets = true /\
    forallb tile_stmt_exact_okb inner = true.
Proof.
  induction stmts as [|s rest IH]; intros lets iv2 lo2 hi2 s2 inner Hm Hok;
    [discriminate|].
  destruct s; cbn in Hm; try discriminate.
  - destruct (match_pre_lets_then_par_loop rest) as [[l0 [[[[iv' lo'] hi'] s'] in']]|];
      [|discriminate].
    injection Hm as <- <- <- <- <- <-.
    cbn in Hok.
    destruct (IH l0 iv' lo' hi' s' in' eq_refl Hok) as [Hl Hi].
    split; [cbn; exact Hl | exact Hi].
  - destruct kind, rest; try discriminate.
    injection Hm as <- <- <- <- <- <-.
    cbn in Hok. rewrite Bool.andb_true_r in Hok.
    split; [reflexivity | exact Hok].
Qed.

Local Lemma split_pullable_lets_exact : forall forbidden no_capture stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  let '(pulled, kept) := split_pullable_lets forbidden no_capture stmts in
  forallb tile_stmt_exact_okb pulled = true /\
  forallb tile_stmt_exact_okb kept = true.
Proof.
  intros forbidden no_capture stmts. revert forbidden no_capture.
  induction stmts as [|s rest IH]; intros forbidden no_capture Hok; cbn in *;
    [split; reflexivity|].
  destruct s; cbn in *; try (split; [reflexivity | exact Hok]).
  destruct (tix_has_any_var forbidden expr || str_in_list iv no_capture).
  - specialize (IH (iv :: forbidden) (iv :: tix_free_vars expr ++ no_capture) Hok).
    destruct (split_pullable_lets (iv :: forbidden) (iv :: tix_free_vars expr ++ no_capture) rest)
      as [p k].
    destruct IH as [Hp Hk]. split; [exact Hp | cbn; exact Hk].
  - specialize (IH forbidden no_capture Hok).
    destruct (split_pullable_lets forbidden no_capture rest) as [p k].
    destruct IH as [Hp Hk]. split; [cbn; exact Hp | exact Hk].
Qed.

Fixpoint find_first_contraction_geom (stmts : list tile_stmt)
    : option (nat * nat * nat * tile_dtype) :=
  let fix go_stmt (st : tile_stmt) {struct st} : option (nat * nat * nat * tile_dtype) :=
    let fix go_list (xs : list tile_stmt) {struct xs} : option (nat * nat * nat * tile_dtype) :=
      match xs with
      | [] => None
      | s :: r =>
          match go_stmt s with
          | Some g => Some g
          | None => go_list r
          end
      end in
    match st with
    | TsContraction _ _ _ _ m k n dt _ _ => Some (m, k, n, dt)
    | TsFor _ _ _ _ _ body => go_list body
    | TsIf _ tb eb =>
        match go_list tb with
        | Some g => Some g
        | None => go_list eb
        end
    | _ => None
    end in
  match stmts with
  | [] => None
  | s :: rest =>
      match go_stmt s with
      | Some g => Some g
      | None => find_first_contraction_geom rest
      end
  end.

Fixpoint find_reduce_k_trip (stmts : list tile_stmt) : Z :=
  match stmts with
  | [] => 1%Z
  | TsFor _ lo hi step TlkReduce _ :: rest =>
      match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
      | Some 0%Z, Some kt, Some 1%Z =>
          if (2 <=? kt)%Z && (kt <=? 32)%Z then kt
          else find_reduce_k_trip rest
      | _, _, _ => find_reduce_k_trip rest
      end
  | _ :: rest => find_reduce_k_trip rest
  end.

Fixpoint pick_cost_sb (cands : list (nat * nat)) (t_o t_i max_so : nat) : nat * nat :=
  match cands with
  | [] => (1%nat, 1%nat)
  | (so, si) :: rest =>
      if Nat.leb so max_so &&
         Nat.eqb (Nat.modulo t_o so) 0%nat &&
         Nat.eqb (Nat.modulo t_i si) 0%nat &&
         Nat.leb (so * si) 8%nat then
        (so, si)
      else pick_cost_sb rest t_o t_i max_so
  end.

(** Analytical HBM traffic model for [(mi, ni)] vs [(ni, mi)] when [rhs] K-strip
    fits in SBUF and P4c cannot already hold the entire [rhs] matrix. *)
Definition cost_model_prefer_swap (caps : tile_target_caps) (t1 t2 : Z)
    (inner_body : list tile_stmt) : bool :=
  let k_tiles := find_reduce_k_trip inner_body in
  if (2 <=? k_tiles)%Z && (k_tiles <=? 32)%Z && (1 <=? t1)%Z && (2 <=? t2)%Z then
    match find_first_contraction_geom inner_body with
    | Some (m_tile, _, n_tile, in_dt) =>
        let dt_b := tile_dtype_bytes in_dt in
        let p4c_cap := (ttc_scratchpad_bytes caps / 3)%Z in
        let sbuf_half := (ttc_scratchpad_bytes caps / 2)%Z in
        let b_whole_sbuf := (k_tiles * t2 * Z.of_nat n_tile * dt_b)%Z in
        let b_strip_1 := (k_tiles * Z.of_nat n_tile * dt_b)%Z in
        if (b_whole_sbuf <=? p4c_cap)%Z || negb (b_strip_1 <=? p4c_cap)%Z then false
        else
          let max_un :=
            if ((4 * b_strip_1) <=? sbuf_half)%Z then 4%nat
            else if ((2 * b_strip_1) <=? sbuf_half)%Z then 2%nat
            else 1%nat in
          let t1_nat := Z.to_nat t1 in
          let t2_nat := Z.to_nat t2 in
          let '(um_m, _) :=
            pick_cost_sb
              [(2%nat, 4%nat); (4%nat, 2%nat); (2%nat, 2%nat);
               (1%nat, 4%nat); (4%nat, 1%nat); (1%nat, 2%nat); (2%nat, 1%nat)]
              t1_nat t2_nat 4%nat in
          let '(un_n, _) :=
            pick_cost_sb
              [(4%nat, 2%nat); (2%nat, 4%nat); (2%nat, 2%nat);
               (4%nat, 1%nat); (1%nat, 4%nat); (2%nat, 1%nat); (1%nat, 2%nat)]
              t2_nat t1_nat max_un in
          let m_groups := Z.of_nat (Nat.div t1_nat (Nat.max 1%nat um_m)) in
          let n_groups := Z.of_nat (Nat.div t2_nat (Nat.max 1%nat un_n)) in
          let bytes_a := (t1 * Z.of_nat m_tile)%Z in
          let bytes_b := (t2 * Z.of_nat n_tile)%Z in
          let traffic_m := (bytes_a + m_groups * bytes_b)%Z in
          let traffic_n := (n_groups * bytes_a + bytes_b)%Z in
          (bytes_a <? bytes_b)%Z && (traffic_n <? traffic_m)%Z
    | None => false
    end
  else false.

Fixpoint select_reuse_loop_order_stmts_fuel (fuel : nat) (caps : tile_target_caps)
    (stmts : list tile_stmt) {struct fuel} : list tile_stmt :=
  match fuel with
  | 0%nat => stmts
  | S fuel' =>
      map (fun st =>
        match st with
        | TsFor iv1 lo1 hi1 s1 TlkParallel outer_body =>
            let outer_body' := select_reuse_loop_order_stmts_fuel fuel' caps outer_body in
            if ttc_supports_nd_tiles caps then
              match match_pre_lets_then_par_loop outer_body' with
              | Some (pre_lets, (iv2, lo2, hi2, s2, inner_body)) =>
                  let pre_let_vars := collect_let_vars_flat pre_lets in
                  let iv1_forb := iv1 :: pre_let_vars in
                  let has_cont := existsb tile_stmt_has_contraction inner_body in
                  let n_cont := count_distinct_contraction_banks inner_body in
                  let iv1_vars := collect_dep_vars_stmts [iv1] (pre_lets ++ inner_body) in
                  let iv1_tids := collect_iv_tids_stmts iv1_vars inner_body in
                  let has_lhs_tr := stmts_has_transpose_dep iv1_vars iv1_tids inner_body in
                  let trip_ok :=
                    match loop_trip_const lo1 hi1 s1, loop_trip_const lo2 hi2 s2 with
                    | Some t1, Some t2 => (t2 <=? t1)%Z
                    | _, _ => false
                    end in
                  let cost_swap :=
                    match loop_trip_const lo1 hi1 s1, loop_trip_const lo2 hi2 s2 with
                    | Some t1, Some t2 => cost_model_prefer_swap caps t1 t2 inner_body
                    | _, _ => false
                    end in
                  let bounds2_indep :=
                    negb (tix_has_any_var iv1_forb lo2 ||
                          tix_has_any_var iv1_forb hi2 ||
                          tix_has_any_var iv1_forb s2) in
                  let bounds1_indep :=
                    negb (tix_has_var iv2 lo1 ||
                          tix_has_var iv2 hi1 ||
                          tix_has_var iv2 s1) in
                  let pre_lets_ok :=
                    negb (tile_stmts_has_any_var [iv2] pre_lets) &&
                    negb (str_in_list iv2 pre_let_vars) in
                  let should_swap :=
                    negb (String.eqb iv1 iv2) &&
                    has_cont &&
                    bounds2_indep && bounds1_indep && pre_lets_ok &&
                    ((2 <=? n_cont)%nat || (negb has_lhs_tr && trip_ok) || cost_swap) in
                  if should_swap then
                    let no_capture :=
                      iv1 :: iv2 :: pre_let_vars ++
                      tix_free_vars lo1 ++ tix_free_vars hi1 ++ tix_free_vars s1 ++
                      lets_free_vars pre_lets in
                    let '(iv2_lets, rem_inner) :=
                      split_pullable_lets iv1_forb no_capture inner_body in
                    TsFor iv2 lo2 hi2 s2 TlkParallel
                      (iv2_lets ++ [TsFor iv1 lo1 hi1 s1 TlkParallel (pre_lets ++ rem_inner)])
                  else
                    TsFor iv1 lo1 hi1 s1 TlkParallel outer_body'
              | None => TsFor iv1 lo1 hi1 s1 TlkParallel outer_body'
              end
            else
              TsFor iv1 lo1 hi1 s1 TlkParallel outer_body'
        | TsFor iv lo hi s kind body =>
            TsFor iv lo hi s kind (select_reuse_loop_order_stmts_fuel fuel' caps body)
        | TsIf c tb eb =>
            TsIf c (select_reuse_loop_order_stmts_fuel fuel' caps tb)
                   (select_reuse_loop_order_stmts_fuel fuel' caps eb)
        | _ => st
        end) stmts
  end.

Definition pass_select_reuse_loop_order (caps : tile_target_caps) (tp : tile_program)
    : tile_program :=
  tp_with_body tp
    (select_reuse_loop_order_stmts_fuel (S (tile_stmts_depth (tp_body tp))) caps (tp_body tp)).

Local Lemma select_reuse_loop_order_stmts_fuel_exact : forall fuel caps stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (select_reuse_loop_order_stmts_fuel fuel caps stmts) = true.
Proof.
  induction fuel as [|fuel' IH]; intros caps stmts Hok; cbn; [exact Hok|].
  induction stmts as [|st rest IHr]; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hst Hrest].
  apply Bool.andb_true_iff. split; [|exact (IHr Hrest)].
  destruct st; cbn in *; try exact Hst.
  - specialize (IH caps body Hst).
    destruct kind; cbn; try exact IH.
    destruct (ttc_supports_nd_tiles caps); cbn; [|exact IH].
    destruct (match_pre_lets_then_par_loop (select_reuse_loop_order_stmts_fuel fuel' caps body))
      as [[pre_lets [[[[iv2 lo2] hi2] s2] inner_body]]|] eqn:Hm; cbn; [|exact IH].
    destruct (_ && _); cbn; [|exact IH].
    apply match_pre_lets_then_par_loop_exact in Hm; [|exact IH].
    destruct Hm as [Hpl Hin].
    pose proof (split_pullable_lets_exact
                  (iv :: collect_let_vars_flat pre_lets)
                  (iv :: iv2 :: collect_let_vars_flat pre_lets ++
                   tix_free_vars lo ++ tix_free_vars hi ++ tix_free_vars step ++
                   lets_free_vars pre_lets)
                  inner_body Hin) as Hsp.
    destruct (split_pullable_lets
                (iv :: collect_let_vars_flat pre_lets)
                (iv :: iv2 :: collect_let_vars_flat pre_lets ++
                 tix_free_vars lo ++ tix_free_vars hi ++ tix_free_vars step ++
                 lets_free_vars pre_lets)
                inner_body) as [iv2_lets rem_inner].
    destruct Hsp as [Hpulled Hkept].
    apply forallb_app_true; [exact Hpulled|].
    cbn. rewrite Bool.andb_true_r.
    apply forallb_app_true; [exact Hpl | exact Hkept].
  - apply Bool.andb_true_iff in Hst as [Ht He].
    rewrite (IH caps then_b Ht), (IH caps else_b He). reflexivity.
Qed.

Theorem pass_select_reuse_loop_order_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_select_reuse_loop_order caps tp) = true.
Proof.
  intros caps pol tp H.
  unfold pass_select_reuse_loop_order.
  apply tp_with_body_preserves_policy; [|exact H].
  intro stmts. apply select_reuse_loop_order_stmts_fuel_exact.
Qed.

(** ** 4b. Pass 8 (also invoked early before Pass 4): Scoped Allocation Sinking
           ([pass_sink_allocs]) *)

(** Split [tail] around a unique [TsFor] statement using [tid] (never a [TsIf])
    followed by a flat [TsFreeTile tid], with no other statement in [tail] using [tid]. *)
Fixpoint split_unique_for_for_tid (tid : nat) (tail : list tile_stmt)
    : option (list tile_stmt * (string * tix_expr * tix_expr * tix_expr * tile_loop_kind * list tile_stmt) * list tile_stmt) :=
  match tail with
  | [] => None
  | (TsFor iv lo hi step kind body as s) :: rest =>
      if tile_stmts_uses_tid tid body then
        let rest_no_free := filter (fun x => negb (stmt_is_free_tid tid x)) rest in
        if existsb (stmt_is_free_tid tid) rest &&
           negb (tile_stmts_uses_tid tid rest_no_free) &&
           negb (tile_stmts_allocs_tid tid body) &&
           negb (tile_stmts_frees_tid tid body) then
          Some ([], (iv, lo, hi, step, kind, body), rest_no_free)
        else None
      else
        match split_unique_for_for_tid tid rest with
        | Some (pre, fl, post) => Some (s :: pre, fl, post)
        | None => None
        end
  | s :: rest =>
      if tile_stmt_uses_tid tid s then None
      else
        match split_unique_for_for_tid tid rest with
        | Some (pre, fl, post) => Some (s :: pre, fl, post)
        | None => None
        end
  end.

Fixpoint split_unique_for_for_accum (bank : Z) (tail : list tile_stmt)
    : option (list tile_stmt * (string * tix_expr * tix_expr * tix_expr * tile_loop_kind * list tile_stmt) * list tile_stmt) :=
  match tail with
  | [] => None
  | (TsFor iv lo hi step kind body as s) :: rest =>
      if tile_stmts_uses_accum_bank bank body then
        if negb (tile_stmts_uses_accum_bank bank rest) &&
           negb (existsb (stmt_is_alloc_accum_bank bank) body) then
          Some ([], (iv, lo, hi, step, kind, body), rest)
        else None
      else
        match split_unique_for_for_accum bank rest with
        | Some (pre, fl, post) => Some (s :: pre, fl, post)
        | None => None
        end
  | s :: rest =>
      if tile_stmt_uses_accum_bank bank s then None
      else
        match split_unique_for_for_accum bank rest with
        | Some (pre, fl, post) => Some (s :: pre, fl, post)
        | None => None
        end
  end.

Fixpoint sink_one_alloc_flat (prefix rest : list tile_stmt) : option (list tile_stmt) :=
  match rest with
  | [] => None
  | (TsAllocTile tid name p fdims dt zeroed as st) :: tail =>
      (* NEVER sink [zeroed = true] or loop-carried tiles into a [TsFor]! *)
      if negb zeroed && negb (tile_stmts_uses_tid tid prefix) then
        match split_unique_for_for_tid tid tail with
        | Some (mid_pre, (iv, lo, hi, step, kind, body), mid_post) =>
            if tile_first_use_is_full_write tid body then
              let body' := st :: body ++ [TsFreeTile tid] in
              Some (prefix ++ mid_pre ++ [TsFor iv lo hi step kind body'] ++ mid_post)
            else sink_one_alloc_flat (prefix ++ [st]) tail
        | None => sink_one_alloc_flat (prefix ++ [st]) tail
        end
      else sink_one_alloc_flat (prefix ++ [st]) tail
  | (TsAllocAccum bank name p f as st) :: tail =>
      if negb (tile_stmts_uses_accum_bank bank prefix) then
        match split_unique_for_for_accum bank tail with
        | Some (mid_pre, (iv, lo, hi, step, TlkParallel, body), mid_post) =>
            let body' := st :: body in
            Some (prefix ++ mid_pre ++ [TsFor iv lo hi step TlkParallel body'] ++ mid_post)
        | _ => sink_one_alloc_flat (prefix ++ [st]) tail
        end
      else sink_one_alloc_flat (prefix ++ [st]) tail
  | st :: tail => sink_one_alloc_flat (prefix ++ [st]) tail
  end.

Fixpoint sink_allocs_flat_iter (iters : nat) (stmts : list tile_stmt) : list tile_stmt :=
  match iters with
  | 0%nat => stmts
  | S iters' =>
      match sink_one_alloc_flat [] stmts with
      | Some stmts' => sink_allocs_flat_iter iters' stmts'
      | None => stmts
      end
  end.

Fixpoint sink_allocs_stmts_fuel (fuel : nat) (stmts : list tile_stmt)
    {struct fuel} : list tile_stmt :=
  match fuel with
  | 0%nat => stmts
  | S fuel' =>
      let stmts1 := sink_allocs_flat_iter (length stmts) stmts in
      map (fun st =>
        match st with
        | TsFor iv lo hi step kind body =>
            TsFor iv lo hi step kind (sink_allocs_stmts_fuel fuel' body)
        | TsIf c tb eb =>
            TsIf c (sink_allocs_stmts_fuel fuel' tb) (sink_allocs_stmts_fuel fuel' eb)
        | _ => st
        end) stmts1
  end.

Definition pass_sink_allocs (caps : tile_target_caps) (tp : tile_program) : tile_program :=
  if negb (ttc_allow_scoped_allocs caps) then tp
  else
    tp_with_body tp
      (sink_allocs_stmts_fuel (S (tile_stmts_depth (tp_body tp))) (tp_body tp)).

Local Lemma forallb_filter_true : forall {A : Type} (p q : A -> bool) xs,
  forallb p xs = true ->
  forallb p (filter q xs) = true.
Proof.
  intros A p q xs H.
  rewrite forallb_forall in H |- *.
  intros x Hx. apply filter_In in Hx as [Hin _]. apply H. exact Hin.
Qed.

Local Lemma split_unique_for_for_tid_exact :
  forall tid tail pre iv lo hi step kind body post,
    split_unique_for_for_tid tid tail = Some (pre, (iv, lo, hi, step, kind, body), post) ->
    forallb tile_stmt_exact_okb tail = true ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros tid tail.
  induction tail as [|s rest IH];
    intros pre iv lo hi step kind body post Hsp Hok; cbn in Hsp; [discriminate|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  assert (Hstep :
    match split_unique_for_for_tid tid rest with
    | Some (p0, fl0, q0) => Some (s :: p0, fl0, q0)
    | None => None
    end = Some (pre, (iv, lo, hi, step, kind, body), post) ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Hm.
    destruct (split_unique_for_for_tid tid rest) as [[[p0 [[[[[i0 l0] h0] s0] k0] b0]] q0]|];
      [|discriminate].
    injection Hm as <- <- <- <- <- <- <- <-.
    destruct (IH p0 i0 l0 h0 s0 k0 b0 q0 eq_refl Hr) as [Hp [Hb Hq]].
    split; [cbn; rewrite Hs, Hp; reflexivity | split; [exact Hb | exact Hq]]. }
  destruct s;
    try (destruct (tile_stmt_uses_tid tid _); [discriminate | exact (Hstep Hsp)]).
  destruct (tile_stmts_uses_tid tid body0); [|exact (Hstep Hsp)].
  destruct (_ && _ && _ && _); [|discriminate].
  injection Hsp as <- <- <- <- <- <- <- <-.
  split; [reflexivity | split; [exact Hs | apply forallb_filter_true; exact Hr]].
Qed.

Local Lemma split_unique_for_for_accum_exact :
  forall bank tail pre iv lo hi step kind body post,
    split_unique_for_for_accum bank tail = Some (pre, (iv, lo, hi, step, kind, body), post) ->
    forallb tile_stmt_exact_okb tail = true ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros bank tail.
  induction tail as [|s rest IH];
    intros pre iv lo hi step kind body post Hsp Hok; cbn in Hsp; [discriminate|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  assert (Hstep :
    match split_unique_for_for_accum bank rest with
    | Some (p0, fl0, q0) => Some (s :: p0, fl0, q0)
    | None => None
    end = Some (pre, (iv, lo, hi, step, kind, body), post) ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Hm.
    destruct (split_unique_for_for_accum bank rest) as [[[p0 [[[[[i0 l0] h0] s0] k0] b0]] q0]|];
      [|discriminate].
    injection Hm as <- <- <- <- <- <- <- <-.
    destruct (IH p0 i0 l0 h0 s0 k0 b0 q0 eq_refl Hr) as [Hp [Hb Hq]].
    split; [cbn; rewrite Hs, Hp; reflexivity | split; [exact Hb | exact Hq]]. }
  destruct s;
    try (destruct (tile_stmt_uses_accum_bank bank _); [discriminate | exact (Hstep Hsp)]).
  destruct (tile_stmts_uses_accum_bank bank body0); [|exact (Hstep Hsp)].
  destruct (_ && _); [|discriminate].
  injection Hsp as <- <- <- <- <- <- <- <-.
  split; [reflexivity | split; [exact Hs | exact Hr]].
Qed.

Local Lemma sink_one_alloc_flat_exact : forall prefix rest out,
  forallb tile_stmt_exact_okb prefix = true ->
  forallb tile_stmt_exact_okb rest = true ->
  sink_one_alloc_flat prefix rest = Some out ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros prefix rest. revert prefix.
  induction rest as [|st tail IH]; intros prefix out Hpre Hrest H;
    cbn in H; [discriminate|].
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  destruct st;
    try exact (IH (prefix ++ [_]) out Hpref_st Htail H).
  - destruct (negb zeroed && negb (tile_stmts_uses_tid tid prefix));
      [|exact (IH (prefix ++ [_]) out Hpref_st Htail H)].
    destruct (split_unique_for_for_tid tid tail)
      as [[[mp [[[[[iv lo] hi] step] kind] body]] mpo]|] eqn:Hsp;
      [|exact (IH (prefix ++ [_]) out Hpref_st Htail H)].
    destruct (tile_first_use_is_full_write tid body);
      [|exact (IH (prefix ++ [_]) out Hpref_st Htail H)].
    injection H as <-.
    apply split_unique_for_for_tid_exact in Hsp; [|exact Htail].
    destruct Hsp as [Hmp [Hbody Hmpo]].
    rewrite !forallb_app. cbn [forallb tile_stmt_exact_okb].
    rewrite !forallb_app, Hpre, Hmp, Hbody, Hmpo. reflexivity.
  - destruct (negb (tile_stmts_uses_accum_bank bank prefix));
      [|exact (IH (prefix ++ [_]) out Hpref_st Htail H)].
    destruct (split_unique_for_for_accum bank tail)
      as [[[mp [[[[[iv lo] hi] step] kind] body]] mpo]|] eqn:Hsp;
      [|exact (IH (prefix ++ [_]) out Hpref_st Htail H)].
    destruct kind;
      [|exact (IH (prefix ++ [_]) out Hpref_st Htail H)
       |exact (IH (prefix ++ [_]) out Hpref_st Htail H)].
    injection H as <-.
    apply split_unique_for_for_accum_exact in Hsp; [|exact Htail].
    destruct Hsp as [Hmp [Hbody Hmpo]].
    rewrite !forallb_app. cbn [forallb tile_stmt_exact_okb].
    rewrite Hpre, Hmp, Hbody, Hmpo. reflexivity.
Qed.

Local Lemma sink_allocs_flat_iter_exact : forall iters stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (sink_allocs_flat_iter iters stmts) = true.
Proof.
  induction iters as [|iters' IH]; intros stmts Hok; cbn; [exact Hok|].
  destruct (sink_one_alloc_flat [] stmts) as [stmts'|] eqn:Hs; [|exact Hok].
  apply IH. eapply sink_one_alloc_flat_exact with (prefix := []);
    [reflexivity | exact Hok | exact Hs].
Qed.

Local Lemma sink_allocs_stmts_fuel_exact : forall fuel stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (sink_allocs_stmts_fuel fuel stmts) = true.
Proof.
  induction fuel as [|fuel' IH]; intros stmts Hok; cbn; [exact Hok|].
  pose proof (sink_allocs_flat_iter_exact (length stmts) stmts Hok) as H1.
  set (stmts1 := sink_allocs_flat_iter (length stmts) stmts) in *.
  induction stmts1 as [|s rest IHr]; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in H1 as [Hs Hr].
  apply Bool.andb_true_iff. split; [|exact (IHr Hr)].
  destruct s; cbn in *; try exact Hs.
  - exact (IH body Hs).
  - apply Bool.andb_true_iff in Hs as [Ht He].
    rewrite (IH then_b Ht), (IH else_b He). reflexivity.
Qed.

Theorem pass_sink_allocs_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_sink_allocs caps tp) = true.
Proof.
  intros caps pol tp H.
  unfold pass_sink_allocs.
  destruct (negb (ttc_allow_scoped_allocs caps)); [exact H|].
  apply tp_with_body_preserves_policy; [|exact H].
  intro stmts. apply sink_allocs_stmts_fuel_exact.
Qed.

(** ** 5. Pass 4: Read-Only LICM, Trainium N-D K-Strip Promotion, & 2D Matrix Hoist
          ([pass_hoist_readonly_and_strips]) *)

Definition max_hoist_budget (caps : tile_target_caps) (sched : tile_schedule_spec) : Z :=
  ((ttc_scratchpad_bytes caps * (if tss_hoist_readonly sched then 70%Z else 55%Z)) / 100)%Z.

Definition loop_not_zero_trip (lo hi step : tix_expr) : bool :=
  match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
  | Some l, Some h, Some s => (0 <? s)%Z && (l <? h)%Z
  | _, _, _ => false
  end.

(** Check if a candidate defining statement [def_st] in [body] (at index split [prefix, def_st :: suffix])
    is a read-only loop-invariant load, broadcast, or transpose eligible for P4a LICM. *)
Definition licm_candidate_def (body_vars : list string) (body : list tile_stmt)
    (prefix : list tile_stmt) (st : tile_stmt) : option (nat * option Z) :=
  match st with
  | TsHbmLoad dst src _ _ _ =>
      match tr_id dst, tr_slices dst with
      | TbrTile tid _, [] =>
          if negb (tile_ref_has_any_var body_vars src) &&
             ref_hbm_not_written_in src body &&
             Nat.eqb (count_writes_tid_stmts tid body) 1%nat &&
             negb (tile_stmts_reads_tid tid prefix) then
            Some (tid, None)
          else None
      | _, _ => None
      end
  | TsBroadcastRow dst src _ _ _ =>
      match tr_id dst, tr_slices dst with
      | TbrTile tid _, [] =>
          let src_inv :=
            negb (tile_ref_has_any_var body_vars src) &&
            match tr_id src with
            | TbrTile stid _ =>
                negb (Nat.eqb stid tid) &&
                negb (tile_stmts_writes_tid stid body) &&
                negb (tile_stmts_allocs_tid stid body)
            | _ => true
            end in
          if src_inv &&
             Nat.eqb (count_writes_tid_stmts tid body) 1%nat &&
             negb (tile_stmts_reads_tid tid prefix) then
            Some (tid, None)
          else None
      | _, _ => None
      end
  | TsTranspose tb _ dst src _ _ _ _ =>
      match tr_id dst, tr_slices dst with
      | TbrTile tid _, [] =>
          let src_inv :=
            negb (tile_ref_has_any_var body_vars src) &&
            match tr_id src with
            | TbrTile stid _ =>
                negb (Nat.eqb stid tid) &&
                negb (tile_stmts_writes_tid stid body) &&
                negb (tile_stmts_allocs_tid stid body)
            | _ => true
            end in
          let bank_clean :=
            negb (existsb (fun s =>
                    match s with
                    | TsAllocAccum _ _ _ _ => false
                    | _ => tile_stmt_uses_accum_bank tb s
                    end) prefix) in
          if src_inv && bank_clean &&
             Nat.eqb (count_writes_tid_stmts tid body) 1%nat &&
             negb (tile_stmts_reads_tid tid prefix) then
            Some (tid, Some tb)
          else None
      | _, _ => None
      end
  | _ => None
  end.

(** Non-recursive matcher for zero-padded [[TsZeroTile; TsHbmLoad]] pairs in LICM. *)
Definition licm_match_zp (body_vars : list string) (full_body prefix rest : list tile_stmt)
    : option (nat * tile_stmt * tile_stmt * list tile_stmt) :=
  match rest with
  | (TsZeroTile tid _ as zst) :: (TsHbmLoad dst src _ _ _ as load_st) :: tail2 =>
      match tr_id dst with
      | TbrTile tid' _ =>
          if Nat.eqb tid tid' &&
             negb (tile_ref_has_any_var body_vars dst) &&
             negb (tile_ref_has_any_var body_vars src) &&
             ref_hbm_not_written_in src full_body &&
             Nat.eqb (count_writes_tid_stmts tid full_body) 2%nat &&
             negb (tile_stmts_reads_tid tid prefix) then
            Some (tid, zst, load_st, tail2)
          else None
      | _ => None
      end
  | _ => None
  end.

Local Lemma licm_match_zp_exact : forall body_vars full_body prefix rest tid zst load_st tail2,
  forallb tile_stmt_exact_okb rest = true ->
  licm_match_zp body_vars full_body prefix rest = Some (tid, zst, load_st, tail2) ->
  tile_stmt_exact_okb zst = true /\
  tile_stmt_exact_okb load_st = true /\
  forallb tile_stmt_exact_okb tail2 = true.
Proof.
  intros body_vars full_body prefix [|s1 [|s2 tl]] tid zst load_st tail2 Hok H;
    unfold licm_match_zp in H; try discriminate; destruct s1; try discriminate.
  destruct s2; try discriminate.
  destruct (tr_id dst); try discriminate.
  match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
  injection H as _ <- <- <-.
  cbn in Hok. repeat split; try exact Hok; reflexivity.
Qed.

(** One sweep of P4a LICM over a loop body: extracts the first hoistable read-only tile
    (either zero-padded [[TsZeroTile; TsHbmLoad]], or plain unsliced load/broadcast/transpose). *)
Fixpoint licm_try_hoist_one (caps : tile_target_caps) (body_vars : list string)
    (full_body : list tile_stmt) (rem_budget : Z)
    (prefix rest : list tile_stmt) {struct rest}
    : option (list tile_stmt * list tile_stmt * list tile_stmt * Z) :=
  match rest with
  | [] => None
  | st :: tail =>
      let try_zp :=
        match licm_match_zp body_vars full_body prefix rest with
        | Some (tid, zst, load_st, tail2) =>
            let body_no_def := prefix ++ tail2 in
            match find_flat_alloc_tid tid prefix with
            | Some (TsAllocTile _ _ p fdims dt _ as alloc_st) =>
                let sz := tile_alloc_budget_bytes caps p fdims dt in
                let has_flat_free := existsb (stmt_is_free_tid tid) tail2 in
                let nested_alloc_free :=
                  existsb (fun s =>
                    match s with
                    | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ => false
                    | _ => tile_stmt_allocs_tid tid s || tile_stmt_frees_tid tid s
                    end) body_no_def in
                if (sz <=? rem_budget)%Z && negb nested_alloc_free then
                  let body1 :=
                    filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s))
                      body_no_def in
                  let pre := [alloc_st; zst; load_st] in
                  let post := if has_flat_free then [TsFreeTile tid] else [] in
                  Some (pre, body1, post, (rem_budget - sz)%Z)
                else None
            | _ =>
                if negb (tile_stmts_allocs_tid tid full_body) &&
                   negb (tile_stmts_frees_tid tid full_body) then
                  Some ([zst; load_st], body_no_def, [], rem_budget)
                else None
            end
        | None => None
        end in
      match try_zp with
      | Some res => Some res
      | None =>
          match licm_candidate_def body_vars full_body prefix st with
          | Some (tid, tb_opt) =>
              let body_no_def := prefix ++ tail in
              match find_flat_alloc_tid tid prefix with
              | Some (TsAllocTile _ name p fdims dt zeroed as alloc_st) =>
                  let sz := tile_alloc_budget_bytes caps p fdims dt in
                  let has_flat_free := existsb (stmt_is_free_tid tid) tail in
                  let nested_alloc_free :=
                    existsb (fun s =>
                      match s with
                      | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ => false
                      | _ => tile_stmt_allocs_tid tid s || tile_stmt_frees_tid tid s
                      end) body_no_def in
                  if (sz <=? rem_budget)%Z && negb nested_alloc_free then
                    let body1 :=
                      filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s))
                        body_no_def in
                    let acc_pre :=
                      match tb_opt with
                      | Some tb =>
                          match find_flat_alloc_accum tb prefix with
                          | Some acc_st => [acc_st]
                          | None => []
                          end
                      | None => []
                      end in
                    let body2 :=
                      match tb_opt with
                      | Some tb =>
                          let body1_no_acc :=
                            filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) body1 in
                          if negb (tile_stmts_uses_accum_bank tb body1_no_acc) then body1_no_acc
                          else body1
                      | None => body1
                      end in
                    let pre := acc_pre ++ [alloc_st; st] in
                    let post := if has_flat_free then [TsFreeTile tid] else [] in
                    Some (pre, body2, post, (rem_budget - sz)%Z)
                  else
                    licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
              | _ =>
                  if negb (tile_stmts_allocs_tid tid full_body) &&
                     negb (tile_stmts_frees_tid tid full_body) then
                    let acc_pre :=
                      match tb_opt with
                      | Some tb =>
                          match find_flat_alloc_accum tb prefix with
                          | Some acc_st => [acc_st]
                          | None => []
                          end
                      | None => []
                      end in
                    let body2 :=
                      match tb_opt with
                      | Some tb =>
                          let body_no_acc :=
                            filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) body_no_def in
                          if negb (tile_stmts_uses_accum_bank tb body_no_acc) then body_no_acc
                          else body_no_def
                      | None => body_no_def
                      end in
                    Some (acc_pre ++ [st], body2, [], rem_budget)
                  else
                    licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
              end
          | None =>
              licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
          end
      end
  end.

Fixpoint licm_hoist_iter (iters : nat) (caps : tile_target_caps) (iv : string)
    (body : list tile_stmt) (rem_budget : Z)
    : list tile_stmt * list tile_stmt * list tile_stmt * Z :=
  match iters with
  | 0%nat => ([], body, [], rem_budget)
  | S iters' =>
      let body_vars := iv :: collect_let_vars_flat body in
      match licm_try_hoist_one caps body_vars body rem_budget [] body with
      | None => ([], body, [], rem_budget)
      | Some (pre1, body1, post1, bud1) =>
          let '(pre2, body2, post2, bud2) :=
            licm_hoist_iter iters' caps iv body1 bud1 in
          (pre1 ++ pre2, body2, post2 ++ post1, bud2)
      end
  end.

Local Lemma find_flat_alloc_tid_in : forall tid stmts st,
  find_flat_alloc_tid tid stmts = Some st ->
  In st stmts.
Proof.
  intros tid stmts st.
  induction stmts as [|s rest IH]; cbn; intro H; [discriminate|].
  destruct s; try (right; exact (IH H)).
  destruct (Nat.eqb tid0 tid); [injection H as <-; left; reflexivity | right; exact (IH H)].
Qed.

Local Lemma find_flat_alloc_accum_in : forall bank stmts st,
  find_flat_alloc_accum bank stmts = Some st ->
  In st stmts.
Proof.
  intros bank stmts st.
  induction stmts as [|s rest IH]; cbn; intro H; [discriminate|].
  destruct s; try (right; exact (IH H)).
  destruct (Z.eqb bank0 bank); [injection H as <-; left; reflexivity | right; exact (IH H)].
Qed.

Local Lemma licm_try_hoist_one_exact :
  forall caps body_vars full_body rem_budget prefix rest pre body' post bud',
    forallb tile_stmt_exact_okb prefix = true ->
    forallb tile_stmt_exact_okb rest = true ->
    licm_try_hoist_one caps body_vars full_body rem_budget prefix rest =
      Some (pre, body', post, bud') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps body_vars full_body rem_budget prefix rest.
  revert prefix.
  induction rest as [|st tail IH]; intros prefix pre body' post bud' Hpre Hrest H;
    cbn [licm_try_hoist_one] in H; [discriminate|].
  assert (Hrest_all : forallb tile_stmt_exact_okb (st :: tail) = true) by exact Hrest.
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  assert (Hbody_no_def : forallb tile_stmt_exact_okb (prefix ++ tail) = true)
    by (apply forallb_app_true; assumption).
  assert (Hacc_ok : forall tb_opt,
    forallb tile_stmt_exact_okb
      (match tb_opt with
       | Some tb => match find_flat_alloc_accum tb prefix with Some a => [a] | None => [] end
       | None => []
       end) = true).
  { intros [tb|]; [|reflexivity].
    destruct (find_flat_alloc_accum tb prefix) as [acc_st|] eqn:Hacc; [|reflexivity].
    cbn. rewrite Bool.andb_true_r.
    rewrite forallb_forall in Hpre. apply Hpre.
    eapply find_flat_alloc_accum_in. exact Hacc. }
  assert (Hstd :
    match licm_candidate_def body_vars full_body prefix st with
    | Some (tid, tb_opt) =>
        match find_flat_alloc_tid tid prefix with
        | Some (TsAllocTile _ name p fdims dt zeroed as alloc_st) =>
            if (tile_alloc_budget_bytes caps p fdims dt <=? rem_budget)%Z &&
               negb (existsb (fun s => match s with
                                       | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ => false
                                       | _ => tile_stmt_allocs_tid tid s || tile_stmt_frees_tid tid s
                                       end) (prefix ++ tail))
            then
              let body1 := filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s)) (prefix ++ tail) in
              let acc_pre := match tb_opt with
                             | Some tb => match find_flat_alloc_accum tb prefix with Some a => [a] | None => [] end
                             | None => []
                             end in
              let body2 := match tb_opt with
                           | Some tb =>
                               let bno := filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) body1 in
                               if negb (tile_stmts_uses_accum_bank tb bno) then bno else body1
                           | None => body1
                           end in
              Some (acc_pre ++ [alloc_st; st], body2,
                    if existsb (stmt_is_free_tid tid) tail then [TsFreeTile tid] else [],
                    (rem_budget - tile_alloc_budget_bytes caps p fdims dt)%Z)
            else licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
        | _ =>
            if negb (tile_stmts_allocs_tid tid full_body) &&
               negb (tile_stmts_frees_tid tid full_body)
            then
              let acc_pre := match tb_opt with
                             | Some tb => match find_flat_alloc_accum tb prefix with Some a => [a] | None => [] end
                             | None => []
                             end in
              let body2 := match tb_opt with
                           | Some tb =>
                               let bno := filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) (prefix ++ tail) in
                               if negb (tile_stmts_uses_accum_bank tb bno) then bno else prefix ++ tail
                           | None => prefix ++ tail
                           end in
              Some (acc_pre ++ [st], body2, [], rem_budget)
            else licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
        end
    | None => licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
    end = Some (pre, body', post, bud') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body' = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Hs.
    destruct (licm_candidate_def body_vars full_body prefix st) as [[tid tb_opt]|];
      [|exact (IH (prefix ++ [st]) pre body' post bud' Hpref_st Htail Hs)].
    assert (Hout :
      (if negb (tile_stmts_allocs_tid tid full_body) &&
          negb (tile_stmts_frees_tid tid full_body)
       then
         let acc_pre := match tb_opt with
                        | Some tb => match find_flat_alloc_accum tb prefix with Some a => [a] | None => [] end
                        | None => []
                        end in
         let body2 := match tb_opt with
                      | Some tb =>
                          let bno := filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) (prefix ++ tail) in
                          if negb (tile_stmts_uses_accum_bank tb bno) then bno else prefix ++ tail
                      | None => prefix ++ tail
                      end in
         Some (acc_pre ++ [st], body2, [], rem_budget)
       else licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail) =
      Some (pre, body', post, bud') ->
      forallb tile_stmt_exact_okb pre = true /\
      forallb tile_stmt_exact_okb body' = true /\
      forallb tile_stmt_exact_okb post = true).
    { intro Ho.
      destruct (negb (tile_stmts_allocs_tid tid full_body) &&
                negb (tile_stmts_frees_tid tid full_body));
        [|exact (IH (prefix ++ [st]) pre body' post bud' Hpref_st Htail Ho)].
      injection Ho as <- <- <- <-.
      split; [apply forallb_app_true; [apply Hacc_ok | cbn; rewrite Hst; reflexivity]|].
      split; [|reflexivity].
      destruct tb_opt as [tb|]; [|exact Hbody_no_def].
      cbn zeta.
      match goal with |- context [if ?b then _ else _] => destruct b end;
        [apply forallb_filter_true |]; exact Hbody_no_def. }
    destruct (find_flat_alloc_tid tid prefix) as [alloc_st|]; [|exact (Hout Hs)].
    destruct alloc_st; try exact (Hout Hs).
    destruct ((tile_alloc_budget_bytes caps p_dim f_dims dt <=? rem_budget)%Z && _);
      [|exact (IH (prefix ++ [st]) pre body' post bud' Hpref_st Htail Hs)].
    injection Hs as <- <- <- <-.
    split; [apply forallb_app_true; [apply Hacc_ok | cbn; rewrite Hst; reflexivity]|].
    split.
    - destruct tb_opt as [tb|].
      + cbn zeta.
        match goal with |- context [if ?b then _ else _] => destruct b end;
          [apply forallb_filter_true|]; apply forallb_filter_true; exact Hbody_no_def.
      + apply forallb_filter_true; exact Hbody_no_def.
    - destruct (existsb (stmt_is_free_tid tid) tail); reflexivity. }
  destruct (licm_match_zp body_vars full_body prefix (st :: tail))
    as [[[[tid zst] load_st] tail2]|] eqn:Hzp; [|exact (Hstd H)].
  pose proof (licm_match_zp_exact _ _ _ _ _ _ _ _ Hrest_all Hzp) as [Hz [Hl Htl2]].
  assert (Hbody_no_zp : forallb tile_stmt_exact_okb (prefix ++ tail2) = true)
    by (apply forallb_app_true; assumption).
  assert (Hout_zp :
    match (if negb (tile_stmts_allocs_tid tid full_body) && negb (tile_stmts_frees_tid tid full_body)
           then Some ([zst; load_st], prefix ++ tail2, [], rem_budget)
           else None) with
    | Some res => Some res
    | None =>
        match licm_candidate_def body_vars full_body prefix st with
        | Some (tid0, tb_opt) =>
            match find_flat_alloc_tid tid0 prefix with
            | Some (TsAllocTile _ name p fdims dt zeroed as alloc_st) =>
                if (tile_alloc_budget_bytes caps p fdims dt <=? rem_budget)%Z &&
                   negb (existsb (fun s => match s with
                                           | TsAllocTile _ _ _ _ _ _ | TsFreeTile _ => false
                                           | _ => tile_stmt_allocs_tid tid0 s || tile_stmt_frees_tid tid0 s
                                           end) (prefix ++ tail))
                then
                  let body1 := filter (fun s => negb (stmt_is_alloc_tid tid0 s || stmt_is_free_tid tid0 s)) (prefix ++ tail) in
                  let acc_pre := match tb_opt with
                                 | Some tb => match find_flat_alloc_accum tb prefix with Some a => [a] | None => [] end
                                 | None => []
                                 end in
                  let body2 := match tb_opt with
                               | Some tb =>
                                   let bno := filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) body1 in
                                   if negb (tile_stmts_uses_accum_bank tb bno) then bno else body1
                               | None => body1
                               end in
                  Some (acc_pre ++ [alloc_st; st], body2,
                        if existsb (stmt_is_free_tid tid0) tail then [TsFreeTile tid0] else [],
                        (rem_budget - tile_alloc_budget_bytes caps p fdims dt)%Z)
                else licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
            | _ =>
                if negb (tile_stmts_allocs_tid tid0 full_body) &&
                   negb (tile_stmts_frees_tid tid0 full_body)
                then
                  let acc_pre := match tb_opt with
                                 | Some tb => match find_flat_alloc_accum tb prefix with Some a => [a] | None => [] end
                                 | None => []
                                 end in
                  let body2 := match tb_opt with
                               | Some tb =>
                                   let bno := filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) (prefix ++ tail) in
                                   if negb (tile_stmts_uses_accum_bank tb bno) then bno else prefix ++ tail
                               | None => prefix ++ tail
                               end in
                  Some (acc_pre ++ [st], body2, [], rem_budget)
                else licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
            end
        | None => licm_try_hoist_one caps body_vars full_body rem_budget (prefix ++ [st]) tail
        end
    end = Some (pre, body', post, bud') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body' = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Ho.
    destruct (negb (tile_stmts_allocs_tid tid full_body) && negb (tile_stmts_frees_tid tid full_body));
      [|exact (Hstd Ho)].
    injection Ho as <- <- <- <-.
    split; [cbn; rewrite Hz, Hl; reflexivity | split; [exact Hbody_no_zp | reflexivity]]. }
  destruct (find_flat_alloc_tid tid prefix) as [alloc_st|]; [|exact (Hout_zp H)].
  destruct alloc_st; try exact (Hout_zp H).
  destruct ((tile_alloc_budget_bytes caps p_dim f_dims dt <=? rem_budget)%Z && _);
    [|exact (Hstd H)].
  injection H as <- <- <- <-.
  split; [cbn; rewrite Hz, Hl; reflexivity|].
  split; [apply forallb_filter_true; exact Hbody_no_zp|].
  destruct (existsb (stmt_is_free_tid tid) tail2); reflexivity.
Qed.

Local Lemma licm_hoist_iter_exact : forall iters caps iv body rem_budget,
  forallb tile_stmt_exact_okb body = true ->
  let '(pre, body', post, _) := licm_hoist_iter iters caps iv body rem_budget in
  forallb tile_stmt_exact_okb pre = true /\
  forallb tile_stmt_exact_okb body' = true /\
  forallb tile_stmt_exact_okb post = true.
Proof.
  induction iters as [|iters' IH]; intros caps iv body rem_budget Hok; cbn.
  - repeat split; exact Hok || reflexivity.
  - destruct (licm_try_hoist_one caps (iv :: collect_let_vars_flat body) body rem_budget [] body)
      as [[[[pre1 body1] post1] bud1]|] eqn:Hone.
    + apply licm_try_hoist_one_exact in Hone; [|reflexivity | exact Hok].
      destruct Hone as [Hpre1 [Hbody1 Hpost1]].
      specialize (IH caps iv body1 bud1 Hbody1).
      destruct (licm_hoist_iter iters' caps iv body1 bud1) as [[[pre2 body2] post2] bud2].
      destruct IH as [Hpre2 [Hbody2 Hpost2]].
      repeat split; try apply forallb_app_true; assumption.
    + repeat split; exact Hok || reflexivity.
Qed.

(** *** P4b: Trainium N-D K-Strip Promotion *)

(** Contiguous free-dim slice coalescing helpers shared by P4b, P4c, and P5. *)
Definition split_last_slice (sls : list tile_slice)
    : option (list tile_slice * tile_slice) :=
  match rev sls with
  | [] => None
  | last_s :: pref_rev => Some (rev pref_rev, last_s)
  end.

Definition tix_matches_mul_off (iv : string) (off : tix_expr) (stride : Z) (e : tix_expr)
    : bool :=
  let e' := tix_simplify e in
  tix_eqb e' (tix_simplify off) ||
  tix_eqb e' (tix_simplify (TixMul (TixVar iv) (TixConst stride))) ||
  tix_eqb e' (tix_simplify (TixMul (TixConst stride) (TixVar iv))).

Definition tix_is_plus_const (lo hi : tix_expr) (delta : Z) : bool :=
  let hi' := tix_simplify hi in
  tix_eqb hi' (tix_simplify (TixAdd lo (TixConst delta))) ||
  tix_eqb hi' (tix_simplify (TixAdd (TixConst delta) lo)).

Definition try_coalesce_contig_src_last
    (iv : string) (let_vars : list string) (off : tix_expr)
    (stride : nat) (trip : Z) (src : tile_ref) : option tile_ref :=
  let stride_z := Z.of_nat stride in
  match split_last_slice (tr_slices src) with
  | Some (pref, TisRange lo hi) =>
      if negb (existsb (tile_slice_has_any_var let_vars) pref) &&
         tix_matches_mul_off iv off stride_z lo &&
         tix_is_plus_const lo hi stride_z then
        Some (mk_tile_ref (tr_id src)
                (pref ++ [TisRange (TixConst 0%Z) (TixConst (trip * stride_z)%Z)]))
      else None
  | _ => None
  end.

Fixpoint find_mul_let_var_early (iv : string) (stride : Z) (lets : list tile_stmt) : tix_expr :=
  match lets with
  | [] => tix_simplify (TixMul (TixVar iv) (TixConst stride))
  | TsLet v (TixMul (TixVar u) (TixConst s)) :: rest =>
      if String.eqb u iv && Z.eqb s stride then TixVar v
      else find_mul_let_var_early iv stride rest
  | TsLet v (TixMul (TixConst s) (TixVar u)) :: rest =>
      if String.eqb u iv && Z.eqb s stride then TixVar v
      else find_mul_let_var_early iv stride rest
  | _ :: rest => find_mul_let_var_early iv stride rest
  end.

Fixpoint find_transpose_of_tid (src_tid : nat) (stmts : list tile_stmt)
    : option (Z * string * nat * string * nat * nat * tile_dtype * bool) :=
  match stmts with
  | [] => None
  | TsTranspose tb tn dst src r c dt be :: rest =>
      match tr_id src, tr_slices src, tr_id dst, tr_slices dst with
      | TbrTile s _, [], TbrTile d dname, [] =>
          if Nat.eqb s src_tid then Some (tb, tn, d, dname, r, c, dt, be)
          else find_transpose_of_tid src_tid rest
      | _, _, _, _ => find_transpose_of_tid src_tid rest
      end
  | _ :: rest => find_transpose_of_tid src_tid rest
  end.

Definition stmt_is_transpose_of (src_tid dst_tid : nat) (st : tile_stmt) : bool :=
  match st with
  | TsTranspose _ _ dst src _ _ _ _ =>
      tile_ref_uses_tid dst_tid dst && tile_ref_uses_tid src_tid src
  | _ => false
  end.

Fixpoint count_reads_tid_stmts (tid : nat) (stmts : list tile_stmt) : nat :=
  match stmts with
  | [] => 0%nat
  | s :: rest =>
      (if tile_stmt_reads_tid tid s then 1%nat else 0%nat) +
      count_reads_tid_stmts tid rest
  end.

(** Non-recursive matcher for zero-padded [[TsZeroTile; TsHbmLoad]] pairs in P4b strip promotion. *)
Definition strip_match_zp (iv_par_vars k_let_vars : list string)
    (body_p_other full_k_body prefix rest : list tile_stmt)
    : option (nat * string * tile_ref * nat * nat * tix_expr * tix_expr * tix_expr * tix_expr * list tile_stmt) :=
  match rest with
  | TsZeroTile tid _ :: TsHbmLoad dst src p_len f_len false :: tail2 =>
      match tr_id dst, tr_slices dst with
      | TbrTile tid' tname, [TisRange r0 r1; TisRange c0 c1] =>
          if negb (tile_ref_has_any_var (iv_par_vars ++ k_let_vars) dst) &&
             negb (tile_ref_has_any_var iv_par_vars src) &&
             tile_ref_has_any_var k_let_vars src &&
             ref_hbm_not_written_in src full_k_body &&
             ref_hbm_not_written_in src body_p_other &&
             Nat.eqb tid tid' &&
             Nat.eqb (count_writes_tid_stmts tid full_k_body) 2%nat &&
             negb (tile_stmts_reads_tid tid prefix) &&
             negb (tile_stmts_uses_tid tid body_p_other) &&
             tid_reads_unsliced_stmts tid (prefix ++ tail2) then
            Some (tid, tname, src, p_len, f_len, r0, r1, c0, c1, tail2)
          else None
      | _, _ => None
      end
  | _ => None
  end.

Local Lemma strip_match_zp_exact :
  forall iv_par_vars k_let_vars body_p_other full_k_body prefix rest
         tid tn src pl fl r0 r1 c0 c1 tail2,
    forallb tile_stmt_exact_okb rest = true ->
    strip_match_zp iv_par_vars k_let_vars body_p_other full_k_body prefix rest =
      Some (tid, tn, src, pl, fl, r0, r1, c0, c1, tail2) ->
    forallb tile_stmt_exact_okb tail2 = true.
Proof.
  intros iv_par_vars k_let_vars body_p_other full_k_body prefix [|s1 [|s2 tl]]
         tid tn src pl fl r0 r1 c0 c1 tail2 Hok H;
    unfold strip_match_zp in H; try discriminate; destruct s1; try discriminate.
  destruct s2; try discriminate.
  destruct zero_pad; [discriminate|].
  destruct (tr_id dst); try discriminate.
  destruct (tr_slices dst) as [|a [|b [|c d0]]]; try destruct a; try destruct b; try discriminate.
  match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
  injection H as _ _ _ _ _ _ _ _ _ <-.
  cbn in Hok. exact Hok.
Qed.

(** Find a promotable K-strip load (plain, zero-padded, or load+transpose) inside [k_body]. *)
Fixpoint strip_try_promote_one
    (caps : tile_target_caps) (aenv : tile_alloc_env)
    (iv_par_vars : list string) (ki : string) (k_tiles : Z)
    (body_p_other : list tile_stmt) (k_lets : list tile_stmt)
    (full_k_body : list tile_stmt) (rem_budget : Z) (next_tid : nat)
    (prefix rest : list tile_stmt) {struct rest}
    : option (list tile_stmt * list tile_stmt * list tile_stmt * Z * nat) :=
  let k_let_vars := ki :: collect_let_vars_flat k_lets in
  match rest with
  | [] => None
  | st :: tail =>
      let try_zp :=
        match strip_match_zp iv_par_vars k_let_vars body_p_other full_k_body prefix rest with
        | Some (tid, tname, src, p_len, f_len, r0, r1, c0, c1, tail2) =>
            match find_transpose_of_tid tid tail2 with
            | None =>
                let dt :=
                  match lookup_alloc_env aenv tid with
                  | Some (_, _, _, d, _) => d
                  | None => TileBF16
                  end in
                let strip_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                if (strip_bytes <=? rem_budget)%Z then
                  let k_tiles_nat := Z.to_nat k_tiles in
                  let strip_tid := next_tid in
                  let strip_name := (tname ++ "_strip")%string in
                  let load_slice_ref :=
                    mk_tile_ref (TbrTile strip_tid strip_name)
                      [TisRange r0 r1; TisIndex (TixVar ki); TisRange c0 c1] in
                  let use_slice_ref :=
                    mk_tile_ref (TbrTile strip_tid strip_name)
                      [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                       TisIndex (TixVar ki);
                       TisRange (TixConst 0%Z) (TixConst (Z.of_nat f_len))] in
                  let pre_loop :=
                    TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                      (k_lets ++ [TsHbmLoad load_slice_ref src p_len f_len false]) in
                  let pre_stmts :=
                    [TsAllocTile strip_tid strip_name p_len [k_tiles_nat; f_len] dt true;
                     pre_loop] in
                  let k_body1 :=
                    filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s || stmt_is_zero_tid tid s))
                      (prefix ++ tail2) in
                  let k_body2 := replace_tid_ref_stmts tid use_slice_ref k_body1 in
                  Some (pre_stmts, k_body2, [TsFreeTile strip_tid],
                        (rem_budget - strip_bytes)%Z, S next_tid)
                else None
            | Some _ => None
            end
        | None => None
        end in
      match try_zp with
      | Some res => Some res
      | None =>
          match st with
          | TsHbmLoad dst src p_len f_len zp =>
              match tr_id dst, tr_slices dst with
              | TbrTile tid tname, [] =>
                  let src_ok :=
                    negb zp &&
                    negb (tile_ref_has_any_var iv_par_vars src) &&
                    tile_ref_has_any_var k_let_vars src &&
                    ref_hbm_not_written_in src full_k_body &&
                    ref_hbm_not_written_in src body_p_other in
                  let tid_ok :=
                    Nat.eqb (count_writes_tid_stmts tid full_k_body) 1%nat &&
                    negb (tile_stmts_reads_tid tid prefix) &&
                    negb (tile_stmts_uses_tid tid body_p_other) &&
                    tid_reads_unsliced_stmts tid (prefix ++ tail) in
                  if src_ok && tid_ok then
                    let dt :=
                      match lookup_alloc_env aenv tid with
                      | Some (_, _, _, d, _) => d
                      | None => TileBF16
                      end in
                    let k_tiles_nat := Z.to_nat k_tiles in
                    match find_transpose_of_tid tid tail with
                    | Some (tb, tn, tid_t, tname_t, r, c, dt_t, be) =>
                        if Nat.eqb (count_reads_tid_stmts tid full_k_body) 1%nat &&
                           Nat.eqb (count_writes_tid_stmts tid_t full_k_body) 1%nat &&
                           negb (tile_stmts_uses_tid tid_t body_p_other) &&
                           tid_reads_unsliced_stmts tid_t (prefix ++ tail) then
                          let strip_bytes := (k_tiles * Z.of_nat r * tile_dtype_bytes dt_t)%Z in
                          if (strip_bytes <=? rem_budget)%Z then
                            let strip_tid := next_tid in
                            let tmp_tid := S next_tid in
                            let strip_name := (tname_t ++ "_strip")%string in
                            let tmp_name := (tname ++ "_pre")%string in
                            let strip_slice_ref :=
                              mk_tile_ref (TbrTile strip_tid strip_name)
                                [TisRange (TixConst 0%Z) (TixConst (Z.of_nat c));
                                 TisIndex (TixVar ki);
                                 TisRange (TixConst 0%Z) (TixConst (Z.of_nat r))] in
                            let acc_alloc :=
                              match find_flat_alloc_accum tb full_k_body with
                              | Some acc_st => [acc_st]
                              | None => [TsAllocAccum tb tn c r]
                              end in
                            let row_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                            let k_off := find_mul_let_var_early ki (Z.of_nat f_len) k_lets in
                            let coal_row_opt :=
                              if ttc_supports_tile_slices caps && negb zp &&
                                 (row_bytes <=? 16384)%Z &&
                                 ((strip_bytes + row_bytes) <=? (ttc_scratchpad_bytes caps / 2))%Z then
                                try_coalesce_contig_src_last ki k_let_vars k_off f_len k_tiles src
                              else None in
                            let pre_stmts :=
                              match coal_row_opt with
                              | Some coal_src =>
                                  let row_name := (tname ++ "_row")%string in
                                  let row_slice :=
                                    mk_tile_ref (TbrTile tmp_tid row_name)
                                      [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                                       TisRange k_off
                                         (tix_simplify (TixAdd k_off (TixConst (Z.of_nat f_len))))] in
                                  let pre_loop :=
                                    TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                                      (k_lets ++
                                       [TsTranspose tb tn strip_slice_ref row_slice r c dt_t be]) in
                                  [TsAllocTile strip_tid strip_name c [k_tiles_nat; r] dt_t false;
                                   TsAllocTile tmp_tid row_name p_len [(k_tiles_nat * f_len)%nat] dt false;
                                   TsHbmLoad (tile_var_ref tmp_tid row_name) coal_src
                                     p_len (k_tiles_nat * f_len)%nat false] ++
                                  acc_alloc ++ [pre_loop; TsFreeTile tmp_tid]
                              | None =>
                                  let pre_loop :=
                                    TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                                      (k_lets ++
                                       [TsHbmLoad (tile_var_ref tmp_tid tmp_name) src p_len f_len zp;
                                        TsTranspose tb tn strip_slice_ref (tile_var_ref tmp_tid tmp_name)
                                          r c dt_t be]) in
                                  [TsAllocTile strip_tid strip_name c [k_tiles_nat; r] dt_t false;
                                   TsAllocTile tmp_tid tmp_name p_len [f_len] dt false] ++
                                  acc_alloc ++ [pre_loop; TsFreeTile tmp_tid]
                              end in
                            let k_body1 :=
                              filter (fun s =>
                                negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s ||
                                      stmt_is_alloc_tid tid_t s || stmt_is_free_tid tid_t s ||
                                      stmt_is_transpose_of tid tid_t s))
                                (prefix ++ tail) in
                            let k_body1_no_acc :=
                              filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) k_body1 in
                            let k_body2 :=
                              if negb (tile_stmts_uses_accum_bank tb k_body1_no_acc) then k_body1_no_acc
                              else k_body1 in
                            let k_body3 := replace_tid_ref_stmts tid_t strip_slice_ref k_body2 in
                            Some (pre_stmts, k_body3, [TsFreeTile strip_tid],
                                  (rem_budget - strip_bytes)%Z, S (S next_tid))
                          else
                            strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                              body_p_other k_lets full_k_body rem_budget next_tid
                              (prefix ++ [st]) tail
                        else
                          strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                            body_p_other k_lets full_k_body rem_budget next_tid
                            (prefix ++ [st]) tail
                    | None =>
                        let strip_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                        if (strip_bytes <=? rem_budget)%Z then
                          let strip_tid := next_tid in
                          let strip_name := (tname ++ "_strip")%string in
                          let strip_slice_ref :=
                            mk_tile_ref (TbrTile strip_tid strip_name)
                              [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                               TisIndex (TixVar ki);
                               TisRange (TixConst 0%Z) (TixConst (Z.of_nat f_len))] in
                          let pre_loop :=
                            TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                              (k_lets ++ [TsHbmLoad strip_slice_ref src p_len f_len zp]) in
                          let pre_stmts :=
                            [TsAllocTile strip_tid strip_name p_len [k_tiles_nat; f_len] dt false;
                             pre_loop] in
                          let k_body1 :=
                            filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s))
                              (prefix ++ tail) in
                          let k_body2 := replace_tid_ref_stmts tid strip_slice_ref k_body1 in
                          Some (pre_stmts, k_body2, [TsFreeTile strip_tid],
                                (rem_budget - strip_bytes)%Z, S next_tid)
                        else
                          strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                            body_p_other k_lets full_k_body rem_budget next_tid
                            (prefix ++ [st]) tail
                    end
                  else
                    strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                      body_p_other k_lets full_k_body rem_budget next_tid
                      (prefix ++ [st]) tail
              | _, _ =>
                  strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                    body_p_other k_lets full_k_body rem_budget next_tid
                    (prefix ++ [st]) tail
              end
          | _ =>
              strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                body_p_other k_lets full_k_body rem_budget next_tid
                (prefix ++ [st]) tail
          end
      end
  end.

Fixpoint strip_promote_iter (iters : nat) (caps : tile_target_caps) (aenv : tile_alloc_env)
    (iv_par_vars : list string) (ki : string) (k_tiles : Z)
    (body_p_other k_lets k_body : list tile_stmt) (rem_budget : Z) (next_tid : nat)
    : list tile_stmt * list tile_stmt * list tile_stmt * Z * nat :=
  match iters with
  | 0%nat => ([], k_body, [], rem_budget, next_tid)
  | S iters' =>
      match strip_try_promote_one caps aenv iv_par_vars ki k_tiles
              body_p_other k_lets k_body rem_budget next_tid [] k_body with
      | None => ([], k_body, [], rem_budget, next_tid)
      | Some (pre1, kb1, post1, bud1, nt1) =>
          let '(pre2, kb2, post2, bud2, nt2) :=
            strip_promote_iter iters' caps aenv iv_par_vars ki k_tiles
              body_p_other k_lets kb1 bud1 nt1 in
          (pre1 ++ pre2, kb2, post2 ++ post1, bud2, nt2)
      end
  end.

(** Locate a single [TlkReduce] K-loop inside [body_p] with constant trip in [[2, 32]]. *)
Fixpoint split_at_k_reduce_loop (stmts : list tile_stmt)
    : option (list tile_stmt * (string * Z * list tile_stmt) * list tile_stmt) :=
  match stmts with
  | [] => None
  | (TsFor ki lo hi step TlkReduce k_body as s) :: rest =>
      match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
      | Some 0%Z, Some k_tiles, Some 1%Z =>
          if (2 <=? k_tiles)%Z && (k_tiles <=? 32)%Z then
            Some ([], (ki, k_tiles, k_body), rest)
          else
            match split_at_k_reduce_loop rest with
            | Some (pre, kl, post) => Some (s :: pre, kl, post)
            | None => None
            end
      | _, _, _ =>
          match split_at_k_reduce_loop rest with
          | Some (pre, kl, post) => Some (s :: pre, kl, post)
          | None => None
          end
      end
  | s :: rest =>
      match split_at_k_reduce_loop rest with
      | Some (pre, kl, post) => Some (s :: pre, kl, post)
      | None => None
      end
  end.

(** *** P4c: 2D Outer-Loop Read-Only Matrix Hoist on Trainium *)

Definition p4c_max_bytes : Z := 65536%Z.

Definition p4c_max_bytes_for (caps : tile_target_caps) : Z :=
  (ttc_scratchpad_bytes caps / 3)%Z.

Definition stmts_3d_strip_alloc_bytes (caps : tile_target_caps) (stmts : list tile_stmt) : Z :=
  fold_left (fun acc st =>
    match st with
    | TsAllocTile _ _ p (d1 :: d2 :: rest) dt _ =>
        (acc + tile_alloc_budget_bytes caps p (d1 :: d2 :: rest) dt)%Z
    | _ => acc
    end) stmts 0%Z.

Fixpoint find_mul_let_var (iv : string) (stride : Z) (lets : list tile_stmt) : tix_expr :=
  match lets with
  | [] => tix_simplify (TixMul (TixVar iv) (TixConst stride))
  | TsLet v (TixMul (TixVar u) (TixConst s)) :: rest =>
      if String.eqb u iv && Z.eqb s stride then TixVar v
      else find_mul_let_var iv stride rest
  | TsLet v (TixMul (TixConst s) (TixVar u)) :: rest =>
      if String.eqb u iv && Z.eqb s stride then TixVar v
      else find_mul_let_var iv stride rest
  | _ :: rest => find_mul_let_var iv stride rest
  end.

(** Match a plain unsliced load or a zero-padded [[TsZeroTile; TsHbmLoad]] pair for P4c. *)
Definition p4c_match_load_at (full_body : list tile_stmt) (rest : list tile_stmt)
    : option (nat * string * tile_ref * nat * nat * bool * bool *
              tix_expr * tix_expr * tix_expr * tix_expr * list tile_stmt) :=
  match rest with
  | TsHbmLoad dst src p_len f_len zp :: tail =>
      match tr_id dst, tr_slices dst with
      | TbrTile tid tname, [] =>
          if Nat.eqb (count_writes_tid_stmts tid full_body) 1%nat then
            Some (tid, tname, src, p_len, f_len, zp, false,
                  TixConst 0%Z, TixConst (Z.of_nat p_len),
                  TixConst 0%Z, TixConst (Z.of_nat f_len), tail)
          else None
      | _, _ => None
      end
  | TsZeroTile tid _ :: TsHbmLoad dst src p_len f_len false :: tail2 =>
      match tr_id dst, tr_slices dst with
      | TbrTile tid' tname, [TisRange r0 r1; TisRange c0 c1] =>
          if Nat.eqb tid tid' && Nat.eqb (count_writes_tid_stmts tid full_body) 2%nat then
            Some (tid, tname, src, p_len, f_len, false, true, r0, r1, c0, c1, tail2)
          else None
      | _, _ => None
      end
  | _ => None
  end.

Definition fresh_mat_name (used : list string) (tname : string) (tid : nat) : string :=
  let base := (tname ++ "_mat")%string in
  if str_in_list base used then (base ++ "_" ++ nat_to_str tid)%string
  else base.

(** P4c Sub-case 1 ([t_k = 1]): hoist an outer-loop-invariant load across inner [TlkParallel] [iv_n]. *)
Fixpoint p4c_try_hoist_1d
    (caps : tile_target_caps) (p4c_cap : Z)
    (aenv : tile_alloc_env) (used_names : list string)
    (bad_vars : list string) (iv_n : string) (t_n : Z)
    (n_lets : list tile_stmt) (other_stmts full_body_n : list tile_stmt)
    (rem_budget : Z) (next_tid : nat) (prefix rest : list tile_stmt) {struct rest}
    : option (list tile_stmt * list tile_stmt * list tile_stmt * Z * nat) :=
  let n_let_vars := iv_n :: collect_let_vars_flat n_lets in
  match rest with
  | [] => None
  | st :: tail =>
      let try_here :=
        match p4c_match_load_at full_body_n rest with
        | Some (tid, tname, src, p_len, f_len, zp, is_zp, r0, r1, c0, c1, tail_after) =>
            let sl_ok :=
              negb (tix_has_any_var (bad_vars ++ n_let_vars) r0 ||
                    tix_has_any_var (bad_vars ++ n_let_vars) r1 ||
                    tix_has_any_var (bad_vars ++ n_let_vars) c0 ||
                    tix_has_any_var (bad_vars ++ n_let_vars) c1) in
            let src_ok :=
              negb zp &&
              negb (tile_ref_has_any_var bad_vars src) &&
              tile_ref_has_any_var n_let_vars src &&
              ref_hbm_not_written_in src full_body_n &&
              ref_hbm_not_written_in src other_stmts in
            let tid_ok :=
              existsb (stmt_is_alloc_tid tid) full_body_n &&
              existsb (stmt_is_free_tid tid) full_body_n &&
              negb (tile_stmts_reads_tid tid prefix) &&
              negb (tile_stmts_uses_tid tid other_stmts) &&
              tid_reads_unsliced_stmts tid (prefix ++ tail_after) in
            if sl_ok && src_ok && tid_ok then
              match find_transpose_of_tid tid tail_after with
              | None =>
                  let '(p_dim, dt) :=
                    match lookup_alloc_env aenv tid with
                    | Some (_, pd, _, d, _) => (pd, d)
                    | None => (p_len, TileBF16)
                    end in
                  let hoist_bytes := (t_n * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                  if (hoist_bytes <=? p4c_cap)%Z && (hoist_bytes <=? rem_budget)%Z then
                    let hoist_tid := next_tid in
                    let hoist_name := fresh_mat_name used_names tname hoist_tid in
                    let off := find_mul_let_var iv_n (Z.of_nat f_len) n_lets in
                    let use_ref :=
                      mk_tile_ref (TbrTile hoist_tid hoist_name)
                        [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_dim));
                         TisRange off (tix_simplify (TixAdd off (TixConst (Z.of_nat f_len))))] in
                    let coal_opt :=
                      if ttc_supports_tile_slices caps && negb zp && negb is_zp &&
                         Nat.eqb p_dim p_len then
                        try_coalesce_contig_src_last iv_n n_let_vars off f_len t_n src
                      else None in
                    let pre_stmts :=
                      match coal_opt with
                      | Some coal_src =>
                          [TsAllocTile hoist_tid hoist_name p_dim [(Z.to_nat t_n * f_len)%nat] dt false;
                           TsHbmLoad (tile_var_ref hoist_tid hoist_name) coal_src
                             p_dim (Z.to_nat t_n * f_len)%nat false]
                      | None =>
                          let load_dst :=
                            mk_tile_ref (TbrTile hoist_tid hoist_name)
                              [TisRange r0 r1;
                               TisRange (tix_simplify (TixAdd off c0)) (tix_simplify (TixAdd off c1))] in
                          let pre_loop :=
                            TsFor iv_n (TixConst 0%Z) (TixConst t_n) (TixConst 1%Z) TlkParallel
                              (n_lets ++ [TsHbmLoad load_dst src p_len f_len zp]) in
                          [TsAllocTile hoist_tid hoist_name p_dim [(Z.to_nat t_n * f_len)%nat] dt is_zp;
                           pre_loop]
                      end in
                    let body1 :=
                      filter (fun s =>
                        negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s || stmt_is_zero_tid tid s))
                        (prefix ++ tail_after) in
                    let body2 := replace_tid_ref_stmts tid use_ref body1 in
                    Some (pre_stmts, body2, [TsFreeTile hoist_tid],
                          (rem_budget - hoist_bytes)%Z, S next_tid)
                  else None
              | Some _ => None
              end
            else None
        | None => None
        end in
      match try_here with
      | Some res => Some res
      | None =>
          p4c_try_hoist_1d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts full_body_n
            rem_budget next_tid (prefix ++ [st]) tail
      end
  end.

Fixpoint p4c_hoist_1d_iter (iters : nat) (caps : tile_target_caps) (p4c_cap : Z)
    (aenv : tile_alloc_env) (used_names : list string)
    (bad_vars : list string) (iv_n : string) (t_n : Z)
    (n_lets other_stmts body_n : list tile_stmt) (rem_budget : Z) (next_tid : nat)
    : list tile_stmt * list tile_stmt * list tile_stmt * Z * nat :=
  match iters with
  | 0%nat => ([], body_n, [], rem_budget, next_tid)
  | S iters' =>
      match p4c_try_hoist_1d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts body_n
              rem_budget next_tid [] body_n with
      | None => ([], body_n, [], rem_budget, next_tid)
      | Some (pre1, bn1, post1, bud1, nt1) =>
          let next_cap := Z.min p4c_cap 32768%Z in
          let used1 := used_names ++ collect_alloc_names_stmts pre1 in
          let '(pre2, bn2, post2, bud2, nt2) :=
            p4c_hoist_1d_iter iters' caps next_cap aenv used1 bad_vars iv_n t_n n_lets other_stmts
              bn1 bud1 nt1 in
          (pre1 ++ pre2, bn2, post2 ++ post1, bud2, nt2)
      end
  end.

(** P4c Sub-case 2 ([t_k >= 2]): hoist an outer-loop-invariant load across [for iv_n: for ki:]. *)
Fixpoint p4c_try_hoist_2d
    (caps : tile_target_caps) (p4c_cap : Z)
    (aenv : tile_alloc_env) (used_names : list string) (bad_vars : list string)
    (iv_n : string) (t_n : Z) (n_lets : list tile_stmt)
    (ki : string) (t_k : Z) (k_lets : list tile_stmt)
    (other_stmts full_k_body : list tile_stmt)
    (rem_budget : Z) (next_tid : nat) (prefix rest : list tile_stmt) {struct rest}
    : option (list tile_stmt * list tile_stmt * list tile_stmt * Z * nat) :=
  let n_let_vars := iv_n :: collect_let_vars_flat n_lets in
  let k_let_vars := ki :: collect_let_vars_flat k_lets in
  match rest with
  | [] => None
  | st :: tail =>
      let try_here :=
        match p4c_match_load_at full_k_body rest with
        | Some (tid, tname, src, p_len, f_len, zp, is_zp, r0, r1, c0, c1, tail_after) =>
            let sl_ok :=
              negb (tix_has_any_var (bad_vars ++ n_let_vars ++ k_let_vars) r0 ||
                    tix_has_any_var (bad_vars ++ n_let_vars ++ k_let_vars) r1 ||
                    tix_has_any_var (bad_vars ++ n_let_vars ++ k_let_vars) c0 ||
                    tix_has_any_var (bad_vars ++ n_let_vars ++ k_let_vars) c1) in
            let src_ok :=
              negb zp &&
              negb (tile_ref_has_any_var bad_vars src) &&
              tile_ref_has_any_var n_let_vars src &&
              tile_ref_has_any_var k_let_vars src &&
              ref_hbm_not_written_in src full_k_body &&
              ref_hbm_not_written_in src other_stmts in
            let tid_ok :=
              existsb (stmt_is_alloc_tid tid) full_k_body &&
              existsb (stmt_is_free_tid tid) full_k_body &&
              negb (tile_stmts_reads_tid tid prefix) &&
              negb (tile_stmts_uses_tid tid other_stmts) &&
              tid_reads_unsliced_stmts tid (prefix ++ tail_after) in
            if sl_ok && src_ok && tid_ok then
              match find_transpose_of_tid tid tail_after with
              | None =>
                  let '(p_dim, dt) :=
                    match lookup_alloc_env aenv tid with
                    | Some (_, pd, _, d, _) => (pd, d)
                    | None => (p_len, TileBF16)
                    end in
                  let hoist_bytes := (t_k * t_n * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                  if (hoist_bytes <=? p4c_cap)%Z && (hoist_bytes <=? rem_budget)%Z then
                    let hoist_tid := next_tid in
                    let hoist_name := fresh_mat_name used_names tname hoist_tid in
                    let off := find_mul_let_var iv_n (Z.of_nat f_len) n_lets in
                    let use_ref_3d :=
                      mk_tile_ref (TbrTile hoist_tid hoist_name)
                        [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_dim));
                         TisIndex (TixVar ki);
                         TisRange off (tix_simplify (TixAdd off (TixConst (Z.of_nat f_len))))] in
                    let coal_opt :=
                      if ttc_supports_tile_slices caps && negb zp && negb is_zp &&
                         Nat.eqb p_dim p_len then
                        try_coalesce_contig_src_last iv_n n_let_vars off f_len t_n src
                      else None in
                    let pre_loop :=
                      match coal_opt with
                      | Some coal_src =>
                          let load_dst_coal :=
                            mk_tile_ref (TbrTile hoist_tid hoist_name)
                              [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_dim));
                               TisIndex (TixVar ki);
                               TisRange (TixConst 0%Z) (TixConst (t_n * Z.of_nat f_len)%Z)] in
                          TsFor ki (TixConst 0%Z) (TixConst t_k) (TixConst 1%Z) TlkParallel
                            (k_lets ++
                             [TsHbmLoad load_dst_coal coal_src p_dim (Z.to_nat t_n * f_len)%nat false])
                      | None =>
                          let load_dst_3d :=
                            mk_tile_ref (TbrTile hoist_tid hoist_name)
                              [TisRange r0 r1;
                               TisIndex (TixVar ki);
                               TisRange (tix_simplify (TixAdd off c0)) (tix_simplify (TixAdd off c1))] in
                          TsFor ki (TixConst 0%Z) (TixConst t_k) (TixConst 1%Z) TlkParallel
                            (k_lets ++
                             [TsFor iv_n (TixConst 0%Z) (TixConst t_n) (TixConst 1%Z) TlkParallel
                                (n_lets ++ [TsHbmLoad load_dst_3d src p_len f_len zp])])
                      end in
                    let pre_stmts :=
                      [TsAllocTile hoist_tid hoist_name p_dim
                         [Z.to_nat t_k; (Z.to_nat t_n * f_len)%nat] dt is_zp;
                       pre_loop] in
                    let kb1 :=
                      filter (fun s =>
                        negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s || stmt_is_zero_tid tid s))
                        (prefix ++ tail_after) in
                    let kb2 := replace_tid_ref_stmts tid use_ref_3d kb1 in
                    Some (pre_stmts, kb2, [TsFreeTile hoist_tid],
                          (rem_budget - hoist_bytes)%Z, S next_tid)
                  else None
              | Some _ => None
              end
            else None
        | None => None
        end in
      match try_here with
      | Some res => Some res
      | None =>
          p4c_try_hoist_2d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts
            full_k_body rem_budget next_tid (prefix ++ [st]) tail
      end
  end.

Fixpoint p4c_hoist_2d_iter (iters : nat) (caps : tile_target_caps) (p4c_cap : Z)
    (aenv : tile_alloc_env) (used_names : list string)
    (bad_vars : list string) (iv_n : string) (t_n : Z)
    (n_lets : list tile_stmt) (ki : string) (t_k : Z)
    (k_lets other_stmts k_body : list tile_stmt) (rem_budget : Z) (next_tid : nat)
    : list tile_stmt * list tile_stmt * list tile_stmt * Z * nat :=
  match iters with
  | 0%nat => ([], k_body, [], rem_budget, next_tid)
  | S iters' =>
      match p4c_try_hoist_2d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets
              other_stmts k_body rem_budget next_tid [] k_body with
      | None => ([], k_body, [], rem_budget, next_tid)
      | Some (pre1, kb1, post1, bud1, nt1) =>
          let next_cap := Z.min p4c_cap 32768%Z in
          let used1 := used_names ++ collect_alloc_names_stmts pre1 in
          let '(pre2, kb2, post2, bud2, nt2) :=
            p4c_hoist_2d_iter iters' caps next_cap aenv used1 bad_vars iv_n t_n n_lets ki t_k k_lets
              other_stmts kb1 bud1 nt1 in
          (pre1 ++ pre2, kb2, post2 ++ post1, bud2, nt2)
      end
  end.

(** Scan all direct inner [TlkParallel] loops in [body_o] for P4c matrix hoisting. *)
Fixpoint p4c_scan_outer_body (caps : tile_target_caps) (p4c_cap : Z)
    (aenv : tile_alloc_env) (used_names : list string) (iv_outer_vars : list string)
    (rem_budget : Z) (next_tid : nat) (prefix rest : list tile_stmt) {struct rest}
    : list tile_stmt * list tile_stmt * list tile_stmt * Z * nat :=
  match rest with
  | [] => ([], prefix, [], rem_budget, next_tid)
  | (TsFor iv_n lo_n hi_n step_n TlkParallel body_n as loop_st) :: tail =>
      let bo_other := prefix ++ tail in
      match tix_eval_const lo_n, tix_eval_const hi_n, tix_eval_const step_n with
      | Some 0%Z, Some t_n, Some 1%Z =>
          if (2 <=? t_n)%Z then
            let n_lets :=
              filter (fun s =>
                match s with
                | TsLet _ e => negb (tix_has_any_var iv_outer_vars e)
                | _ => false
                end) body_n in
            let n_let_vars := collect_let_vars_flat n_lets in
            let all_n_let_vars := collect_let_vars_flat body_n in
            let bad_n_vars :=
              iv_outer_vars ++
              filter (fun v => negb (str_in_list v n_let_vars)) all_n_let_vars in
            (* Try 2D ([for iv_n: for ki:]) first *)
            let '(pre2, body_n1, post2, bud1, nt1) :=
              match split_at_k_reduce_loop body_n with
              | Some (bn_pre, (ki, t_k, k_body), bn_post) =>
                  let n_scope_vars := iv_outer_vars ++ iv_n :: all_n_let_vars in
                  let k_lets :=
                    filter (fun s =>
                      match s with
                      | TsLet _ e => negb (tix_has_any_var n_scope_vars e)
                      | _ => false
                      end) k_body in
                  let k_let_vars := collect_let_vars_flat k_lets in
                  let all_k_let_vars := collect_let_vars_flat k_body in
                  let bad_2d_vars :=
                    bad_n_vars ++
                    filter (fun v => negb (str_in_list v k_let_vars)) all_k_let_vars in
                  let '(p2, kb', pt2, b2, n2) :=
                    p4c_hoist_2d_iter (length k_body) caps p4c_cap aenv used_names bad_2d_vars
                      iv_n t_n n_lets ki t_k k_lets
                      (bo_other ++ bn_pre ++ bn_post) k_body rem_budget next_tid in
                  (p2,
                   bn_pre ++
                   [TsFor ki (TixConst 0%Z) (TixConst t_k) (TixConst 1%Z) TlkReduce kb'] ++
                   bn_post,
                   pt2, b2, n2)
              | None => ([], body_n, [], rem_budget, next_tid)
              end in
            (* Also try 1D ([for iv_n:]) loads *)
            let used1 := used_names ++ collect_alloc_names_stmts pre2 in
            let cap_after_2d :=
              if negb (Nat.eqb (length pre2) 0%nat) then Z.min p4c_cap 32768%Z
              else p4c_cap in
            let '(pre1, body_n2, post1, bud2, nt2) :=
              p4c_hoist_1d_iter (length body_n1) caps cap_after_2d aenv used1 bad_n_vars
                iv_n t_n n_lets bo_other body_n1 bud1 nt1 in
            let used2 := used1 ++ collect_alloc_names_stmts pre1 in
            let new_loop := TsFor iv_n lo_n hi_n step_n TlkParallel body_n2 in
            let cap_next :=
              if negb (Nat.eqb (length pre1) 0%nat) then Z.min cap_after_2d 32768%Z
              else cap_after_2d in
            let '(pre_r, out_body, post_r, bud_r, nt_r) :=
              p4c_scan_outer_body caps cap_next aenv used2 iv_outer_vars bud2 nt2 (prefix ++ [new_loop]) tail in
            (pre2 ++ pre1 ++ pre_r, out_body, post_r ++ post1 ++ post2, bud_r, nt_r)
          else
            p4c_scan_outer_body caps p4c_cap aenv used_names iv_outer_vars rem_budget next_tid
              (prefix ++ [loop_st]) tail
      | _, _, _ =>
          p4c_scan_outer_body caps p4c_cap aenv used_names iv_outer_vars rem_budget next_tid
            (prefix ++ [loop_st]) tail
      end
  | st :: tail =>
      p4c_scan_outer_body caps p4c_cap aenv used_names iv_outer_vars rem_budget next_tid
        (prefix ++ [st]) tail
  end.

Local Lemma find_transpose_of_tid_exact :
  forall src_tid stmts tb tn d dn r c dt be,
    forallb tile_stmt_exact_okb stmts = true ->
    find_transpose_of_tid src_tid stmts = Some (tb, tn, d, dn, r, c, dt, be) ->
    be = true.
Proof.
  intros src_tid stmts tb tn d dn r c dt be.
  induction stmts as [|s rest IH]; cbn; intros Hok H; [discriminate|].
  apply Bool.andb_true_iff in Hok as [Hs Hr].
  destruct s; try exact (IH Hr H).
  destruct (tr_id src), (tr_slices src), (tr_id dst), (tr_slices dst);
    try exact (IH Hr H).
  destruct (Nat.eqb tid src_tid); [|exact (IH Hr H)].
  injection H as _ _ _ _ _ _ _ <-. exact Hs.
Qed.

Local Lemma strip_try_promote_one_exact :
  forall caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body
         rem_budget next_tid prefix rest pre kb' post bud' nt',
    forallb tile_stmt_exact_okb k_lets = true ->
    forallb tile_stmt_exact_okb full_k_body = true ->
    forallb tile_stmt_exact_okb prefix = true ->
    forallb tile_stmt_exact_okb rest = true ->
    strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets
      full_k_body rem_budget next_tid prefix rest = Some (pre, kb', post, bud', nt') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb kb' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body
         rem_budget next_tid prefix rest.
  revert prefix.
  induction rest as [|st tail IH];
    intros prefix pre kb' post bud' nt' Hkl Hfk Hpre Hrest H;
    cbn [strip_try_promote_one] in H; [discriminate|].
  assert (Hrest_all : forallb tile_stmt_exact_okb (st :: tail) = true) by exact Hrest.
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  assert (Hpt : forallb tile_stmt_exact_okb (prefix ++ tail) = true)
    by (apply forallb_app_true; assumption).
  assert (Hstd :
    match st with
    | TsHbmLoad dst src p_len f_len zp =>
        match tr_id dst, tr_slices dst with
        | TbrTile tid tname, [] =>
            if (negb zp &&
                negb (tile_ref_has_any_var iv_par_vars src) &&
                tile_ref_has_any_var (ki :: collect_let_vars_flat k_lets) src &&
                ref_hbm_not_written_in src full_k_body &&
                ref_hbm_not_written_in src body_p_other) &&
               (Nat.eqb (count_writes_tid_stmts tid full_k_body) 1%nat &&
                negb (tile_stmts_reads_tid tid prefix) &&
                negb (tile_stmts_uses_tid tid body_p_other) &&
                tid_reads_unsliced_stmts tid (prefix ++ tail)) then
              let dt := match lookup_alloc_env aenv tid with Some (_, _, _, d, _) => d | None => TileBF16 end in
              let k_tiles_nat := Z.to_nat k_tiles in
              match find_transpose_of_tid tid tail with
              | Some (tb, tn, tid_t, tname_t, r, c, dt_t, be) =>
                  if Nat.eqb (count_reads_tid_stmts tid full_k_body) 1%nat &&
                     Nat.eqb (count_writes_tid_stmts tid_t full_k_body) 1%nat &&
                     negb (tile_stmts_uses_tid tid_t body_p_other) &&
                     tid_reads_unsliced_stmts tid_t (prefix ++ tail) then
                    let strip_bytes := (k_tiles * Z.of_nat r * tile_dtype_bytes dt_t)%Z in
                    if (strip_bytes <=? rem_budget)%Z then
                      let strip_tid := next_tid in
                      let tmp_tid := S next_tid in
                      let strip_name := (tname_t ++ "_strip")%string in
                      let tmp_name := (tname ++ "_pre")%string in
                      let strip_slice_ref :=
                        mk_tile_ref (TbrTile strip_tid strip_name)
                          [TisRange (TixConst 0%Z) (TixConst (Z.of_nat c));
                           TisIndex (TixVar ki);
                           TisRange (TixConst 0%Z) (TixConst (Z.of_nat r))] in
                      let acc_alloc := match find_flat_alloc_accum tb full_k_body with Some a => [a] | None => [TsAllocAccum tb tn c r] end in
                      let row_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                      let k_off := find_mul_let_var_early ki (Z.of_nat f_len) k_lets in
                      let coal_row_opt :=
                        if ttc_supports_tile_slices caps && negb zp &&
                           (row_bytes <=? 16384)%Z &&
                           ((strip_bytes + row_bytes) <=? (ttc_scratchpad_bytes caps / 2))%Z then
                          try_coalesce_contig_src_last ki (ki :: collect_let_vars_flat k_lets) k_off f_len k_tiles src
                        else None in
                      let pre_stmts :=
                        match coal_row_opt with
                        | Some coal_src =>
                            let row_name := (tname ++ "_row")%string in
                            let row_slice :=
                              mk_tile_ref (TbrTile tmp_tid row_name)
                                [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                                 TisRange k_off (tix_simplify (TixAdd k_off (TixConst (Z.of_nat f_len))))] in
                            let pre_loop :=
                              TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                                (k_lets ++ [TsTranspose tb tn strip_slice_ref row_slice r c dt_t be]) in
                            [TsAllocTile strip_tid strip_name c [k_tiles_nat; r] dt_t false;
                             TsAllocTile tmp_tid row_name p_len [(k_tiles_nat * f_len)%nat] dt false;
                             TsHbmLoad (tile_var_ref tmp_tid row_name) coal_src p_len (k_tiles_nat * f_len)%nat false] ++
                            acc_alloc ++ [pre_loop; TsFreeTile tmp_tid]
                        | None =>
                            let pre_loop :=
                              TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                                (k_lets ++ [TsHbmLoad (tile_var_ref tmp_tid tmp_name) src p_len f_len zp;
                                            TsTranspose tb tn strip_slice_ref (tile_var_ref tmp_tid tmp_name) r c dt_t be]) in
                            [TsAllocTile strip_tid strip_name c [k_tiles_nat; r] dt_t false;
                             TsAllocTile tmp_tid tmp_name p_len [f_len] dt false] ++
                            acc_alloc ++ [pre_loop; TsFreeTile tmp_tid]
                        end in
                      let k_body1 :=
                        filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s ||
                                               stmt_is_alloc_tid tid_t s || stmt_is_free_tid tid_t s ||
                                               stmt_is_transpose_of tid tid_t s)) (prefix ++ tail) in
                      let k_body1_no_acc := filter (fun s => negb (stmt_is_alloc_accum_bank tb s)) k_body1 in
                      let k_body2 := if negb (tile_stmts_uses_accum_bank tb k_body1_no_acc) then k_body1_no_acc else k_body1 in
                      let k_body3 := replace_tid_ref_stmts tid_t strip_slice_ref k_body2 in
                      Some (pre_stmts, k_body3, [TsFreeTile strip_tid], (rem_budget - strip_bytes)%Z, S (S next_tid))
                    else strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body rem_budget next_tid (prefix ++ [st]) tail
                  else strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body rem_budget next_tid (prefix ++ [st]) tail
              | None =>
                  let strip_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
                  if (strip_bytes <=? rem_budget)%Z then
                    let strip_tid := next_tid in
                    let strip_name := (tname ++ "_strip")%string in
                    let strip_slice_ref :=
                      mk_tile_ref (TbrTile strip_tid strip_name)
                        [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                         TisIndex (TixVar ki);
                         TisRange (TixConst 0%Z) (TixConst (Z.of_nat f_len))] in
                    let pre_loop :=
                      TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                        (k_lets ++ [TsHbmLoad strip_slice_ref src p_len f_len zp]) in
                    let pre_stmts := [TsAllocTile strip_tid strip_name p_len [k_tiles_nat; f_len] dt false; pre_loop] in
                    let k_body1 := filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s)) (prefix ++ tail) in
                    let k_body2 := replace_tid_ref_stmts tid strip_slice_ref k_body1 in
                    Some (pre_stmts, k_body2, [TsFreeTile strip_tid], (rem_budget - strip_bytes)%Z, S next_tid)
                  else strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body rem_budget next_tid (prefix ++ [st]) tail
              end
            else strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body rem_budget next_tid (prefix ++ [st]) tail
        | _, _ => strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body rem_budget next_tid (prefix ++ [st]) tail
        end
    | _ => strip_try_promote_one caps aenv iv_par_vars ki k_tiles body_p_other k_lets full_k_body rem_budget next_tid (prefix ++ [st]) tail
    end = Some (pre, kb', post, bud', nt') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb kb' = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Hs.
    destruct st; try exact (IH (prefix ++ [_]) pre kb' post bud' nt' Hkl Hfk Hpref_st Htail Hs).
    destruct (tr_id dst) as [|tid tname| |], (tr_slices dst);
      try exact (IH (prefix ++ [_]) pre kb' post bud' nt' Hkl Hfk Hpref_st Htail Hs).
    match type of Hs with (if ?b then _ else _) = _ => destruct b end;
      [|exact (IH (prefix ++ [_]) pre kb' post bud' nt' Hkl Hfk Hpref_st Htail Hs)].
    cbn zeta in Hs.
    destruct (find_transpose_of_tid tid tail)
      as [[[[[[[[tb tn] tid_t] tname_t] r] c] dt_t] be]|] eqn:Htr.
    - match type of Hs with (if ?b then _ else _) = _ => destruct b end;
        [|exact (IH (prefix ++ [_]) pre kb' post bud' nt' Hkl Hfk Hpref_st Htail Hs)].
      match type of Hs with
      | (if ?b then _ else _) = _ => destruct b
      end;
        [|exact (IH (prefix ++ [_]) pre kb' post bud' nt' Hkl Hfk Hpref_st Htail Hs)].
      injection Hs as <- <- <- <- <-.
      pose proof (find_transpose_of_tid_exact tid tail tb tn tid_t tname_t r c dt_t be Htail Htr) as Hbe.
      split; [|split].
      + match goal with
        | |- context [match ?co with Some _ => _ | None => _ end] => destruct co
        end;
        cbn; apply forallb_app_true;
        [ destruct (find_flat_alloc_accum tb full_k_body) as [acc_st|] eqn:Hfa; [|reflexivity];
          cbn; rewrite Bool.andb_true_r;
          rewrite forallb_forall in Hfk; apply Hfk;
          eapply find_flat_alloc_accum_in; exact Hfa
        | cbn; rewrite Bool.andb_true_r;
          apply forallb_app_true; [exact Hkl|];
          cbn; rewrite Hbe; reflexivity
        | destruct (find_flat_alloc_accum tb full_k_body) as [acc_st|] eqn:Hfa; [|reflexivity];
          cbn; rewrite Bool.andb_true_r;
          rewrite forallb_forall in Hfk; apply Hfk;
          eapply find_flat_alloc_accum_in; exact Hfa
        | cbn; rewrite Bool.andb_true_r;
          apply forallb_app_true; [exact Hkl|];
          cbn; rewrite Hbe; reflexivity ].
      + cbn zeta. rewrite replace_tid_ref_stmts_exact.
        match goal with |- context [if ?b then _ else _] => destruct b end;
          [apply forallb_filter_true|]; apply forallb_filter_true; exact Hpt.
      + reflexivity.
    - match type of Hs with
      | (if ?b then _ else _) = _ => destruct b
      end;
        [|exact (IH (prefix ++ [_]) pre kb' post bud' nt' Hkl Hfk Hpref_st Htail Hs)].
      injection Hs as <- <- <- <- <-.
      split; [|split].
      + cbn. rewrite Bool.andb_true_r.
        apply forallb_app_true; [exact Hkl | reflexivity].
      + rewrite replace_tid_ref_stmts_exact.
        apply forallb_filter_true. exact Hpt.
      + reflexivity. }
  destruct (strip_match_zp iv_par_vars (ki :: collect_let_vars_flat k_lets)
              body_p_other full_k_body prefix (st :: tail))
    as [[[[[[[[[[tid tname] src] p_len] f_len] r0] r1] c0] c1] tail2]|] eqn:Hzp;
    [|exact (Hstd H)].
  pose proof (strip_match_zp_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrest_all Hzp) as Htl2.
  destruct (find_transpose_of_tid tid tail2); [exact (Hstd H)|].
  destruct (_ <=? rem_budget)%Z; [|exact (Hstd H)].
  injection H as <- <- <- <- <-.
  split; [|split].
  - cbn. rewrite Bool.andb_true_r. apply forallb_app_true; [exact Hkl | reflexivity].
  - rewrite replace_tid_ref_stmts_exact.
    apply forallb_filter_true. apply forallb_app_true; assumption.
  - reflexivity.
Qed.

Local Lemma strip_promote_iter_exact :
  forall iters caps aenv iv_par_vars ki k_tiles body_p_other k_lets k_body rem_budget next_tid,
    forallb tile_stmt_exact_okb k_lets = true ->
    forallb tile_stmt_exact_okb k_body = true ->
    let '(pre, kb', post, _, _) :=
      strip_promote_iter iters caps aenv iv_par_vars ki k_tiles
        body_p_other k_lets k_body rem_budget next_tid in
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb kb' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  induction iters as [|iters' IH];
    intros caps aenv iv_par_vars ki k_tiles body_p_other k_lets k_body rem_budget next_tid Hkl Hkb;
    cbn.
  - repeat split; exact Hkb || reflexivity.
  - destruct (strip_try_promote_one caps aenv iv_par_vars ki k_tiles
                body_p_other k_lets k_body rem_budget next_tid [] k_body)
      as [[[[[pre1 kb1] post1] bud1] nt1]|] eqn:Hone.
    + apply strip_try_promote_one_exact in Hone; [|exact Hkl | exact Hkb | reflexivity | exact Hkb].
      destruct Hone as [Hpre1 [Hkb1 Hpost1]].
      specialize (IH caps aenv iv_par_vars ki k_tiles body_p_other k_lets kb1 bud1 nt1 Hkl Hkb1).
      destruct (strip_promote_iter iters' caps aenv iv_par_vars ki k_tiles
                  body_p_other k_lets kb1 bud1 nt1) as [[[[pre2 kb2] post2] bud2] nt2].
      destruct IH as [Hpre2 [Hkb2 Hpost2]].
      repeat split; try apply forallb_app_true; assumption.
    + repeat split; exact Hkb || reflexivity.
Qed.

Local Lemma split_at_k_reduce_loop_exact :
  forall stmts pre ki k_tiles k_body post,
    split_at_k_reduce_loop stmts = Some (pre, (ki, k_tiles, k_body), post) ->
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb k_body = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  induction stmts as [|s rest IH]; intros pre ki k_tiles k_body post Hsp Hok;
    cbn in Hsp; [discriminate|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  assert (Hstep :
    match split_at_k_reduce_loop rest with
    | Some (p0, kl0, q0) => Some (s :: p0, kl0, q0)
    | None => None
    end = Some (pre, (ki, k_tiles, k_body), post) ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb k_body = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Hm.
    destruct (split_at_k_reduce_loop rest) as [[[p0 [[k0 kt0] kb0]] q0]|]; [|discriminate].
    injection Hm as <- <- <- <- <-.
    destruct (IH p0 k0 kt0 kb0 q0 eq_refl Hr) as [Hp [Hk Hq]].
    split; [cbn; rewrite Hs, Hp; reflexivity | split; [exact Hk | exact Hq]]. }
  destruct s; try exact (Hstep Hsp).
  destruct kind; try exact (Hstep Hsp).
  destruct (tix_eval_const lo) as [[| |]|]; try exact (Hstep Hsp).
  destruct (tix_eval_const hi) as [h|]; try exact (Hstep Hsp).
  destruct (tix_eval_const step) as [[|[| |]|]|]; try exact (Hstep Hsp).
  destruct ((2 <=? h)%Z && (h <=? 32)%Z); [|exact (Hstep Hsp)].
  injection Hsp as <- <- <- <- <-.
  split; [reflexivity | split; [exact Hs | exact Hr]].
Qed.

Local Lemma p4c_match_load_at_tail_exact :
  forall full_body rest tid tn src pl fl zp izp r0 r1 c0 c1 tail_after,
    forallb tile_stmt_exact_okb rest = true ->
    p4c_match_load_at full_body rest =
      Some (tid, tn, src, pl, fl, zp, izp, r0, r1, c0, c1, tail_after) ->
    forallb tile_stmt_exact_okb tail_after = true.
Proof.
  intros full_body [|s1 [|s2 tl]] tid tn src pl fl zp izp r0 r1 c0 c1 tail_after Hok Hm;
    cbn in Hm; try discriminate.
  - cbn in Hok. apply Bool.andb_true_iff in Hok as [_ Hr].
    destruct s1; try discriminate.
    destruct (tr_id dst), (tr_slices dst); try discriminate.
    destruct (Nat.eqb _ 1%nat); [injection Hm as _ _ _ _ _ _ _ _ _ _ _ <-; exact Hr | discriminate].
  - cbn in Hok. apply Bool.andb_true_iff in Hok as [_ Hrest].
    apply Bool.andb_true_iff in Hrest as [Hs2 Htl].
    destruct s1; try discriminate.
    + destruct s2; try discriminate.
      destruct zero_pad; [discriminate|].
      destruct (tr_id dst); try discriminate.
      destruct (tr_slices dst) as [|a [|b [|c d]]]; try destruct a; try destruct b; try discriminate.
      destruct (_ && _); [injection Hm as _ _ _ _ _ _ _ _ _ _ _ <-; exact Htl | discriminate].
    + destruct (tr_id dst), (tr_slices dst); try discriminate.
      destruct (Nat.eqb _ 1%nat);
        [injection Hm as _ _ _ _ _ _ _ _ _ _ _ <-; cbn; rewrite Hs2, Htl; reflexivity | discriminate].
Qed.

Local Lemma p4c_try_hoist_1d_exact :
  forall caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts full_body_n rem_budget next_tid
         prefix rest pre bn' post bud' nt',
    forallb tile_stmt_exact_okb n_lets = true ->
    forallb tile_stmt_exact_okb prefix = true ->
    forallb tile_stmt_exact_okb rest = true ->
    p4c_try_hoist_1d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts full_body_n
      rem_budget next_tid prefix rest = Some (pre, bn', post, bud', nt') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb bn' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts full_body_n rem_budget next_tid prefix rest.
  revert prefix.
  induction rest as [|st tail IH];
    intros prefix pre bn' post bud' nt' Hnl Hpre Hrest H;
    cbn [p4c_try_hoist_1d] in H; [discriminate|].
  assert (Hrest_all : forallb tile_stmt_exact_okb (st :: tail) = true) by exact Hrest.
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  destruct (p4c_match_load_at full_body_n (st :: tail))
    as [[[[[[[[[[[[tid tname] src] p_len] f_len] zp] is_zp] r0] r1] c0] c1] tail_after]|] eqn:Hm;
    [|exact (IH (prefix ++ [st]) pre bn' post bud' nt' Hnl Hpref_st Htail H)].
  pose proof (p4c_match_load_at_tail_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrest_all Hm) as Hta.
  destruct (_ && _ && _);
    [|exact (IH (prefix ++ [st]) pre bn' post bud' nt' Hnl Hpref_st Htail H)].
  destruct (find_transpose_of_tid tid tail_after);
    [exact (IH (prefix ++ [st]) pre bn' post bud' nt' Hnl Hpref_st Htail H)|].
  destruct (lookup_alloc_env aenv tid) as [[[[[? pd] ?] d] ?]|];
  destruct ((_ <=? p4c_cap)%Z && (_ <=? rem_budget)%Z);
    try exact (IH (prefix ++ [st]) pre bn' post bud' nt' Hnl Hpref_st Htail H);
    injection H as <- <- <- <- <-;
    (split;
     [ match goal with
       | |- context [match ?co with Some _ => _ | None => _ end] => destruct co
       end;
       [reflexivity | cbn; rewrite Bool.andb_true_r; apply forallb_app_true; [exact Hnl | reflexivity]]
     | split; [rewrite replace_tid_ref_stmts_exact; apply forallb_filter_true; apply forallb_app_true; assumption | reflexivity]]).
Qed.

Local Lemma p4c_hoist_1d_iter_exact :
  forall iters caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts body_n rem_budget next_tid,
    forallb tile_stmt_exact_okb n_lets = true ->
    forallb tile_stmt_exact_okb body_n = true ->
    let '(pre, bn', post, _, _) :=
      p4c_hoist_1d_iter iters caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts body_n rem_budget next_tid in
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb bn' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  induction iters as [|iters' IH];
    intros caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts body_n rem_budget next_tid Hnl Hbn;
    cbn; [repeat split; exact Hbn || reflexivity|].
  destruct (p4c_try_hoist_1d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets other_stmts body_n rem_budget next_tid [] body_n)
    as [[[[[pre1 bn1] post1] bud1] nt1]|] eqn:Hone.
  - apply p4c_try_hoist_1d_exact in Hone; [|exact Hnl | reflexivity | exact Hbn].
    destruct Hone as [Hp1 [Hb1 Hpt1]].
    specialize (IH caps (Z.min p4c_cap 32768%Z) aenv (used_names ++ collect_alloc_names_stmts pre1) bad_vars iv_n t_n n_lets other_stmts bn1 bud1 nt1 Hnl Hb1).
    destruct (p4c_hoist_1d_iter iters' _ _ _ _ _ _ _ _ _ _ _ _) as [[[[pre2 bn2] post2] bud2] nt2].
    destruct IH as [Hp2 [Hb2 Hpt2]].
    repeat split; try apply forallb_app_true; assumption.
  - repeat split; exact Hbn || reflexivity.
Qed.

Local Lemma p4c_try_hoist_2d_exact :
  forall caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts full_k_body
         rem_budget next_tid prefix rest pre kb' post bud' nt',
    forallb tile_stmt_exact_okb n_lets = true ->
    forallb tile_stmt_exact_okb k_lets = true ->
    forallb tile_stmt_exact_okb prefix = true ->
    forallb tile_stmt_exact_okb rest = true ->
    p4c_try_hoist_2d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts
      full_k_body rem_budget next_tid prefix rest = Some (pre, kb', post, bud', nt') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb kb' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts full_k_body rem_budget next_tid prefix rest.
  revert prefix.
  induction rest as [|st tail IH];
    intros prefix pre kb' post bud' nt' Hnl Hkl Hpre Hrest H;
    cbn [p4c_try_hoist_2d] in H; [discriminate|].
  assert (Hrest_all : forallb tile_stmt_exact_okb (st :: tail) = true) by exact Hrest.
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  destruct (p4c_match_load_at full_k_body (st :: tail))
    as [[[[[[[[[[[[tid tname] src] p_len] f_len] zp] is_zp] r0] r1] c0] c1] tail_after]|] eqn:Hm;
    [|exact (IH (prefix ++ [st]) pre kb' post bud' nt' Hnl Hkl Hpref_st Htail H)].
  pose proof (p4c_match_load_at_tail_exact _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrest_all Hm) as Hta.
  destruct (_ && _ && _);
    [|exact (IH (prefix ++ [st]) pre kb' post bud' nt' Hnl Hkl Hpref_st Htail H)].
  destruct (find_transpose_of_tid tid tail_after);
    [exact (IH (prefix ++ [st]) pre kb' post bud' nt' Hnl Hkl Hpref_st Htail H)|].
  destruct (lookup_alloc_env aenv tid) as [[[[[? pd] ?] d] ?]|];
  destruct ((_ <=? p4c_cap)%Z && (_ <=? rem_budget)%Z);
    try exact (IH (prefix ++ [st]) pre kb' post bud' nt' Hnl Hkl Hpref_st Htail H);
    injection H as <- <- <- <- <-;
    (split;
     [ match goal with
       | |- context [match ?co with Some _ => _ | None => _ end] => destruct co
       end;
       [ cbn; rewrite Bool.andb_true_r; apply forallb_app_true; [exact Hkl | reflexivity]
       | cbn; rewrite Bool.andb_true_r; apply forallb_app_true; [exact Hkl | cbn; rewrite Bool.andb_true_r; apply forallb_app_true; [exact Hnl | reflexivity]]]
     | split; [rewrite replace_tid_ref_stmts_exact; apply forallb_filter_true; apply forallb_app_true; assumption | reflexivity]]).
Qed.

Local Lemma p4c_hoist_2d_iter_exact :
  forall iters caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts k_body rem_budget next_tid,
    forallb tile_stmt_exact_okb n_lets = true ->
    forallb tile_stmt_exact_okb k_lets = true ->
    forallb tile_stmt_exact_okb k_body = true ->
    let '(pre, kb', post, _, _) :=
      p4c_hoist_2d_iter iters caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts k_body rem_budget next_tid in
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb kb' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  induction iters as [|iters' IH];
    intros caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts k_body rem_budget next_tid Hnl Hkl Hkb;
    cbn; [repeat split; exact Hkb || reflexivity|].
  destruct (p4c_try_hoist_2d caps p4c_cap aenv used_names bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts k_body rem_budget next_tid [] k_body)
    as [[[[[pre1 kb1] post1] bud1] nt1]|] eqn:Hone.
  - apply p4c_try_hoist_2d_exact in Hone; [|exact Hnl | exact Hkl | reflexivity | exact Hkb].
    destruct Hone as [Hp1 [Hb1 Hpt1]].
    specialize (IH caps (Z.min p4c_cap 32768%Z) aenv (used_names ++ collect_alloc_names_stmts pre1) bad_vars iv_n t_n n_lets ki t_k k_lets other_stmts kb1 bud1 nt1 Hnl Hkl Hb1).
    destruct (p4c_hoist_2d_iter iters' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[[pre2 kb2] post2] bud2] nt2].
    destruct IH as [Hp2 [Hb2 Hpt2]].
    repeat split; try apply forallb_app_true; assumption.
  - repeat split; exact Hkb || reflexivity.
Qed.

Local Lemma p4c_scan_outer_body_exact :
  forall caps p4c_cap aenv used_names iv_outer_vars rem_budget next_tid prefix rest,
    forallb tile_stmt_exact_okb prefix = true ->
    forallb tile_stmt_exact_okb rest = true ->
    let '(pre, out_b, post, _, _) :=
      p4c_scan_outer_body caps p4c_cap aenv used_names iv_outer_vars rem_budget next_tid prefix rest in
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb out_b = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps p4c_cap aenv used_names iv_outer_vars rem_budget next_tid prefix rest.
  revert p4c_cap used_names rem_budget next_tid prefix.
  induction rest as [|st tail IH];
    intros p4c_cap used_names rem_budget next_tid prefix Hpre Hrest; cbn.
  - repeat split; exact Hpre || reflexivity.
  - cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
    assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
      by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
    destruct st; try exact (IH p4c_cap used_names rem_budget next_tid (prefix ++ [_]) Hpref_st Htail).
    destruct kind; try exact (IH p4c_cap used_names rem_budget next_tid (prefix ++ [_]) Hpref_st Htail).
    destruct (tix_eval_const lo) as [[| |]|]; try exact (IH p4c_cap used_names rem_budget next_tid (prefix ++ [_]) Hpref_st Htail).
    destruct (tix_eval_const hi) as [t_n|]; try exact (IH p4c_cap used_names rem_budget next_tid (prefix ++ [_]) Hpref_st Htail).
    destruct (tix_eval_const step) as [[|[| |]|]|]; try exact (IH p4c_cap used_names rem_budget next_tid (prefix ++ [_]) Hpref_st Htail).
    destruct (2 <=? t_n)%Z; [|exact (IH p4c_cap used_names rem_budget next_tid (prefix ++ [_]) Hpref_st Htail)].
    assert (Hnl : forallb tile_stmt_exact_okb
                    (filter (fun s => match s with
                                      | TsLet _ e => negb (tix_has_any_var iv_outer_vars e)
                                      | _ => false
                                      end) body) = true)
      by (apply forallb_filter_true; exact Hst).
    assert (H2d :
      let '(p2, bn1, pt2, _, _) :=
        match split_at_k_reduce_loop body with
        | Some (bn_pre, (ki, t_k, k_body), bn_post) =>
            let n_scope_vars := iv_outer_vars ++ iv :: collect_let_vars_flat body in
            let k_lets := filter (fun s => match s with TsLet _ e => negb (tix_has_any_var n_scope_vars e) | _ => false end) k_body in
            let bad_2d_vars :=
              (iv_outer_vars ++ filter (fun v => negb (str_in_list v (collect_let_vars_flat (filter (fun s => match s with TsLet _ e => negb (tix_has_any_var iv_outer_vars e) | _ => false end) body)))) (collect_let_vars_flat body)) ++
              filter (fun v => negb (str_in_list v (collect_let_vars_flat k_lets))) (collect_let_vars_flat k_body) in
            let '(p2, kb', pt2, b2, n2) :=
              p4c_hoist_2d_iter (length k_body) caps p4c_cap aenv used_names bad_2d_vars
                iv t_n (filter (fun s => match s with TsLet _ e => negb (tix_has_any_var iv_outer_vars e) | _ => false end) body)
                ki t_k k_lets ((prefix ++ tail) ++ bn_pre ++ bn_post) k_body rem_budget next_tid in
            (p2, bn_pre ++ [TsFor ki (TixConst 0%Z) (TixConst t_k) (TixConst 1%Z) TlkReduce kb'] ++ bn_post, pt2, b2, n2)
        | None => ([], body, [], rem_budget, next_tid)
        end in
      forallb tile_stmt_exact_okb p2 = true /\
      forallb tile_stmt_exact_okb bn1 = true /\
      forallb tile_stmt_exact_okb pt2 = true).
    { destruct (split_at_k_reduce_loop body) as [[[bn_pre [[ki t_k] k_body]] bn_post]|] eqn:Hsp;
        [|repeat split; exact Hst || reflexivity].
      apply split_at_k_reduce_loop_exact in Hsp; [|exact Hst].
      destruct Hsp as [Hbp [Hkb Hpo]].
      assert (Hkl : forallb tile_stmt_exact_okb
                      (filter (fun s => match s with TsLet _ e => negb (tix_has_any_var (iv_outer_vars ++ iv :: collect_let_vars_flat body) e) | _ => false end) k_body) = true)
        by (apply forallb_filter_true; exact Hkb).
      cbn zeta.
      match goal with
      | |- context [p4c_hoist_2d_iter ?it ?cp ?pc ?ae ?un ?bv ?in_ ?tn ?nl ?ki_ ?tk ?kl ?os ?kb ?rb ?nt] =>
          pose proof (p4c_hoist_2d_iter_exact it cp pc ae un bv in_ tn nl ki_ tk kl os kb rb nt Hnl Hkl Hkb) as H2ok
      end.
      destruct (p4c_hoist_2d_iter _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[[p2 kb'] pt2] b2] n2].
      destruct H2ok as [Hp2 [Hkb' Hpt2]].
      split; [exact Hp2 | split; [|exact Hpt2]].
      apply forallb_app_true; [exact Hbp|].
      apply forallb_app_true; [cbn; rewrite Hkb'; reflexivity | exact Hpo]. }
    cbn zeta.
    destruct (match split_at_k_reduce_loop body with Some _ => _ | None => _ end)
      as [[[[pre2 body_n1] post2] bud1] nt1].
    destruct H2d as [Hp2 [Hbn1 Hpt2]].
    match goal with
    | |- context [p4c_hoist_1d_iter ?it ?cp ?pc ?ae ?un ?bv ?in_ ?tn ?nl ?os ?bn ?rb ?nt] =>
        pose proof (p4c_hoist_1d_iter_exact it cp pc ae un bv in_ tn nl os bn rb nt Hnl Hbn1) as H1ok
    end.
    destruct (p4c_hoist_1d_iter _ _ _ _ _ _ _ _ _ _ _ _ _) as [[[[pre1 body_n2] post1] bud2] nt2].
    destruct H1ok as [Hp1 [Hbn2 Hpt1]].
    assert (Hpref_nl : forallb tile_stmt_exact_okb (prefix ++ [TsFor iv lo hi step TlkParallel body_n2]) = true)
      by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hbn2; reflexivity]).
    match goal with
    | |- context [p4c_scan_outer_body caps ?cn aenv ?un2 iv_outer_vars bud2 nt2 ?pr tail] =>
        specialize (IH cn un2 bud2 nt2 pr Hpref_nl Htail)
    end.
    destruct (p4c_scan_outer_body caps _ aenv _ iv_outer_vars bud2 nt2 _ tail) as [[[[pre_r out_b] post_r] bud_r] nt_r].
    destruct IH as [Hpr [Hob Hptr]].
    repeat split; try (rewrite !forallb_app, ?Hp2, ?Hp1, ?Hpr, ?Hptr, ?Hpt1, ?Hpt2; reflexivity); exact Hob.
Qed.

(** Combined bottom-up P4a (LICM) + P4b (Trainium N-D K-strip) + P4c (2D matrix hoist). *)
Fixpoint hoist_readonly_and_strips_fuel (fuel : nat) (caps : tile_target_caps)
    (aenv : tile_alloc_env) (rem_budget : Z) (next_tid : nat)
    (stmts : list tile_stmt) {struct fuel}
    : list tile_stmt * Z * nat :=
  match fuel with
  | 0%nat => (stmts, rem_budget, next_tid)
  | S fuel' =>
      flat_map_state2
        (fun bud nt st =>
          match st with
          | TsFor iv lo hi step kind body =>
              let '(body1, bud_in, nt_in) :=
                hoist_readonly_and_strips_fuel fuel' caps aenv bud nt body in
              (* P4a: LICM out of [TsFor iv] *)
              let '(licm_pre, body2, licm_post, bud_licm) :=
                if loop_not_zero_trip lo hi step then
                  licm_hoist_iter (length body1) caps iv body1 bud_in
                else ([], body1, [], bud_in) in
              (* P4b: Trainium N-D K-strip promotion out of [TlkParallel] *)
              let '(strip_pre, body3, strip_post, bud_s, nt_s) :=
                match kind with
                | TlkParallel =>
                    if ttc_supports_nd_tiles caps && loop_not_zero_trip lo hi step then
                      match split_at_k_reduce_loop body2 with
                      | Some (bp_pre, (ki, k_tiles, k_body), bp_post) =>
                          let iv_par_vars := collect_dep_vars_stmts [iv] body2 in
                          let k_lets :=
                            filter (fun s =>
                              match s with
                              | TsLet _ e => negb (tix_has_any_var iv_par_vars e)
                              | _ => false
                              end) k_body in
                          let bp_other := bp_pre ++ bp_post in
                          let '(sp, kb', spt, bs, nts) :=
                            strip_promote_iter (length k_body) caps aenv iv_par_vars
                              ki k_tiles bp_other k_lets k_body bud_licm nt_in in
                          let body_new :=
                            bp_pre ++
                            [TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z)
                               TlkReduce kb'] ++
                            bp_post in
                          (sp, body_new, spt, bs, nts)
                      | None => ([], body2, [], bud_licm, nt_in)
                      end
                    else ([], body2, [], bud_licm, nt_in)
                | _ => ([], body2, [], bud_licm, nt_in)
                end in
              (* P4c: 2D Outer-Loop Read-Only Matrix Hoist on Trainium *)
              let '(mat_pre, body4, mat_post, bud_m, nt_m) :=
                match kind with
                | TlkParallel =>
                    if ttc_supports_nd_tiles caps && loop_not_zero_trip lo hi step then
                      let iv_outer_vars := collect_dep_vars_stmts [iv] body3 in
                      let base_p4c_cap := p4c_max_bytes_for caps in
                      let eff_p4c_cap :=
                        Z.min base_p4c_cap
                          (Z.max 0%Z
                            ((ttc_scratchpad_bytes caps / 2) -
                             4 * stmts_3d_strip_alloc_bytes caps body3))%Z in
                      let used0 :=
                        map (fun e => fst (fst (fst (fst (snd e))))) aenv ++
                        collect_alloc_names_stmts body3 in
                      p4c_scan_outer_body caps eff_p4c_cap aenv used0 iv_outer_vars bud_s nt_s [] body3
                    else ([], body3, [], bud_s, nt_s)
                | _ => ([], body3, [], bud_s, nt_s)
                end in
              (licm_pre ++ strip_pre ++ mat_pre ++
               [TsFor iv lo hi step kind body4] ++
               mat_post ++ strip_post ++ licm_post, bud_m, nt_m)
          | TsIf c tb eb =>
              let '(tb', b1, n1) :=
                hoist_readonly_and_strips_fuel fuel' caps aenv bud nt tb in
              let '(eb', b2, n2) :=
                hoist_readonly_and_strips_fuel fuel' caps aenv b1 n1 eb in
              ([TsIf c tb' eb'], b2, n2)
          | _ => ([st], bud, nt)
          end) rem_budget next_tid stmts
  end.

(** Generic K-loop row-DMA coalescing for prologue reduction loops whose
    per-[ki] [TsHbmLoad] feeds a [TsTranspose] writing directly into a sliced
    3D strip (e.g., LoRA's [x_raw -> x_t_strip[:, ki, :]] + [h_psum] loop). *)
Fixpoint coalesce_k_row_transpose_scan (caps : tile_target_caps) (aenv : tile_alloc_env)
    (ki : string) (k_tiles : Z) (k_lets full_k_body : list tile_stmt)
    (next_tid : nat) (rest : list tile_stmt) {struct rest}
    : option (list tile_stmt * list tile_stmt * list tile_stmt * nat) :=
  match rest with
  | [] => None
  | TsHbmLoad dst src p_len f_len false :: tail =>
      let try_here :=
        match tr_id dst, tr_slices dst, tr_id src with
        | TbrTile tid tname, [], TbrHbm _ _ =>
            let feeds_sliced_tr :=
              existsb (fun s =>
                match s with
                | TsTranspose _ _ td ts _ _ _ _ =>
                    match tr_slices td with
                    | _ :: _ => tile_ref_uses_tid tid ts
                    | [] => false
                    end
                | _ => false
                end) full_k_body in
            if feeds_sliced_tr &&
               ref_hbm_not_written_in src full_k_body &&
               Nat.eqb (count_writes_tid_stmts tid full_k_body) 1%nat &&
               Nat.eqb (count_reads_tid_stmts tid full_k_body) 1%nat &&
               existsb (stmt_is_alloc_tid tid) full_k_body &&
               existsb (stmt_is_free_tid tid) full_k_body &&
               tid_reads_unsliced_stmts tid full_k_body then
              let dt :=
                match lookup_alloc_env aenv tid with
                | Some (_, _, _, d, _) => d
                | None => TileBF16
                end in
              let row_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt)%Z in
              let k_let_vars := ki :: collect_let_vars_flat k_lets in
              let k_off := find_mul_let_var_early ki (Z.of_nat f_len) k_lets in
              if (row_bytes <=? 16384)%Z then
                match try_coalesce_contig_src_last ki k_let_vars k_off f_len k_tiles src with
                | Some coal_src =>
                    let row_tid := next_tid in
                    let row_name := (tname ++ "_row")%string in
                    let total_f := (Z.to_nat k_tiles * f_len)%nat in
                    let row_slice :=
                      mk_tile_ref (TbrTile row_tid row_name)
                        [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                         TisRange k_off (tix_simplify (TixAdd k_off (TixConst (Z.of_nat f_len))))] in
                    let k_body1 :=
                      filter (fun s =>
                        negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s ||
                              match s with TsHbmLoad d _ _ _ _ => tile_ref_uses_tid tid d | _ => false end)) full_k_body in
                    let k_body2 := replace_tid_ref_stmts tid row_slice k_body1 in
                    let pre :=
                      [TsAllocTile row_tid row_name p_len [total_f] dt false;
                       TsHbmLoad (tile_var_ref row_tid row_name) coal_src p_len total_f false] in
                    Some (pre, k_body2, [TsFreeTile row_tid], S next_tid)
                | None => None
                end
              else None
            else None
        | _, _, _ => None
        end in
      match try_here with
      | Some res => Some res
      | None => coalesce_k_row_transpose_scan caps aenv ki k_tiles k_lets full_k_body next_tid tail
      end
  | _ :: tail =>
      coalesce_k_row_transpose_scan caps aenv ki k_tiles k_lets full_k_body next_tid tail
  end.

Fixpoint coalesce_k_row_transpose_stmts_fuel (fuel : nat) (caps : tile_target_caps)
    (aenv : tile_alloc_env) (next_tid : nat) (stmts : list tile_stmt) {struct fuel}
    : list tile_stmt * nat :=
  match fuel with
  | 0%nat => (stmts, next_tid)
  | S fuel' =>
      flat_map_state1
        (fun nt st =>
          match st with
          | TsFor ki lo hi step TlkReduce body =>
              let '(body1, nt1) :=
                coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt body in
              match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
              | Some 0%Z, Some kt, Some 1%Z =>
                  if (2 <=? kt)%Z && (kt <=? 32)%Z then
                    let k_lets :=
                      filter (fun s => match s with TsLet _ _ => true | _ => false end) body1 in
                    match coalesce_k_row_transpose_scan caps aenv ki kt k_lets body1 nt1 body1 with
                    | Some (pre, body2, post, nt2) =>
                        (pre ++ [TsFor ki lo hi step TlkReduce body2] ++ post, nt2)
                    | None => ([TsFor ki lo hi step TlkReduce body1], nt1)
                    end
                  else ([TsFor ki lo hi step TlkReduce body1], nt1)
              | _, _, _ => ([TsFor ki lo hi step TlkReduce body1], nt1)
              end
          | TsFor iv lo hi step kind body =>
              let '(body1, nt1) :=
                coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt body in
              ([TsFor iv lo hi step kind body1], nt1)
          | TsIf c tb eb =>
              let '(tb1, nt1) :=
                coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt tb in
              let '(eb1, nt2) :=
                coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt1 eb in
              ([TsIf c tb1 eb1], nt2)
          | _ => ([st], nt)
          end) next_tid stmts
  end.

Definition coalesce_k_row_transpose_body (caps : tile_target_caps) (body : list tile_stmt)
    : list tile_stmt :=
  if ttc_supports_tile_slices caps then
    let aenv := collect_alloc_env_stmts body in
    let nt := S (tile_stmts_max_tid body) in
    fst (coalesce_k_row_transpose_stmts_fuel (S (tile_stmts_depth body)) caps aenv nt body)
  else body.

Definition pass_hoist_readonly_and_strips (caps : tile_target_caps)
    (sched : tile_schedule_spec) (tp : tile_program) : tile_program :=
  (* Early alloc scoping BEFORE P4/P5 so loop-local tiles sit inside their innermost loop. *)
  let body0 :=
    if ttc_allow_scoped_allocs caps then
      sink_allocs_stmts_fuel (S (tile_stmts_depth (tp_body tp))) (tp_body tp)
    else tp_body tp in
  let aenv := collect_alloc_env_stmts body0 in
  let budget := max_hoist_budget caps sched in
  let next_tid := S (tile_stmts_max_tid body0) in
  let '(body', _, _) :=
    hoist_readonly_and_strips_fuel (S (tile_stmts_depth body0))
      caps aenv budget next_tid body0 in
  tp_with_body tp (coalesce_k_row_transpose_body caps body').

Local Lemma hoist_readonly_and_strips_fuel_exact :
  forall fuel caps aenv rem_budget next_tid stmts,
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb
      (fst (fst (hoist_readonly_and_strips_fuel fuel caps aenv rem_budget next_tid stmts))) = true.
Proof.
  induction fuel as [|fuel' IH];
    intros caps aenv rem_budget next_tid stmts Hok; cbn; [exact Hok|].
  apply flat_map_state2_exact; [|exact Hok].
  intros bud nt st Hst.
  destruct st; cbn in *; try reflexivity; try (rewrite Hst; reflexivity).
  - pose proof (IH caps aenv bud nt body Hst) as Hb1.
    destruct (hoist_readonly_and_strips_fuel fuel' caps aenv bud nt body)
      as [[body1 bud_in] nt_in].
    cbn in Hb1.
    assert (Hlicm :
      let '(lp, b2, lpt, _) :=
        if loop_not_zero_trip lo hi step then
          licm_hoist_iter (length body1) caps iv body1 bud_in
        else ([], body1, [], bud_in) in
      forallb tile_stmt_exact_okb lp = true /\
      forallb tile_stmt_exact_okb b2 = true /\
      forallb tile_stmt_exact_okb lpt = true).
    { destruct (loop_not_zero_trip lo hi step).
      - apply licm_hoist_iter_exact. exact Hb1.
      - split; [reflexivity | split; [exact Hb1 | reflexivity]]. }
    destruct (if loop_not_zero_trip lo hi step then _ else _)
      as [[[licm_pre body2] licm_post] bud_licm].
    destruct Hlicm as [Hlp [Hb2 Hlpt]].
    assert (Hstrip :
      let '(sp, b3, spt, _, _) :=
        match kind with
        | TlkParallel =>
            if ttc_supports_nd_tiles caps && loop_not_zero_trip lo hi step then
              match split_at_k_reduce_loop body2 with
              | Some (bp_pre, (ki, k_tiles, k_body), bp_post) =>
                  let iv_par_vars := collect_dep_vars_stmts [iv] body2 in
                  let k_lets :=
                    filter (fun s0 =>
                      match s0 with
                      | TsLet _ e => negb (tix_has_any_var iv_par_vars e)
                      | _ => false
                      end) k_body in
                  let bp_other := bp_pre ++ bp_post in
                  let '(sp, kb', spt, bs, nts) :=
                    strip_promote_iter (length k_body) caps aenv iv_par_vars
                      ki k_tiles bp_other k_lets k_body bud_licm nt_in in
                  let body_new :=
                    bp_pre ++
                    [TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z)
                       TlkReduce kb'] ++
                    bp_post in
                  (sp, body_new, spt, bs, nts)
              | None => ([], body2, [], bud_licm, nt_in)
              end
            else ([], body2, [], bud_licm, nt_in)
        | _ => ([], body2, [], bud_licm, nt_in)
        end in
      forallb tile_stmt_exact_okb sp = true /\
      forallb tile_stmt_exact_okb b3 = true /\
      forallb tile_stmt_exact_okb spt = true).
    { destruct kind; try (split; [reflexivity | split; [exact Hb2 | reflexivity]]).
      destruct (ttc_supports_nd_tiles caps && loop_not_zero_trip lo hi step);
        [|split; [reflexivity | split; [exact Hb2 | reflexivity]]].
      destruct (split_at_k_reduce_loop body2) as [[[bp_pre [[ki k_tiles_z] k_body]] bp_post]|] eqn:Hsp;
        [|split; [reflexivity | split; [exact Hb2 | reflexivity]]].
      apply split_at_k_reduce_loop_exact in Hsp; [|exact Hb2].
      destruct Hsp as [Hbp_pre [Hkb Hbp_post]].
      assert (Hkl : forallb tile_stmt_exact_okb
                      (filter (fun s0 => match s0 with
                                         | TsLet _ e => negb (tix_has_any_var (collect_dep_vars_stmts [iv] body2) e)
                                         | _ => false
                                         end) k_body) = true)
        by (apply forallb_filter_true; exact Hkb).
      pose proof (strip_promote_iter_exact (length k_body) caps aenv
                    (collect_dep_vars_stmts [iv] body2) ki k_tiles_z
                    (bp_pre ++ bp_post) _ k_body bud_licm nt_in Hkl Hkb) as Hsp_ok.
      cbn zeta.
      destruct (strip_promote_iter _ _ _ _ _ _ _ _ _ _ _) as [[[[sp kb'] spt] bs] nts].
      destruct Hsp_ok as [Hsp1 [Hkb' Hspt1]].
      split; [exact Hsp1 | split; [|exact Hspt1]].
      apply forallb_app_true; [exact Hbp_pre|].
      apply forallb_app_true; [cbn; rewrite Hkb'; reflexivity | exact Hbp_post]. }
    destruct (match kind with TlkParallel => _ | _ => _ end)
      as [[[[strip_pre body3] strip_post] bud_s] nt_s].
    destruct Hstrip as [Hsp1 [Hb3 Hspt1]].
    assert (Hmat :
      let '(mp, b4, mpt, _, _) :=
        match kind with
        | TlkParallel =>
            if ttc_supports_nd_tiles caps && loop_not_zero_trip lo hi step then
              let eff_p4c_cap :=
                Z.min (p4c_max_bytes_for caps)
                  (Z.max 0%Z
                    ((ttc_scratchpad_bytes caps / 2) -
                     4 * stmts_3d_strip_alloc_bytes caps body3))%Z in
              let used0 :=
                map (fun e => fst (fst (fst (fst (snd e))))) aenv ++
                collect_alloc_names_stmts body3 in
              p4c_scan_outer_body caps eff_p4c_cap aenv used0 (collect_dep_vars_stmts [iv] body3) bud_s nt_s [] body3
            else ([], body3, [], bud_s, nt_s)
        | _ => ([], body3, [], bud_s, nt_s)
        end in
      forallb tile_stmt_exact_okb mp = true /\
      forallb tile_stmt_exact_okb b4 = true /\
      forallb tile_stmt_exact_okb mpt = true).
    { destruct kind; try (split; [reflexivity | split; [exact Hb3 | reflexivity]]).
      destruct (ttc_supports_nd_tiles caps && loop_not_zero_trip lo hi step);
        [|split; [reflexivity | split; [exact Hb3 | reflexivity]]].
      apply p4c_scan_outer_body_exact; [reflexivity | exact Hb3]. }
    destruct (match kind with TlkParallel => _ | _ => _ end)
      as [[[[mat_pre body4] mat_post] bud_m] nt_m].
    destruct Hmat as [Hmp1 [Hb4 Hmpt1]].
    cbn [fst]. rewrite !forallb_app. cbn [forallb tile_stmt_exact_okb].
    rewrite !forallb_app, Hlp, Hsp1, Hmp1, Hb4, Hmpt1, Hspt1, Hlpt. reflexivity.
  - apply Bool.andb_true_iff in Hst as [Ht He].
    pose proof (IH caps aenv bud nt then_b Ht) as IHt.
    destruct (hoist_readonly_and_strips_fuel fuel' caps aenv bud nt then_b)
      as [[tb' b1] n1].
    pose proof (IH caps aenv b1 n1 else_b He) as IHe.
    destruct (hoist_readonly_and_strips_fuel fuel' caps aenv b1 n1 else_b)
      as [[eb' b2] n2].
    cbn in *. rewrite IHt, IHe. reflexivity.
Qed.

Local Lemma coalesce_k_row_transpose_scan_exact :
  forall caps aenv ki kt k_lets full_k_body nt rest pre kb' post nt',
    forallb tile_stmt_exact_okb full_k_body = true ->
    coalesce_k_row_transpose_scan caps aenv ki kt k_lets full_k_body nt rest =
      Some (pre, kb', post, nt') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb kb' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps aenv ki kt k_lets full_k_body nt rest.
  induction rest as [|s tl IH]; intros pre kb' post nt' Hfk H;
    cbn [coalesce_k_row_transpose_scan] in H; [discriminate|].
  destruct s; try exact (IH pre kb' post nt' Hfk H).
  destruct zero_pad; [exact (IH pre kb' post nt' Hfk H)|].
  cbn zeta in H.
  destruct (tr_id dst) as [|tid tname| |], (tr_slices dst), (tr_id src);
    try exact (IH pre kb' post nt' Hfk H).
  match type of H with context [if ?b then _ else None] => destruct b end;
    [|exact (IH pre kb' post nt' Hfk H)].
  destruct (_ <=? 16384)%Z; [|exact (IH pre kb' post nt' Hfk H)].
  destruct (try_coalesce_contig_src_last _ _ _ _ _ _); [|exact (IH pre kb' post nt' Hfk H)].
  injection H as <- <- <- <-.
  repeat split; try reflexivity.
  rewrite replace_tid_ref_stmts_exact.
  apply forallb_filter_true. exact Hfk.
Qed.

Local Lemma coalesce_k_row_transpose_stmts_fuel_exact :
  forall fuel caps aenv nt stmts,
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb
      (fst (coalesce_k_row_transpose_stmts_fuel fuel caps aenv nt stmts)) = true.
Proof.
  induction fuel as [|fuel' IH]; intros caps aenv nt stmts Hok;
    cbn [coalesce_k_row_transpose_stmts_fuel]; [exact Hok|].
  apply flat_map_state1_exact; [|exact Hok].
  intros nt0 st Hst.
  destruct st; cbn [tile_stmt_exact_okb] in *;
    try (cbn [fst forallb tile_stmt_exact_okb]; rewrite ?Hst; reflexivity).
  - pose proof (IH caps aenv nt0 body Hst) as Hb1.
    destruct (coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt0 body) as [body1 nt1].
    cbn [fst] in Hb1.
    destruct kind; try (cbn [fst forallb tile_stmt_exact_okb]; rewrite Hb1; reflexivity).
    destruct (tix_eval_const lo) as [[| |]|], (tix_eval_const hi) as [kt|],
             (tix_eval_const step) as [[|[| |]|]|];
      try (cbn [fst forallb tile_stmt_exact_okb]; rewrite Hb1; reflexivity).
    destruct ((2 <=? kt)%Z && (kt <=? 32)%Z);
      [|cbn [fst forallb tile_stmt_exact_okb]; rewrite Hb1; reflexivity].
    destruct (coalesce_k_row_transpose_scan caps aenv iv kt _ body1 nt1 body1)
      as [[[[pre body2] post] nt2]|] eqn:Hsc;
      [|cbn [fst forallb tile_stmt_exact_okb]; rewrite Hb1; reflexivity].
    apply coalesce_k_row_transpose_scan_exact in Hsc as [Hp [Hb2 Hpt]]; [|exact Hb1].
    cbn [fst]. rewrite !forallb_app. cbn [forallb tile_stmt_exact_okb].
    rewrite Hp, Hb2, Hpt. reflexivity.
  - apply Bool.andb_true_iff in Hst as [Ht He].
    pose proof (IH caps aenv nt0 then_b Ht) as IHt.
    destruct (coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt0 then_b) as [tb1 nt1].
    pose proof (IH caps aenv nt1 else_b He) as IHe.
    destruct (coalesce_k_row_transpose_stmts_fuel fuel' caps aenv nt1 else_b) as [eb1 nt2].
    cbn [fst forallb tile_stmt_exact_okb] in *. rewrite IHt, IHe. reflexivity.
Qed.

Local Lemma coalesce_k_row_transpose_body_exact : forall caps body,
  forallb tile_stmt_exact_okb body = true ->
  forallb tile_stmt_exact_okb (coalesce_k_row_transpose_body caps body) = true.
Proof.
  intros caps body H. unfold coalesce_k_row_transpose_body.
  destruct (ttc_supports_tile_slices caps);
    [apply coalesce_k_row_transpose_stmts_fuel_exact |]; exact H.
Qed.

Theorem pass_hoist_readonly_and_strips_preserves_policy : forall caps sched pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_hoist_readonly_and_strips caps sched tp) = true.
Proof.
  intros caps sched [] tp H; unfold pass_hoist_readonly_and_strips; cbn zeta.
  - assert (Hb0 : forallb tile_stmt_exact_okb
                    (if ttc_allow_scoped_allocs caps then
                       sink_allocs_stmts_fuel (S (tile_stmts_depth (tp_body tp))) (tp_body tp)
                     else tp_body tp) = true).
    { destruct (ttc_allow_scoped_allocs caps);
        [apply sink_allocs_stmts_fuel_exact |]; exact H. }
    set (body0 := if ttc_allow_scoped_allocs caps then _ else _) in *.
    pose proof (hoist_readonly_and_strips_fuel_exact
                  (S (tile_stmts_depth body0)) caps
                  (collect_alloc_env_stmts body0)
                  (max_hoist_budget caps sched)
                  (S (tile_stmts_max_tid body0))
                  body0 Hb0) as Hex.
    destruct (hoist_readonly_and_strips_fuel _ _ _ _ _ _) as [[body' b] n].
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body].
    apply coalesce_k_row_transpose_body_exact. exact Hex.
  - destruct (hoist_readonly_and_strips_fuel _ _ _ _ _ _) as [[body' b] n].
    reflexivity.
Qed.

(** ** 6. Pass 5: Unroll-and-Jam ([pass_unroll_and_jam]) *)

Fixpoint stmts_has_double_row_stmt (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_has_double_row_stmt s || any rest
    end in
  match st with
  | TsContraction _ _ _ _ _ _ _ _ _ true => true
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_has_double_row (stmts : list tile_stmt) : bool :=
  existsb stmts_has_double_row_stmt stmts.

Fixpoint stmts_has_transpose_stmt (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_has_transpose_stmt s || any rest
    end in
  match st with
  | TsTranspose _ _ _ _ _ _ _ _ => true
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_has_transpose (stmts : list tile_stmt) : bool :=
  existsb stmts_has_transpose_stmt stmts.

Fixpoint stmts_has_store_stmt (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_has_store_stmt s || any rest
    end in
  match st with
  | TsHbmStore _ _ _ _ => true
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_has_store (stmts : list tile_stmt) : bool :=
  existsb stmts_has_store_stmt stmts.

Fixpoint stmts_drains_bank_stmt (bank : Z) (st : tile_stmt) {struct st} : bool :=
  let fix any (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => stmts_drains_bank_stmt bank s || any rest
    end in
  match st with
  | TsAccumDrain _ b _ _ _ _ _ => Z.eqb b bank
  | TsFor _ _ _ _ _ body => any body
  | TsIf _ tb eb => any tb || any eb
  | _ => false
  end.

Definition stmts_drains_bank (bank : Z) (stmts : list tile_stmt) : bool :=
  existsb (stmts_drains_bank_stmt bank) stmts.

Definition has_inner_par_contraction_loop (stmts : list tile_stmt) : bool :=
  existsb (fun s =>
    match s with
    | TsFor _ _ _ _ TlkParallel body => existsb tile_stmt_has_contraction body
    | _ => false
    end) stmts.

(** Split [outer_body] into [(outer_pre, TsFor iv_i 0 t_i 1 TlkParallel inner_body, outer_post)]
    where [outer_pre] has no HBM stores (may include Phase-1 pre-contraction setup such as LoRA,
    checked for PSUM drain in [apply_mode_a_superblock]), [inner_body] is an innermost parallel
    contraction loop (not wrapping another parallel contraction loop, e.g. outer batch [bi]),
    and [outer_post] has no contractions (may include fused epilogues such as RMSNorm or Softmax). *)
Fixpoint split_outer_par_loop (stmts : list tile_stmt)
    : option (list tile_stmt * (string * Z * list tile_stmt) * list tile_stmt) :=
  match stmts with
  | [] => None
  | (TsFor iv_i lo_i hi_i s_i TlkParallel inner_body as s) :: rest =>
      match tix_eval_const lo_i, tix_eval_const hi_i, tix_eval_const s_i with
      | Some 0%Z, Some t_i, Some 1%Z =>
          if (1 <=? t_i)%Z &&
             existsb tile_stmt_has_contraction inner_body &&
             negb (has_inner_par_contraction_loop inner_body) &&
             negb (existsb tile_stmt_has_contraction rest) then
            Some ([], (iv_i, t_i, inner_body), rest)
          else
            if negb (stmts_has_store_stmt s) then
              match split_outer_par_loop rest with
              | Some (pre, il, post) => Some (s :: pre, il, post)
              | None => None
              end
            else None
      | _, _, _ =>
          if negb (stmts_has_store_stmt s) then
            match split_outer_par_loop rest with
            | Some (pre, il, post) => Some (s :: pre, il, post)
            | None => None
            end
          else None
      end
  | s :: rest =>
      if negb (stmts_has_store_stmt s) then
        match split_outer_par_loop rest with
        | Some (pre, il, post) => Some (s :: pre, il, post)
        | None => None
        end
      else None
  end.

(** Split [inner_body] at a single [TlkReduce] loop (if any). *)
Fixpoint split_at_any_reduce_loop (stmts : list tile_stmt)
    : option (list tile_stmt * (string * tix_expr * tix_expr * tix_expr * list tile_stmt) * list tile_stmt) :=
  match stmts with
  | [] => None
  | (TsFor ki lo hi step TlkReduce k_body) :: rest =>
      Some ([], (ki, lo, hi, step, k_body), rest)
  | s :: rest =>
      match split_at_any_reduce_loop rest with
      | Some (pre, kl, post) => Some (s :: pre, kl, post)
      | None => None
      end
  end.

(** Split [stmts] into [(up_to_last_contraction, after_last_contraction)] when there is
    no [TlkReduce] loop (e.g., 1-trip K already unrolled by Pass 1). *)
Fixpoint split_after_last_contraction (stmts : list tile_stmt)
    : list tile_stmt * list tile_stmt :=
  match stmts with
  | [] => ([], [])
  | s :: rest =>
      if existsb tile_stmt_has_contraction rest then
        let '(pre, post) := split_after_last_contraction rest in
        (s :: pre, post)
      else if tile_stmt_has_contraction s then
        ([s], rest)
      else
        ([], s :: rest)
  end.

(** Rename every [TsLet v e] in [lets_stmts] to [v ++ suffix], updating both
    subsequent [lets_stmts] and [body_stmts]. *)
Definition apply_var_ren_stmt (ren : list (string * string)) (st : tile_stmt) : tile_stmt :=
  fold_left (fun s p => subst_tix_stmt (fst p) (TixVar (snd p)) s) ren st.

Definition apply_var_ren_stmts (ren : list (string * string)) (stmts : list tile_stmt)
    : list tile_stmt :=
  fold_left (fun xs p => subst_tix_stmts (fst p) (TixVar (snd p)) xs) ren stmts.

Fixpoint rename_lets_aux (suffix : string) (ren : list (string * string))
    (lets : list tile_stmt) : list tile_stmt * list (string * string) :=
  match lets with
  | [] => ([], ren)
  | TsLet v e :: rest =>
      let e' := fold_left (fun ex p => subst_tix (fst p) (TixVar (snd p)) ex) ren e in
      let v' := (v ++ suffix)%string in
      let '(rest', ren') := rename_lets_aux suffix (ren ++ [(v, v')]) rest in
      (TsLet v' e' :: rest', ren')
  | s :: rest =>
      let s' := apply_var_ren_stmt ren s in
      let '(rest', ren') := rename_lets_aux suffix ren rest in
      (s' :: rest', ren')
  end.

Definition rename_lets_in_stmts (suffix : string) (lets : list tile_stmt)
    (target : list tile_stmt) : list tile_stmt * list tile_stmt :=
  let '(lets', ren) := rename_lets_aux suffix [] lets in
  (lets', apply_var_ren_stmts ren target).

Local Lemma subst_tix_stmt_exact_helper : forall v rep st,
  tile_stmt_exact_okb (subst_tix_stmt v rep st) = tile_stmt_exact_okb st.
Proof.
  intros v rep st.
  pose proof (subst_tix_stmts_preserves_exact v rep [st]) as H.
  cbn in H. destruct (tile_stmt_let_shadows v st); cbn in H;
    rewrite !Bool.andb_true_r in H; exact H.
Qed.

Local Lemma apply_var_ren_stmt_exact : forall ren st,
  tile_stmt_exact_okb (apply_var_ren_stmt ren st) = tile_stmt_exact_okb st.
Proof.
  intros ren. unfold apply_var_ren_stmt.
  induction ren as [|[u u'] rest IH]; intro st; cbn; [reflexivity|].
  rewrite IH, subst_tix_stmt_exact_helper. reflexivity.
Qed.

Local Lemma apply_var_ren_stmts_exact : forall ren stmts,
  forallb tile_stmt_exact_okb (apply_var_ren_stmts ren stmts) =
  forallb tile_stmt_exact_okb stmts.
Proof.
  intros ren. unfold apply_var_ren_stmts.
  induction ren as [|[u u'] rest IH]; intro stmts; cbn; [reflexivity|].
  rewrite IH.
  change (tile_stmts_policy_okb TilePolicyExact (subst_tix_stmts u (TixVar u') stmts) =
          tile_stmts_policy_okb TilePolicyExact stmts).
  apply subst_tix_stmts_preserves_exact.
Qed.

Local Lemma rename_lets_aux_exact : forall suffix ren lets,
  forallb tile_stmt_exact_okb lets = true ->
  forallb tile_stmt_exact_okb (fst (rename_lets_aux suffix ren lets)) = true.
Proof.
  intros suffix ren lets. revert ren.
  induction lets as [|s rest IH]; intros ren Hl; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hl as [Hs Hr].
  destruct s;
    try (specialize (IH ren Hr);
         destruct (rename_lets_aux suffix ren rest) as [r' ren'];
         cbn [fst forallb] in *; rewrite apply_var_ren_stmt_exact, Hs, IH; reflexivity).
  specialize (IH (ren ++ [(iv, (iv ++ suffix)%string)]) Hr).
  destruct (rename_lets_aux suffix (ren ++ [(iv, (iv ++ suffix)%string)]) rest) as [r' ren'].
  cbn in *. exact IH.
Qed.

Local Lemma rename_lets_in_stmts_exact : forall suffix lets target,
  forallb tile_stmt_exact_okb lets = true ->
  forallb tile_stmt_exact_okb target = true ->
  let '(l', t') := rename_lets_in_stmts suffix lets target in
  forallb tile_stmt_exact_okb l' = true /\
  forallb tile_stmt_exact_okb t' = true.
Proof.
  intros suffix lets target Hl Ht.
  unfold rename_lets_in_stmts.
  pose proof (rename_lets_aux_exact suffix [] lets Hl) as Haux.
  destruct (rename_lets_aux suffix [] lets) as [lets' ren].
  cbn in Haux. split; [exact Haux|].
  rewrite apply_var_ren_stmts_exact. exact Ht.
Qed.

(** Lookup accumulator [(p_dim, f_dim)] for a given PSUM bank from [stmts]. *)
Fixpoint find_accum_dims_stmt (bank : Z) (st : tile_stmt) {struct st}
    : option (nat * nat) :=
  let fix go (xs : list tile_stmt) {struct xs} : option (nat * nat) :=
    match xs with
    | [] => None
    | s :: rest =>
        match find_accum_dims_stmt bank s with
        | Some d => Some d
        | None => go rest
        end
    end in
  match st with
  | TsAllocAccum b _ p f => if Z.eqb b bank then Some (p, f) else None
  | TsContraction b _ _ _ m _ n _ _ _ => if Z.eqb b bank then Some (m, n) else None
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb =>
      match go tb with
      | Some d => Some d
      | None => go eb
      end
  | _ => None
  end.

Fixpoint find_accum_dims_for_bank_opt (bank : Z) (stmts : list tile_stmt)
    : option (nat * nat) :=
  match stmts with
  | [] => None
  | s :: rest =>
      match find_accum_dims_stmt bank s with
      | Some d => Some d
      | None => find_accum_dims_for_bank_opt bank rest
      end
  end.

Definition find_accum_dims_for_bank (bank : Z) (stmts : list tile_stmt) : nat * nat :=
  match find_accum_dims_for_bank_opt bank stmts with
  | Some d => d
  | None => (128%nat, 512%nat)
  end.

Definition superblock_psum_name (r c a_idx accum_per_tile : nat) : string :=
  if Nat.eqb accum_per_tile 1%nat then
    ("psum_" ++ nat_to_str r ++ nat_to_str c)%string
  else
    ("psum_" ++ nat_to_str r ++ "_" ++ nat_to_str c ++ "_" ++ nat_to_str a_idx)%string.

Fixpoint build_slot_bank_map (r c si accum_per_tile a_idx : nat)
    (orig_banks : list Z) : list (Z * (Z * string)) :=
  match orig_banks with
  | [] => []
  | ob :: rest =>
      let nb := Z.of_nat ((r * si + c) * accum_per_tile + a_idx) in
      let nm := superblock_psum_name r c a_idx accum_per_tile in
      (ob, (nb, nm)) :: build_slot_bank_map r c si accum_per_tile (S a_idx) rest
  end.

Definition outer_pre_live_bytes (caps : tile_target_caps) (stmts : list tile_stmt) : Z :=
  fold_left (fun acc st =>
    match st with
    | TsAllocTile tid _ p fdims dt _ =>
        if tile_stmts_frees_tid tid stmts then acc
        else (acc + tile_alloc_budget_bytes caps p fdims dt)%Z
    | _ => acc
    end) stmts 0%Z.

Definition outer_post_peak_bytes (caps : tile_target_caps) (stmts : list tile_stmt) : Z :=
  fold_left (fun acc st =>
    match st with
    | TsAllocTile _ _ p fdims dt _ =>
        (acc + tile_alloc_budget_bytes caps p fdims dt)%Z
    | _ => acc
    end) stmts 0%Z.

Definition stmt_is_load_tid (tid : nat) (st : tile_stmt) : bool :=
  match st with
  | TsHbmLoad dst _ _ _ _ =>
      match tr_id dst, tr_slices dst with
      | TbrTile t _, [] => Nat.eqb t tid
      | _, _ => false
      end
  | _ => false
  end.

(** Lift an inner-K [TsHbmLoad + TsTranspose] chain out of [k_body] into a pre-K
    3D strip loop (used for multi-accum kernels like SwiGLU so [t_psum] bank 7 is
    drained before all 8 PSUM banks are used by the superblocked matmuls). *)
Fixpoint try_lift_k_transpose_scan
    (caps : tile_target_caps) (aenv : tile_alloc_env) (o_vars i_vars : list string)
    (ki : string) (k_tiles : Z) (k_shared_lets full_k_body : list tile_stmt)
    (next_tid : nat) (rest : list tile_stmt) {struct rest}
    : option (bool * tile_stmt * list tile_stmt * list tile_stmt * list tile_stmt * Z * nat) :=
  match rest with
  | [] => None
  | TsHbmLoad dst src p_len f_len zp :: tail =>
      let try_here :=
        match tr_id dst, tr_slices dst with
        | TbrTile tid_raw tname_raw, [] =>
            if negb zp &&
               ref_hbm_not_written_in src full_k_body &&
               Nat.eqb (count_writes_tid_stmts tid_raw full_k_body) 1%nat &&
               Nat.eqb (count_reads_tid_stmts tid_raw full_k_body) 1%nat &&
               existsb (stmt_is_alloc_tid tid_raw) full_k_body then
              match find_transpose_of_tid tid_raw full_k_body with
              | Some (tb, tn, tid_t, tname_t, r, c, dt_t, be) =>
                  let src_is_i :=
                    tile_ref_has_any_var i_vars src && negb (tile_ref_has_any_var o_vars src) in
                  let src_is_o :=
                    tile_ref_has_any_var o_vars src && negb (tile_ref_has_any_var i_vars src) in
                  let strip_bytes := (k_tiles * Z.of_nat r * tile_dtype_bytes dt_t)%Z in
                  if (src_is_i || src_is_o) &&
                     Nat.eqb (count_writes_tid_stmts tid_t full_k_body) 1%nat &&
                     existsb (stmt_is_alloc_tid tid_t) full_k_body &&
                     tid_reads_unsliced_stmts tid_t full_k_body &&
                     (strip_bytes <=? 16384)%Z then
                    let dt_raw :=
                      match lookup_alloc_env aenv tid_raw with
                      | Some (_, _, _, d, _) => d
                      | None => TileBF16
                      end in
                    let strip_tid := next_tid in
                    let tmp_tid := S next_tid in
                    let strip_name := (tname_t ++ "_strip")%string in
                    let tmp_name := (tname_raw ++ "_pre")%string in
                    let strip_slice_ref :=
                      mk_tile_ref (TbrTile strip_tid strip_name)
                        [TisRange (TixConst 0%Z) (TixConst (Z.of_nat c));
                         TisIndex (TixVar ki);
                         TisRange (TixConst 0%Z) (TixConst (Z.of_nat r))] in
                    let k_let_vars := ki :: collect_let_vars_flat k_shared_lets in
                    let k_off := find_mul_let_var_early ki (Z.of_nat f_len) k_shared_lets in
                    let row_bytes := (k_tiles * Z.of_nat f_len * tile_dtype_bytes dt_raw)%Z in
                    let coal_row_opt :=
                      if ttc_supports_tile_slices caps && negb zp && (row_bytes <=? 16384)%Z then
                        try_coalesce_contig_src_last ki k_let_vars k_off f_len k_tiles src
                      else None in
                    let lifted_pre :=
                      match coal_row_opt with
                      | Some coal_src =>
                          let row_name := (tname_raw ++ "_row")%string in
                          let row_slice :=
                            mk_tile_ref (TbrTile tmp_tid row_name)
                              [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_len));
                               TisRange k_off (tix_simplify (TixAdd k_off (TixConst (Z.of_nat f_len))))] in
                          let pre_loop :=
                            TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                              (k_shared_lets ++
                               [TsTranspose tb tn strip_slice_ref row_slice r c dt_t be]) in
                          [TsAllocTile strip_tid strip_name c [Z.to_nat k_tiles; r] dt_t false;
                           TsAllocTile tmp_tid row_name p_len [(Z.to_nat k_tiles * f_len)%nat] dt_raw false;
                           TsHbmLoad (tile_var_ref tmp_tid row_name) coal_src
                             p_len (Z.to_nat k_tiles * f_len)%nat false;
                           pre_loop;
                           TsFreeTile tmp_tid]
                      | None =>
                          let pre_loop :=
                            TsFor ki (TixConst 0%Z) (TixConst k_tiles) (TixConst 1%Z) TlkParallel
                              (k_shared_lets ++
                               [TsAllocTile tmp_tid tmp_name p_len [f_len] dt_raw false;
                                TsHbmLoad (tile_var_ref tmp_tid tmp_name) src p_len f_len zp;
                                TsTranspose tb tn strip_slice_ref (tile_var_ref tmp_tid tmp_name)
                                  r c dt_t be;
                                TsFreeTile tmp_tid]) in
                          [TsAllocTile strip_tid strip_name c [Z.to_nat k_tiles; r] dt_t false;
                           pre_loop]
                      end in
                    let lifted_post := [TsFreeTile strip_tid] in
                    let k_body1 :=
                      filter (fun s =>
                        negb (stmt_is_alloc_tid tid_raw s || stmt_is_free_tid tid_raw s ||
                              stmt_is_alloc_tid tid_t s || stmt_is_free_tid tid_t s ||
                              stmt_is_load_tid tid_raw s || stmt_is_transpose_of tid_raw tid_t s))
                        full_k_body in
                    let k_body2 := replace_tid_ref_stmts tid_t strip_slice_ref k_body1 in
                    Some (src_is_i, TsAllocAccum tb tn c r, lifted_pre, lifted_post,
                          k_body2, strip_bytes, S (S next_tid))
                  else None
              | None => None
              end
            else None
        | _, _ => None
        end in
      match try_here with
      | Some res => Some res
      | None =>
          try_lift_k_transpose_scan caps aenv o_vars i_vars ki k_tiles k_shared_lets
            full_k_body next_tid tail
      end
  | _ :: tail =>
      try_lift_k_transpose_scan caps aenv o_vars i_vars ki k_tiles k_shared_lets
        full_k_body next_tid tail
  end.

Definition has_large_row_alloc (stmts : list tile_stmt) : bool :=
  existsb (fun s =>
    match s with
    | TsAllocTile _ _ _ [f] dt _ => (4096 <=? Z.of_nat f * tile_dtype_bytes dt)%Z
    | _ => false
    end) stmts.

Definition has_large_live_row_alloc (outer_pre outer_post : list tile_stmt) : bool :=
  existsb (fun s =>
    match s with
    | TsAllocTile tid _ _ [f] dt _ =>
        (4096 <=? Z.of_nat f * tile_dtype_bytes dt)%Z &&
        negb (existsb (stmt_is_free_tid tid) outer_pre)
    | _ => false
    end) outer_pre ||
  has_large_row_alloc outer_post.

Fixpoint find_first_contraction_refs (stmts : list tile_stmt)
    : option (tile_ref * tile_ref) :=
  let fix go_stmt (st : tile_stmt) {struct st} : option (tile_ref * tile_ref) :=
    let fix go_list (xs : list tile_stmt) {struct xs} : option (tile_ref * tile_ref) :=
      match xs with
      | [] => None
      | s :: r =>
          match go_stmt s with
          | Some p => Some p
          | None => go_list r
          end
      end in
    match st with
    | TsContraction _ _ lhs rhs _ _ _ _ _ _ => Some (lhs, rhs)
    | TsFor _ _ _ _ _ body => go_list body
    | TsIf _ tb eb =>
        match go_list tb with
        | Some p => Some p
        | None => go_list eb
        end
    | _ => None
    end in
  match stmts with
  | [] => None
  | s :: rest =>
      match go_stmt s with
      | Some p => Some p
      | None => find_first_contraction_refs rest
      end
  end.

Fixpoint pick_auto_superblock (cands : list (nat * nat)) (t_o t_i accum_per_tile avail_banks : nat)
    (max_so : nat) : nat * nat :=
  match cands with
  | [] => (1%nat, 1%nat)
  | (so, si) :: rest =>
      if Nat.leb so max_so &&
         Nat.eqb (Nat.modulo t_o so) 0%nat &&
         Nat.eqb (Nat.modulo t_i si) 0%nat &&
         Nat.leb (so * si * accum_per_tile) avail_banks then
        (so, si)
      else
        pick_auto_superblock rest t_o t_i accum_per_tile avail_banks max_so
  end.

Fixpoint pick_auto_superblock_peel (cands : list (nat * nat))
    (t_o t_i accum_per_tile avail_banks max_so min_tiles : nat) : option (nat * nat) :=
  match cands with
  | [] => None
  | (so, si) :: rest =>
      if (2 <=? so)%nat && Nat.leb so max_so && Nat.ltb so t_o &&
         negb (Nat.eqb (Nat.modulo t_o so) 0%nat) &&
         Nat.eqb (Nat.modulo t_i si) 0%nat &&
         Nat.leb (so * si * accum_per_tile) avail_banks &&
         Nat.leb min_tiles (so * si) then
        Some (so, si)
      else
        pick_auto_superblock_peel rest t_o t_i accum_per_tile avail_banks max_so min_tiles
  end.

Definition select_superblock_factors (caps : tile_target_caps) (sched : tile_schedule_spec)
    (lhs_is_inner inner_streams_hbm : bool) (t_o t_i accum_per_tile avail_banks max_so : nat)
    (has_if : bool) : nat * nat :=
  let sm := tss_superblock_m sched in
  let sn := tss_superblock_n sched in
  let '(req_o, req_i) := if lhs_is_inner then (sn, sm) else (sm, sn) in
  if (1 <? sm)%nat || (1 <? sn)%nat then
    if (1 <=? req_o)%nat && (1 <=? req_i)%nat &&
       Nat.leb req_o max_so &&
       Nat.eqb (Nat.modulo t_o req_o) 0%nat &&
       Nat.eqb (Nat.modulo t_i req_i) 0%nat &&
       Nat.leb (req_o * req_i * accum_per_tile) avail_banks then
      (req_o, req_i)
    else (1%nat, 1%nat)
  else if negb has_if && (1 <=? accum_per_tile)%nat &&
          ((2 <=? t_o)%nat || (2 <=? t_i)%nat) then
    (* Prefer 4x2 when moving rhs is outer (lhs_is_inner) OR when inner rhs is streamed
       from HBM (halving outer trips / HBM reloads of streamed W/B); otherwise prefer
       2 on stationary (lhs) x 4 on moving (rhs) for 4x PE stationary reuse! *)
    let prefer_4x2 := lhs_is_inner || inner_streams_hbm in
    let cands :=
      if prefer_4x2 then
        [(4%nat, 2%nat); (2%nat, 4%nat); (2%nat, 2%nat);
         (4%nat, 1%nat); (1%nat, 4%nat); (2%nat, 1%nat); (1%nat, 2%nat)]
      else
        [(2%nat, 4%nat); (4%nat, 2%nat); (2%nat, 2%nat);
         (1%nat, 4%nat); (4%nat, 1%nat); (1%nat, 2%nat); (2%nat, 1%nat)] in
    let '(so0, si0) := pick_auto_superblock cands t_o t_i accum_per_tile avail_banks max_so in
    if Nat.eqb so0 1%nat && (3 <=? t_o)%nat && (2 <=? max_so)%nat then
      let peel_cands :=
        if prefer_4x2 then
          [(4%nat, 2%nat); (2%nat, 4%nat); (2%nat, 2%nat); (2%nat, 1%nat)]
        else
          [(2%nat, 4%nat); (4%nat, 2%nat); (2%nat, 2%nat); (2%nat, 1%nat)] in
      match pick_auto_superblock_peel peel_cands t_o t_i accum_per_tile avail_banks
              max_so (so0 * si0)%nat with
      | Some (sp_o, sp_i) => (sp_o, sp_i)
      | None => (so0, si0)
      end
    else (so0, si0)
  else (1%nat, 1%nat).

(** Helper: classify sequential [TsLet] chains inside [k_body] into [o]-only,
    [i]-only, and [both] variable sets. *)
Fixpoint classify_k_body_lets (o_lv i_lv both_lv : list string) (stmts : list tile_stmt)
    : list string * list string * list string :=
  match stmts with
  | [] => (o_lv, i_lv, both_lv)
  | TsLet v e :: rest =>
      let dep_o := tix_has_any_var o_lv e in
      let dep_i := tix_has_any_var i_lv e in
      let dep_b := tix_has_any_var both_lv e in
      if dep_b || (dep_o && dep_i) then
        classify_k_body_lets o_lv i_lv (v :: both_lv) rest
      else if dep_o then
        classify_k_body_lets (v :: o_lv) i_lv both_lv rest
      else if dep_i then
        classify_k_body_lets o_lv (v :: i_lv) both_lv rest
      else
        classify_k_body_lets o_lv i_lv both_lv rest
  | _ :: rest => classify_k_body_lets o_lv i_lv both_lv rest
  end.

Fixpoint classify_k_body_go (o_tids i_tids : list nat)
    (o_lv i_lv both_lv : list string) (stmts : list tile_stmt)
    : list tile_stmt * list tile_stmt * list tile_stmt *
      list tile_stmt * list tile_stmt * list tile_stmt :=
  match stmts with
  | [] => ([], [], [], [], [], [])
  | st :: rest =>
      match st with
      | TsLet v e =>
          let dep_o := tix_has_any_var o_lv e in
          let dep_i := tix_has_any_var i_lv e in
          let dep_b := tix_has_any_var both_lv e in
          if dep_b || (dep_o && dep_i) then
            let '(sh, os, ofr, is_, ifr, bth) :=
              classify_k_body_go o_tids i_tids o_lv i_lv (v :: both_lv) rest in
            (sh, os, ofr, is_, ifr, st :: bth)
          else if dep_o then
            let '(sh, os, ofr, is_, ifr, bth) :=
              classify_k_body_go o_tids i_tids (v :: o_lv) i_lv both_lv rest in
            (sh, st :: os, ofr, is_, ifr, bth)
          else if dep_i then
            let '(sh, os, ofr, is_, ifr, bth) :=
              classify_k_body_go o_tids i_tids o_lv (v :: i_lv) both_lv rest in
            (sh, os, ofr, st :: is_, ifr, bth)
          else
            let '(sh, os, ofr, is_, ifr, bth) :=
              classify_k_body_go o_tids i_tids o_lv i_lv both_lv rest in
            (st :: sh, os, ofr, is_, ifr, bth)
      | _ =>
          let '(sh, os, ofr, is_, ifr, bth) :=
            classify_k_body_go o_tids i_tids o_lv i_lv both_lv rest in
          let is_o_only :=
            match st with
            | TsContraction _ _ _ _ _ _ _ _ _ _ | TsAccumDrain _ _ _ _ _ _ _
            | TsAllocAccum _ _ _ _ | TsLet _ _ => false
            | TsAllocTile t _ _ _ _ _ | TsFreeTile t | TsZeroTile t _ =>
                nat_in_list t o_tids
            | _ =>
                existsb (fun t => tile_stmt_writes_tid t st) o_tids &&
                negb (tile_stmt_has_any_var (i_lv ++ both_lv) st ||
                      existsb (fun t => tile_stmt_uses_tid t st) i_tids)
            end in
          let is_i_only :=
            match st with
            | TsContraction _ _ _ _ _ _ _ _ _ _ | TsAccumDrain _ _ _ _ _ _ _
            | TsAllocAccum _ _ _ _ | TsLet _ _ => false
            | TsAllocTile t _ _ _ _ _ | TsFreeTile t | TsZeroTile t _ =>
                nat_in_list t i_tids
            | _ =>
                existsb (fun t => tile_stmt_writes_tid t st) i_tids &&
                negb (tile_stmt_has_any_var (o_lv ++ both_lv) st ||
                      existsb (fun t => tile_stmt_uses_tid t st) o_tids)
            end in
          if is_o_only then
            match st with
            | TsFreeTile _ => (sh, os, st :: ofr, is_, ifr, bth)
            | _ => (sh, st :: os, ofr, is_, ifr, bth)
            end
          else if is_i_only then
            match st with
            | TsFreeTile _ => (sh, os, ofr, is_, st :: ifr, bth)
            | _ => (sh, os, ofr, st :: is_, ifr, bth)
            end
          else
            (sh, os, ofr, is_, ifr, st :: bth)
      end
  end.

(** Partition [k_body] (already stripped of [TsAllocAccum]) into shared lets,
    [iv_o]-only setup/frees, [iv_i]-only setup/frees, and per-[(r, c)] contraction/both
    statements. Classifies [TsLet]s sequentially by [o_vars]/[i_vars] dependence,
    and only promotes tiles allocated inside [k_body] into [o_setup]/[i_setup]. *)
Definition classify_k_body (o_vars i_vars : list string) (k_body : list tile_stmt)
    : list tile_stmt * list tile_stmt * list tile_stmt *
      list tile_stmt * list tile_stmt * list tile_stmt :=
  let k_let_names := collect_let_vars_flat k_body in
  let o_init := filter (fun v => negb (str_in_list v k_let_names) && negb (str_in_list v i_vars)) o_vars in
  let i_init := filter (fun v => negb (str_in_list v k_let_names) && negb (str_in_list v o_vars)) i_vars in
  let both_init := filter (fun v => negb (str_in_list v k_let_names) && str_in_list v i_vars) o_vars in
  let '(o_all_vars, i_all_vars, both_all_vars) :=
    classify_k_body_lets o_init i_init both_init k_body in
  let k_alloc_tids := map fst (collect_alloc_tids_stmts k_body) in
  let o_tids_raw := collect_iv_tids_stmts o_all_vars k_body in
  let i_tids_raw := collect_iv_tids_stmts i_all_vars k_body in
  let both_tids_raw := collect_iv_tids_stmts both_all_vars k_body in
  let o_cand :=
    filter (fun t => negb (nat_in_list t i_tids_raw || nat_in_list t both_tids_raw)) o_tids_raw in
  let i_cand :=
    filter (fun t => negb (nat_in_list t o_tids_raw || nat_in_list t both_tids_raw)) i_tids_raw in
  let o_tids :=
    if forallb (fun t => nat_in_list t k_alloc_tids) o_cand then o_cand else [] in
  let i_tids :=
    if forallb (fun t => nat_in_list t k_alloc_tids) i_cand then i_cand else [] in
  classify_k_body_go o_tids i_tids o_init i_init both_init k_body.

(** Structural fallback for stationary-axis detection from output [TsHbmStore] slices:
    last slice = moving (RHS/N) axis, second-to-last slice = stationary (LHS/M) axis. *)
Fixpoint hbm_store_lhs_is_inner (o_vars i_vars : list string) (stmts : list tile_stmt)
    : bool :=
  let fix go_stmt (st : tile_stmt) {struct st} : option bool :=
    let fix go_list (xs : list tile_stmt) {struct xs} : option bool :=
      match xs with
      | [] => None
      | s :: r =>
          match go_stmt s with
          | Some b => Some b
          | None => go_list r
          end
      end in
    match st with
    | TsHbmStore dst _ _ _ =>
        match split_last_slice (tr_slices dst) with
        | Some (pref, col_sl) =>
            let co := tile_slice_has_any_var o_vars col_sl in
            let ci := tile_slice_has_any_var i_vars col_sl in
            if co && negb ci then Some true
            else if ci && negb co then Some false
            else
              match split_last_slice pref with
              | Some (_, row_sl) =>
                  let ro := tile_slice_has_any_var o_vars row_sl in
                  let ri := tile_slice_has_any_var i_vars row_sl in
                  if ri && negb ro then Some true
                  else if ro && negb ri then Some false
                  else None
              | None => None
              end
        | None => None
        end
    | TsFor _ _ _ _ _ body => go_list body
    | TsIf _ tb eb =>
        match go_list tb with
        | Some b => Some b
        | None => go_list eb
        end
    | _ => None
    end in
  match stmts with
  | [] => false
  | s :: rest =>
      match go_stmt s with
      | Some b => b
      | None => hbm_store_lhs_is_inner o_vars i_vars rest
      end
  end.

Definition subst_and_simplify_stmts (v : string) (rep : tix_expr) (stmts : list tile_stmt)
    : list tile_stmt :=
  subst_tix_stmts v (tix_simplify rep) stmts.

Definition slot_iv_expr (iv_g : string) (stride idx : nat) (groups : nat) : tix_expr :=
  if Nat.eqb groups 1%nat then TixConst (Z.of_nat idx)
  else if Nat.eqb stride 1%nat then TixVar iv_g
  else
    tix_simplify
      (TixAdd (TixMul (TixVar iv_g) (TixConst (Z.of_nat stride)))
              (TixConst (Z.of_nat idx))).

(** Build per-slot alpha-renamed copies for [r = 0 .. so-1] or [c = 0 .. si-1]. *)
Fixpoint build_1d_ren_maps (prefix_tag : string) (tids : list (nat * string))
    (count idx next_tid : nat) : list (list (nat * (nat * string))) * nat :=
  match count with
  | 0%nat => ([], next_tid)
  | S count' =>
      let suf := (prefix_tag ++ nat_to_str idx)%string in
      let '(ren, nt1) := build_fresh_tid_ren suf next_tid tids in
      let '(rest, nt2) := build_1d_ren_maps prefix_tag tids count' (S idx) nt1 in
      (ren :: rest, nt2)
  end.

Fixpoint build_2d_ren_maps (tids : list (nat * string))
    (so si r c next_tid : nat) : list (nat * nat * list (nat * (nat * string))) * nat :=
  match so with
  | 0%nat => ([], next_tid)
  | S so' =>
      let fix row_go (rem_c cur_c nt : nat)
          : list (nat * nat * list (nat * (nat * string))) * nat :=
        match rem_c with
        | 0%nat => ([], nt)
        | S rem_c' =>
            let suf := ("_" ++ nat_to_str r ++ nat_to_str cur_c)%string in
            let '(ren, nt1) := build_fresh_tid_ren suf nt tids in
            let '(rest_row, nt2) := row_go rem_c' (S cur_c) nt1 in
            ((r, cur_c, ren) :: rest_row, nt2)
        end in
      let '(row_maps, nt1) := row_go si c next_tid in
      let '(rest_maps, nt2) := build_2d_ren_maps tids so' si (S r) c nt1 in
      (row_maps ++ rest_maps, nt2)
  end.

Fixpoint lookup_2d_ren (maps : list (nat * nat * list (nat * (nat * string)))) (r c : nat)
    : list (nat * (nat * string)) :=
  match maps with
  | [] => []
  | (r', c', m) :: rest =>
      if Nat.eqb r r' && Nat.eqb c c' then m else lookup_2d_ren rest r c
  end.

Definition build_rc_pairs (so si : nat) : list (nat * nat) :=
  flat_map (fun r => map (fun c => (r, c)) (seq 0%nat si)) (seq 0%nat so).

Definition build_rc_pairs_col_major (so si : nat) : list (nat * nat) :=
  flat_map (fun c => map (fun r => (r, c)) (seq 0%nat so)) (seq 0%nat si).

(** Coalesce [u >= 2] unrolled streaming K-loop HBM loads with contiguous free-dim
    columns into ONE wide [(p, u * f)] SBUF load + per-slot slices. *)
Definition try_coalesce_k_stream_setup
    (caps : tile_target_caps) (setup frees k_both : list tile_stmt)
    (iv iv_g : string) (u g : nat) (axis_lets : list tile_stmt)
    (axis_vars : list string) (next_tid : nat)
    : option (nat * nat * string * nat * nat * list tile_stmt * list tile_stmt * nat) :=
  if ttc_supports_tile_slices caps && (2 <=? u)%nat then
    match setup, frees with
    | [TsAllocTile tid tname p_dim [f_dim] dt false;
       TsHbmLoad dst src p_len f_len false], [TsFreeTile tid'] =>
        match tr_id dst, tr_slices dst, tr_id src with
        | TbrTile dtid _, [], TbrHbm _ _ =>
            if Nat.eqb tid tid' && Nat.eqb tid dtid &&
               Nat.eqb p_dim p_len && Nat.eqb f_dim f_len &&
               tid_reads_unsliced_stmts tid k_both &&
               ((Z.of_nat u * Z.of_nat f_dim * tile_dtype_bytes dt) <=? 16384)%Z then
              let f_z := Z.of_nat f_dim in
              let off := find_mul_let_var_early iv f_z axis_lets in
              match split_last_slice (tr_slices src) with
              | Some (pref, TisRange lo hi) =>
                  if negb (existsb (tile_slice_has_any_var axis_vars) pref) &&
                     tix_matches_mul_off iv off f_z lo &&
                     tix_is_plus_const lo hi f_z then
                    let blk_tid := next_tid in
                    let blk_name := (tname ++ "_blk")%string in
                    let total_f := (u * f_dim)%nat in
                    let base_lo :=
                      if Nat.eqb g 1%nat then TixConst 0%Z
                      else tix_simplify (TixMul (TixVar iv_g) (TixConst (Z.of_nat total_f))) in
                    let base_hi := tix_simplify (TixAdd base_lo (TixConst (Z.of_nat total_f))) in
                    let coal_src := mk_tile_ref (tr_id src) (pref ++ [TisRange base_lo base_hi]) in
                    let coal_setup :=
                      [TsAllocTile blk_tid blk_name p_dim [total_f] dt false;
                       TsHbmLoad (tile_var_ref blk_tid blk_name) coal_src p_dim total_f false] in
                    Some (tid, blk_tid, blk_name, p_dim, f_dim,
                          coal_setup, [TsFreeTile blk_tid], S next_tid)
                  else None
              | _ => None
              end
            else None
        | _, _, _ => None
        end
    | _, _ => None
    end
  else None.

Definition slice_is_full_2d (p f : nat) (sls : list tile_slice) : bool :=
  match sls with
  | [] => true
  | [TisRange r0 r1; TisRange c0 c1] =>
      tix_eqb (tix_simplify r0) (TixConst 0%Z) &&
      tix_eqb (tix_simplify r1) (TixConst (Z.of_nat p)) &&
      tix_eqb (tix_simplify c0) (TixConst 0%Z) &&
      tix_eqb (tix_simplify c1) (TixConst (Z.of_nat f))
  | _ => false
  end.

(** Match a simple 4-statement PSUM drain + HBM store epilogue in [post_k]. *)
Definition match_simple_drain_store (stmts : list tile_stmt)
    : option (nat * nat * nat * tile_dtype * Z * bool * tile_buf_ref *
              list tile_slice * tix_expr * tix_expr) :=
  match stmts with
  | [TsAllocTile c_tid _ p_dim [f_dim] dt false;
     TsAccumDrain dr_dst bank _ m n None use_se;
     TsHbmStore st_dst st_src sp sf;
     TsFreeTile c_tid'] =>
      match tr_id dr_dst, tr_slices dr_dst, tr_id st_src, tr_id st_dst with
      | TbrTile dr_t _, [], TbrTile sr_t _, TbrHbm _ _ =>
          if Nat.eqb c_tid c_tid' && Nat.eqb c_tid dr_t && Nat.eqb c_tid sr_t &&
             Nat.eqb p_dim m && Nat.eqb f_dim n && Nat.eqb sp m && Nat.eqb sf n &&
             slice_is_full_2d m n (tr_slices st_src) then
            match split_last_slice (tr_slices st_dst) with
            | Some (pref, TisRange lo_f hi_f) =>
                Some (c_tid, p_dim, f_dim, dt, bank, use_se, tr_id st_dst, pref, lo_f, hi_f)
            | _ => None
            end
          else None
      | _, _, _, _ => None
      end
  | _ => None
  end.

Fixpoint split_leading_lets (stmts : list tile_stmt) : list tile_stmt * list tile_stmt :=
  match stmts with
  | (TsLet _ _ as s) :: rest =>
      let '(ls, r) := split_leading_lets rest in (s :: ls, r)
  | _ => ([], stmts)
  end.

Definition ref_is_3d_full_col (stid p_dim f_dim : nat) (r : tile_ref) : bool :=
  match tr_id r with
  | TbrTile t _ =>
      if Nat.eqb t stid then
        match tr_slices r with
        | [TisRange r0 r1; TisIndex _; TisRange c0 c1] =>
            tix_eqb (tix_simplify r0) (TixConst 0%Z) &&
            tix_eqb (tix_simplify r1) (TixConst (Z.of_nat p_dim)) &&
            tix_eqb (tix_simplify c0) (TixConst 0%Z) &&
            tix_eqb (tix_simplify c1) (TixConst (Z.of_nat f_dim))
        | _ => false
        end
      else true
  | _ => true
  end.

Definition stmt_tid_refs_3d_full_col (stid p_dim f_dim : nat) (st : tile_stmt) : bool :=
  let ok := ref_is_3d_full_col stid p_dim f_dim in
  match st with
  | TsContraction _ _ lhs rhs _ _ _ _ _ _ => ok lhs && ok rhs
  | TsFor _ _ _ _ _ _ | TsIf _ _ _ => negb (tile_stmt_uses_tid stid st)
  | _ => negb (tile_stmt_uses_tid stid st)
  end.

Definition rewrite_3d_strip_col_ref (stid blk_tid : nat) (blk_name : string)
    (slot f_dim : nat) (r : tile_ref) : tile_ref :=
  match tr_id r, tr_slices r with
  | TbrTile t _, [r_sl; idx_sl; TisRange _ _] =>
      if Nat.eqb t stid then
        mk_tile_ref (TbrTile blk_tid blk_name)
          [r_sl; idx_sl;
           TisRange (TixConst (Z.of_nat (slot * f_dim)))
                    (TixConst (Z.of_nat ((slot + 1) * f_dim)))]
      else r
  | _, _ => r
  end.

Definition rewrite_3d_strip_col_stmts (stid blk_tid : nat) (blk_name : string)
    (slot f_dim : nat) (stmts : list tile_stmt) : list tile_stmt :=
  let rw := rewrite_3d_strip_col_ref stid blk_tid blk_name slot f_dim in
  map (fun st =>
    match st with
    | TsContraction b acc lhs rhs m k n dt am dr =>
        TsContraction b acc (rw lhs) (rw rhs) m k n dt am dr
    | _ => st
    end) stmts.

(** Coalesce [so] separate hoisted outer 3D strip preload loops (e.g., [b_tile_strip_o0..3])
    into ONE contiguous 3D strip [(p_dim, [k_t; so * f_dim])] + ONE [for ki] DMA loop! *)
Definition try_coalesce_outer_3d_strip
    (caps : tile_target_caps) (outer_pre_no_acc outer_post : list tile_stmt)
    (k_both other_stmts : list tile_stmt)
    (iv_o iv_o_g : string) (so g_o : nat) (o_vars : list string) (next_tid : nat)
    : option (nat * nat * string * nat * list tile_stmt * list tile_stmt * nat) :=
  if ttc_supports_tile_slices caps && (2 <=? so)%nat then
    let '(o_lets, o_rest) := split_leading_lets outer_pre_no_acc in
    match o_rest, outer_post with
    | [TsAllocTile stid sname p_dim [k_t; f_dim] dt false;
       TsFor ki (TixConst 0%Z) (TixConst k_t_z) (TixConst 1%Z) TlkParallel k_loop_body],
      [TsFreeTile stid'] =>
        if Nat.eqb stid stid' && Z.eqb k_t_z (Z.of_nat k_t) &&
           negb (tile_stmts_uses_tid stid other_stmts) &&
           forallb (stmt_tid_refs_3d_full_col stid p_dim f_dim) k_both &&
           ((Z.of_nat so * Z.of_nat f_dim * tile_dtype_bytes dt) <=? 16384)%Z then
          let '(kl_lets, kl_rest) := split_leading_lets k_loop_body in
          match kl_rest with
          | [TsHbmLoad ldst lsrc p_len f_len false] =>
              match tr_id ldst, tr_slices ldst, tr_id lsrc with
              | TbrTile dtid _,
                [TisRange r0 r1; TisIndex (TixVar ki'); TisRange c0 c1],
                TbrHbm _ _ =>
                  let f_z := Z.of_nat f_dim in
                  let o_off := find_mul_let_var_early iv_o f_z o_lets in
                  if Nat.eqb dtid stid && String.eqb ki ki' &&
                     Nat.eqb p_dim p_len && Nat.eqb f_dim f_len &&
                     tix_eqb (tix_simplify r0) (TixConst 0%Z) &&
                     tix_eqb (tix_simplify r1) (TixConst (Z.of_nat p_dim)) &&
                     tix_eqb (tix_simplify c0) (TixConst 0%Z) &&
                     tix_eqb (tix_simplify c1) (TixConst f_z) then
                    match split_last_slice (tr_slices lsrc) with
                    | Some (pref, TisRange lo hi) =>
                        if negb (existsb (tile_slice_has_any_var o_vars) pref) &&
                           tix_matches_mul_off iv_o o_off f_z lo &&
                           tix_is_plus_const lo hi f_z then
                          let blk_tid := next_tid in
                          let blk_name := (sname ++ "_blk")%string in
                          let total_f := (so * f_dim)%nat in
                          let o_base :=
                            if Nat.eqb g_o 1%nat then TixConst 0%Z
                            else tix_simplify (TixMul (TixVar iv_o_g) (TixConst (Z.of_nat total_f))) in
                          let o_end := tix_simplify (TixAdd o_base (TixConst (Z.of_nat total_f))) in
                          let coal_src := mk_tile_ref (tr_id lsrc) (pref ++ [TisRange o_base o_end]) in
                          let coal_dst :=
                            mk_tile_ref (TbrTile blk_tid blk_name)
                              [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_dim));
                               TisIndex (TixVar ki);
                               TisRange (TixConst 0%Z) (TixConst (Z.of_nat total_f))] in
                          let coal_lets :=
                            flat_map (fun r =>
                              let eo := slot_iv_expr iv_o_g so r g_o in
                              let suf := ("_o" ++ nat_to_str r)%string in
                              let s1 := subst_and_simplify_stmts iv_o eo o_lets in
                              fst (rename_lets_in_stmts suf s1 [])) (seq 0%nat so) in
                          let coal_pre :=
                            coal_lets ++
                            [TsAllocTile blk_tid blk_name p_dim [k_t; total_f] dt false;
                             TsFor ki (TixConst 0%Z) (TixConst k_t_z) (TixConst 1%Z) TlkParallel
                               (kl_lets ++ [TsHbmLoad coal_dst coal_src p_dim total_f false])] in
                          Some (stid, blk_tid, blk_name, f_dim, coal_pre, [TsFreeTile blk_tid], S next_tid)
                        else None
                    | _ => None
                    end
                  else None
              | _, _, _ => None
              end
          | _ => None
          end
        else None
    | _, _ => None
    end
  else None.

(** Mode A transformation on a matched 2D parallel contraction nest. *)
Definition apply_mode_a_superblock
    (caps : tile_target_caps) (aenv : tile_alloc_env) (sched : tile_schedule_spec)
    (lnc_cores : Z) (outer_live : Z) (next_tid : nat)
    (iv_o : string) (t_o_z : Z) (outer_pre : list tile_stmt)
    (iv_i : string) (t_i_z : Z) (inner_body : list tile_stmt)
    (outer_post : list tile_stmt)
    : option (list tile_stmt * nat) :=
  let outer_pre_banks := dedup_z (flat_map collect_contraction_banks_stmt outer_pre) in
  if Z.eqb lnc_cores 2%Z || stmts_has_double_row inner_body ||
     negb (forallb (fun b => stmts_drains_bank b outer_pre) outer_pre_banks) then None
  else
    let t_o := Z.to_nat t_o_z in
    let t_i := Z.to_nat t_i_z in
    let orig_banks := dedup_z (flat_map collect_contraction_banks_stmt inner_body) in
    let accum_per_tile := length orig_banks in
    if Nat.eqb accum_per_tile 0%nat then None
    else
      let '(pre_k, k_loop_info, k_body_raw, post_k) :=
        match split_at_any_reduce_loop inner_body with
        | Some (pk, (ki, lo_k, hi_k, step_k, kb), ptk) =>
            (pk, Some (ki, lo_k, hi_k, step_k), kb, ptk)
        | None =>
            let '(k_part, ptk) := split_after_last_contraction inner_body in
            let '(lets_k, rest_k) :=
              (filter (fun s => match s with TsLet _ _ => true | _ => false end) k_part,
               filter (fun s => match s with TsLet _ _ => false | _ => true end) k_part) in
            (lets_k, None, rest_k, ptk)
        end in
      let is_alloc_acc (s : tile_stmt) : bool :=
        match s with TsAllocAccum _ _ _ _ => true | _ => false end in
      let outer_pre_no_acc := filter (fun s => negb (is_alloc_acc s)) outer_pre in
      let pre_k_no_acc := filter (fun s => negb (is_alloc_acc s)) pre_k in
      let k_body_no_acc := filter (fun s => negb (is_alloc_acc s)) k_body_raw in
      let k_other_accs :=
        filter (fun s =>
          match s with
          | TsAllocAccum b _ _ _ => negb (z_in_list b orig_banks)
          | _ => false
          end) (pre_k ++ k_body_raw) in
      let pre_k_lets :=
        filter (fun s => match s with TsLet _ _ => true | _ => false end) pre_k_no_acc in
      let pre_k_body :=
        filter (fun s => match s with TsLet _ _ => false | _ => true end) pre_k_no_acc in
      let o_vars := collect_dep_vars_stmts [iv_o] (outer_pre_no_acc ++ pre_k_lets ++ k_body_no_acc) in
      let i_vars := collect_dep_vars_stmts [iv_i] (pre_k_lets ++ k_body_no_acc) in
      let k_shared_lets_raw :=
        filter (fun s =>
          match s with
          | TsLet _ e => negb (tix_has_any_var o_vars e || tix_has_any_var i_vars e)
          | _ => false
          end) k_body_no_acc in
      (* Lift inner-K Load+Transpose into a pre-K 3D strip loop (with coalesced
         [a_raw_row] DMA!) so [t_psum] bank 7 is drained before all 8 PSUM banks run,
         unlocking 8-bank superblocking on both multi-accum (SwiGLU) and N-outer
         single-accum GEMMs whenever the lifted strip(s) + transient row buffer fit. *)
      let inner_has_tr_raw := stmts_has_transpose k_body_no_acc in
      let lift_sbuf_limit := ((ttc_scratchpad_bytes caps * 5) / 6)%Z in
      let base_outer_pre_b := outer_pre_live_bytes caps outer_pre_no_acc in
      let base_outer_post_b := outer_post_peak_bytes caps outer_post in
      let '(lifted_acc, lifted_o_pre, lifted_o_post, lifted_i_pre, lifted_i_post,
            k_body_eff, extra_o_bytes, extra_i_bytes, nt0) :=
        if inner_has_tr_raw && ttc_supports_nd_tiles caps && (1 <=? accum_per_tile)%nat then
          match k_loop_info with
          | Some (ki, lo_k, hi_k, step_k) =>
              match tix_eval_const lo_k, tix_eval_const hi_k, tix_eval_const step_k with
              | Some 0%Z, Some kt_z, Some 1%Z =>
                  if (2 <=? kt_z)%Z && (kt_z <=? 32)%Z then
                    match try_lift_k_transpose_scan caps aenv o_vars i_vars ki kt_z
                            k_shared_lets_raw k_body_no_acc next_tid k_body_no_acc with
                    | Some (true, acc_st, lpre, lpost, kb', lbytes, nt_l) =>
                        if ((outer_live + base_outer_post_b + 2 * base_outer_pre_b + 3 * lbytes)
                             <=? lift_sbuf_limit)%Z then
                          ([acc_st], [], [], lpre, lpost, kb', 0%Z, (5 * lbytes)%Z, nt_l)
                        else ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid)
                    | Some (false, acc_st, lpre, lpost, kb', lbytes, nt_l) =>
                        if ((outer_live + base_outer_post_b + 2 * (base_outer_pre_b + lbytes) + lbytes)
                             <=? lift_sbuf_limit)%Z then
                          ([acc_st], lpre, lpost, [], [], kb', lbytes, lbytes, nt_l)
                        else ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid)
                    | None => ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid)
                    end
                  else ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid)
              | _, _, _ => ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid)
              end
          | None => ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid)
          end
        else ([], [], [], [], [], k_body_no_acc, 0%Z, 0%Z, next_tid) in
      let inner_has_tr := stmts_has_transpose k_body_eff in
      (* Generic stationary-axis detection: inspect whether contraction [lhs]
         depends on [iv_i] (inner) vs [iv_o] (outer). *)
      let o_all_tids :=
        collect_iv_tids_stmts o_vars (outer_pre_no_acc ++ lifted_o_pre ++ pre_k_no_acc ++ k_body_eff) in
      let i_all_tids :=
        collect_iv_tids_stmts i_vars (pre_k_no_acc ++ lifted_i_pre ++ k_body_eff) in
      let lhs_is_inner :=
        match find_first_contraction_refs (k_body_eff ++ pre_k_body) with
        | Some (lhs, rhs) =>
            let lo := tile_ref_has_any_var o_vars lhs || ref_uses_any_tid o_all_tids lhs in
            let li := tile_ref_has_any_var i_vars lhs || ref_uses_any_tid i_all_tids lhs in
            let ro := tile_ref_has_any_var o_vars rhs || ref_uses_any_tid o_all_tids rhs in
            let ri := tile_ref_has_any_var i_vars rhs || ref_uses_any_tid i_all_tids rhs in
            if li && negb lo then true
            else if lo && negb li then false
            else if ro && negb ri then true
            else if ri && negb ro then false
            else hbm_store_lhs_is_inner o_vars i_vars (post_k ++ outer_post)
        | None => hbm_store_lhs_is_inner o_vars i_vars (post_k ++ outer_post)
        end in
      let max_banks := Nat.min (tss_psum_banks sched) (ttc_accum_banks caps) in
      let avail_banks := if inner_has_tr then (max_banks - 1)%nat else max_banks in
      let pre_bytes := (outer_pre_live_bytes caps outer_pre_no_acc + extra_o_bytes)%Z in
      let post_bytes := outer_post_peak_bytes caps outer_post in
      let base_bytes := (outer_live + post_bytes + extra_i_bytes)%Z in
      let budget_limit := ((ttc_scratchpad_bytes caps * 75) / 100)%Z in
      let half_sbuf := (ttc_scratchpad_bytes caps / 2)%Z in
      let has_big_row := has_large_live_row_alloc outer_pre_no_acc outer_post in
      let small_row_epilogue := has_big_row && (t_o <=? 8)%nat && (t_i <=? 2)%nat in
      let max_so_raw :=
        if (pre_bytes <=? 0)%Z then 4%nat
        else if ((base_bytes + 4 * pre_bytes) <=? budget_limit)%Z &&
                ((4 * pre_bytes) <=? half_sbuf)%Z then 4%nat
        else if ((base_bytes + 2 * pre_bytes) <=? budget_limit)%Z &&
                ((2 * pre_bytes) <=? half_sbuf)%Z then 2%nat
        else 1%nat in
      let max_so :=
        if small_row_epilogue then 1%nat
        else if has_big_row then Nat.min max_so_raw 2%nat
        else max_so_raw in
      let inner_streams_hbm :=
        existsb (fun s =>
          match s with
          | TsHbmLoad _ src _ _ _ => tile_ref_has_any_var i_vars src
          | _ => false
          end) k_body_eff in
      let '(so, si) :=
        select_superblock_factors caps sched lhs_is_inner inner_streams_hbm t_o t_i
          accum_per_tile avail_banks max_so (stmts_has_if inner_body) in
      if Nat.leb (so * si) 1%nat then None
      else
        let g_o := Nat.div t_o so in
        let rem_o := Nat.modulo t_o so in
        let main_o := (g_o * so)%nat in
        let g_i := Nat.div t_i si in
        let iv_o_g := (iv_o ++ "_g")%string in
        let iv_i_g := (iv_i ++ "_g")%string in
        let t_bank_opt :=
          if inner_has_tr then Some (Z.of_nat (max_banks - 1)) else None in
        (* Keep only [TsAllocAccum]s actually used by [outer_pre_no_acc]/[outer_post]
           or remaining inner transposes — drops any dead original [c_psum]. *)
        let outer_acc_allocs :=
          filter (fun s =>
            match s with
            | TsAllocAccum b _ _ _ =>
                tile_stmts_uses_accum_bank b outer_pre_no_acc ||
                tile_stmts_uses_accum_bank b outer_post ||
                (inner_has_tr && negb (z_in_list b orig_banks) &&
                 tile_stmts_uses_accum_bank b k_body_eff)
            | _ => false
            end) outer_pre in
        let inner_other_acc_stmts :=
          if inner_has_tr then
            remap_accum_stmts [] t_bank_opt
              (filter (fun s =>
                match s with
                | TsAllocAccum b _ _ _ => tile_stmts_uses_accum_bank b k_body_eff
                | _ => false
                end) k_other_accs)
          else [] in
        (* Classify [k_body_eff] for operand sharing *)
        let '(k_shared_lets, o_setup, o_frees, i_setup, i_frees, k_both) :=
          classify_k_body o_vars i_vars k_body_eff in
        (* Collect tids to alpha-rename per r, per c, and per (r, c) *)
        let outer_tids :=
          collect_alloc_tids_stmts (outer_pre_no_acc ++ lifted_o_pre ++ outer_post) in
        let o_k_tids := collect_alloc_tids_stmts o_setup in
        let i_k_tids := collect_alloc_tids_stmts (lifted_i_pre ++ i_setup) in
        let rc_tids := collect_alloc_tids_stmts (pre_k_body ++ k_both ++ post_k) in
        let all_local_ids := map fst (outer_tids ++ o_k_tids ++ i_k_tids ++ rc_tids) in
        let all_written_stmts :=
          outer_pre_no_acc ++ lifted_o_pre ++ lifted_i_pre ++
          pre_k_body ++ k_body_eff ++ post_k ++ outer_post in
        if negb (forallb (fun t => nat_in_list t all_local_ids)
                   (tile_stmts_written_tids all_written_stmts)) then None
        else
        let '(outer_rens, nt1) := build_1d_ren_maps "_o" (outer_tids ++ o_k_tids) so 0%nat nt0 in
        let '(i_rens, nt2) := build_1d_ren_maps "_i" i_k_tids si 0%nat nt1 in
        let '(rc_rens, nt3) := build_2d_ren_maps rc_tids so si 0%nat 0%nat nt2 in
        (* Try coalescing contiguous streaming input loads in [o_setup] and [i_setup]. *)
        let '(o_coal_opt, nt3a) :=
          match try_coalesce_k_stream_setup caps o_setup o_frees k_both
                  iv_o iv_o_g so g_o outer_pre_no_acc o_vars nt3 with
          | Some (ot, obt, obn, op, of_, cs, cf, nt') =>
              (Some (ot, obt, obn, op, of_, cs, cf), nt')
          | None => (None, nt3)
          end in
        let '(i_coal_opt, nt3b) :=
          match try_coalesce_k_stream_setup caps i_setup i_frees k_both
                  iv_i iv_i_g si g_i pre_k_lets i_vars nt3a with
          | Some (it, ibt, ibn, ip, if_, cs, cf, nt') =>
              (Some (it, ibt, ibn, ip, if_, cs, cf), nt')
          | None => (None, nt3a)
          end in
        let '(o_strip_coal_opt, nt3c) :=
          match try_coalesce_outer_3d_strip caps outer_pre_no_acc outer_post k_both
                  (o_setup ++ i_setup ++ pre_k_body ++ post_k) iv_o iv_o_g so g_o o_vars nt3b with
          | Some (st, bt, bn, sf, cpre, cpost, nt') =>
              (Some (st, bt, bn, sf, cpre, cpost), nt')
          | None => (None, nt3b)
          end in
        (* Helper: transform statements for outer index r (renaming outer_pre TsLets) *)
        let outer_let_vars := collect_let_vars_flat outer_pre_no_acc in
        let inner_let_vars := collect_let_vars_flat pre_k_lets in
        let rename_outer_let_uses (r : nat) (xs : list tile_stmt) : list tile_stmt :=
          let suf := ("_o" ++ nat_to_str r)%string in
          fold_left (fun acc v => subst_tix_stmts v (TixVar (v ++ suf)%string) acc)
            outer_let_vars xs in
        let rename_inner_let_uses (c : nat) (xs : list tile_stmt) : list tile_stmt :=
          let suf := ("_i" ++ nat_to_str c)%string in
          fold_left (fun acc v => subst_tix_stmts v (TixVar (v ++ suf)%string) acc)
            inner_let_vars xs in
        let subst_slices_o (r : nat) (sls : list tile_slice) : list tile_slice :=
          let eo := slot_iv_expr iv_o_g so r g_o in
          let suf := ("_o" ++ nat_to_str r)%string in
          map (fun sl =>
            let sl1 := subst_tix_slice iv_o (tix_simplify eo) sl in
            fold_left (fun acc v => subst_tix_slice v (TixVar (v ++ suf)%string) acc)
              outer_let_vars sl1) sls in
        let subst_slices_i (c : nat) (sls : list tile_slice) : list tile_slice :=
          let ei := slot_iv_expr iv_i_g si c g_i in
          let suf := ("_i" ++ nat_to_str c)%string in
          map (fun sl =>
            let sl1 := subst_tix_slice iv_i (tix_simplify ei) sl in
            fold_left (fun acc v => subst_tix_slice v (TixVar (v ++ suf)%string) acc)
              inner_let_vars sl1) sls in
        let mk_outer_pre_r (r : nat) : list tile_stmt :=
          let ren_r := nth r outer_rens [] in
          let eo := slot_iv_expr iv_o_g so r g_o in
          let suf := ("_o" ++ nat_to_str r)%string in
          let s1 := subst_and_simplify_stmts iv_o eo outer_pre_no_acc in
          let '(s2, _) := rename_lets_in_stmts suf s1 [] in
          rename_tid_map_stmts ren_r s2 in
        let mk_outer_post_r (r : nat) : list tile_stmt :=
          let ren_r := nth r outer_rens [] in
          let eo := slot_iv_expr iv_o_g so r g_o in
          let suf := ("_op" ++ nat_to_str r)%string in
          let s1 := rename_outer_let_uses r (subst_and_simplify_stmts iv_o eo outer_post) in
          let '(s2, _) := rename_lets_in_stmts suf s1 [] in
          rename_tid_map_stmts ren_r s2 in
        let mk_lifted_o_pre_r (r : nat) : list tile_stmt :=
          let ren_r := nth r outer_rens [] in
          let eo := slot_iv_expr iv_o_g so r g_o in
          rename_tid_map_stmts ren_r
            (rename_outer_let_uses r (subst_and_simplify_stmts iv_o eo lifted_o_pre)) in
        let mk_lifted_o_post_r (r : nat) : list tile_stmt :=
          rename_tid_map_stmts (nth r outer_rens []) lifted_o_post in
        let mk_pre_k_lets_c (c : nat) : list tile_stmt :=
          let ei := slot_iv_expr iv_i_g si c g_i in
          let suf := ("_i" ++ nat_to_str c)%string in
          let s1 := subst_and_simplify_stmts iv_i ei pre_k_lets in
          let '(s2, _) := rename_lets_in_stmts suf s1 [] in
          s2 in
        let mk_lifted_i_pre_c (c : nat) : list tile_stmt :=
          let ren_c := nth c i_rens [] in
          let ei := slot_iv_expr iv_i_g si c g_i in
          rename_tid_map_stmts ren_c
            (rename_inner_let_uses c (subst_and_simplify_stmts iv_i ei lifted_i_pre)) in
        let mk_lifted_i_post_c (c : nat) : list tile_stmt :=
          rename_tid_map_stmts (nth c i_rens []) lifted_i_post in
        let mk_slot_accum_allocs (rc : nat * nat) : list tile_stmt :=
          let '(r, c) := rc in
          let bm := build_slot_bank_map r c si accum_per_tile 0%nat orig_banks in
          map (fun entry =>
            let '(ob, (nb, nnm)) := entry in
            let '(p, f) := find_accum_dims_for_bank ob inner_body in
            TsAllocAccum nb nnm p f) bm in
        let o_setup_let_vars := collect_let_vars_flat o_setup in
        let i_setup_let_vars := collect_let_vars_flat i_setup in
        let rename_o_setup_let_uses (r : nat) (xs : list tile_stmt) : list tile_stmt :=
          let suf := ("_ok" ++ nat_to_str r)%string in
          fold_left (fun acc v => subst_tix_stmts v (TixVar (v ++ suf)%string) acc)
            o_setup_let_vars xs in
        let rename_i_setup_let_uses (c : nat) (xs : list tile_stmt) : list tile_stmt :=
          let suf := ("_ik" ++ nat_to_str c)%string in
          fold_left (fun acc v => subst_tix_stmts v (TixVar (v ++ suf)%string) acc)
            i_setup_let_vars xs in
        let mk_o_setup_r (r : nat) : list tile_stmt :=
          let ren_r := nth r outer_rens [] in
          let eo := slot_iv_expr iv_o_g so r g_o in
          let suf := ("_ok" ++ nat_to_str r)%string in
          let s1 := rename_outer_let_uses r (subst_and_simplify_stmts iv_o eo o_setup) in
          let '(s2, _) := rename_lets_in_stmts suf s1 [] in
          rename_tid_map_stmts ren_r (remap_accum_stmts [] t_bank_opt s2) in
        let mk_o_frees_r (r : nat) : list tile_stmt :=
          rename_tid_map_stmts (nth r outer_rens []) o_frees in
        let mk_i_setup_c (c : nat) : list tile_stmt :=
          let ren_c := nth c i_rens [] in
          let ei := slot_iv_expr iv_i_g si c g_i in
          let suf := ("_ik" ++ nat_to_str c)%string in
          let s1 := rename_inner_let_uses c (subst_and_simplify_stmts iv_i ei i_setup) in
          let '(s2, _) := rename_lets_in_stmts suf s1 [] in
          rename_tid_map_stmts ren_c (remap_accum_stmts [] t_bank_opt s2) in
        let mk_i_frees_c (c : nat) : list tile_stmt :=
          rename_tid_map_stmts (nth c i_rens []) i_frees in
        let xform_rc (rc : nat * nat) (xs : list tile_stmt) : list tile_stmt :=
          let '(r, c) := rc in
          let eo := slot_iv_expr iv_o_g so r g_o in
          let ei := slot_iv_expr iv_i_g si c g_i in
          let bm := build_slot_bank_map r c si accum_per_tile 0%nat orig_banks in
          let ren := nth r outer_rens [] ++ nth c i_rens [] ++ lookup_2d_ren rc_rens r c in
          let s1 :=
            rename_i_setup_let_uses c
              (rename_o_setup_let_uses r
                (rename_inner_let_uses c
                  (rename_outer_let_uses r
                    (subst_and_simplify_stmts iv_i ei
                      (subst_and_simplify_stmts iv_o eo xs))))) in
          let '(s2, _) := rename_lets_in_stmts ("_rc" ++ nat_to_str r ++ nat_to_str c)%string s1 [] in
          rename_tid_map_stmts ren (remap_accum_stmts bm t_bank_opt s2) in
        let xform_k_rc (rc : nat * nat) : list tile_stmt :=
          let '(r, c) := rc in
          let kb1 :=
            match o_coal_opt with
            | Some (ot, obt, obn, op, of_, _, _) =>
                let sl :=
                  mk_tile_ref (TbrTile obt obn)
                    [TisRange (TixConst 0%Z) (TixConst (Z.of_nat op));
                     TisRange (TixConst (Z.of_nat (r * of_)))
                              (TixConst (Z.of_nat ((r + 1) * of_)))] in
                replace_tid_ref_stmts ot sl k_both
            | None => k_both
            end in
          let kb2 :=
            match i_coal_opt with
            | Some (it, ibt, ibn, ip, if_, _, _) =>
                let sl :=
                  mk_tile_ref (TbrTile ibt ibn)
                    [TisRange (TixConst 0%Z) (TixConst (Z.of_nat ip));
                     TisRange (TixConst (Z.of_nat (c * if_)))
                              (TixConst (Z.of_nat ((c + 1) * if_)))] in
                replace_tid_ref_stmts it sl kb1
            | None => kb1
            end in
          let kb3 :=
            match o_strip_coal_opt with
            | Some (st, bt, bn, sf, _, _) =>
                rewrite_3d_strip_col_stmts st bt bn r sf kb2
            | None => kb2
            end in
          xform_rc rc kb3 in
        let rc_pairs := build_rc_pairs so si in
        (* Emit contractions with stationary (lhs) axis OUTER for PE-array reuse! *)
        let k_rc_pairs :=
          if lhs_is_inner then build_rc_pairs_col_major so si else rc_pairs in
        let o_setup_stmts :=
          match o_coal_opt with
          | Some (_, _, _, _, _, cs, _) => cs
          | None => flat_map mk_o_setup_r (seq 0%nat so)
          end in
        let o_free_stmts :=
          match o_coal_opt with
          | Some (_, _, _, _, _, _, cf) => cf
          | None => flat_map mk_o_frees_r (seq 0%nat so)
          end in
        let i_setup_stmts :=
          match i_coal_opt with
          | Some (_, _, _, _, _, cs, _) => cs
          | None => flat_map mk_i_setup_c (seq 0%nat si)
          end in
        let i_free_stmts :=
          match i_coal_opt with
          | Some (_, _, _, _, _, _, cf) => cf
          | None => flat_map mk_i_frees_c (seq 0%nat si)
          end in
        let jammed_k_stmts :=
          k_shared_lets ++
          o_setup_stmts ++
          i_setup_stmts ++
          flat_map xform_k_rc k_rc_pairs ++
          i_free_stmts ++
          o_free_stmts in
        let k_section :=
          match k_loop_info with
          | Some (ki, lo_k, hi_k, step_k) =>
              [TsFor ki lo_k hi_k step_k TlkReduce jammed_k_stmts]
          | None => jammed_k_stmts
          end in
        (* Try coalesced wide output row drain + store across contiguous N-dimension. *)
        let '(post_k_stmts, nt4) :=
          match (if ttc_supports_tile_slices caps then match_simple_drain_store post_k else None) with
          | Some (c_tid, p_dim, f_dim, dt, bank, use_se, hbm_id, pref, lo_f, hi_f) =>
              if z_in_list bank orig_banks &&
                 negb (tile_stmts_uses_tid c_tid pre_k_body) &&
                 negb (tile_stmts_uses_tid c_tid k_body_eff) then
                let f_z := Z.of_nat f_dim in
                let i_off := find_mul_let_var_early iv_i f_z pre_k_lets in
                let o_off := find_mul_let_var_early iv_o f_z outer_pre_no_acc in
                let i_drives_n :=
                  (2 <=? si)%nat &&
                  negb (existsb (tile_slice_has_any_var i_vars) pref) &&
                  tix_matches_mul_off iv_i i_off f_z lo_f &&
                  tix_is_plus_const lo_f hi_f f_z &&
                  ((Z.of_nat si * f_z * tile_dtype_bytes dt) <=? 16384)%Z in
                let o_drives_n :=
                  (2 <=? so)%nat &&
                  negb (existsb (tile_slice_has_any_var o_vars) pref) &&
                  tix_matches_mul_off iv_o o_off f_z lo_f &&
                  tix_is_plus_const lo_f hi_f f_z &&
                  ((Z.of_nat so * f_z * tile_dtype_bytes dt) <=? 16384)%Z in
                if i_drives_n then
                  let row_f := (si * f_dim)%nat in
                  let n_base :=
                    if Nat.eqb g_i 1%nat then TixConst 0%Z
                    else tix_simplify (TixMul (TixVar iv_i_g) (TixConst (Z.of_nat row_f))) in
                  let n_end := tix_simplify (TixAdd n_base (TixConst (Z.of_nat row_f))) in
                  flat_map_state1 (fun nt r =>
                    let row_tid := nt in
                    let row_nm := ("out_row_" ++ nat_to_str r)%string in
                    let drains :=
                      map (fun c =>
                        let bm := build_slot_bank_map r c si accum_per_tile 0%nat orig_banks in
                        let '(nb, nnm) :=
                          match lookup_bank_map bm bank with
                          | Some p => p
                          | None => (bank, ""%string)
                          end in
                        let dst_sl :=
                          mk_tile_ref (TbrTile row_tid row_nm)
                            [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_dim));
                             TisRange (TixConst (Z.of_nat (c * f_dim)))
                                      (TixConst (Z.of_nat ((c + 1) * f_dim)))] in
                        TsAccumDrain dst_sl nb nnm p_dim f_dim None use_se) (seq 0%nat si) in
                    let hbm_dst :=
                      mk_tile_ref hbm_id (subst_slices_o r pref ++ [TisRange n_base n_end]) in
                    (TsAllocTile row_tid row_nm p_dim [row_f] dt false ::
                     drains ++
                     [TsHbmStore hbm_dst (tile_var_ref row_tid row_nm) p_dim row_f;
                      TsFreeTile row_tid], S nt)) nt3c (seq 0%nat so)
                else if o_drives_n then
                  let row_f := (so * f_dim)%nat in
                  let n_base :=
                    if Nat.eqb g_o 1%nat then TixConst 0%Z
                    else tix_simplify (TixMul (TixVar iv_o_g) (TixConst (Z.of_nat row_f))) in
                  let n_end := tix_simplify (TixAdd n_base (TixConst (Z.of_nat row_f))) in
                  flat_map_state1 (fun nt c =>
                    let row_tid := nt in
                    let row_nm := ("out_row_" ++ nat_to_str c)%string in
                    let drains :=
                      map (fun r =>
                        let bm := build_slot_bank_map r c si accum_per_tile 0%nat orig_banks in
                        let '(nb, nnm) :=
                          match lookup_bank_map bm bank with
                          | Some p => p
                          | None => (bank, ""%string)
                          end in
                        let dst_sl :=
                          mk_tile_ref (TbrTile row_tid row_nm)
                            [TisRange (TixConst 0%Z) (TixConst (Z.of_nat p_dim));
                             TisRange (TixConst (Z.of_nat (r * f_dim)))
                                      (TixConst (Z.of_nat ((r + 1) * f_dim)))] in
                        TsAccumDrain dst_sl nb nnm p_dim f_dim None use_se) (seq 0%nat so) in
                    let hbm_dst :=
                      mk_tile_ref hbm_id (subst_slices_i c pref ++ [TisRange n_base n_end]) in
                    (TsAllocTile row_tid row_nm p_dim [row_f] dt false ::
                     drains ++
                     [TsHbmStore hbm_dst (tile_var_ref row_tid row_nm) p_dim row_f;
                      TsFreeTile row_tid], S nt)) nt3c (seq 0%nat si)
                else
                  (flat_map (fun rc => xform_rc rc post_k) rc_pairs, nt3c)
              else
                (flat_map (fun rc => xform_rc rc post_k) rc_pairs, nt3c)
          | None =>
              (flat_map (fun rc => xform_rc rc post_k) rc_pairs, nt3c)
          end in
        let inner_g_body :=
          flat_map mk_pre_k_lets_c (seq 0%nat si) ++
          (if negb (Nat.eqb (length lifted_i_pre) 0%nat) then lifted_acc else []) ++
          flat_map mk_lifted_i_pre_c (seq 0%nat si) ++
          inner_other_acc_stmts ++
          flat_map mk_slot_accum_allocs rc_pairs ++
          flat_map (fun rc => xform_rc rc pre_k_body) rc_pairs ++
          k_section ++
          flat_map mk_lifted_i_post_c (seq 0%nat si) ++
          post_k_stmts in
        let inner_wrapped :=
          if Nat.eqb g_i 1%nat then inner_g_body
          else [TsFor iv_i_g (TixConst 0%Z) (TixConst (Z.of_nat g_i)) (TixConst 1%Z)
                  TlkParallel inner_g_body] in
        let outer_pre_stmts :=
          match o_strip_coal_opt with
          | Some (_, _, _, _, cpre, _) => cpre
          | None => flat_map mk_outer_pre_r (seq 0%nat so)
          end in
        let outer_post_stmts :=
          match o_strip_coal_opt with
          | Some (_, _, _, _, _, cpost) => cpost
          | None => flat_map mk_outer_post_r (seq 0%nat so)
          end in
        let outer_g_body :=
          outer_acc_allocs ++
          outer_pre_stmts ++
          (if negb (Nat.eqb (length lifted_o_pre) 0%nat) then lifted_acc else []) ++
          flat_map mk_lifted_o_pre_r (seq 0%nat so) ++
          inner_wrapped ++
          flat_map mk_lifted_o_post_r (seq 0%nat so) ++
          outer_post_stmts in
        let outer_wrapped :=
          if Nat.eqb g_o 1%nat then outer_g_body
          else [TsFor iv_o_g (TixConst 0%Z) (TixConst (Z.of_nat g_o)) (TixConst 1%Z)
                  TlkParallel outer_g_body] in
        (* If [so] does not divide [t_o], peel the [rem_o] remainder iterations with fresh tids. *)
        if Nat.eqb rem_o 0%nat then
          Some (outer_wrapped, nt4)
        else
          let orig_outer_body :=
            outer_pre ++
            [TsFor iv_i (TixConst 0%Z) (TixConst t_i_z) (TixConst 1%Z) TlkParallel inner_body] ++
            outer_post in
          let rem_tids := collect_alloc_tids_stmts orig_outer_body in
          let '(rem_ren, nt5) := build_fresh_tid_ren "_rem" nt4 rem_tids in
          let tail_stmts :=
            if Nat.eqb rem_o 1%nat then
              rename_tid_map_stmts rem_ren
                (subst_and_simplify_stmts iv_o (TixConst (Z.of_nat main_o)) orig_outer_body)
            else
              let iv_rem := (iv_o ++ "_rem")%string in
              let iv_rem_e :=
                tix_simplify (TixAdd (TixConst (Z.of_nat main_o)) (TixVar iv_rem)) in
              [TsFor iv_rem (TixConst 0%Z) (TixConst (Z.of_nat rem_o)) (TixConst 1%Z)
                 TlkParallel
                 (rename_tid_map_stmts rem_ren
                    (subst_and_simplify_stmts iv_o iv_rem_e orig_outer_body))] in
          Some (outer_wrapped ++ tail_stmts, nt5).

(** Mode B: 1D Outer Q-Unroll across Multi-Block Sequential Reduction. *)
Fixpoint split_at_seq_reduce_loop (stmts : list tile_stmt)
    : option (list tile_stmt * (string * tix_expr * tix_expr * tix_expr * list tile_stmt) * list tile_stmt) :=
  match stmts with
  | [] => None
  | (TsFor iv_kv lo_kv hi_kv step_kv TlkSequential kv_body as s) :: rest =>
      match loop_trip_const lo_kv hi_kv step_kv with
      | Some t_kv =>
          if (2 <=? t_kv)%Z then Some ([], (iv_kv, lo_kv, hi_kv, step_kv, kv_body), rest)
          else
            match split_at_seq_reduce_loop rest with
            | Some (pre, kl, post) => Some (s :: pre, kl, post)
            | None => None
            end
      | None =>
          match split_at_seq_reduce_loop rest with
          | Some (pre, kl, post) => Some (s :: pre, kl, post)
          | None => None
          end
      end
  | s :: rest =>
      match split_at_seq_reduce_loop rest with
      | Some (pre, kl, post) => Some (s :: pre, kl, post)
      | None => None
      end
  end.

Definition mode_b_mk_slot (iv_q iv_q_g : string) (g_q u : nat)
    (ren : list (nat * (nat * string)))
    (q_pre per_q_kv q_post : list tile_stmt)
    : list tile_stmt * list tile_stmt * list tile_stmt :=
  let eq_e := slot_iv_expr iv_q_g 2%nat u g_q in
  let suf := ("_q" ++ nat_to_str u)%string in
  let pre1 := subst_and_simplify_stmts iv_q eq_e q_pre in
  let '(pre2, rest_comb) :=
    rename_lets_in_stmts suf pre1
      (subst_and_simplify_stmts iv_q eq_e (per_q_kv ++ q_post)) in
  let kv_u := firstn (length per_q_kv) rest_comb in
  let post_u := skipn (length per_q_kv) rest_comb in
  (rename_tid_map_stmts ren pre2,
   rename_tid_map_stmts ren kv_u,
   rename_tid_map_stmts ren post_u).

Local Lemma forallb_firstn_true : forall {A : Type} (p : A -> bool) n xs,
  forallb p xs = true ->
  forallb p (firstn n xs) = true.
Proof.
  intros A p n. induction n as [|n IH]; intros [|x rest] H; cbn in *; try reflexivity.
  apply Bool.andb_true_iff in H as [Hx Hr].
  rewrite Hx, (IH rest Hr). reflexivity.
Qed.

Local Lemma forallb_skipn_true : forall {A : Type} (p : A -> bool) n xs,
  forallb p xs = true ->
  forallb p (skipn n xs) = true.
Proof.
  intros A p n. induction n as [|n IH]; intros [|x rest] H; cbn in *; try exact H; try reflexivity.
  apply Bool.andb_true_iff in H as [_ Hr]. exact (IH rest Hr).
Qed.

Local Lemma mode_b_mk_slot_exact : forall iv_q iv_q_g g_q u ren q_pre per_q_kv q_post,
  forallb tile_stmt_exact_okb q_pre = true ->
  forallb tile_stmt_exact_okb per_q_kv = true ->
  forallb tile_stmt_exact_okb q_post = true ->
  let '(p, k, po) := mode_b_mk_slot iv_q iv_q_g g_q u ren q_pre per_q_kv q_post in
  forallb tile_stmt_exact_okb p = true /\
  forallb tile_stmt_exact_okb k = true /\
  forallb tile_stmt_exact_okb po = true.
Proof.
  intros iv_q iv_q_g g_q u ren q_pre per_q_kv q_post Hpre Hkv Hpost.
  unfold mode_b_mk_slot.
  assert (Hpre1 : forallb tile_stmt_exact_okb
                    (subst_and_simplify_stmts iv_q (slot_iv_expr iv_q_g 2%nat u g_q) q_pre) = true).
  { unfold subst_and_simplify_stmts.
    change (tile_stmts_policy_okb TilePolicyExact
              (subst_tix_stmts iv_q (tix_simplify (slot_iv_expr iv_q_g 2%nat u g_q)) q_pre) = true).
    rewrite subst_tix_stmts_preserves_exact. exact Hpre. }
  assert (Hrc : forallb tile_stmt_exact_okb
                  (subst_and_simplify_stmts iv_q (slot_iv_expr iv_q_g 2%nat u g_q) (per_q_kv ++ q_post)) = true).
  { unfold subst_and_simplify_stmts.
    change (tile_stmts_policy_okb TilePolicyExact
              (subst_tix_stmts iv_q (tix_simplify (slot_iv_expr iv_q_g 2%nat u g_q)) (per_q_kv ++ q_post)) = true).
    rewrite subst_tix_stmts_preserves_exact. apply forallb_app_true; assumption. }
  pose proof (rename_lets_in_stmts_exact ("_q" ++ nat_to_str u)%string _ _ Hpre1 Hrc) as Hrn.
  cbn zeta.
  destruct (rename_lets_in_stmts ("_q" ++ nat_to_str u)%string _ _) as [pre2 rest_comb].
  destruct Hrn as [Hpre2 Hrc2].
  split; [|split].
  - change (tile_stmts_policy_okb TilePolicyExact (rename_tid_map_stmts ren pre2) = true).
    rewrite rename_tid_map_stmts_preserves_exact. exact Hpre2.
  - change (tile_stmts_policy_okb TilePolicyExact
              (rename_tid_map_stmts ren (firstn (length per_q_kv) rest_comb)) = true).
    rewrite rename_tid_map_stmts_preserves_exact. apply forallb_firstn_true. exact Hrc2.
  - change (tile_stmts_policy_okb TilePolicyExact
              (rename_tid_map_stmts ren (skipn (length per_q_kv) rest_comb)) = true).
    rewrite rename_tid_map_stmts_preserves_exact. apply forallb_skipn_true. exact Hrc2.
Qed.

Definition apply_mode_b_q_unroll
    (next_tid : nat) (iv_q : string) (t_q_z : Z) (q_body : list tile_stmt)
    : option (list tile_stmt * nat) :=
  if negb ((2 <=? t_q_z)%Z && Z.eqb (Z.modulo t_q_z 2%Z) 0%Z) then None
  else
    match split_at_seq_reduce_loop q_body with
    | None => None
    | Some (q_pre, (iv_kv, lo_kv, hi_kv, step_kv, kv_body), q_post) =>
        let q_vars := collect_dep_vars_stmts [iv_q] (q_pre ++ kv_body ++ q_post) in
        let q_pre_tids := map fst (collect_alloc_tids_stmts q_pre) in
        let kv_q_tids := collect_iv_tids_stmts q_vars kv_body in
        let q_dep_tids := q_pre_tids ++ kv_q_tids in
        let stmt_uses_q_dep (st : tile_stmt) : bool :=
          existsb (fun t => tile_stmt_uses_tid t st) q_dep_tids in
        let is_shared_preload_loop (st : tile_stmt) : bool :=
          match st with
          | TsFor _ _ _ _ TlkParallel lbody =>
              negb (existsb tile_stmt_has_contraction lbody) &&
              negb (stmts_has_store lbody) &&
              negb (tile_stmt_has_any_var q_vars st) &&
              negb (stmt_uses_q_dep st) &&
              stmts_hbm_loads_disjoint_from_stores lbody q_body &&
              existsb (fun s => match s with TsHbmLoad _ _ _ _ _ => true | _ => false end) lbody
          | _ => false
          end in
        let flat_kv_alloc_tids :=
          fold_left (fun acc s =>
            match s with TsAllocTile t _ _ _ _ _ => t :: acc | _ => acc end) kv_body [] in
        let shared_tids :=
          fold_left (fun acc st =>
            match st with
            | TsHbmLoad dst src _ _ _ =>
                match tr_id dst with
                | TbrTile t _ =>
                    if negb (tile_ref_has_any_var q_vars src) &&
                       ref_hbm_not_written_in src q_body &&
                       negb (nat_in_list t q_dep_tids) &&
                       Nat.eqb (count_writes_tid_stmts t kv_body) 1%nat then
                      t :: acc
                    else acc
                | _ => acc
                end
            | TsFor _ _ _ _ TlkParallel _ =>
                if is_shared_preload_loop st then
                  filter (fun t =>
                    tile_stmt_writes_tid t st &&
                    negb (nat_in_list t q_dep_tids) &&
                    Nat.eqb (count_writes_tid_stmts t kv_body) 1%nat)
                    flat_kv_alloc_tids ++ acc
                else acc
            | _ => acc
            end) kv_body [] in
        if Nat.eqb (length shared_tids) 0%nat then None
        else
          let is_shared_stmt (st : tile_stmt) : bool :=
            match st with
            | TsLet _ e => negb (tix_has_any_var q_vars e)
            | TsAllocTile t _ _ _ _ _ | TsFreeTile t | TsZeroTile t _ =>
                nat_in_list t shared_tids
            | TsHbmLoad dst _ _ _ _ =>
                match tr_id dst with
                | TbrTile t _ => nat_in_list t shared_tids
                | _ => false
                end
            | TsFor _ _ _ _ TlkParallel _ => is_shared_preload_loop st
            | _ => false
            end in
          let is_free (s : tile_stmt) : bool :=
            match s with TsFreeTile _ => true | _ => false end in
          let shared_all := filter is_shared_stmt kv_body in
          let shared_setup := filter (fun s => negb (is_free s)) shared_all in
          let shared_frees := filter is_free shared_all in
          let per_q_kv := filter (fun s => negb (is_shared_stmt s)) kv_body in
          let q_pre_banks := dedup_z (flat_map collect_contraction_banks_stmt q_pre) in
          let kv_banks := dedup_z (flat_map collect_contraction_banks_stmt per_q_kv) in
          let all_drained :=
            forallb (fun b => stmts_drains_bank b q_pre) q_pre_banks &&
            forallb (fun b => stmts_drains_bank b per_q_kv) kv_banks in
          let q_local_tids := collect_alloc_tids_stmts (q_pre ++ per_q_kv ++ q_post) in
          let q_local_ids := map fst q_local_tids in
          let per_q_writes_local :=
            forallb (fun t => nat_in_list t q_local_ids)
              (tile_stmts_written_tids (q_pre ++ per_q_kv ++ q_post)) in
          if negb all_drained || negb per_q_writes_local then None
          else
            let t_q := Z.to_nat t_q_z in
            let g_q := Nat.div t_q 2%nat in
            let iv_q_g := (iv_q ++ "_g")%string in
            let '(ren0, nt1) := build_fresh_tid_ren "_q0" next_tid q_local_tids in
            let '(ren1, nt2) := build_fresh_tid_ren "_q1" nt1 q_local_tids in
            let '(pre0, kv0, post0) := mode_b_mk_slot iv_q iv_q_g g_q 0%nat ren0 q_pre per_q_kv q_post in
            let '(pre1, kv1, post1) := mode_b_mk_slot iv_q iv_q_g g_q 1%nat ren1 q_pre per_q_kv q_post in
            let unrolled_body :=
              pre0 ++ pre1 ++
              [TsFor iv_kv lo_kv hi_kv step_kv TlkSequential
                 (shared_setup ++ kv0 ++ kv1 ++ shared_frees)] ++
              post0 ++ post1 in
            let out :=
              if Nat.eqb g_q 1%nat then unrolled_body
              else [TsFor iv_q_g (TixConst 0%Z) (TixConst (Z.of_nat g_q)) (TixConst 1%Z)
                      TlkParallel unrolled_body] in
            Some (out, nt2)
    end.

Fixpoint max_live_at_for_aux (caps : tile_target_caps) (seen_live : list (nat * Z))
    (best : Z) (stmts : list tile_stmt) : Z :=
  match stmts with
  | [] => best
  | TsAllocTile tid _ p fdims dt _ :: rest =>
      max_live_at_for_aux caps ((tid, tile_alloc_budget_bytes caps p fdims dt) :: seen_live)
        best rest
  | TsFreeTile tid :: rest =>
      max_live_at_for_aux caps (filter (fun p => negb (Nat.eqb (fst p) tid)) seen_live)
        best rest
  | TsFor _ _ _ _ _ _ :: rest =>
      let cur := fold_left (fun acc p => (acc + snd p)%Z) seen_live 0%Z in
      max_live_at_for_aux caps seen_live (Z.max best cur) rest
  | _ :: rest => max_live_at_for_aux caps seen_live best rest
  end.

Definition drop_dead_flat_alloc_accums (stmts : list tile_stmt) : list tile_stmt :=
  let non_acc :=
    filter (fun s => match s with TsAllocAccum _ _ _ _ => false | _ => true end) stmts in
  filter (fun s =>
    match s with
    | TsAllocAccum b _ _ _ => tile_stmts_uses_accum_bank b non_acc
    | _ => true
    end) stmts.

Fixpoint unroll_and_jam_stmts_fuel_aux (fuel : nat) (caps : tile_target_caps)
    (aenv : tile_alloc_env) (sched : tile_schedule_spec) (lnc_cores : Z)
    (outer_live : Z) (next_tid : nat)
    (stmts : list tile_stmt) {struct fuel} : list tile_stmt * nat :=
  match fuel with
  | 0%nat => (stmts, next_tid)
  | S fuel' =>
      let block_live := (outer_live + max_live_at_for_aux caps [] 0%Z stmts)%Z in
      let '(out_raw, nt_out) :=
        flat_map_state1
          (fun nt st =>
            match st with
            | TsFor iv_o lo_o hi_o s_o TlkParallel outer_body =>
                match tix_eval_const lo_o, tix_eval_const hi_o, tix_eval_const s_o with
                | Some 0%Z, Some t_o_z, Some 1%Z =>
                    if (1 <=? t_o_z)%Z then
                      match split_outer_par_loop outer_body with
                      | Some (outer_pre, (iv_i, t_i_z, inner_body), outer_post) =>
                          match apply_mode_a_superblock caps aenv sched lnc_cores block_live nt
                                  iv_o t_o_z outer_pre iv_i t_i_z inner_body outer_post with
                          | Some (out, nt') => (out, nt')
                          | None =>
                              match apply_mode_b_q_unroll nt iv_o t_o_z outer_body with
                              | Some (out, nt') => (out, nt')
                              | None =>
                                  let '(body', nt') :=
                                    unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores
                                      block_live nt outer_body in
                                  ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
                              end
                          end
                      | None =>
                          match apply_mode_b_q_unroll nt iv_o t_o_z outer_body with
                          | Some (out, nt') => (out, nt')
                          | None =>
                              let '(body', nt') :=
                                unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores
                                  block_live nt outer_body in
                              ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
                          end
                      end
                    else
                      let '(body', nt') :=
                        unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores
                          block_live nt outer_body in
                      ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
                | _, _, _ =>
                    let '(body', nt') :=
                      unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores
                        block_live nt outer_body in
                    ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
                end
            | TsFor iv lo hi s kind body =>
                let '(body', nt') :=
                  unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores block_live nt body in
                ([TsFor iv lo hi s kind body'], nt')
            | TsIf c tb eb =>
                let '(tb', nt1) :=
                  unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores block_live nt tb in
                let '(eb', nt2) :=
                  unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc_cores block_live nt1 eb in
                ([TsIf c tb' eb'], nt2)
            | _ => ([st], nt)
            end) next_tid stmts in
      (drop_dead_flat_alloc_accums out_raw, nt_out)
  end.

Definition unroll_and_jam_stmts_fuel (fuel : nat) (caps : tile_target_caps)
    (sched : tile_schedule_spec) (lnc_cores : Z) (next_tid : nat)
    (stmts : list tile_stmt) : list tile_stmt * nat :=
  unroll_and_jam_stmts_fuel_aux fuel caps (collect_alloc_env_stmts stmts)
    sched lnc_cores 0%Z next_tid stmts.

Definition pass_unroll_and_jam (caps : tile_target_caps) (sched : tile_schedule_spec)
    (tp : tile_program) : tile_program :=
  if Nat.eqb (ttc_accum_banks caps) 0%nat then tp
  else
    let next_tid := S (tile_stmts_max_tid (tp_body tp)) in
    let '(body', _) :=
      unroll_and_jam_stmts_fuel (S (tile_stmts_depth (tp_body tp)))
        caps sched (tp_lnc_cores tp) next_tid (tp_body tp) in
    tp_with_body tp body'.

Local Lemma tile_stmts_exact_no_contraction : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  existsb tile_stmt_has_contraction stmts = false.
Proof.
  intro stmts.
  induction stmts as [|s rest IH]; cbn; intro H; [reflexivity|].
  apply Bool.andb_true_iff in H as [Hs Hr].
  pose proof (tile_program_exact_no_contraction
                (mk_tile_program ""%string ""%string [] [] [] [] [] [] 1%Z false [s])) as Hc.
  cbn in Hc. rewrite Hs, Bool.andb_true_r in Hc.
  specialize (Hc eq_refl).
  rewrite Bool.orb_false_r in Hc. rewrite Hc, (IH Hr). reflexivity.
Qed.

Local Lemma split_outer_par_loop_none_when_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  split_outer_par_loop stmts = None.
Proof.
  induction stmts as [|s rest IH]; intro Hok; cbn; [reflexivity|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  specialize (IH Hr).
  assert (Htail :
    (if negb (stmts_has_store_stmt s)
     then match split_outer_par_loop rest with
          | Some (pre, il, post) => Some (s :: pre, il, post)
          | None => None
          end
     else None) = None).
  { rewrite IH. destruct (negb (stmts_has_store_stmt s)); reflexivity. }
  destruct s; try exact Htail.
  destruct kind; try exact Htail.
  destruct (tix_eval_const lo) as [[| |]|]; try exact Htail.
  destruct (tix_eval_const hi) as [h|]; try exact Htail.
  destruct (tix_eval_const step) as [[|[| |]|]|]; try exact Htail.
  rewrite (tile_stmts_exact_no_contraction body Hs).
  rewrite Bool.andb_false_r. cbn [andb]. exact Htail.
Qed.

Local Lemma split_at_seq_reduce_loop_exact :
  forall stmts pre iv lo hi step body post,
    split_at_seq_reduce_loop stmts = Some (pre, (iv, lo, hi, step, body), post) ->
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  induction stmts as [|s rest IH]; intros pre iv lo hi step body post Hsp Hok;
    cbn in Hsp; [discriminate|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  assert (Hstep :
    match split_at_seq_reduce_loop rest with
    | Some (p0, kl0, q0) => Some (s :: p0, kl0, q0)
    | None => None
    end = Some (pre, (iv, lo, hi, step, body), post) ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body = true /\
    forallb tile_stmt_exact_okb post = true).
  { intro Hm.
    destruct (split_at_seq_reduce_loop rest) as [[[p0 [[[[i0 l0] h0] s0] b0]] q0]|];
      [|discriminate].
    injection Hm as <- <- <- <- <- <- <-.
    destruct (IH p0 i0 l0 h0 s0 b0 q0 eq_refl Hr) as [Hp [Hb Hq]].
    split; [cbn; rewrite Hs, Hp; reflexivity | split; [exact Hb | exact Hq]]. }
  destruct s; try exact (Hstep Hsp).
  destruct kind; try exact (Hstep Hsp).
  destruct (loop_trip_const lo0 hi0 step0) as [tkv|]; [|exact (Hstep Hsp)].
  destruct (2 <=? tkv)%Z; [|exact (Hstep Hsp)].
  injection Hsp as <- <- <- <- <- <- <-.
  split; [reflexivity | split; [exact Hs | exact Hr]].
Qed.

Local Lemma apply_mode_b_q_unroll_exact : forall nt iv_q t_q_z q_body out nt',
  forallb tile_stmt_exact_okb q_body = true ->
  apply_mode_b_q_unroll nt iv_q t_q_z q_body = Some (out, nt') ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros nt iv_q t_q_z q_body out nt' Hok H.
  unfold apply_mode_b_q_unroll in H.
  destruct (negb ((2 <=? t_q_z)%Z && Z.eqb (Z.modulo t_q_z 2%Z) 0%Z)); [discriminate|].
  destruct (split_at_seq_reduce_loop q_body)
    as [[[q_pre [[[[iv_kv lo_kv] hi_kv] step_kv] kv_body]] q_post]|] eqn:Hsp;
    [|discriminate].
  apply split_at_seq_reduce_loop_exact in Hsp; [|exact Hok].
  destruct Hsp as [Hqpre [Hkv Hqpost]].
  cbn zeta in H.
  destruct (Nat.eqb _ 0%nat); [discriminate|].
  match type of H with (if ?b then _ else _) = _ => destruct b end; [discriminate|].
  destruct (build_fresh_tid_ren "_q0" nt _) as [ren0 nt1].
  destruct (build_fresh_tid_ren "_q1" nt1 _) as [ren1 nt2].
  match type of H with
  | context [mode_b_mk_slot iv_q ?ivg ?gq 0%nat ren0 q_pre ?pq q_post] =>
      set (per_q := pq) in *; set (iv_g := ivg) in *; set (g_q := gq) in *
  end.
  assert (Hpq : forallb tile_stmt_exact_okb per_q = true)
    by (subst per_q; apply forallb_filter_true; exact Hkv).
  pose proof (mode_b_mk_slot_exact iv_q iv_g g_q 0%nat ren0 q_pre per_q q_post Hqpre Hpq Hqpost) as H0.
  pose proof (mode_b_mk_slot_exact iv_q iv_g g_q 1%nat ren1 q_pre per_q q_post Hqpre Hpq Hqpost) as H1.
  destruct (mode_b_mk_slot iv_q iv_g g_q 0%nat ren0 q_pre per_q q_post) as [[pre0 kv0] post0].
  destruct (mode_b_mk_slot iv_q iv_g g_q 1%nat ren1 q_pre per_q q_post) as [[pre1 kv1] post1].
  destruct H0 as [Hp0 [Hkv0 Hpo0]], H1 as [Hp1 [Hkv1 Hpo1]].
  injection H as <- <-.
  destruct (Nat.eqb g_q 1%nat);
    cbn [forallb tile_stmt_exact_okb];
    rewrite !forallb_app; cbn [forallb tile_stmt_exact_okb];
    rewrite !forallb_app, Hp0, Hp1, Hkv0, Hkv1, Hpo0, Hpo1;
    repeat (apply Bool.andb_true_iff; split);
    try reflexivity;
    apply forallb_filter_true; apply forallb_filter_true; exact Hkv.
Qed.

Local Lemma drop_dead_flat_alloc_accums_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (drop_dead_flat_alloc_accums stmts) = true.
Proof.
  intros stmts Hok. unfold drop_dead_flat_alloc_accums.
  apply forallb_filter_true. exact Hok.
Qed.

Local Lemma unroll_and_jam_stmts_fuel_aux_exact : forall fuel caps aenv sched lnc ol nt stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb
    (fst (unroll_and_jam_stmts_fuel_aux fuel caps aenv sched lnc ol nt stmts)) = true.
Proof.
  induction fuel as [|fuel' IH]; intros caps aenv sched lnc ol nt stmts Hok; cbn; [exact Hok|].
  set (bl := (ol + max_live_at_for_aux caps [] 0%Z stmts)%Z).
  assert (Hfm :
    forallb tile_stmt_exact_okb
      (fst (flat_map_state1
        (fun nt0 st =>
          match st with
          | TsFor iv_o lo_o hi_o s_o TlkParallel outer_body =>
              match tix_eval_const lo_o, tix_eval_const hi_o, tix_eval_const s_o with
              | Some 0%Z, Some t_o_z, Some 1%Z =>
                  if (1 <=? t_o_z)%Z then
                    match split_outer_par_loop outer_body with
                    | Some (outer_pre, (iv_i, t_i_z, inner_body), outer_post) =>
                        match apply_mode_a_superblock caps aenv sched lnc bl nt0
                                iv_o t_o_z outer_pre iv_i t_i_z inner_body outer_post with
                        | Some (out, nt') => (out, nt')
                        | None =>
                            match apply_mode_b_q_unroll nt0 iv_o t_o_z outer_body with
                            | Some (out, nt') => (out, nt')
                            | None =>
                                let '(body', nt') :=
                                  unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 outer_body in
                                ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
                            end
                        end
                    | None =>
                        match apply_mode_b_q_unroll nt0 iv_o t_o_z outer_body with
                        | Some (out, nt') => (out, nt')
                        | None =>
                            let '(body', nt') :=
                              unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 outer_body in
                            ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
                        end
                    end
                  else
                    let '(body', nt') :=
                      unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 outer_body in
                    ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
              | _, _, _ =>
                  let '(body', nt') :=
                    unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 outer_body in
                  ([TsFor iv_o lo_o hi_o s_o TlkParallel body'], nt')
              end
          | TsFor iv lo hi s kind body =>
              let '(body', nt') :=
                unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 body in
              ([TsFor iv lo hi s kind body'], nt')
          | TsIf c tb eb =>
              let '(tb', nt1) := unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 tb in
              let '(eb', nt2) := unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt1 eb in
              ([TsIf c tb' eb'], nt2)
          | _ => ([st], nt0)
          end) nt stmts)) = true).
  { apply flat_map_state1_exact; [|exact Hok].
    intros nt0 st Hst.
    destruct st; cbn in *; try reflexivity; try (rewrite Hst; reflexivity).
    - assert (Hrec_for :
        forallb tile_stmt_exact_okb
          (fst (let '(body', nt') :=
                  unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 body in
                ([TsFor iv lo hi step kind body'], nt'))) = true).
      { pose proof (IH caps aenv sched lnc bl nt0 body Hst) as Hb.
        destruct (unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 body) as [b' nt'].
        cbn in *. rewrite Hb. reflexivity. }
      destruct kind; try exact Hrec_for.
      destruct (tix_eval_const lo) as [[| |]|]; try exact Hrec_for.
      destruct (tix_eval_const hi) as [h|]; try exact Hrec_for.
      destruct (tix_eval_const step) as [[|[| |]|]|]; try exact Hrec_for.
      destruct (1 <=? h)%Z; [|exact Hrec_for].
      rewrite (split_outer_par_loop_none_when_exact body Hst).
      destruct (apply_mode_b_q_unroll nt0 iv h body) as [[out nt']|] eqn:Hmb;
        [|exact Hrec_for].
      cbn [fst]. eapply apply_mode_b_q_unroll_exact; [exact Hst | exact Hmb].
    - apply Bool.andb_true_iff in Hst as [Ht He].
      pose proof (IH caps aenv sched lnc bl nt0 then_b Ht) as IHt.
      destruct (unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt0 then_b) as [tb' nt1].
      pose proof (IH caps aenv sched lnc bl nt1 else_b He) as IHe.
      destruct (unroll_and_jam_stmts_fuel_aux fuel' caps aenv sched lnc bl nt1 else_b) as [eb' nt2].
      cbn in *. rewrite IHt, IHe. reflexivity. }
  destruct (flat_map_state1 _ nt stmts) as [out_raw nt_out].
  cbn in Hfm |- *. apply drop_dead_flat_alloc_accums_exact. exact Hfm.
Qed.

Local Lemma unroll_and_jam_stmts_fuel_exact : forall fuel caps sched lnc nt stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb
    (fst (unroll_and_jam_stmts_fuel fuel caps sched lnc nt stmts)) = true.
Proof.
  intros fuel caps sched lnc nt stmts Hok.
  unfold unroll_and_jam_stmts_fuel.
  apply unroll_and_jam_stmts_fuel_aux_exact. exact Hok.
Qed.

Theorem pass_unroll_and_jam_preserves_policy : forall caps sched pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_unroll_and_jam caps sched tp) = true.
Proof.
  intros caps sched [] tp H; unfold pass_unroll_and_jam; cbn zeta.
  - destruct (Nat.eqb (ttc_accum_banks caps) 0%nat); [exact H|].
    pose proof (unroll_and_jam_stmts_fuel_exact
                  (S (tile_stmts_depth (tp_body tp))) caps sched (tp_lnc_cores tp)
                  (S (tile_stmts_max_tid (tp_body tp))) (tp_body tp) H) as Hex.
    destruct (unroll_and_jam_stmts_fuel _ _ _ _ _ _) as [body' n].
    exact Hex.
  - destruct (Nat.eqb (ttc_accum_banks caps) 0%nat); [reflexivity|].
    destruct (unroll_and_jam_stmts_fuel _ _ _ _ _ _) as [body' n].
    reflexivity.
Qed.

(** ** 7. Pass 6: Copy/Slice Propagation & Dead-Tile Coalescing
          ([pass_copy_slice_and_coalesce]) *)

Definition hbm_dtype_env : Type := list (nat * tile_dtype).

Fixpoint lookup_hbm_dtype (henv : hbm_dtype_env) (bid : nat) : option tile_dtype :=
  match henv with
  | [] => None
  | (i, dt) :: rest => if Nat.eqb i bid then Some dt else lookup_hbm_dtype rest bid
  end.

Definition ref_dtype_opt (aenv : tile_alloc_env) (henv : hbm_dtype_env) (r : tile_ref)
    : option tile_dtype :=
  match tr_id r with
  | TbrTile tid _ =>
      match lookup_alloc_env aenv tid with
      | Some (_, _, _, dt, _) => Some dt
      | None => None
      end
  | TbrHbm bid _ => lookup_hbm_dtype henv bid
  | _ => None
  end.

(** Check that [src] is not mutated or freed before [d_tid]'s last read in [rest],
    and that no variable in [src] is rebound by a [TsLet] before [d_tid]'s last read. *)
Fixpoint src_safe_until_last_use (d_tid : nat) (src : tile_ref) (rest : list tile_stmt)
    : bool :=
  if negb (tile_stmts_reads_tid d_tid rest) then true
  else
    match rest with
    | [] => true
    | s :: tl =>
        let src_ok :=
          match tr_id src with
          | TbrTile stid _ =>
              negb (tile_stmt_writes_tid stid s) && negb (tile_stmt_frees_tid stid s)
          | _ => true
          end in
        let let_ok :=
          match s with
          | TsLet v _ => negb (tile_ref_has_any_var [v] src)
          | _ => true
          end in
        src_ok && let_ok && src_safe_until_last_use d_tid src tl
    end.

(** Recursive read/write counts (used for cross-loop single-use slice->transpose forwarding). *)
Fixpoint count_reads_tid_rec_stmt (tid : nat) (st : tile_stmt) {struct st} : nat :=
  let fix go (xs : list tile_stmt) {struct xs} : nat :=
    match xs with
    | [] => 0%nat
    | s :: rest => count_reads_tid_rec_stmt tid s + go rest
    end in
  match st with
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb + go eb
  | _ => if tile_stmt_reads_tid tid st then 1%nat else 0%nat
  end.

Definition count_reads_tid_rec_stmts (tid : nat) (stmts : list tile_stmt) : nat :=
  fold_left (fun acc s => acc + count_reads_tid_rec_stmt tid s) stmts 0%nat.

Fixpoint count_writes_tid_rec_stmt (tid : nat) (st : tile_stmt) {struct st} : nat :=
  let fix go (xs : list tile_stmt) {struct xs} : nat :=
    match xs with
    | [] => 0%nat
    | s :: rest => count_writes_tid_rec_stmt tid s + go rest
    end in
  match st with
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb + go eb
  | _ => if tile_stmt_writes_tid tid st then 1%nat else 0%nat
  end.

Definition count_writes_tid_rec_stmts (tid : nat) (stmts : list tile_stmt) : nat :=
  fold_left (fun acc s => acc + count_writes_tid_rec_stmt tid s) stmts 0%nat.

(** True if [tid] is freed or unconditionally fully overwritten before any read in [stmts],
    and not live after [stmts] if control reaches the end without overwrite/free. *)
Fixpoint tid_dead_before_overwrite (tid : nat) (live_after : list nat)
    (stmts : list tile_stmt) : bool :=
  match stmts with
  | [] => negb (nat_in_list tid live_after)
  | s :: rest =>
      match s with
      | TsFreeTile t =>
          if Nat.eqb t tid then true else tid_dead_before_overwrite tid live_after rest
      | _ =>
          if tile_stmt_reads_tid tid s then false
          else if stmt_is_full_write_tid tid s then true
          else if tile_stmt_writes_tid tid s then false
          else tid_dead_before_overwrite tid live_after rest
      end
  end.

(** True if [tid]'s first reference in flat [stmts] (before any loop/if/read/partial write)
    is an unconditional full-tile write. *)
Fixpoint tid_first_flat_use_is_full_write (tid : nat) (stmts : list tile_stmt) : bool :=
  match stmts with
  | [] => false
  | s :: rest =>
      if tile_stmt_reads_tid tid s then false
      else if stmt_is_full_write_tid tid s then true
      else if tile_stmt_writes_tid tid s then false
      else tid_first_flat_use_is_full_write tid rest
  end.

(** Remove any [TsAllocTile tid] (and its flat [TsFreeTile tid]) in a flat block where
    [tid] is no longer referenced by any other statement in that block and not in [live_after]. *)
Definition drop_dead_local_allocs_live (live_after : list nat) (stmts : list tile_stmt)
    : list tile_stmt :=
  let dead_tids :=
    fold_left (fun acc st =>
      match st with
      | TsAllocTile tid _ _ _ _ _ =>
          let other_uses :=
            existsb (fun s =>
              if stmt_is_alloc_tid tid s || stmt_is_free_tid tid s then false
              else tile_stmt_uses_tid tid s) stmts in
          if negb other_uses && negb (nat_in_list tid live_after) then tid :: acc else acc
      | _ => acc
      end) stmts [] in
  filter (fun s =>
    match s with
    | TsAllocTile tid _ _ _ _ _ | TsFreeTile tid => negb (nat_in_list tid dead_tids)
    | _ => true
    end) stmts.

Definition drop_dead_local_allocs (stmts : list tile_stmt) : list tile_stmt :=
  drop_dead_local_allocs_live [] stmts.

Local Lemma drop_dead_local_allocs_live_exact : forall live_after stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (drop_dead_local_allocs_live live_after stmts) = true.
Proof.
  intros live_after stmts Hok. unfold drop_dead_local_allocs_live.
  apply forallb_filter_true. exact Hok.
Qed.

Local Lemma drop_dead_local_allocs_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (drop_dead_local_allocs stmts) = true.
Proof.
  intros stmts. apply drop_dead_local_allocs_live_exact.
Qed.

Fixpoint clear_redundant_zeroed (stmts : list tile_stmt) : list tile_stmt :=
  match stmts with
  | [] => []
  | (TsAllocTile tid name p fdims dt true as st) :: rest =>
      if tid_first_flat_use_is_full_write tid rest then
        TsAllocTile tid name p fdims dt false :: clear_redundant_zeroed rest
      else
        st :: clear_redundant_zeroed rest
  | st :: rest => st :: clear_redundant_zeroed rest
  end.

Local Lemma clear_redundant_zeroed_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (clear_redundant_zeroed stmts) = true.
Proof.
  induction stmts as [|s rest IH]; cbn; intro Hok; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hs Hr].
  destruct s; cbn [clear_redundant_zeroed forallb];
    try (rewrite Hs, (IH Hr); reflexivity).
  destruct zeroed; [destruct (tid_first_flat_use_is_full_write tid rest)|];
    cbn [forallb tile_stmt_exact_okb]; exact (IH Hr).
Qed.

(** Helper for backward copy folding: inspect a producer's unsliced [dst] and rebuild with [new_dst]. *)
Definition backward_fold_producer (st : tile_stmt) (new_dst : tile_ref) (d_tid : nat)
    (allow_dst_slice : bool) : option (tile_ref * tile_stmt) :=
  let dst_unsliced := match tr_slices new_dst with [] => true | _ => false end in
  match st with
  | TsAccumDrain tmp b an m n sc_opt use_se =>
      if dst_unsliced || allow_dst_slice then
        Some (tmp, TsAccumDrain new_dst b an m n sc_opt use_se)
      else None
  | TsElemBinary tmp lhs rhs bop dims =>
      if dst_unsliced then Some (tmp, TsElemBinary new_dst lhs rhs bop dims) else None
  | TsElemScalar tmp src op0 c0 op1 use_se dims =>
      if dst_unsliced then Some (tmp, TsElemScalar new_dst src op0 c0 op1 use_se dims) else None
  | TsElemLut tmp src lop sc dom ve dims =>
      if dst_unsliced then Some (tmp, TsElemLut new_dst src lop sc dom ve dims) else None
  | TsElemUnaryExact tmp src uop use_se dims =>
      if dst_unsliced then Some (tmp, TsElemUnaryExact new_dst src uop use_se dims) else None
  | TsRowReduce tmp src rop ax p f =>
      if dst_unsliced && negb (tile_stmt_reads_tid d_tid st) then
        Some (tmp, TsRowReduce new_dst src rop ax p f)
      else None
  | TsFillScalar tmp c0 dims =>
      if dst_unsliced then Some (tmp, TsFillScalar new_dst c0 dims) else None
  | TsHbmLoad tmp src p f zp =>
      if dst_unsliced && negb (tile_stmt_reads_tid d_tid st) then
        Some (tmp, TsHbmLoad new_dst src p f zp)
      else None
  | _ => None
  end.

Local Lemma backward_fold_producer_exact : forall st new_dst d_tid als tmp st',
  tile_stmt_exact_okb st = true ->
  backward_fold_producer st new_dst d_tid als = Some (tmp, st') ->
  tile_stmt_exact_okb st' = true.
Proof.
  intros st new_dst d_tid als tmp st' Hok H.
  unfold backward_fold_producer in H.
  destruct (tr_slices new_dst); destruct st; cbn in H; try discriminate;
    try destruct als; try destruct (negb _); try discriminate;
    injection H as _ <-; exact Hok.
Qed.

(** Helper for forward copy folding: fold [dst = copy(src); dst = op(dst, ...)] -> [dst = op(src, ...)]. *)
Definition forward_fold_consumer (d_tid : nat) (dst_ref src_ref : tile_ref)
    (st2 : tile_stmt) : option tile_stmt :=
  let rs := replace_tid_in_scalar d_tid src_ref in
  match st2 with
  | TsElemScalar dst2 src2 op0 c0 op1_opt use_se dims =>
      if tile_ref_eqb dst2 dst_ref && tile_ref_eqb src2 dst_ref then
        Some (TsElemScalar dst_ref src_ref op0 (rs c0)
                (option_map (fun p => (fst p, rs (snd p))) op1_opt) use_se dims)
      else None
  | TsElemBinary dst2 lhs rhs bop dims =>
      if tile_ref_eqb dst2 dst_ref &&
         (tile_ref_eqb lhs dst_ref || tile_ref_eqb rhs dst_ref) &&
         (tile_ref_eqb lhs dst_ref || negb (tile_ref_uses_tid d_tid lhs)) &&
         (tile_ref_eqb rhs dst_ref || negb (tile_ref_uses_tid d_tid rhs)) then
        let lhs' := if tile_ref_eqb lhs dst_ref then src_ref else lhs in
        let rhs' := if tile_ref_eqb rhs dst_ref then src_ref else rhs in
        Some (TsElemBinary dst_ref lhs' rhs' bop dims)
      else None
  | TsElemLut dst2 src2 lop sc_opt dom_opt ve dims =>
      if tile_ref_eqb dst2 dst_ref && tile_ref_eqb src2 dst_ref then
        Some (TsElemLut dst_ref src_ref lop (option_map rs sc_opt)
                (option_map (fun p => (rs (fst p), rs (snd p))) dom_opt) ve dims)
      else None
  | TsElemUnaryExact dst2 src2 uop use_se dims =>
      if tile_ref_eqb dst2 dst_ref && tile_ref_eqb src2 dst_ref then
        Some (TsElemUnaryExact dst_ref src_ref uop use_se dims)
      else None
  | _ => None
  end.

Local Lemma forward_fold_consumer_exact : forall d_tid dst_ref src_ref st2 st2',
  tile_stmt_exact_okb st2 = true ->
  forward_fold_consumer d_tid dst_ref src_ref st2 = Some st2' ->
  tile_stmt_exact_okb st2' = true.
Proof.
  intros d_tid dst_ref src_ref st2 st2' Hok H.
  destruct st2; cbn in H; try discriminate;
    destruct (_ && _); try discriminate;
    injection H as <-; cbn in *; try exact Hok.
  rewrite replace_tid_in_scalar_exact_okb.
  destruct op1_opt as [[b1 c1]|];
    [cbn; rewrite replace_tid_in_scalar_exact_okb |]; exact Hok.
Qed.

(** Non-recursive helper: Copy-headed patterns (self-copy, forward fold, slice->transpose,
    and whole-block copy propagation). *)
Definition copy_prop_try_head (caps : tile_target_caps) (aenv : tile_alloc_env)
    (henv : hbm_dtype_env) (orig_body : list tile_stmt) (live_after : list nat)
    (prefix : list tile_stmt) (st1 : tile_stmt) (rest1 : list tile_stmt)
    : option (list tile_stmt) :=
  match st1 with
  | TsElemUnaryExact dst_ref src_ref TileUnaryCopy _ _ =>
      if tile_ref_eqb dst_ref src_ref then
        Some (prefix ++ rest1)
      else
        match tr_id dst_ref, tr_slices dst_ref with
        | TbrTile d_tid _, [] =>
            let same_dt :=
              match ref_dtype_opt aenv henv dst_ref, ref_dtype_opt aenv henv src_ref with
              | Some d1, Some d2 => tile_dtype_eqb d1 d2
              | _, _ => false
              end in
            let not_self :=
              match tr_id src_ref with
              | TbrTile stid _ => negb (Nat.eqb stid d_tid)
              | _ => true
              end in
            let try_fwd :=
              match rest1 with
              | st2 :: tail =>
                  match tr_slices src_ref with
                  | [] =>
                      if same_dt && not_self then
                        match forward_fold_consumer d_tid dst_ref src_ref st2 with
                        | Some st2' => Some (prefix ++ st2' :: tail)
                        | None => None
                        end
                      else None
                  | _ => None
                  end
              | [] => None
              end in
            match try_fwd with
            | Some res => Some res
            | None =>
                let try_tr :=
                  match rest1 with
                  | TsTranspose tb tn tr_dst tr_src r c dt be :: tail =>
                      let tr_slice_ok :=
                        match tr_slices src_ref with
                        | [] => true
                        | _ => ttc_supports_tile_slices caps
                        end in
                      let local_single :=
                        existsb (stmt_is_alloc_tid d_tid) prefix &&
                        negb (tile_stmts_writes_tid d_tid prefix) &&
                        negb (tile_stmts_reads_tid d_tid prefix) &&
                        negb (tile_stmts_writes_tid d_tid tail) &&
                        negb (tile_stmts_reads_tid d_tid tail) &&
                        negb (nat_in_list d_tid live_after) in
                      let global_single :=
                        Nat.eqb (count_reads_tid_rec_stmts d_tid orig_body) 1%nat &&
                        Nat.eqb (count_writes_tid_rec_stmts d_tid orig_body) 1%nat &&
                        negb (nat_in_list d_tid live_after) in
                      if same_dt && not_self && tr_slice_ok &&
                         tile_ref_eqb dst_ref tr_src &&
                         (local_single || global_single) then
                        let comb :=
                          prefix ++ TsTranspose tb tn tr_dst src_ref r c dt be :: tail in
                        if local_single then
                          Some (filter (fun s => negb (stmt_is_alloc_tid d_tid s || stmt_is_free_tid d_tid s)) comb)
                        else Some comb
                      else None
                  | _ => None
                  end in
                match try_tr with
                | Some res => Some res
                | None =>
                    let slice_ok :=
                      match tr_slices src_ref with
                      | [] => true
                      | _ => ttc_supports_tile_slices caps && tid_reads_unsliced_stmts d_tid rest1
                      end in
                    if same_dt && slice_ok && not_self &&
                       existsb (stmt_is_alloc_tid d_tid) prefix &&
                       negb (tile_stmts_writes_tid d_tid prefix) &&
                       negb (tile_stmts_reads_tid d_tid prefix) &&
                       negb (tile_stmts_writes_tid d_tid rest1) &&
                       negb (nat_in_list d_tid live_after) &&
                       src_safe_until_last_use d_tid src_ref rest1 then
                      let tail1 := replace_tid_ref_stmts d_tid src_ref rest1 in
                      Some (filter (fun s => negb (stmt_is_alloc_tid d_tid s || stmt_is_free_tid d_tid s))
                              (prefix ++ tail1))
                    else None
                end
            end
        | _, _ => None
        end
  | _ => None
  end.

(** Non-recursive helper: Backward copy folding [[st1 writing tmp; dst = copy(tmp)]]. *)
Definition copy_prop_try_bwd (caps : tile_target_caps) (aenv : tile_alloc_env)
    (henv : hbm_dtype_env) (live_after : list nat) (prefix : list tile_stmt)
    (st1 : tile_stmt) (rest1 : list tile_stmt) : option (list tile_stmt) :=
  match rest1 with
  | TsElemUnaryExact dst_ref tmp_ref' TileUnaryCopy _ _ :: tail =>
      match tr_id dst_ref with
      | TbrTile d_tid _ =>
          match backward_fold_producer st1 dst_ref d_tid (ttc_supports_tile_slices caps) with
          | Some (tmp_ref, st1') =>
              match tr_id tmp_ref, tr_slices tmp_ref with
              | TbrTile tmp_tid _, [] =>
                  let same_dt :=
                    match ref_dtype_opt aenv henv tmp_ref, ref_dtype_opt aenv henv dst_ref with
                    | Some d1, Some d2 => tile_dtype_eqb d1 d2
                    | _, _ => false
                    end in
                  let globally_dead :=
                    negb (tile_stmts_reads_tid tmp_tid tail) &&
                    negb (tile_stmts_writes_tid tmp_tid tail) &&
                    negb (tile_stmts_reads_tid tmp_tid prefix) &&
                    negb (tile_stmts_writes_tid tmp_tid prefix) &&
                    negb (nat_in_list tmp_tid live_after) in
                  let local_dead_before_ov :=
                    existsb (stmt_is_alloc_tid tmp_tid) prefix &&
                    tid_dead_before_overwrite tmp_tid live_after tail in
                  if tile_ref_eqb tmp_ref tmp_ref' && same_dt &&
                     (globally_dead || local_dead_before_ov) then
                    let combined := prefix ++ st1' :: tail in
                    if globally_dead &&
                       existsb (stmt_is_alloc_tid tmp_tid) prefix &&
                       existsb (stmt_is_free_tid tmp_tid) tail then
                      Some (filter (fun s => negb (stmt_is_alloc_tid tmp_tid s || stmt_is_free_tid tmp_tid s))
                              combined)
                    else Some combined
                  else None
              | _, _ => None
              end
          | None => None
          end
      | _ => None
      end
  | _ => None
  end.

(** Pass 6a: One sweep of self-copy drop, forward copy folding, slice->transpose
    forwarding, general copy propagation, and backward copy folding in a flat block. *)
Fixpoint copy_prop_one_step (caps : tile_target_caps) (aenv : tile_alloc_env)
    (henv : hbm_dtype_env) (orig_body : list tile_stmt) (live_after : list nat)
    (prefix rest : list tile_stmt) {struct rest}
    : option (list tile_stmt) :=
  match rest with
  | [] => None
  | st1 :: rest1 =>
      match copy_prop_try_head caps aenv henv orig_body live_after prefix st1 rest1 with
      | Some res => Some res
      | None =>
          match copy_prop_try_bwd caps aenv henv live_after prefix st1 rest1 with
          | Some res => Some res
          | None => copy_prop_one_step caps aenv henv orig_body live_after (prefix ++ [st1]) rest1
          end
      end
  end.

Fixpoint copy_prop_iter (iters : nat) (caps : tile_target_caps) (aenv : tile_alloc_env)
    (henv : hbm_dtype_env) (orig_body : list tile_stmt) (live_after : list nat)
    (stmts : list tile_stmt) : list tile_stmt :=
  match iters with
  | 0%nat => stmts
  | S iters' =>
      match copy_prop_one_step caps aenv henv orig_body live_after [] stmts with
      | Some stmts' => copy_prop_iter iters' caps aenv henv orig_body live_after stmts'
      | None => stmts
      end
  end.

(** Pass 6b: Live-range-aware in-place dead-source coalescing on Trainium elementwise blocks. *)
Definition elem_op_dst_and_srcs (st : tile_stmt) : option (tile_ref * list tile_ref) :=
  match st with
  | TsElemBinary dst lhs rhs _ _ => Some (dst, [lhs; rhs])
  | TsElemScalar dst src _ _ _ _ _ => Some (dst, [src])
  | TsElemUnaryExact dst src _ _ _ => Some (dst, [src])
  | TsElemLut dst src _ _ _ _ _ => Some (dst, [src])
  | _ => None
  end.

Fixpoint split_live_range (tid : nat) (stmts : list tile_stmt)
    : list tile_stmt * list tile_stmt :=
  match stmts with
  | [] => ([], [])
  | s :: rest =>
      if stmt_is_free_tid tid s || stmt_is_full_write_tid tid s then
        ([], s :: rest)
      else
        let '(lp, ap) := split_live_range tid rest in
        (s :: lp, ap)
  end.

Local Lemma split_live_range_exact : forall tid stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  let '(lp, ap) := split_live_range tid stmts in
  forallb tile_stmt_exact_okb lp = true /\
  forallb tile_stmt_exact_okb ap = true.
Proof.
  intros tid stmts.
  induction stmts as [|s rest IH]; intro Hok; cbn; [split; reflexivity|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  destruct (stmt_is_free_tid tid s || stmt_is_full_write_tid tid s).
  - split; [reflexivity | cbn; rewrite Hs, Hr; reflexivity].
  - specialize (IH Hr).
    destruct (split_live_range tid rest) as [lp ap].
    destruct IH as [Hlp Hap].
    split; [cbn; rewrite Hs, Hlp; reflexivity | exact Hap].
Qed.

Fixpoint find_coalesce_src (d_tid : nat) (d_p : nat) (d_fdims : list nat) (d_dt : tile_dtype)
    (live_after : list nat) (prefix live_part tail : list tile_stmt) (srcs : list tile_ref)
    : option (nat * string) :=
  match srcs with
  | [] => None
  | r :: rest =>
      match tr_id r, tr_slices r with
      | TbrTile s_tid s_name, [] =>
          if negb (Nat.eqb s_tid d_tid) then
            match find_flat_alloc_tid s_tid prefix with
            | Some (TsAllocTile _ _ sp sfdims sdt _) =>
                let same_shape :=
                  Nat.eqb sp d_p && list_eqb Nat.eqb sfdims d_fdims &&
                  tile_dtype_eqb sdt d_dt in
                let dead_after :=
                  negb (tile_stmts_reads_tid s_tid tail) &&
                  negb (tile_stmts_writes_tid s_tid tail) &&
                  negb (tile_stmts_frees_tid s_tid prefix) &&
                  negb (nat_in_list s_tid live_after) in
                let free_ok :=
                  existsb (stmt_is_free_tid s_tid) tail &&
                  negb (existsb (fun s =>
                          match s with
                          | TsFreeTile _ => false
                          | _ => tile_stmt_frees_tid s_tid s
                          end) live_part) in
                if same_shape && dead_after && free_ok then
                  Some (s_tid, s_name)
                else find_coalesce_src d_tid d_p d_fdims d_dt live_after prefix live_part tail rest
            | _ => find_coalesce_src d_tid d_p d_fdims d_dt live_after prefix live_part tail rest
            end
          else find_coalesce_src d_tid d_p d_fdims d_dt live_after prefix live_part tail rest
      | _, _ => find_coalesce_src d_tid d_p d_fdims d_dt live_after prefix live_part tail rest
      end
  end.

Fixpoint coalesce_one_step (live_after : list nat) (prefix rest : list tile_stmt)
    : option (list tile_stmt) :=
  match rest with
  | [] => None
  | st :: tail =>
      match elem_op_dst_and_srcs st with
      | Some (dst, srcs) =>
          match tr_id dst, tr_slices dst with
          | TbrTile d_tid _, [] =>
              if negb (tile_stmt_reads_tid d_tid st) &&
                 negb (tile_stmts_frees_tid d_tid prefix) &&
                 negb (nat_in_list d_tid live_after) then
                match find_flat_alloc_tid d_tid prefix with
                | Some (TsAllocTile _ _ d_p d_fdims d_dt _) =>
                    let '(live_part, after_part) := split_live_range d_tid tail in
                    match find_coalesce_src d_tid d_p d_fdims d_dt live_after prefix live_part tail srcs with
                    | Some (s_tid, s_name) =>
                        let st1 := rename_tid_stmt d_tid s_tid s_name st in
                        let tail1 :=
                          if existsb (stmt_is_free_tid s_tid) live_part then
                            let lp_nf := filter (fun s => negb (stmt_is_free_tid s_tid s)) live_part in
                            rename_tid_stmts d_tid s_tid s_name lp_nf ++
                            [TsFreeTile s_tid] ++ after_part
                          else
                            rename_tid_stmts d_tid s_tid s_name live_part ++ after_part in
                        Some (prefix ++ st1 :: tail1)
                    | None => coalesce_one_step live_after (prefix ++ [st]) tail
                    end
                | _ => coalesce_one_step live_after (prefix ++ [st]) tail
                end
              else coalesce_one_step live_after (prefix ++ [st]) tail
          | _, _ => coalesce_one_step live_after (prefix ++ [st]) tail
          end
      | None => coalesce_one_step live_after (prefix ++ [st]) tail
      end
  end.

Fixpoint coalesce_iter (iters : nat) (live_after : list nat) (stmts : list tile_stmt)
    : list tile_stmt :=
  match iters with
  | 0%nat => stmts
  | S iters' =>
      match coalesce_one_step live_after [] stmts with
      | Some stmts' => coalesce_iter iters' live_after stmts'
      | None => stmts
      end
  end.

Definition drop_self_copies (stmts : list tile_stmt) : list tile_stmt :=
  filter (fun s =>
    match s with
    | TsElemUnaryExact dst src TileUnaryCopy _ _ => negb (tile_ref_eqb dst src)
    | _ => true
    end) stmts.

Local Lemma drop_self_copies_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (drop_self_copies stmts) = true.
Proof.
  intros stmts Hok. unfold drop_self_copies.
  apply forallb_filter_true. exact Hok.
Qed.

Fixpoint copy_slice_and_coalesce_fuel_live (fuel : nat) (caps : tile_target_caps)
    (aenv : tile_alloc_env) (henv : hbm_dtype_env) (orig_body : list tile_stmt)
    (live_after : list nat) (stmts : list tile_stmt)
    {struct fuel} : list tile_stmt :=
  match fuel with
  | 0%nat => stmts
  | S fuel' =>
      let fix rec_children (xs : list tile_stmt) {struct xs} : list tile_stmt :=
        match xs with
        | [] => []
        | TsFor iv lo hi s kind body :: rest =>
            let body_allocs := block_alloc_tids body in
            let carried_reads :=
              filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
            let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest ++ carried_reads) in
            TsFor iv lo hi s kind
              (copy_slice_and_coalesce_fuel_live fuel' caps aenv henv orig_body child_live body)
            :: rec_children rest
        | TsIf c tb eb :: rest =>
            let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
            TsIf c
              (copy_slice_and_coalesce_fuel_live fuel' caps aenv henv orig_body child_live tb)
              (copy_slice_and_coalesce_fuel_live fuel' caps aenv henv orig_body child_live eb)
            :: rec_children rest
        | st :: rest => st :: rec_children rest
        end in
      let stmts1 := rec_children stmts in
      let stmts2 :=
        copy_prop_iter (2 * length stmts1)%nat caps aenv henv orig_body live_after stmts1 in
      let stmts3 :=
        if ttc_supports_tile_slices caps then
          let sc := drop_self_copies (coalesce_iter (2 * length stmts2)%nat live_after stmts2) in
          clear_redundant_zeroed (drop_dead_local_allocs_live live_after sc)
        else
          drop_dead_local_allocs_live live_after stmts2 in
      stmts3
  end.

Definition copy_slice_and_coalesce_fuel (fuel : nat) (caps : tile_target_caps)
    (aenv : tile_alloc_env) (henv : hbm_dtype_env) (orig_body stmts : list tile_stmt)
    : list tile_stmt :=
  copy_slice_and_coalesce_fuel_live fuel caps aenv henv orig_body [] stmts.

Definition pass_copy_slice_and_coalesce (caps : tile_target_caps) (tp : tile_program)
    : tile_program :=
  let aenv := collect_alloc_env_stmts (tp_body tp) in
  let henv := map (fun d => (thd_buf_id d, thd_dt d)) (tp_hbm_decls tp) in
  tp_with_body tp
    (copy_slice_and_coalesce_fuel (S (tile_stmts_depth (tp_body tp)))
       caps aenv henv (tp_body tp) (tp_body tp)).

Local Lemma copy_prop_try_head_exact : forall caps aenv henv orig_body live_after prefix st1 rest1 out,
  forallb tile_stmt_exact_okb prefix = true ->
  tile_stmt_exact_okb st1 = true ->
  forallb tile_stmt_exact_okb rest1 = true ->
  copy_prop_try_head caps aenv henv orig_body live_after prefix st1 rest1 = Some out ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros caps aenv henv orig_body live_after prefix st1 rest1 out Hpre Hst1 Hrest1 H.
  unfold copy_prop_try_head in H.
  destruct st1; try discriminate.
  destruct uop; try discriminate.
  destruct (tile_ref_eqb dst src);
    [injection H as <-; apply forallb_app_true; assumption|].
  destruct (tr_id dst) as [|d_tid _| |]; try discriminate.
  destruct (tr_slices dst); [|discriminate].
  cbn zeta in H.
  assert (Hwhole :
    (if (match ref_dtype_opt aenv henv dst, ref_dtype_opt aenv henv src with
         | Some d1, Some d2 => tile_dtype_eqb d1 d2
         | _, _ => false
         end) &&
        (match tr_slices src with
         | [] => true
         | _ => ttc_supports_tile_slices caps && tid_reads_unsliced_stmts d_tid rest1
         end) &&
        (match tr_id src with TbrTile stid _ => negb (Nat.eqb stid d_tid) | _ => true end) &&
        existsb (stmt_is_alloc_tid d_tid) prefix &&
        negb (tile_stmts_writes_tid d_tid prefix) &&
        negb (tile_stmts_reads_tid d_tid prefix) &&
        negb (tile_stmts_writes_tid d_tid rest1) &&
        negb (nat_in_list d_tid live_after) &&
        src_safe_until_last_use d_tid src rest1
     then Some (filter (fun s => negb (stmt_is_alloc_tid d_tid s || stmt_is_free_tid d_tid s))
                  (prefix ++ replace_tid_ref_stmts d_tid src rest1))
     else None) = Some out ->
    forallb tile_stmt_exact_okb out = true).
  { intro Hw.
    match type of Hw with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
    injection Hw as <-.
    apply forallb_filter_true, forallb_app_true; [exact Hpre|].
    rewrite replace_tid_ref_stmts_exact. exact Hrest1. }
  assert (Htr_step :
    match
      match rest1 with
      | TsTranspose tb tn tr_dst tr_src r c dt be :: tail =>
          if (match ref_dtype_opt aenv henv dst, ref_dtype_opt aenv henv src with
              | Some d1, Some d2 => tile_dtype_eqb d1 d2
              | _, _ => false
              end) &&
             (match tr_id src with TbrTile stid _ => negb (Nat.eqb stid d_tid) | _ => true end) &&
             (match tr_slices src with [] => true | _ => ttc_supports_tile_slices caps end) &&
             tile_ref_eqb dst tr_src &&
             ((existsb (stmt_is_alloc_tid d_tid) prefix &&
               negb (tile_stmts_writes_tid d_tid prefix) &&
               negb (tile_stmts_reads_tid d_tid prefix) &&
               negb (tile_stmts_writes_tid d_tid tail) &&
               negb (tile_stmts_reads_tid d_tid tail) &&
               negb (nat_in_list d_tid live_after)) ||
              (Nat.eqb (count_reads_tid_rec_stmts d_tid orig_body) 1%nat &&
               Nat.eqb (count_writes_tid_rec_stmts d_tid orig_body) 1%nat &&
               negb (nat_in_list d_tid live_after)))
          then
            if existsb (stmt_is_alloc_tid d_tid) prefix &&
               negb (tile_stmts_writes_tid d_tid prefix) &&
               negb (tile_stmts_reads_tid d_tid prefix) &&
               negb (tile_stmts_writes_tid d_tid tail) &&
               negb (tile_stmts_reads_tid d_tid tail) &&
               negb (nat_in_list d_tid live_after)
            then Some (filter (fun s => negb (stmt_is_alloc_tid d_tid s || stmt_is_free_tid d_tid s))
                         (prefix ++ TsTranspose tb tn tr_dst src r c dt be :: tail))
            else Some (prefix ++ TsTranspose tb tn tr_dst src r c dt be :: tail)
          else None
      | _ => None
      end
    with
    | Some res => Some res
    | None =>
        if (match ref_dtype_opt aenv henv dst, ref_dtype_opt aenv henv src with
            | Some d1, Some d2 => tile_dtype_eqb d1 d2
            | _, _ => false
            end) &&
           (match tr_slices src with
            | [] => true
            | _ => ttc_supports_tile_slices caps && tid_reads_unsliced_stmts d_tid rest1
            end) &&
           (match tr_id src with TbrTile stid _ => negb (Nat.eqb stid d_tid) | _ => true end) &&
           existsb (stmt_is_alloc_tid d_tid) prefix &&
           negb (tile_stmts_writes_tid d_tid prefix) &&
           negb (tile_stmts_reads_tid d_tid prefix) &&
           negb (tile_stmts_writes_tid d_tid rest1) &&
           negb (nat_in_list d_tid live_after) &&
           src_safe_until_last_use d_tid src rest1
        then Some (filter (fun s => negb (stmt_is_alloc_tid d_tid s || stmt_is_free_tid d_tid s))
                     (prefix ++ replace_tid_ref_stmts d_tid src rest1))
        else None
    end = Some out ->
    forallb tile_stmt_exact_okb out = true).
  { intro Ht.
    destruct rest1 as [|s2 tail]; [exact (Hwhole Ht)|].
    destruct s2; try exact (Hwhole Ht).
    match type of Ht with match (if ?b then _ else _) with _ => _ end = _ => destruct b end;
      [|exact (Hwhole Ht)].
    cbn in Hrest1. apply Bool.andb_true_iff in Hrest1 as [Htr Htail].
    assert (Hcomb : forallb tile_stmt_exact_okb
                      (prefix ++ TsTranspose tmp_bank tmp_name dst0 src rows cols dt bit_exact :: tail) = true)
      by (apply forallb_app_true; [exact Hpre | cbn; rewrite Htr, Htail; reflexivity]).
    match type of Ht with match (if ?b then _ else _) with _ => _ end = _ => destruct b end;
      injection Ht as <-; [apply forallb_filter_true; exact Hcomb | exact Hcomb]. }
  destruct rest1 as [|s2 tail]; [exact (Htr_step H)|].
  destruct (tr_slices src); [|exact (Htr_step H)].
  match type of H with match (if ?b then _ else _) with _ => _ end = _ => destruct b end;
    [|exact (Htr_step H)].
  destruct (forward_fold_consumer d_tid dst src s2) as [s2'|] eqn:Hff;
    [|exact (Htr_step H)].
  injection H as <-.
  cbn in Hrest1. apply Bool.andb_true_iff in Hrest1 as [Hs2 Htail].
  apply forallb_app_true; [exact Hpre|].
  cbn. rewrite (forward_fold_consumer_exact _ _ _ _ _ Hs2 Hff), Htail. reflexivity.
Qed.

Local Lemma copy_prop_try_bwd_exact : forall caps aenv henv live_after prefix st1 rest1 out,
  forallb tile_stmt_exact_okb prefix = true ->
  tile_stmt_exact_okb st1 = true ->
  forallb tile_stmt_exact_okb rest1 = true ->
  copy_prop_try_bwd caps aenv henv live_after prefix st1 rest1 = Some out ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros caps aenv henv live_after prefix st1 rest1 out Hpre Hst1 Hrest1 H.
  unfold copy_prop_try_bwd in H.
  destruct rest1 as [|s2 tail]; [discriminate|].
  cbn in Hrest1. apply Bool.andb_true_iff in Hrest1 as [_ Htail].
  destruct s2; try discriminate.
  destruct uop; try discriminate.
  destruct (tr_id dst) as [|d_tid _| |]; try discriminate.
  destruct (backward_fold_producer st1 dst d_tid (ttc_supports_tile_slices caps))
    as [[tmp_ref st1']|] eqn:Hbf; [|discriminate].
  destruct (tr_id tmp_ref) as [|tmp_tid _| |]; try discriminate.
  destruct (tr_slices tmp_ref); [|discriminate].
  cbn zeta in H.
  match type of H with (if ?b then _ else _) = _ => destruct b end; [|discriminate].
  pose proof (backward_fold_producer_exact st1 dst d_tid (ttc_supports_tile_slices caps)
                tmp_ref st1' Hst1 Hbf) as Hst1'.
  assert (Hcomb : forallb tile_stmt_exact_okb (prefix ++ st1' :: tail) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst1', Htail; reflexivity]).
  match type of H with (if ?b then _ else _) = _ => destruct b end;
    injection H as <-; [apply forallb_filter_true; exact Hcomb | exact Hcomb].
Qed.

Local Lemma copy_prop_one_step_exact : forall caps aenv henv orig_body live_after prefix rest out,
  forallb tile_stmt_exact_okb prefix = true ->
  forallb tile_stmt_exact_okb rest = true ->
  copy_prop_one_step caps aenv henv orig_body live_after prefix rest = Some out ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros caps aenv henv orig_body live_after prefix rest. revert prefix.
  induction rest as [|st1 rest1 IH]; intros prefix out Hpre Hrest H;
    cbn [copy_prop_one_step] in H; [discriminate|].
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst1 Hrest1].
  destruct (copy_prop_try_head caps aenv henv orig_body live_after prefix st1 rest1) as [res|] eqn:Hh.
  - injection H as <-.
    eapply copy_prop_try_head_exact; [exact Hpre | exact Hst1 | exact Hrest1 | exact Hh].
  - destruct (copy_prop_try_bwd caps aenv henv live_after prefix st1 rest1) as [res|] eqn:Hb.
    + injection H as <-.
      eapply copy_prop_try_bwd_exact; [exact Hpre | exact Hst1 | exact Hrest1 | exact Hb].
    + apply (IH (prefix ++ [st1]) out); [|exact Hrest1 | exact H].
      apply forallb_app_true; [exact Hpre | cbn; rewrite Hst1; reflexivity].
Qed.

Local Lemma copy_prop_iter_exact : forall iters caps aenv henv orig_body live_after stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (copy_prop_iter iters caps aenv henv orig_body live_after stmts) = true.
Proof.
  induction iters as [|iters' IH]; intros caps aenv henv orig_body live_after stmts Hok; cbn; [exact Hok|].
  destruct (copy_prop_one_step caps aenv henv orig_body live_after [] stmts) as [stmts'|] eqn:Hstep;
    [|exact Hok].
  apply IH. eapply copy_prop_one_step_exact with (prefix := []);
    [reflexivity | exact Hok | exact Hstep].
Qed.

Local Lemma rename_tid_stmt_exact : forall old_id new_id new_name st,
  tile_stmt_exact_okb (rename_tid_stmt old_id new_id new_name st) =
  tile_stmt_exact_okb st.
Proof.
  intros old_id new_id new_name st.
  pose proof (rename_tid_map_stmts_preserves_exact [(old_id, (new_id, new_name))] [st]) as H.
  cbn in H. rewrite !Bool.andb_true_r in H. exact H.
Qed.

Local Lemma coalesce_one_step_exact : forall live_after prefix rest out,
  forallb tile_stmt_exact_okb prefix = true ->
  forallb tile_stmt_exact_okb rest = true ->
  coalesce_one_step live_after prefix rest = Some out ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros live_after prefix rest. revert prefix.
  induction rest as [|st tail IH]; intros prefix out Hpre Hrest H;
    cbn in H; [discriminate|].
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  destruct (elem_op_dst_and_srcs st) as [[dst srcs]|];
    [|exact (IH (prefix ++ [st]) out Hpref_st Htail H)].
  destruct (tr_id dst) as [|d_tid _| |], (tr_slices dst);
    try exact (IH (prefix ++ [st]) out Hpref_st Htail H).
  match type of H with (if ?b then _ else _) = _ => destruct b end;
    [|exact (IH (prefix ++ [st]) out Hpref_st Htail H)].
  destruct (find_flat_alloc_tid d_tid prefix) as [alloc_st|];
    [|exact (IH (prefix ++ [st]) out Hpref_st Htail H)].
  destruct alloc_st;
    try exact (IH (prefix ++ [st]) out Hpref_st Htail H).
  pose proof (split_live_range_exact d_tid tail Htail) as Hsl.
  destruct (split_live_range d_tid tail) as [lp ap].
  destruct Hsl as [Hlp Hap].
  destruct (find_coalesce_src d_tid p_dim f_dims dt live_after prefix lp tail srcs) as [[s_tid s_name]|];
    [|exact (IH (prefix ++ [st]) out Hpref_st Htail H)].
  injection H as <-.
  apply forallb_app_true; [exact Hpre|].
  cbn. apply Bool.andb_true_iff. split; [rewrite rename_tid_stmt_exact; exact Hst|].
  destruct (existsb (stmt_is_free_tid s_tid) lp).
  - apply forallb_app_true.
    + unfold rename_tid_stmts.
      change (tile_stmts_policy_okb TilePolicyExact
                (rename_tid_map_stmts [(d_tid, (s_tid, s_name))]
                  (filter (fun s => negb (stmt_is_free_tid s_tid s)) lp)) = true).
      rewrite rename_tid_map_stmts_preserves_exact.
      apply forallb_filter_true. exact Hlp.
    + cbn. exact Hap.
  - apply forallb_app_true; [|exact Hap].
    unfold rename_tid_stmts.
    change (tile_stmts_policy_okb TilePolicyExact
              (rename_tid_map_stmts [(d_tid, (s_tid, s_name))] lp) = true).
    rewrite rename_tid_map_stmts_preserves_exact. exact Hlp.
Qed.

Local Lemma coalesce_iter_exact : forall iters live_after stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (coalesce_iter iters live_after stmts) = true.
Proof.
  induction iters as [|iters' IH]; intros live_after stmts Hok; cbn; [exact Hok|].
  destruct (coalesce_one_step live_after [] stmts) as [stmts'|] eqn:Hstep; [|exact Hok].
  apply IH. eapply coalesce_one_step_exact with (prefix := []);
    [reflexivity | exact Hok | exact Hstep].
Qed.

Local Lemma copy_slice_and_coalesce_fuel_live_exact :
  forall fuel caps aenv henv orig_body live_after stmts,
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb
      (copy_slice_and_coalesce_fuel_live fuel caps aenv henv orig_body live_after stmts) = true.
Proof.
  induction fuel as [|fuel' IH]; intros caps aenv henv orig_body live_after stmts Hok;
    cbn [copy_slice_and_coalesce_fuel_live]; [exact Hok|].
  set (rec_children :=
    fix rec_children (xs : list tile_stmt) {struct xs} : list tile_stmt :=
      match xs with
      | [] => []
      | TsFor iv lo hi s kind body :: rest =>
          let body_allocs := block_alloc_tids body in
          let carried_reads :=
            filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest ++ carried_reads) in
          TsFor iv lo hi s kind
            (copy_slice_and_coalesce_fuel_live fuel' caps aenv henv orig_body child_live body)
          :: rec_children rest
      | TsIf c tb eb :: rest =>
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
          TsIf c
            (copy_slice_and_coalesce_fuel_live fuel' caps aenv henv orig_body child_live tb)
            (copy_slice_and_coalesce_fuel_live fuel' caps aenv henv orig_body child_live eb)
          :: rec_children rest
      | st :: rest => st :: rec_children rest
      end) in *.
  assert (H1 : forallb tile_stmt_exact_okb (rec_children stmts) = true).
  { induction stmts as [|s rest IHr]; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in Hok as [Hs Hr].
    destruct s; cbn [rec_children forallb tile_stmt_exact_okb] in *;
      try discriminate;
      try (rewrite ?Hs, (IHr Hr); reflexivity).
    - rewrite (IH caps aenv henv orig_body _ body Hs), (IHr Hr). reflexivity.
    - apply Bool.andb_true_iff in Hs as [Ht He].
      rewrite (IH caps aenv henv orig_body _ then_b Ht),
              (IH caps aenv henv orig_body _ else_b He),
              (IHr Hr). reflexivity. }
  destruct (ttc_supports_tile_slices caps).
  - apply clear_redundant_zeroed_exact, drop_dead_local_allocs_live_exact,
          drop_self_copies_exact, coalesce_iter_exact, copy_prop_iter_exact; exact H1.
  - apply drop_dead_local_allocs_live_exact, copy_prop_iter_exact; exact H1.
Qed.

Local Lemma copy_slice_and_coalesce_fuel_exact : forall fuel caps aenv henv orig_body stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb
    (copy_slice_and_coalesce_fuel fuel caps aenv henv orig_body stmts) = true.
Proof.
  intros fuel caps aenv henv orig_body stmts.
  apply copy_slice_and_coalesce_fuel_live_exact.
Qed.

Theorem pass_copy_slice_and_coalesce_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_copy_slice_and_coalesce caps tp) = true.
Proof.
  intros caps pol tp H.
  unfold pass_copy_slice_and_coalesce.
  apply tp_with_body_preserves_policy; [|exact H].
  intro stmts. apply copy_slice_and_coalesce_fuel_exact.
Qed.

(** ** 8. Pass 7: Capability- & Policy-Gated Peephole Fusion ([pass_peephole_fuse]) *)

Definition ref_dead_in (r : tile_ref) (live_after : list nat) (stmts : list tile_stmt) : bool :=
  match tr_id r with
  | TbrTile tid _ => negb (tile_stmts_reads_tid tid stmts) && negb (nat_in_list tid live_after)
  | _ => false
  end.

Definition ref_unsliced_tid (r : tile_ref) : option nat :=
  match tr_id r, tr_slices r with
  | TbrTile t _, [] => Some t
  | _, _ => None
  end.

Fixpoint lookup_tix_let (lenv : list (string * tix_expr)) (v : string) : option tix_expr :=
  match lenv with
  | [] => None
  | (k, e) :: rest => if String.eqb k v then Some e else lookup_tix_let rest v
  end.

Fixpoint tix_expand (fuel : nat) (lenv : list (string * tix_expr)) (e : tix_expr) : tix_expr :=
  match fuel with
  | 0%nat => tix_simplify e
  | S fuel' =>
      let e' :=
        match e with
        | TixVar v =>
            match lookup_tix_let lenv v with
            | Some rhs => tix_expand fuel' lenv rhs
            | None => TixVar v
            end
        | TixAdd a b => TixAdd (tix_expand fuel' lenv a) (tix_expand fuel' lenv b)
        | TixSub a b => TixSub (tix_expand fuel' lenv a) (tix_expand fuel' lenv b)
        | TixMul a b => TixMul (tix_expand fuel' lenv a) (tix_expand fuel' lenv b)
        | TixFloorDiv a b => TixFloorDiv (tix_expand fuel' lenv a) (tix_expand fuel' lenv b)
        | TixMin a b => TixMin (tix_expand fuel' lenv a) (tix_expand fuel' lenv b)
        | _ => e
        end in
      tix_simplify e'
  end.

Fixpoint tix_provably_nonneg (nonneg : list string) (e : tix_expr) : bool :=
  match e with
  | TixConst z => (0 <=? z)%Z
  | TixProgramId _ => true
  | TixVar v => str_in_list v nonneg
  | TixAdd a b => tix_provably_nonneg nonneg a && tix_provably_nonneg nonneg b
  | TixMul a b => tix_provably_nonneg nonneg a && tix_provably_nonneg nonneg b
  | TixMin a b => tix_provably_nonneg nonneg a && tix_provably_nonneg nonneg b
  | TixFloorDiv a b =>
      tix_provably_nonneg nonneg a &&
      match tix_eval_const b with Some d => (0 <? d)%Z | None => false end
  | TixSub _ _ => false
  end.

Fixpoint tix_is_mul_of (k : Z) (fuel : nat) (lenv : list (string * tix_expr))
    (e : tix_expr) : bool :=
  match fuel with
  | 0%nat => false
  | S fuel' =>
      if (k <=? 0)%Z then false
      else
        match tix_simplify e with
        | TixConst z => Z.eqb (Z.modulo z k) 0%Z
        | TixVar v =>
            match lookup_tix_let lenv v with
            | Some rhs => tix_is_mul_of k fuel' lenv rhs
            | None => false
            end
        | TixMul a b =>
            tix_is_mul_of k fuel' lenv a || tix_is_mul_of k fuel' lenv b
        | TixAdd a b | TixSub a b =>
            tix_is_mul_of k fuel' lenv a && tix_is_mul_of k fuel' lenv b
        | _ => false
        end
  end.

Fixpoint tix_upper_bound_const (fuel : nat) (lenv : list (string * tix_expr))
    (e : tix_expr) : option Z :=
  match fuel with
  | 0%nat => None
  | S fuel' =>
      match tix_simplify e with
      | TixConst z => Some z
      | TixVar v =>
          match lookup_tix_let lenv v with
          | Some rhs => tix_upper_bound_const fuel' lenv rhs
          | None => None
          end
      | TixMin a b =>
          match tix_upper_bound_const fuel' lenv a, tix_upper_bound_const fuel' lenv b with
          | Some x, Some y => Some (Z.min x y)
          | Some x, None => Some x
          | None, Some y => Some y
          | None, None => None
          end
      | TixAdd a b =>
          match tix_upper_bound_const fuel' lenv a, tix_upper_bound_const fuel' lenv b with
          | Some x, Some y => Some (x + y)%Z
          | _, _ => None
          end
      | TixSub a b =>
          match tix_upper_bound_const fuel' lenv a, tix_eval_const b with
          | Some x, Some y => Some (x - y)%Z
          | _, _ => None
          end
      | _ => None
      end
  end.

Definition tix_same_expr (lenv : list (string * tix_expr)) (a b : tix_expr) : bool :=
  tix_eqb (tix_simplify a) (tix_simplify b) ||
  tix_eqb (tix_expand 2%nat lenv a) (tix_expand 2%nat lenv b).

(** Check whether [hi <= q_lo + slack] is provable from [lenv] (used to verify
    that an enclosing [TsIf] guard proves [kv_lo <= q_lo] or, when both are
    multiples of 128, [kv_lo <= q_lo + 127], which implies [kv_lo <= q_lo]). *)
Fixpoint expr_le_q_plus_slack (fuel : nat) (lenv : list (string * tix_expr))
    (q_lo hi : tix_expr) (slack : Z) : bool :=
  match fuel with
  | 0%nat => false
  | S fuel' =>
      if tix_same_expr lenv hi q_lo then (0 <=? slack)%Z
      else
        let hi_s := tix_simplify hi in
        match hi_s with
        | TixVar v =>
            match lookup_tix_let lenv v with
            | Some rhs => expr_le_q_plus_slack fuel' lenv q_lo rhs slack
            | None => false
            end
        | TixAdd a b =>
            (if tix_same_expr lenv a q_lo then
               match tix_upper_bound_const 3%nat lenv b with
               | Some ub => (ub <=? slack)%Z
               | None => false
               end
             else false) ||
            (if tix_same_expr lenv b q_lo then
               match tix_upper_bound_const 3%nat lenv a with
               | Some ub => (ub <=? slack)%Z
               | None => false
               end
             else false)
        | TixSub a b =>
            match tix_eval_const b with
            | Some c =>
                if (0 <=? c)%Z then
                  expr_le_q_plus_slack fuel' lenv q_lo a (slack + c)%Z
                else false
            | None => false
            end
        | _ => false
        end
  end.

Definition cmp_proves_kv_le_q (lenv : list (string * tix_expr))
    (q_lo kv_lo : tix_expr) (base_slack : Z) (op : tile_cmp_op) (lhs rhs : tix_expr) : bool :=
  let check_le (lo hi : tix_expr) (strict : Z) : bool :=
    tix_same_expr lenv lo kv_lo &&
    expr_le_q_plus_slack 4%nat lenv q_lo hi (base_slack + strict)%Z in
  match op with
  | TcmpLe => check_le lhs rhs 0%Z
  | TcmpLt => check_le lhs rhs 1%Z
  | TcmpGe => check_le rhs lhs 0%Z
  | TcmpGt => check_le rhs lhs 1%Z
  | TcmpEq => check_le lhs rhs 0%Z || check_le rhs lhs 0%Z
  | TcmpNe => false
  end.

Fixpoint cond_proves_causal_nonempty (lenv : list (string * tix_expr))
    (q_lo kv_lo : tix_expr) (base_slack : Z) (c : tile_cond) : bool :=
  match c with
  | TcondCmp op l r => cmp_proves_kv_le_q lenv q_lo kv_lo base_slack op l r
  | TcondAnd a b =>
      cond_proves_causal_nonempty lenv q_lo kv_lo base_slack a ||
      cond_proves_causal_nonempty lenv q_lo kv_lo base_slack b
  | TcondOr _ _ => false
  end.

(** Sound check that [off = q_start - kv_start >= 0] holds for every row [r in [0..127]],
    guaranteeing at least one unmasked key per row so [exp(-1e30 - m[r]) = 0.0].
    Rejects strictly upper-triangular guards (e.g. [m0 + 128 <= k0], [q < kv]) and
    unrelated comparisons, with zero hardcoded variable names. *)
Definition causal_offset_nonempty_row (nonneg : list string)
    (lenv : list (string * tix_expr)) (guards : list tile_cond) (off : tix_expr) : bool :=
  if tix_provably_nonneg nonneg (tix_simplify off) ||
     tix_provably_nonneg nonneg (tix_expand 2%nat lenv off) then
    true
  else
    let check_sub (q_lo kv_lo : tix_expr) : bool :=
      let aligned128 :=
        tix_is_mul_of 128%Z 3%nat lenv q_lo && tix_is_mul_of 128%Z 3%nat lenv kv_lo in
      let slack := if aligned128 then 127%Z else 0%Z in
      existsb (cond_proves_causal_nonempty lenv q_lo kv_lo slack) guards in
    match tix_simplify off with
    | TixSub q_lo kv_lo => check_sub q_lo kv_lo
    | _ =>
        match tix_expand 2%nat lenv off with
        | TixSub q_lo kv_lo => check_sub q_lo kv_lo
        | _ => false
        end
    end.

Definition update_nonneg_let (nonneg : list string) (v : string) (e : tix_expr)
    : list string :=
  let rest := filter (fun u => negb (String.eqb u v)) nonneg in
  if tix_provably_nonneg nonneg e then v :: rest else rest.

Definition update_lenv_let (lenv : list (string * tix_expr)) (v : string) (e : tix_expr)
    : list (string * tix_expr) :=
  let e_exp := tix_expand 2%nat lenv e in
  let filtered :=
    filter (fun p => negb (String.eqb (fst p) v) && negb (tix_has_var v (snd p))) lenv in
  if negb (tix_has_var v e_exp) then (v, e_exp) :: filtered else filtered.

Record causal_track_state : Type := mk_causal_track_state {
  cts_tiles : list (nat * nat * tix_expr * bool);
  cts_row_max : list (nat * nat);      (* (rm_tid, src_tid): rm >= row_max(src_tid) *)
  cts_neg_row_max : list (nat * nat)   (* (neg_tid, src_tid): neg = -rm <= -row_max(src_tid) *)
}.

Definition empty_causal_track : causal_track_state :=
  mk_causal_track_state [] [] [].

Definition pair_nat_in_list (p : nat * nat) (xs : list (nat * nat)) : bool :=
  existsb (fun q => Nat.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q)) xs.

Definition tracked_remove_tid (tid : nat) (tr : causal_track_state) : causal_track_state :=
  mk_causal_track_state
    (filter (fun e => let '(t, _, _, _) := e in negb (Nat.eqb t tid)) (cts_tiles tr))
    (filter (fun p => negb (Nat.eqb (fst p) tid) && negb (Nat.eqb (snd p) tid)) (cts_row_max tr))
    (filter (fun p => negb (Nat.eqb (fst p) tid) && negb (Nat.eqb (snd p) tid)) (cts_neg_row_max tr)).

Fixpoint tracked_lookup_tid_aux (tid : nat) (xs : list (nat * nat * tix_expr * bool))
    : option (nat * tix_expr * bool) :=
  match xs with
  | [] => None
  | (t, w, off, pe) :: rest =>
      if Nat.eqb t tid then Some (w, off, pe) else tracked_lookup_tid_aux tid rest
  end.

Definition tracked_lookup_tid (tid : nat) (tr : causal_track_state)
    : option (nat * tix_expr * bool) :=
  tracked_lookup_tid_aux tid (cts_tiles tr).

Definition tracked_matches (tid w : nat) (off : tix_expr) (tr : causal_track_state) : bool :=
  existsb (fun e =>
    let '(t, w', off', pe) := e in
    Nat.eqb t tid && Nat.eqb w w' && tix_eqb off off' && pe) (cts_tiles tr).

Definition tracked_set (tid w : nat) (off : tix_expr) (pe : bool) (tr : causal_track_state)
    : causal_track_state :=
  let tr1 := tracked_remove_tid tid tr in
  mk_causal_track_state
    ((tid, w, off, pe) :: cts_tiles tr1)
    (cts_row_max tr1)
    (cts_neg_row_max tr1).

Definition tracked_add_row_max (rm_tid s_tid : nat) (tr : causal_track_state)
    : causal_track_state :=
  mk_causal_track_state
    (cts_tiles tr)
    ((rm_tid, s_tid) :: cts_row_max tr)
    (cts_neg_row_max tr).

Definition tracked_add_neg_row_max (neg_tid s_tid : nat) (tr : causal_track_state)
    : causal_track_state :=
  mk_causal_track_state
    (cts_tiles tr)
    (cts_row_max tr)
    ((neg_tid, s_tid) :: cts_neg_row_max tr).

Definition row_max_srcs_of (rm_tid : nat) (tr : causal_track_state) : list nat :=
  map snd (filter (fun p => Nat.eqb (fst p) rm_tid) (cts_row_max tr)).

Definition neg_row_max_srcs_of (neg_tid : nat) (tr : causal_track_state) : list nat :=
  map snd (filter (fun p => Nat.eqb (fst p) neg_tid) (cts_neg_row_max tr)).

Definition tracked_invalidate_stmt (st : tile_stmt) (tr : causal_track_state)
    : causal_track_state :=
  match st with
  | TsLet v _ =>
      mk_causal_track_state
        (filter (fun e => let '(_, _, off, _) := e in negb (tix_has_var v off)) (cts_tiles tr))
        (cts_row_max tr)
        (cts_neg_row_max tr)
  | _ =>
      let touches (t : nat) : bool :=
        tile_stmt_writes_tid t st ||
        tile_stmt_allocs_tid t st ||
        tile_stmt_frees_tid t st in
      mk_causal_track_state
        (filter (fun e => let '(t, _, _, _) := e in negb (touches t)) (cts_tiles tr))
        (filter (fun p => negb (touches (fst p)) && negb (touches (snd p))) (cts_row_max tr))
        (filter (fun p => negb (touches (fst p)) && negb (touches (snd p))) (cts_neg_row_max tr))
  end.

Definition is_neginf_mask_val (sc : tile_scalar) : bool :=
  match sc with
  | TscSci (-1)%Z 30%Z => true
  | _ => false
  end.

Definition is_zero_mask_val (sc : tile_scalar) : bool :=
  match sc with
  | TscSci 0%Z 0%Z => true
  | _ => false
  end.

Definition causal_pre_exp_sub_ok (s_tid : nat) (op : tile_bin_op) (c : tile_scalar)
    (tr : causal_track_state) : bool :=
  match op, c with
  | TileBinSub, TscRef rm_ref =>
      match ref_unsliced_tid rm_ref with
      | Some rm_tid => pair_nat_in_list (rm_tid, s_tid) (cts_row_max tr)
      | None => false
      end
  | _, _ => false
  end.

Definition causal_post_exp_op_ok (op : tile_bin_op) : bool :=
  match op with
  | TileBinMul => true
  | _ => false
  end.

(** Explicit tile-ID dataflow transfer for causal mask tracking with row-max provenance:
    - [TsCausalMask dst _ w off (-1e30)] records [(dst_tid, w, off, false)] (pre-exp);
    - [TsRowReduce rm s TileRedMax] on pre-exp [s] records [(rm, s)] in [cts_row_max];
    - [TsElemBinary d lhs rhs TileBinMax] propagates [cts_row_max] (online FlashAttention-2
      [m_new = max(m_run, m_tile) >= row_max(s)]);
    - [TsElemScalar neg rm TileBinMul (TscInt (-1)) None] and [TileUnaryNeg] record
      [(neg, s)] in [cts_neg_row_max] for every [(rm, s)] in [cts_row_max];
    - Pre-exp [TsElemScalar] ONLY propagates on [TileBinSub (TscRef rm)] with [(rm, s)] in
      [cts_row_max] (disallowing pre-exp [TileBinAdd], [TileBinMul], and arbitrary biases);
    - Post-exp [TsElemScalar] propagates on scaling ([TileBinMul]);
    - [TsElemLut ... TileLutExp None] and [TsActReduce ... TactExp (None | Some neg_rm)]
      (with [(neg_rm, s)] in [cts_neg_row_max]) transition pre-exp -> post-exp;
    - [TsElemUnaryExact ... TileUnaryCopy] / [TileUnaryCast TileBF16] preserve state;
    - Any other write/alloc/free/let-rebind invalidates affected tracked entries. *)
Definition causal_track_step (st : tile_stmt) (tr : causal_track_state)
    : causal_track_state :=
  match st with
  | TsCausalMask dst _ w off fv =>
      let tr1 := tracked_invalidate_stmt st tr in
      if is_neginf_mask_val fv then
        match ref_unsliced_tid dst with
        | Some d_tid => tracked_set d_tid w off false tr1
        | None => tr1
        end
      else tr1
  | TsRowReduce dst src TileRedMax _ _ _ =>
      let rm_opt :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some rm_tid, Some s_tid =>
            if negb (Nat.eqb rm_tid s_tid) then
              match tracked_lookup_tid s_tid tr with
              | Some (_, _, false) => Some (rm_tid, s_tid)
              | _ => None
              end
            else None
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match rm_opt with
      | Some (rm_tid, s_tid) => tracked_add_row_max rm_tid s_tid tr1
      | None => tr1
      end
  | TsElemBinary dst lhs rhs TileBinMax _ =>
      let srcs :=
        match ref_unsliced_tid dst with
        | Some d_tid =>
            let ls := match ref_unsliced_tid lhs with Some lt => row_max_srcs_of lt tr | None => [] end in
            let rs := match ref_unsliced_tid rhs with Some rt => row_max_srcs_of rt tr | None => [] end in
            Some (d_tid, filter (fun s => negb (Nat.eqb d_tid s)) (ls ++ rs))
        | None => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match srcs with
      | Some (d_tid, ss) =>
          fold_left (fun acc s => tracked_add_row_max d_tid s acc) ss tr1
      | None => tr1
      end
  | TsElemLut dst src TileLutExp None _ _ _ =>
      let prop :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some d_tid, Some s_tid =>
            match tracked_lookup_tid s_tid tr with
            | Some (w, off, false) => Some (d_tid, w, off)
            | _ => None
            end
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match prop with
      | Some (d_tid, w, off) => tracked_set d_tid w off true tr1
      | None => tr1
      end
  | TsActReduce dst src TactExp bias_opt _ red_dst =>
      let prop :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some d_tid, Some s_tid =>
            let bias_ok :=
              match bias_opt with
              | None => true
              | Some b_ref =>
                  match ref_unsliced_tid b_ref with
                  | Some b_tid => pair_nat_in_list (b_tid, s_tid) (cts_neg_row_max tr)
                  | None => false
                  end
              end in
            if bias_ok && negb (tile_ref_uses_tid d_tid red_dst) then
              match tracked_lookup_tid s_tid tr with
              | Some (w, off, false) => Some (d_tid, w, off)
              | _ => None
              end
            else None
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match prop with
      | Some (d_tid, w, off) => tracked_set d_tid w off true tr1
      | None => tr1
      end
  | TsElemScalar dst src op0 c0 op1_opt _ _ =>
      let neg_rm_opt :=
        match op0, c0, op1_opt, ref_unsliced_tid dst, ref_unsliced_tid src with
        | TileBinMul, TscInt (-1)%Z, None, Some neg_tid, Some rm_tid =>
            Some (neg_tid, filter (fun s => negb (Nat.eqb neg_tid s)) (row_max_srcs_of rm_tid tr))
        | _, _, _, _, _ => None
        end in
      let prop :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some d_tid, Some s_tid =>
            match tracked_lookup_tid s_tid tr with
            | Some (w, off, false) =>
                let ops_ok :=
                  causal_pre_exp_sub_ok s_tid op0 c0 tr &&
                  match op1_opt with
                  | None => true
                  | Some _ => false
                  end in
                if ops_ok then Some (d_tid, w, off, false) else None
            | Some (w, off, true) =>
                let ops_ok :=
                  causal_post_exp_op_ok op0 &&
                  match op1_opt with
                  | Some (op1, _) => causal_post_exp_op_ok op1
                  | None => true
                  end in
                if ops_ok then Some (d_tid, w, off, true) else None
            | None => None
            end
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      let tr2 :=
        match neg_rm_opt with
        | Some (neg_tid, ss) =>
            fold_left (fun acc s => tracked_add_neg_row_max neg_tid s acc) ss tr1
        | None => tr1
        end in
      match prop with
      | Some (d_tid, w, off, pe) => tracked_set d_tid w off pe tr2
      | None => tr2
      end
  | TsElemUnaryExact dst src TileUnaryNeg _ _ =>
      let neg_rm_opt :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some neg_tid, Some rm_tid =>
            Some (neg_tid, filter (fun s => negb (Nat.eqb neg_tid s)) (row_max_srcs_of rm_tid tr))
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match neg_rm_opt with
      | Some (neg_tid, ss) =>
          fold_left (fun acc s => tracked_add_neg_row_max neg_tid s acc) ss tr1
      | None => tr1
      end
  | TsElemUnaryExact dst src TileUnaryCopy _ _ =>
      let prop :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some d_tid, Some s_tid =>
            Some (d_tid, s_tid, tracked_lookup_tid s_tid tr,
                  filter (fun s => negb (Nat.eqb d_tid s)) (row_max_srcs_of s_tid tr),
                  filter (fun s => negb (Nat.eqb d_tid s)) (neg_row_max_srcs_of s_tid tr),
                  map fst (filter (fun p => Nat.eqb (snd p) s_tid && negb (Nat.eqb (fst p) d_tid))
                             (cts_row_max tr)),
                  map fst (filter (fun p => Nat.eqb (snd p) s_tid && negb (Nat.eqb (fst p) d_tid))
                             (cts_neg_row_max tr)))
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match prop with
      | Some (d_tid, _, t_opt, rm_ss, ng_ss, rms_for, ngs_for) =>
          let tr2 :=
            match t_opt with
            | Some (w, off, pe) => tracked_set d_tid w off pe tr1
            | None => tr1
            end in
          let tr3 := fold_left (fun acc s => tracked_add_row_max d_tid s acc) rm_ss tr2 in
          let tr4 := fold_left (fun acc s => tracked_add_neg_row_max d_tid s acc) ng_ss tr3 in
          let tr5 := fold_left (fun acc rm => tracked_add_row_max rm d_tid acc) rms_for tr4 in
          fold_left (fun acc ng => tracked_add_neg_row_max ng d_tid acc) ngs_for tr5
      | None => tr1
      end
  | TsElemUnaryExact dst src (TileUnaryCast TileBF16) _ _ =>
      let prop :=
        match ref_unsliced_tid dst, ref_unsliced_tid src with
        | Some d_tid, Some s_tid =>
            match tracked_lookup_tid s_tid tr with
            | Some (w, off, pe) => Some (d_tid, w, off, pe)
            | None => None
            end
        | _, _ => None
        end in
      let tr1 := tracked_invalidate_stmt st tr in
      match prop with
      | Some (d_tid, w, off, pe) => tracked_set d_tid w off pe tr1
      | None => tr1
      end
  | _ => tracked_invalidate_stmt st tr
  end.

Definition causal_track_steps (stmts : list tile_stmt) (tr : causal_track_state)
    : causal_track_state :=
  fold_left (fun acc s => causal_track_step s acc) stmts tr.

(** Helper: peel an optional leading [TsAllocTile] (for a subsequent destination)
    from a statement list so fusion works both with top-of-block and interleaved allocs. *)
Definition peel_opt_alloc (stmts : list tile_stmt)
    : list tile_stmt * list tile_stmt :=
  match stmts with
  | (TsAllocTile _ _ _ _ _ _ as a) :: rest => ([a], rest)
  | _ => ([], stmts)
  end.

Definition peel_opt_free_and_alloc (tid : nat) (stmts : list tile_stmt)
    : list tile_stmt * list tile_stmt * list tile_stmt :=
  match stmts with
  | (TsFreeTile t as f) :: (TsAllocTile _ _ _ _ _ _ as a) :: rest =>
      if Nat.eqb t tid then ([a], [f], rest) else ([], [], stmts)
  | (TsFreeTile t as f) :: rest =>
      if Nat.eqb t tid then ([], [f], rest) else ([], [], stmts)
  | (TsAllocTile _ _ _ _ _ _ as a) :: rest => ([a], [], rest)
  | _ => ([], [], stmts)
  end.

(** Peel leading [TsFreeTile] statements (used by loop-post scale pushdown). *)
Fixpoint peel_leading_frees (stmts : list tile_stmt) : list tile_stmt * list tile_stmt :=
  match stmts with
  | (TsFreeTile _ as f) :: rest =>
      let '(fs, tl) := peel_leading_frees rest in (f :: fs, tl)
  | _ => ([], stmts)
  end.

Local Lemma peel_leading_frees_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  let '(fs, tl) := peel_leading_frees stmts in
  forallb tile_stmt_exact_okb fs = true /\
  forallb tile_stmt_exact_okb tl = true.
Proof.
  induction stmts as [|s rest IH]; intro Hok; cbn; [split; reflexivity|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  destruct s; try (split; [reflexivity | cbn [forallb]; rewrite Hs, Hr; reflexivity]).
  specialize (IH Hr).
  destruct (peel_leading_frees rest) as [fs tl].
  destruct IH as [Hfs Htl].
  split; [cbn; exact Hfs | exact Htl].
Qed.

Fixpoint count_unscaled_drains_tid (s_tid : nat) (stmts : list tile_stmt) : nat :=
  match stmts with
  | [] => 0%nat
  | TsAccumDrain dst _ _ _ _ None false :: rest =>
      (if tile_ref_uses_tid s_tid dst then 1%nat else 0%nat) +
      count_unscaled_drains_tid s_tid rest
  | _ :: rest => count_unscaled_drains_tid s_tid rest
  end.

Definition all_writes_are_unscaled_drains (s_tid : nat) (stmts : list tile_stmt) : bool :=
  forallb (fun s =>
    if tile_stmt_writes_tid s_tid s then
      match s with
      | TsAccumDrain dst _ _ _ _ None false => tile_ref_uses_tid s_tid dst
      | _ => false
      end
    else true) stmts.

Definition push_scale_into_drains_stmts (s_tid : nat) (sc : tile_scalar)
    (stmts : list tile_stmt) : list tile_stmt :=
  map (fun s =>
    match s with
    | TsAccumDrain dst b an m n None false =>
        if tile_ref_uses_tid s_tid dst then
          TsAccumDrain dst b an m n (Some sc) false
        else s
    | _ => s
    end) stmts.

Local Lemma push_scale_into_drains_stmts_exact : forall s_tid sc stmts,
  tile_scalar_val_exact_okb sc = true ->
  forallb tile_stmt_exact_okb (push_scale_into_drains_stmts s_tid sc stmts) =
  forallb tile_stmt_exact_okb stmts.
Proof.
  intros s_tid sc stmts Hsc. unfold push_scale_into_drains_stmts.
  induction stmts as [|s rest IH]; cbn; [reflexivity|].
  rewrite IH. destruct s; try reflexivity.
  destruct scale_opt, use_se; try reflexivity.
  destruct (tile_ref_uses_tid s_tid dst); cbn; [rewrite Hsc |]; reflexivity.
Qed.

Definition scalar_invar_for_loop (iv : string) (nb_body frees : list tile_stmt)
    (sc : tile_scalar) : bool :=
  let loop_vars := iv :: collect_let_vars_flat nb_body in
  match sc with
  | TscRef r =>
      negb (tile_ref_has_any_var loop_vars r) &&
      match tr_id r with
      | TbrTile stid _ =>
          negb (tile_stmts_writes_tid stid nb_body) &&
          negb (tile_stmts_allocs_tid stid nb_body) &&
          negb (tile_stmts_frees_tid stid nb_body) &&
          negb (tile_stmts_frees_tid stid frees)
      | _ => true
      end
  | _ => true
  end.

(** Scan up to [steps] non-control statements not touching [ex_tid] for a dead-source
    BF16 cast [p_bf = cast_bf16(ex)], allowing [TsActReduce] to emit BF16 directly. *)
Fixpoint find_bf16_cast_of (steps : nat) (live_after : list nat)
    (ex_tid : nat) (ex m_ref l_ref : tile_ref)
    (mid_rev rest : list tile_stmt) {struct steps}
    : option (tile_ref * list tile_stmt * list tile_stmt * list tile_stmt) :=
  match steps, rest with
  | 0%nat, _ | _, [] => None
  | S steps', TsElemUnaryExact p_bf ex'' (TileUnaryCast TileBF16) _ _ :: tail5 =>
      let mid := rev mid_rev in
      match tr_id p_bf with
      | TbrTile p_tid _ =>
          if tile_ref_eqb ex ex'' && ref_dead_in ex live_after tail5 &&
             negb (tile_ref_uses_tid p_tid m_ref) &&
             negb (tile_ref_uses_tid p_tid l_ref) &&
             negb (tile_stmts_reads_tid p_tid mid) &&
             negb (tile_stmts_writes_tid p_tid mid) &&
             negb (tile_stmts_frees_tid p_tid mid) then
            let alloc_p := filter (stmt_is_alloc_tid p_tid) mid in
            let mid_no_al := filter (fun s => negb (stmt_is_alloc_tid p_tid s)) mid in
            Some (p_bf, alloc_p, mid_no_al, tail5)
          else None
      | _ => None
      end
  | S steps', s :: tl =>
      match s with
      | TsFor _ _ _ _ _ _ | TsIf _ _ _ => None
      | _ =>
          if tile_stmt_reads_tid ex_tid s ||
             tile_stmt_writes_tid ex_tid s ||
             tile_stmt_frees_tid ex_tid s then None
          else find_bf16_cast_of steps' live_after ex_tid ex m_ref l_ref (s :: mid_rev) tl
      end
  end.

(** Pre-sweep Rule (f): eliminate redundant zero-value causal masks BEFORE
    [peephole_fuse_block] with explicit tile-ID dataflow tracking so Sweep 1
    immediately exposes [TsActReduce(exp)] + BF16 cast fold. *)
Fixpoint elim_redundant_causal_masks_aux (nonneg : list string)
    (lenv : list (string * tix_expr)) (guards : list tile_cond)
    (tracked : causal_track_state) (stmts : list tile_stmt) : list tile_stmt :=
  match stmts with
  | [] => []
  | (TsLet v e as st0) :: rest =>
      let nonneg' := update_nonneg_let nonneg v e in
      let lenv' := update_lenv_let lenv v e in
      let guards' := filter (fun c => negb (tile_cond_has_any_var [v] c)) guards in
      let tracked' := causal_track_step st0 tracked in
      st0 :: elim_redundant_causal_masks_aux nonneg' lenv' guards' tracked' rest
  | (TsCausalMask dst src w off fv as st0) :: rest =>
      if is_neginf_mask_val fv then
        let tracked' := causal_track_step st0 tracked in
        st0 :: elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
      else if is_zero_mask_val fv &&
              causal_offset_nonempty_row nonneg lenv guards off then
        match ref_unsliced_tid src with
        | Some s_tid =>
            if tracked_matches s_tid w off tracked then
              if tile_ref_eqb dst src then
                elim_redundant_causal_masks_aux nonneg lenv guards tracked rest
              else
                match ref_unsliced_tid dst with
                | Some d_tid =>
                    let tracked' := tracked_set d_tid w off true tracked in
                    TsElemUnaryExact dst src TileUnaryCopy false None ::
                    elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
                | None =>
                    let tracked' := causal_track_step st0 tracked in
                    st0 :: elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
                end
            else
              let tracked' := causal_track_step st0 tracked in
              st0 :: elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
        | None =>
            let tracked' := causal_track_step st0 tracked in
            st0 :: elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
        end
      else
        let tracked' := causal_track_step st0 tracked in
        st0 :: elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
  | st0 :: rest =>
      let tracked' := causal_track_step st0 tracked in
      st0 :: elim_redundant_causal_masks_aux nonneg lenv guards tracked' rest
  end.

Definition elim_redundant_causal_masks_block (is_bounded : bool)
    (nonneg : list string) (lenv : list (string * tix_expr)) (guards : list tile_cond)
    (tracked : causal_track_state) (stmts : list tile_stmt) : list tile_stmt :=
  if is_bounded then elim_redundant_causal_masks_aux nonneg lenv guards tracked stmts
  else stmts.

Definition tile_scalar_is_const (sc : tile_scalar) : bool :=
  match sc with
  | TscInt _ | TscSci _ _ | TscRatio _ _ => true
  | TscRef _ => false
  end.

Definition tile_bin_op_nki_ok (op : tile_bin_op) : bool :=
  match op with
  | TileBinDiv => false
  | _ => true
  end.

(** Rule (g): Direct BF16 Cast Fold into producing [TsElemScalar], [TsElemBinary], or [TsElemLut].
    Gated on [is_bounded] so [TilePolicyExact] never changes rounding precision. *)
Definition try_fold_bf16_cast_next (caps : tile_target_caps) (is_bounded : bool)
    (live_after : list nat) (tmp : tile_ref)
    (rest : list tile_stmt) : option (list tile_stmt * tile_ref * list tile_stmt) :=
  if ttc_has_psum_scalar_drain caps && is_bounded &&
     match tr_slices tmp with [] => true | _ => false end then
    let '(al1, rest1) := peel_opt_alloc rest in
    match rest1 with
    | TsElemUnaryExact dst_bf tmp' (TileUnaryCast TileBF16) _ _ :: tail =>
        if tile_ref_eqb tmp tmp' &&
           ref_dead_in tmp live_after tail &&
           negb (tile_ref_eqb tmp dst_bf) &&
           (match tr_slices dst_bf with [] => true | _ => ttc_supports_tile_slices caps end) then
          Some (al1, dst_bf, tail)
        else None
    | _ => None
    end
  else None.

(** Rule (h): 2-Op [tensor_scalar] Fusion (at least one operand must be a literal constant).
    Defers to Rule (c) ([fuse_exp_scale]) when the second op is a multiply feeding [TileLutExp]. *)
Definition try_fuse_two_op_scalar (caps : tile_target_caps) (is_bounded : bool)
    (fuse_exp_scale : bool) (live_after : list nat)
    (t : tile_ref) (op0 : tile_bin_op) (c0 : tile_scalar) (rest : list tile_stmt)
    : option (list tile_stmt * tile_ref * tile_bin_op * tile_scalar * list tile_stmt) :=
  if ttc_has_psum_scalar_drain caps && is_bounded && tile_bin_op_nki_ok op0 then
    let '(al1, rest1) := peel_opt_alloc rest in
    match rest1 with
    | TsElemScalar d t' op1 c1 None _ _ :: tail =>
        let defer_to_exp_scale :=
          if fuse_exp_scale then
            match op1 with
            | TileBinMul =>
                let '(_, tail_no_al) := peel_opt_alloc tail in
                match tail_no_al with
                | TsElemLut _ src' TileLutExp None _ _ _ :: _ =>
                    tile_ref_eqb d src'
                | _ => false
                end
            | _ => false
            end
          else false in
        let c1_uses_t :=
          match tr_id t, c1 with
          | TbrTile t_tid _, TscRef r1 => tile_ref_uses_tid t_tid r1
          | _, _ => false
          end in
        if negb defer_to_exp_scale &&
           tile_bin_op_nki_ok op1 &&
           tile_ref_eqb t t' &&
           negb c1_uses_t &&
           (ref_dead_in t live_after tail || tile_ref_eqb d t) &&
           (match tr_slices t with [] => true | _ => tile_ref_eqb d t end) &&
           (tile_scalar_is_const c0 || tile_scalar_is_const c1) then
          Some (al1, d, op1, c1, tail)
        else None
    | _ => None
    end
  else None.

Fixpoint peephole_fuse_block (bfuel : nat)
    (caps : tile_target_caps) (is_bounded : bool) (sched : tile_schedule_spec)
    (nonneg : list string) (lenv : list (string * tix_expr)) (guards : list tile_cond)
    (live_after : list nat) (tracked : causal_track_state)
    (next_tid : nat) (stmts : list tile_stmt) {struct bfuel}
    : list tile_stmt * nat :=
  match bfuel, stmts with
  | 0%nat, _ | _, [] => (stmts, next_tid)
  | S bfuel', (TsLet v e as st0) :: rest =>
      let nonneg' := update_nonneg_let nonneg v e in
      let lenv' := update_lenv_let lenv v e in
      let guards' := filter (fun c => negb (tile_cond_has_any_var [v] c)) guards in
      let tracked' := causal_track_step st0 tracked in
      let '(rest', nt') :=
        peephole_fuse_block bfuel' caps is_bounded sched nonneg' lenv' guards' live_after
          tracked' next_tid rest in
      (st0 :: rest', nt')
  (* Rule (e3): Loop-post scale pushdown into [TsAccumDrain] (allowed under Exact & Bounded!) *)
  | S bfuel', (TsFor iv lo hi step TlkParallel nb_body as st0) :: rest =>
      let '(frees, rest1) := peel_leading_frees rest in
      match rest1 with
      | TsElemScalar dst src TileBinMul sc None _ _ :: tail =>
          match tr_id dst, tr_slices dst with
          | TbrTile s_tid _, [] =>
              if ttc_has_psum_scalar_drain caps &&
                 tile_ref_eqb dst src &&
                 negb (tile_stmts_reads_tid s_tid nb_body) &&
                 negb (tile_stmts_allocs_tid s_tid nb_body) &&
                 negb (tile_stmts_frees_tid s_tid nb_body) &&
                 negb (tile_stmts_frees_tid s_tid frees) &&
                 scalar_invar_for_loop iv nb_body frees sc &&
                 Nat.ltb 0%nat (count_unscaled_drains_tid s_tid nb_body) &&
                 all_writes_are_unscaled_drains s_tid nb_body then
                let nb_body' := push_scale_into_drains_stmts s_tid sc nb_body in
                let st_new := TsFor iv lo hi step TlkParallel nb_body' in
                let tracked' := causal_track_steps (st_new :: frees) tracked in
                let '(tail', nt') :=
                  peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                    tracked' next_tid tail in
                (st_new :: frees ++ tail', nt')
              else
                let '(rest', nt') :=
                  peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                    (causal_track_step st0 tracked) next_tid rest in
                (st0 :: rest', nt')
          | _, _ =>
              let '(rest', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_step st0 tracked) next_tid rest in
              (st0 :: rest', nt')
          end
      | _ =>
          let '(rest', nt') :=
            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
              (causal_track_step st0 tracked) next_tid rest in
          (st0 :: rest', nt')
      end
  (* Rule (e): VE scaled PSUM drain (allowed under BOTH Exact and Bounded!) *)
  | S bfuel', (TsAccumDrain tmp b an m n None false as st0) :: rest =>
      let '(al1, rest1) := peel_opt_alloc rest in
      match rest1 with
      | TsElemScalar dst tmp' TileBinMul sc None _ _ :: tail =>
          let tmp_ok :=
            ttc_has_psum_scalar_drain caps &&
            tile_ref_eqb tmp tmp' &&
            (ref_dead_in tmp live_after tail || tile_ref_eqb dst tmp) &&
            (match tr_slices tmp with [] => true | _ => tile_ref_eqb dst tmp end) in
          if tmp_ok then
            let em := al1 ++ [TsAccumDrain dst b an m n (Some sc) false] in
            let '(tail', nt') :=
              peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                (causal_track_steps em tracked) next_tid tail in
            (em ++ tail', nt')
          else
            let '(rest', nt') :=
              peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                (causal_track_step st0 tracked) next_tid rest in
            (st0 :: rest', nt')
      | _ =>
          let '(rest', nt') :=
            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
              (causal_track_step st0 tracked) next_tid rest in
          (st0 :: rest', nt')
      end
  (* Rule (e2): Fused BF16 cast on scaled PSUM drain (allowed under BOTH Exact and Bounded!) *)
  | S bfuel', (TsAccumDrain tmp b an m n (Some sc) false as st0) :: rest =>
      let '(al1, rest1) := peel_opt_alloc rest in
      match rest1 with
      | TsElemUnaryExact dst tmp' (TileUnaryCast TileBF16) _ _ :: tail =>
          let cast_ok :=
            ttc_has_psum_scalar_drain caps &&
            tile_ref_eqb tmp tmp' &&
            ref_dead_in tmp live_after tail &&
            (match tr_slices tmp with [] => true | _ => false end) &&
            (match tr_slices dst with [] => true | _ => ttc_supports_tile_slices caps end) in
          if cast_ok then
            let em := al1 ++ [TsAccumDrain dst b an m n (Some sc) false] in
            let '(tail', nt') :=
              peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                (causal_track_steps em tracked) next_tid tail in
            (em ++ tail', nt')
          else
            let '(rest', nt') :=
              peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                (causal_track_step st0 tracked) next_tid rest in
            (st0 :: rest', nt')
      | _ =>
          let '(rest', nt') :=
            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
              (causal_track_step st0 tracked) next_tid rest in
          (st0 :: rest', nt')
      end
  (* Rule (a): activation_reduce(square, add), or Rule (g): direct BF16 cast fold *)
  | S bfuel', (TsElemBinary sq x1 x2 bop dims as st0) :: rest =>
      let try_a :=
        match bop with
        | TileBinMul =>
            if ttc_has_act_reduce caps && is_bounded then
              let '(al1, rest1) := peel_opt_alloc rest in
              match rest1 with
              | TsRowReduce sum sq' TileRedAdd 1%nat _ _ :: tail =>
                  if tile_ref_eqb x1 x2 && tile_ref_eqb sq sq' && ref_dead_in sq live_after tail then
                    Some (al1, sum, tail)
                  else None
              | _ => None
              end
            else None
        | _ => None
        end in
      match try_a with
      | Some (al1, sum, tail) =>
          let em := al1 ++ [TsActReduce sq x1 TactSquare None TileRedAdd sum] in
          let '(tail', nt') :=
            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
              (causal_track_steps em tracked) next_tid tail in
          (em ++ tail', nt')
      | None =>
          match try_fold_bf16_cast_next caps is_bounded live_after sq rest with
          | Some (al1, dst_bf, tail) =>
              let em := al1 ++ [TsElemBinary dst_bf x1 x2 bop dims] in
              let '(tail', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_steps em tracked) next_tid tail in
              (em ++ tail', nt')
          | None =>
              let '(rest', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_step st0 tracked) next_tid rest in
              (st0 :: rest', nt')
          end
      end
  (* Rule (b): activation_reduce(exp), Rule (c): exp(scale*x), Rule (h): 2-op tensor_scalar, Rule (g): BF16 fold *)
  | S bfuel', (TsElemScalar dst0 src0 op0 c0 op1_opt use_se0 dims0 as st0) :: rest =>
      let try_bc : option (list tile_stmt * nat) :=
        match op1_opt with
        | Some _ => None
        | None =>
            if is_bounded then
              match op0, c0 with
              | TileBinSub, TscRef m_ref =>
                  if ttc_has_act_reduce caps then
                    let '(al1, rest1) := peel_opt_alloc rest in
                    match rest1 with
                    | TsElemLut ex sh' TileLutExp None None _ _ :: rest2 =>
                        let sh_tid := match tr_id dst0 with TbrTile t _ => t | _ => 0%nat end in
                        let '(al2, fr_sh, rest3) :=
                          if tile_ref_eqb dst0 ex then
                            let '(a, r) := peel_opt_alloc rest2 in (a, [], r)
                          else peel_opt_free_and_alloc sh_tid rest2 in
                        match rest3 with
                        | TsRowReduce l ex' TileRedAdd 1%nat p _ :: rest4 =>
                            if tile_ref_eqb dst0 sh' && tile_ref_eqb ex ex' &&
                               negb (tile_ref_eqb dst0 m_ref) &&
                               (tile_ref_eqb dst0 ex || ref_dead_in dst0 live_after rest2) then
                              let ex_tid := match tr_id ex with TbrTile t _ => t | _ => 0%nat end in
                              let '(target_dst, extra_al, mid_after, tail_after) :=
                                match find_bf16_cast_of 8%nat live_after ex_tid ex m_ref l [] rest4 with
                                | Some (p_bf, al_p, mid_p, tail5) => (p_bf, al_p, mid_p, tail5)
                                | None => (ex, [], [], rest4)
                                end in
                              let neg_m_tid := next_tid in
                              let neg_m_name := ("neg_m_" ++ nat_to_str neg_m_tid)%string in
                              let neg_m_ref := tile_var_ref neg_m_tid neg_m_name in
                              let em :=
                                al1 ++ al2 ++ extra_al ++
                                [TsAllocTile neg_m_tid neg_m_name p [1%nat] TileF32 false;
                                 TsElemScalar neg_m_ref m_ref TileBinMul (TscInt (-1)%Z) None false None;
                                 TsActReduce target_dst src0 TactExp (Some neg_m_ref) TileRedAdd l;
                                 TsFreeTile neg_m_tid] ++ fr_sh in
                              let '(tail', nt') :=
                                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                                  (causal_track_steps em tracked)
                                  (S next_tid) (mid_after ++ tail_after) in
                              Some (em ++ tail', nt')
                            else None
                        | _ => None
                        end
                    | _ => None
                    end
                  else None
              | TileBinMul, sc =>
                  if tss_fuse_exp_scale sched then
                    let '(al1, rest1) := peel_opt_alloc rest in
                    match rest1 with
                    | TsElemLut dst tmp' TileLutExp None dom_opt ve dims :: tail =>
                        if tile_ref_eqb dst0 tmp' &&
                           (ref_dead_in dst0 live_after tail || tile_ref_eqb dst dst0) then
                          let em := al1 ++ [TsElemLut dst src0 TileLutExp (Some sc) dom_opt ve dims] in
                          let '(tail', nt') :=
                            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                              (causal_track_steps em tracked) next_tid tail in
                          Some (em ++ tail', nt')
                        else None
                    | _ => None
                    end
                  else None
              | _, _ => None
              end
            else None
        end in
      match try_bc with
      | Some res => res
      | None =>
          let try_h :=
            match op1_opt with
            | None =>
                try_fuse_two_op_scalar caps is_bounded (tss_fuse_exp_scale sched) live_after
                  dst0 op0 c0 rest
            | Some _ => None
            end in
          match try_h with
          | Some (al1, d, op1, c1, tail) =>
              let em := al1 ++ [TsElemScalar d src0 op0 c0 (Some (op1, c1)) false dims0] in
              let '(tail', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_steps em tracked) next_tid tail in
              (em ++ tail', nt')
          | None =>
              match try_fold_bf16_cast_next caps is_bounded live_after dst0 rest with
              | Some (al1, dst_bf, tail) =>
                  let em := al1 ++ [TsElemScalar dst_bf src0 op0 c0 op1_opt use_se0 dims0] in
                  let '(tail', nt') :=
                    peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                      (causal_track_steps em tracked) next_tid tail in
                  (em ++ tail', nt')
              | None =>
                  let '(rest', nt') :=
                    peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                      (causal_track_step st0 tracked) next_tid rest in
                  (st0 :: rest', nt')
              end
          end
      end
  (* Rule (g) on [TsElemLut]: direct BF16 cast fold *)
  | S bfuel', (TsElemLut tmp src lop sc_opt dom_opt use_ve dims as st0) :: rest =>
      match try_fold_bf16_cast_next caps is_bounded live_after tmp rest with
      | Some (al1, dst_bf, tail) =>
          let em := al1 ++ [TsElemLut dst_bf src lop sc_opt dom_opt use_ve dims] in
          let '(tail', nt') :=
            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
              (causal_track_steps em tracked) next_tid tail in
          (em ++ tail', nt')
      | None =>
          let '(rest', nt') :=
            peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
              (causal_track_step st0 tracked) next_tid rest in
          (st0 :: rest', nt')
      end
  (* Rule (d): rsqrt = recip(sqrt(x)) *)
  | S bfuel', (TsElemUnaryExact tmp src TileUnarySqrt _ _ as st0) :: rest =>
      if is_bounded then
        let '(al1, rest1) := peel_opt_alloc rest in
        match rest1 with
        | TsElemLut dst tmp' TileLutRecip None dom_opt _ dims :: tail =>
            if tile_ref_eqb tmp tmp' &&
               (ref_dead_in tmp live_after tail || tile_ref_eqb dst tmp) then
              let em := al1 ++ [TsElemLut dst src TileLutRsqrt None dom_opt false dims] in
              let '(tail', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_steps em tracked) next_tid tail in
              (em ++ tail', nt')
            else
              let '(rest', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_step st0 tracked) next_tid rest in
              (st0 :: rest', nt')
        | _ =>
            let '(rest', nt') :=
              peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                (causal_track_step st0 tracked) next_tid rest in
            (st0 :: rest', nt')
        end
      else
        let '(rest', nt') :=
          peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
            (causal_track_step st0 tracked) next_tid rest in
        (st0 :: rest', nt')
  (* Rule (f): sound single causal mask with explicit tile-ID dataflow tracking *)
  | S bfuel', (TsCausalMask dst src w off fv as st0) :: rest =>
      if is_bounded && is_neginf_mask_val fv then
        let '(rest', nt') :=
          peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
            (causal_track_step st0 tracked) next_tid rest in
        (st0 :: rest', nt')
      else if is_bounded && is_zero_mask_val fv &&
              causal_offset_nonempty_row nonneg lenv guards off then
        match ref_unsliced_tid src with
        | Some s_tid =>
            if tracked_matches s_tid w off tracked then
              if tile_ref_eqb dst src then
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  tracked next_tid rest
              else
                match ref_unsliced_tid dst with
                | Some d_tid =>
                    let '(rest', nt') :=
                      peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                        (tracked_set d_tid w off true tracked) next_tid rest in
                    (TsElemUnaryExact dst src TileUnaryCopy false None :: rest', nt')
                | None =>
                    let '(rest', nt') :=
                      peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                        (causal_track_step st0 tracked) next_tid rest in
                    (st0 :: rest', nt')
                end
            else
              let '(rest', nt') :=
                peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                  (causal_track_step st0 tracked) next_tid rest in
              (st0 :: rest', nt')
        | None =>
            let '(rest', nt') :=
              peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
                (causal_track_step st0 tracked) next_tid rest in
            (st0 :: rest', nt')
        end
      else
        let '(rest', nt') :=
          peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
            (causal_track_step st0 tracked) next_tid rest in
        (st0 :: rest', nt')
  | S bfuel', st0 :: rest =>
      let '(rest', nt') :=
        peephole_fuse_block bfuel' caps is_bounded sched nonneg lenv guards live_after
          (causal_track_step st0 tracked) next_tid rest in
      (st0 :: rest', nt')
  end.

Fixpoint peephole_fuse_stmts_fuel_live (fuel : nat) (caps : tile_target_caps)
    (is_bounded : bool) (sched : tile_schedule_spec)
    (nonneg : list string) (lenv : list (string * tix_expr)) (guards : list tile_cond)
    (live_after : list nat) (next_tid : nat) (stmts : list tile_stmt) {struct fuel}
    : list tile_stmt * nat :=
  match fuel with
  | 0%nat => (stmts, next_tid)
  | S fuel' =>
      let fix rec_children (nn : list string) (le : list (string * tix_expr))
          (gs : list tile_cond) (nt : nat) (xs : list tile_stmt) {struct xs}
          : list tile_stmt * nat :=
        match xs with
        | [] => ([], nt)
        | (TsLet v e as st) :: rest =>
            let nn' := update_nonneg_let nn v e in
            let le' := update_lenv_let le v e in
            let gs' := filter (fun c => negb (tile_cond_has_any_var [v] c)) gs in
            let '(rest', nt') := rec_children nn' le' gs' nt rest in
            (st :: rest', nt')
        | TsFor iv lo hi s kind body :: rest =>
            let body_allocs := block_alloc_tids body in
            let carried_reads :=
              filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
            let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest ++ carried_reads) in
            let nn_base := filter (fun u => negb (String.eqb u iv)) nn in
            let child_nn :=
              if tix_provably_nonneg nn lo && tix_provably_nonneg nn s then iv :: nn_base else nn_base in
            let child_le :=
              filter (fun p => negb (String.eqb (fst p) iv) && negb (tix_has_var iv (snd p))) le in
            let child_gs := filter (fun c => negb (tile_cond_has_any_var [iv] c)) gs in
            let '(body', nt1) :=
              peephole_fuse_stmts_fuel_live fuel' caps is_bounded sched
                child_nn child_le child_gs child_live nt body in
            let '(rest', nt2) := rec_children nn le gs nt1 rest in
            (TsFor iv lo hi s kind body' :: rest', nt2)
        | TsIf c tb eb :: rest =>
            let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
            let '(tb', nt1) :=
              peephole_fuse_stmts_fuel_live fuel' caps is_bounded sched
                nn le (c :: gs) child_live nt tb in
            let '(eb', nt2) :=
              peephole_fuse_stmts_fuel_live fuel' caps is_bounded sched
                nn le gs child_live nt1 eb in
            let '(rest', nt3) := rec_children nn le gs nt2 rest in
            (TsIf c tb' eb' :: rest', nt3)
        | st :: rest =>
            let '(rest', nt') := rec_children nn le gs nt rest in
            (st :: rest', nt')
        end in
      let '(stmts1, nt1) := rec_children nonneg lenv guards next_tid stmts in
      let stmts1b := elim_redundant_causal_masks_block is_bounded nonneg lenv guards empty_causal_track stmts1 in
      let '(stmts2, nt2) :=
        peephole_fuse_block (length stmts1b) caps is_bounded sched nonneg lenv guards live_after empty_causal_track nt1 stmts1b in
      let '(stmts3, nt3) :=
        peephole_fuse_block (length stmts2) caps is_bounded sched nonneg lenv guards live_after empty_causal_track nt2 stmts2 in
      (drop_dead_local_allocs_live live_after stmts3, nt3)
  end.

Definition peephole_fuse_stmts_fuel (fuel : nat) (caps : tile_target_caps)
    (is_bounded : bool) (sched : tile_schedule_spec) (_in_utri_guard : bool)
    (next_tid : nat) (stmts : list tile_stmt) : list tile_stmt * nat :=
  peephole_fuse_stmts_fuel_live fuel caps is_bounded sched [] [] [] [] next_tid stmts.

Local Lemma peel_opt_alloc_exact : forall stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  let '(al, rest) := peel_opt_alloc stmts in
  forallb tile_stmt_exact_okb al = true /\
  forallb tile_stmt_exact_okb rest = true.
Proof.
  intros [|s rest] Hok; [split; reflexivity|].
  destruct s; split; try reflexivity; exact Hok.
Qed.

(** When [is_bounded = false] ([TilePolicyExact]), ONLY exact-preserving PSUM drain
    rules (e), (e2), (e3) can fire, so [forallb tile_stmt_exact_okb] is preserved. *)
Local Lemma peephole_fuse_block_exact :
  forall bfuel caps sched nonneg lenv guards live_after tracked nt stmts,
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb
      (fst (peephole_fuse_block bfuel caps false sched nonneg lenv guards live_after tracked nt stmts)) = true.
Proof.
  induction bfuel as [|bfuel' IH];
    intros caps sched nonneg lenv guards live_after tracked nt [|st rest] Hok;
    cbn [peephole_fuse_block forallb] in *;
    try exact Hok; try reflexivity.
  apply Bool.andb_true_iff in Hok as [Hst Hrest].
  assert (Hpass :
    forall nn le gs tr,
      forallb tile_stmt_exact_okb
        (fst (let '(rest', nt') :=
                peephole_fuse_block bfuel' caps false sched nn le gs live_after tr nt rest in
              (st :: rest', nt'))) = true).
  { intros nn le gs tr.
    specialize (IH caps sched nn le gs live_after tr nt rest Hrest).
    destruct (peephole_fuse_block bfuel' caps false sched nn le gs live_after tr nt rest) as [r' nt'].
    cbn [fst forallb] in *. rewrite Hst, IH. reflexivity. }
  destruct st; cbn [tile_stmt_exact_okb] in *; try (apply Hpass); try discriminate.
  - destruct kind; try (apply Hpass).
    pose proof (peel_leading_frees_exact rest Hrest) as Hpf.
    destruct (peel_leading_frees rest) as [frees rest1].
    destruct Hpf as [Hfs Hrest1].
    destruct rest1 as [|s1 tail]; [apply Hpass|].
    cbn [forallb] in Hrest1. apply Bool.andb_true_iff in Hrest1 as [Hs1 Htail].
    destruct s1; try (apply Hpass).
    destruct op0; try (apply Hpass).
    destruct op1_opt; try (apply Hpass).
    destruct (tr_id dst) as [|s_tid _| |]; try (apply Hpass).
    destruct (tr_slices dst); try (apply Hpass).
    match goal with |- context [if ?b then _ else _] => destruct b end; [|apply Hpass].
    match goal with
    | |- context [peephole_fuse_block bfuel' caps false sched nonneg lenv guards live_after ?tr nt tail] =>
        specialize (IH caps sched nonneg lenv guards live_after tr nt tail Htail);
        destruct (peephole_fuse_block bfuel' caps false sched nonneg lenv guards live_after tr nt tail)
          as [t' nt']
    end.
    cbn [tile_stmt_exact_okb tile_bop_exact_okb] in Hs1.
    rewrite Bool.andb_true_r in Hs1.
    cbn [fst forallb tile_stmt_exact_okb] in *.
    rewrite (push_scale_into_drains_stmts_exact _ _ _ Hs1), Hst.
    cbn. apply forallb_app_true; assumption.
  - destruct scale_opt as [sc|]; destruct use_se; try (apply Hpass).
    + pose proof (peel_opt_alloc_exact rest Hrest) as Hpa.
      destruct (peel_opt_alloc rest) as [al1 rest1].
      destruct Hpa as [Hal1 Hrest1].
      destruct rest1 as [|s1 tail]; [apply Hpass|].
      cbn [forallb] in Hrest1. apply Bool.andb_true_iff in Hrest1 as [_ Htail].
      destruct s1; try (apply Hpass).
      destruct uop; try (apply Hpass).
      destruct to_dt; try (apply Hpass).
      match goal with |- context [if ?b then _ else _] => destruct b end; [|apply Hpass].
      match goal with
      | |- context [peephole_fuse_block bfuel' caps false sched nonneg lenv guards live_after ?tr nt tail] =>
          specialize (IH caps sched nonneg lenv guards live_after tr nt tail Htail);
          destruct (peephole_fuse_block bfuel' caps false sched nonneg lenv guards live_after tr nt tail)
            as [t' nt']
      end.
      cbn [fst] in *. rewrite forallb_app. apply Bool.andb_true_iff. split; [|exact IH].
      apply forallb_app_true; [exact Hal1 | cbn [forallb tile_stmt_exact_okb]; rewrite Hst; reflexivity].
    + pose proof (peel_opt_alloc_exact rest Hrest) as Hpa.
      destruct (peel_opt_alloc rest) as [al1 rest1].
      destruct Hpa as [Hal1 Hrest1].
      destruct rest1 as [|s1 tail]; [apply Hpass|].
      cbn [forallb] in Hrest1. apply Bool.andb_true_iff in Hrest1 as [Hs1 Htail].
      destruct s1; try (apply Hpass).
      destruct op0; try (apply Hpass).
      destruct op1_opt; try (apply Hpass).
      match goal with |- context [if ?b then _ else _] => destruct b end; [|apply Hpass].
      match goal with
      | |- context [peephole_fuse_block bfuel' caps false sched nonneg lenv guards live_after ?tr nt tail] =>
          specialize (IH caps sched nonneg lenv guards live_after tr nt tail Htail);
          destruct (peephole_fuse_block bfuel' caps false sched nonneg lenv guards live_after tr nt tail)
            as [t' nt']
      end.
      cbn [tile_stmt_exact_okb tile_bop_exact_okb andb] in Hs1.
      rewrite Bool.andb_true_r in Hs1.
      cbn [fst] in *. rewrite forallb_app. apply Bool.andb_true_iff. split; [|exact IH].
      apply forallb_app_true; [exact Hal1 | cbn [forallb tile_stmt_exact_okb]; rewrite Hs1; reflexivity].
  - assert (Ha_none :
      (match bop with
       | TileBinMul =>
           if ttc_has_act_reduce caps && false then
             let '(al1, rest1) := peel_opt_alloc rest in
             match rest1 with
             | TsRowReduce sum sq' TileRedAdd 1%nat _ _ :: tail =>
                 if tile_ref_eqb lhs rhs && tile_ref_eqb dst sq' && ref_dead_in dst live_after tail then
                   Some (al1, sum, tail)
                 else None
             | _ => None
             end
           else None
       | _ => None
       end) = None).
    { destruct bop; try reflexivity. rewrite Bool.andb_false_r. reflexivity. }
    assert (Hg_none : try_fold_bf16_cast_next caps false live_after dst rest = None).
    { unfold try_fold_bf16_cast_next. rewrite Bool.andb_false_r. reflexivity. }
    cbn zeta. rewrite Ha_none, Hg_none. apply Hpass.
  - assert (Hbc_none :
      (match op1_opt with
       | Some _ => None
       | None => None
       end : option (list tile_stmt * nat)) = None) by (destruct op1_opt; reflexivity).
    assert (Hh_none :
      (match op1_opt with
       | None => try_fuse_two_op_scalar caps false (tss_fuse_exp_scale sched) live_after dst op0 c0 rest
       | Some _ => None
       end) = None).
    { destruct op1_opt; [reflexivity|].
      unfold try_fuse_two_op_scalar. rewrite Bool.andb_false_r. reflexivity. }
    assert (Hg_none : try_fold_bf16_cast_next caps false live_after dst rest = None).
    { unfold try_fold_bf16_cast_next. rewrite Bool.andb_false_r. reflexivity. }
    cbn zeta. rewrite Hbc_none, Hh_none, Hg_none. apply Hpass.
  - destruct uop; apply Hpass.
Qed.

Local Lemma peephole_fuse_stmts_fuel_live_exact :
  forall fuel caps sched nonneg lenv guards live_after nt stmts,
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb
      (fst (peephole_fuse_stmts_fuel_live fuel caps false sched nonneg lenv guards live_after nt stmts)) = true.
Proof.
  induction fuel as [|fuel' IH];
    intros caps sched nonneg lenv guards live_after nt stmts Hok;
    cbn [peephole_fuse_stmts_fuel_live]; [exact Hok|].
  set (rec_children :=
    fix rec_children (nn : list string) (le : list (string * tix_expr))
        (gs : list tile_cond) (nt0 : nat) (xs : list tile_stmt) {struct xs}
        : list tile_stmt * nat :=
      match xs with
      | [] => ([], nt0)
      | (TsLet v e as st) :: rest =>
          let nn' := update_nonneg_let nn v e in
          let le' := update_lenv_let le v e in
          let gs' := filter (fun c => negb (tile_cond_has_any_var [v] c)) gs in
          let '(rest', nt') := rec_children nn' le' gs' nt0 rest in
          (st :: rest', nt')
      | TsFor iv lo hi s kind body :: rest =>
          let body_allocs := block_alloc_tids body in
          let carried_reads :=
            filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest ++ carried_reads) in
          let nn_base := filter (fun u => negb (String.eqb u iv)) nn in
          let child_nn :=
            if tix_provably_nonneg nn lo && tix_provably_nonneg nn s then iv :: nn_base else nn_base in
          let child_le :=
            filter (fun p => negb (String.eqb (fst p) iv) && negb (tix_has_var iv (snd p))) le in
          let child_gs := filter (fun c => negb (tile_cond_has_any_var [iv] c)) gs in
          let '(body', nt1) :=
            peephole_fuse_stmts_fuel_live fuel' caps false sched
              child_nn child_le child_gs child_live nt0 body in
          let '(rest', nt2) := rec_children nn le gs nt1 rest in
          (TsFor iv lo hi s kind body' :: rest', nt2)
      | TsIf c tb eb :: rest =>
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
          let '(tb', nt1) :=
            peephole_fuse_stmts_fuel_live fuel' caps false sched
              nn le (c :: gs) child_live nt0 tb in
          let '(eb', nt2) :=
            peephole_fuse_stmts_fuel_live fuel' caps false sched
              nn le gs child_live nt1 eb in
          let '(rest', nt3) := rec_children nn le gs nt2 rest in
          (TsIf c tb' eb' :: rest', nt3)
      | st :: rest =>
          let '(rest', nt') := rec_children nn le gs nt0 rest in
          (st :: rest', nt')
      end) in *.
  assert (Hrec : forall xs nn le gs nt0,
            forallb tile_stmt_exact_okb xs = true ->
            forallb tile_stmt_exact_okb (fst (rec_children nn le gs nt0 xs)) = true).
  { induction xs as [|s rest IHr]; intros nn le gs nt0 Hxs; cbn in *; [reflexivity|].
    apply Bool.andb_true_iff in Hxs as [Hs Hr].
    destruct s; cbn [rec_children tile_stmt_exact_okb] in *;
      try discriminate;
      try (specialize (IHr nn le gs nt0 Hr);
           destruct (rec_children nn le gs nt0 rest) as [r' nt'];
           cbn in *; rewrite ?Hs, IHr; reflexivity).
    - specialize (IHr (update_nonneg_let nn iv expr) (update_lenv_let le iv expr)
                    (filter (fun c => negb (tile_cond_has_any_var [iv] c)) gs) nt0 Hr).
      destruct (rec_children _ _ _ nt0 rest) as [r' nt'].
      cbn in *. exact IHr.
    - match goal with
      | |- context [peephole_fuse_stmts_fuel_live fuel' caps false sched ?cnn ?cle ?cgs ?cl nt0 body] =>
          pose proof (IH caps sched cnn cle cgs cl nt0 body Hs) as Hb;
          destruct (peephole_fuse_stmts_fuel_live fuel' caps false sched cnn cle cgs cl nt0 body) as [b' nt1]
      end.
      specialize (IHr nn le gs nt1 Hr).
      destruct (rec_children nn le gs nt1 rest) as [r' nt2].
      cbn in *. rewrite Hb, IHr. reflexivity.
    - apply Bool.andb_true_iff in Hs as [Ht He].
      match goal with
      | |- context [peephole_fuse_stmts_fuel_live fuel' caps false sched nn le (cond :: gs) ?cl nt0 then_b] =>
          pose proof (IH caps sched nn le (cond :: gs) cl nt0 then_b Ht) as IHt;
          destruct (peephole_fuse_stmts_fuel_live fuel' caps false sched nn le (cond :: gs) cl nt0 then_b)
            as [tb' nt1];
          pose proof (IH caps sched nn le gs cl nt1 else_b He) as IHe;
          destruct (peephole_fuse_stmts_fuel_live fuel' caps false sched nn le gs cl nt1 else_b)
            as [eb' nt2]
      end.
      specialize (IHr nn le gs nt2 Hr).
      destruct (rec_children nn le gs nt2 rest) as [r' nt3].
      cbn in *. rewrite IHt, IHe, IHr. reflexivity. }
  specialize (Hrec stmts nonneg lenv guards nt Hok).
  destruct (rec_children nonneg lenv guards nt stmts) as [stmts1 nt1].
  cbn [fst] in Hrec.
  cbn [elim_redundant_causal_masks_block].
  pose proof (peephole_fuse_block_exact (length stmts1) caps sched nonneg lenv guards live_after empty_causal_track nt1 stmts1 Hrec) as Hbl1.
  destruct (peephole_fuse_block (length stmts1) caps false sched nonneg lenv guards live_after empty_causal_track nt1 stmts1)
    as [stmts2 nt2].
  cbn [fst] in Hbl1.
  pose proof (peephole_fuse_block_exact (length stmts2) caps sched nonneg lenv guards live_after empty_causal_track nt2 stmts2 Hbl1) as Hbl2.
  destruct (peephole_fuse_block (length stmts2) caps false sched nonneg lenv guards live_after empty_causal_track nt2 stmts2)
    as [stmts3 nt3].
  cbn in *. apply drop_dead_local_allocs_live_exact. exact Hbl2.
Qed.

Local Lemma peephole_fuse_stmts_fuel_exact :
  forall fuel caps sched in_utri nt stmts,
    forallb tile_stmt_exact_okb stmts = true ->
    forallb tile_stmt_exact_okb
      (fst (peephole_fuse_stmts_fuel fuel caps false sched in_utri nt stmts)) = true.
Proof.
  intros fuel caps sched in_utri nt stmts.
  apply peephole_fuse_stmts_fuel_live_exact.
Qed.

(** ** 9. Pass 8 ([pass_sink_allocs]) is defined above Section 5 so Pass 4
          can invoke early scoping before LICM/strip/matrix hoisting. *)

(** ** 10a. Generic LICM for Pure Loop-Invariant [TsElemBinary]
             ([pass_licm_pure_binary]) *)

Definition replace_tid_reads_in_stmt (old_tid : nat) (new_ref : tile_ref) (st : tile_stmt)
    : tile_stmt :=
  let rr := replace_tid_in_ref old_tid new_ref in
  let rs := replace_tid_in_scalar old_tid new_ref in
  match st with
  | TsHbmLoad dst src p f zp => TsHbmLoad dst (rr src) p f zp
  | TsHbmStore dst src p f => TsHbmStore dst (rr src) p f
  | TsContraction b acc lhs rhs m k n dt am dr =>
      TsContraction b acc (rr lhs) (rr rhs) m k n dt am dr
  | TsAccumDrain dst b an m n sc_opt use_se =>
      TsAccumDrain dst b an m n (option_map rs sc_opt) use_se
  | TsTranspose tb tn dst src r c dt be =>
      TsTranspose tb tn dst (rr src) r c dt be
  | TsRowReduce dst src rop ax p f =>
      TsRowReduce dst (rr src) rop ax p f
  | TsBroadcastRow dst src p f dt =>
      TsBroadcastRow dst (rr src) p f dt
  | TsElemBinary dst lhs rhs bop dims =>
      TsElemBinary dst (rr lhs) (rr rhs) bop dims
  | TsElemScalar dst src op0 c0 op1_opt use_se dims =>
      TsElemScalar dst (rr src) op0 (rs c0)
        (option_map (fun p => (fst p, rs (snd p))) op1_opt) use_se dims
  | TsFillScalar dst c0 dims =>
      TsFillScalar dst (rs c0) dims
  | TsElemLut dst src lop sc_opt dom_opt ve dims =>
      TsElemLut dst (rr src) lop (option_map rs sc_opt)
        (option_map (fun p => (rs (fst p), rs (snd p))) dom_opt) ve dims
  | TsElemUnaryExact dst src uop use_se dims =>
      TsElemUnaryExact dst (rr src) uop use_se dims
  | TsActReduce dst src act bias_opt rop red_dst =>
      TsActReduce dst (rr src) act (option_map rr bias_opt) rop red_dst
  | TsCausalMask dst src w off fv =>
      TsCausalMask dst (rr src) w off (rs fv)
  | TsAffineScan dst a b init op0 op1 p f =>
      TsAffineScan dst (rr a) (rr b) (rr init) op0 op1 p f
  | _ => st
  end.

Local Lemma replace_tid_reads_in_stmt_exact : forall old_tid new_ref st,
  tile_stmt_exact_okb (replace_tid_reads_in_stmt old_tid new_ref st) =
  tile_stmt_exact_okb st.
Proof.
  intros old_tid new_ref st. destruct st; cbn; try reflexivity.
  - destruct scale_opt as [sv|]; [apply replace_tid_in_scalar_exact_okb | reflexivity].
  - rewrite replace_tid_in_scalar_exact_okb.
    destruct op1_opt as [[b1 c1]|];
      [cbn; rewrite replace_tid_in_scalar_exact_okb |]; reflexivity.
  - apply replace_tid_in_scalar_exact_okb.
Qed.

Fixpoint rewrite_reads_until_overwrite (old_tid : nat) (new_ref : tile_ref)
    (stmts : list tile_stmt) : option (list tile_stmt * bool) :=
  match stmts with
  | [] => Some ([], false)
  | s :: rest =>
      match s with
      | TsFor _ _ _ _ _ _ | TsIf _ _ _ =>
          if tile_stmt_writes_tid old_tid s ||
             tile_stmt_allocs_tid old_tid s ||
             tile_stmt_frees_tid old_tid s then None
          else
            match rewrite_reads_until_overwrite old_tid new_ref rest with
            | Some (rest', ov) =>
                Some ((if tile_stmt_reads_tid old_tid s then
                         replace_tid_ref_stmt old_tid new_ref s
                       else s) :: rest', ov)
            | None => None
            end
      | TsAllocTile t _ _ _ _ _ =>
          if Nat.eqb t old_tid then None
          else
            match rewrite_reads_until_overwrite old_tid new_ref rest with
            | Some (rest', ov) => Some (s :: rest', ov)
            | None => None
            end
      | TsFreeTile t =>
          if Nat.eqb t old_tid then Some (s :: rest, true)
          else
            match rewrite_reads_until_overwrite old_tid new_ref rest with
            | Some (rest', ov) => Some (s :: rest', ov)
            | None => None
            end
      | _ =>
          if stmt_is_full_write_tid old_tid s then
            Some (replace_tid_reads_in_stmt old_tid new_ref s :: rest, true)
          else if tile_stmt_writes_tid old_tid s then None
          else
            match rewrite_reads_until_overwrite old_tid new_ref rest with
            | Some (rest', ov) =>
                Some (replace_tid_reads_in_stmt old_tid new_ref s :: rest', ov)
            | None => None
            end
      end
  end.

Local Lemma maybe_replace_tid_exact : forall old_tid new_ref s,
  tile_stmt_exact_okb s = true ->
  tile_stmt_exact_okb
    (if tile_stmt_reads_tid old_tid s then replace_tid_ref_stmt old_tid new_ref s else s) = true.
Proof.
  intros old_tid new_ref s Hs.
  destruct (tile_stmt_reads_tid old_tid s);
    [rewrite replace_tid_ref_stmt_exact |]; exact Hs.
Qed.

Local Lemma rewrite_reads_until_overwrite_exact : forall old_tid new_ref stmts out ov,
  forallb tile_stmt_exact_okb stmts = true ->
  rewrite_reads_until_overwrite old_tid new_ref stmts = Some (out, ov) ->
  forallb tile_stmt_exact_okb out = true.
Proof.
  intros old_tid new_ref.
  induction stmts as [|s rest IH]; intros out ov Hok H;
    cbn [rewrite_reads_until_overwrite] in H.
  - injection H as <- <-. reflexivity.
  - cbn [forallb] in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
    assert (Hflat :
      (if stmt_is_full_write_tid old_tid s
       then Some (replace_tid_reads_in_stmt old_tid new_ref s :: rest, true)
       else if tile_stmt_writes_tid old_tid s then None
       else match rewrite_reads_until_overwrite old_tid new_ref rest with
            | Some (rest', ov0) => Some (replace_tid_reads_in_stmt old_tid new_ref s :: rest', ov0)
            | None => None
            end) = Some (out, ov) ->
      forallb tile_stmt_exact_okb out = true).
    { intro Hf.
      destruct (stmt_is_full_write_tid old_tid s).
      - injection Hf as <- <-. cbn [forallb].
        rewrite replace_tid_reads_in_stmt_exact, Hs, Hr. reflexivity.
      - destruct (tile_stmt_writes_tid old_tid s); [discriminate|].
        destruct (rewrite_reads_until_overwrite old_tid new_ref rest) as [[r' o']|] eqn:Hr'; [|discriminate].
        injection Hf as <- <-. cbn [forallb].
        rewrite replace_tid_reads_in_stmt_exact, Hs.
        exact (IH r' o' Hr eq_refl). }
    destruct s; try exact (Hflat H).
    + destruct (Nat.eqb tid old_tid); [discriminate|].
      destruct (rewrite_reads_until_overwrite old_tid new_ref rest) as [[r' o']|] eqn:Hr'; [|discriminate].
      injection H as <- <-. cbn [forallb]. exact (IH r' o' Hr eq_refl).
    + destruct (Nat.eqb tid old_tid).
      * injection H as <- <-. cbn [forallb]. exact Hr.
      * destruct (rewrite_reads_until_overwrite old_tid new_ref rest) as [[r' o']|] eqn:Hr'; [|discriminate].
        injection H as <- <-. cbn [forallb]. exact (IH r' o' Hr eq_refl).
    + destruct (_ || _ || _); [discriminate|].
      destruct (rewrite_reads_until_overwrite old_tid new_ref rest) as [[r' o']|] eqn:Hr'; [|discriminate].
      injection H as <- <-. cbn [forallb].
      rewrite (IH r' o' Hr eq_refl), Bool.andb_true_r.
      exact (maybe_replace_tid_exact old_tid new_ref (TsFor iv lo hi step kind body) Hs).
    + destruct (_ || _ || _); [discriminate|].
      destruct (rewrite_reads_until_overwrite old_tid new_ref rest) as [[r' o']|] eqn:Hr'; [|discriminate].
      injection H as <- <-. cbn [forallb].
      rewrite (IH r' o' Hr eq_refl), Bool.andb_true_r.
      exact (maybe_replace_tid_exact old_tid new_ref (TsIf cond then_b else_b) Hs).
Qed.

Fixpoint list_nat_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => Nat.eqb x y && list_nat_eqb xr yr
  | _, _ => false
  end.

(** Check whether [tid] is dead before its next full overwrite/free (or end of block) in [stmts].
    Returns [(is_dead, is_overwritten_or_freed)]. Conservative on partial writes and control flow. *)
Fixpoint tid_dead_before_write (tid : nat) (stmts : list tile_stmt) : bool * bool :=
  match stmts with
  | [] => (true, false)
  | s :: rest =>
      match s with
      | TsFor _ _ _ _ _ _ | TsIf _ _ _ =>
          if tile_stmt_reads_tid tid s || tile_stmt_writes_tid tid s ||
             tile_stmt_allocs_tid tid s || tile_stmt_frees_tid tid s then (false, false)
          else tid_dead_before_write tid rest
      | _ =>
          if tile_stmt_reads_tid tid s then (false, false)
          else if stmt_is_full_write_tid tid s || stmt_is_free_tid tid s then (true, true)
          else if tile_stmt_writes_tid tid s then (false, false)
          else tid_dead_before_write tid rest
      end
  end.

Definition licm_ref_invar_whole_tid (body_vars : list string) (full_body : list tile_stmt)
    (r : tile_ref) : option nat :=
  match tr_id r, tr_slices r with
  | TbrTile rt _, [] =>
      if negb (tile_ref_has_any_var body_vars r) &&
         negb (tile_stmts_writes_tid rt full_body) &&
         negb (tile_stmts_allocs_tid rt full_body) &&
         negb (tile_stmts_frees_tid rt full_body) then Some rt
      else None
  | _, _ => None
  end.

Fixpoint licm_pure_binary_try_one (caps : tile_target_caps) (is_bounded : bool)
    (aenv : tile_alloc_env) (live_after : list nat) (body_vars : list string)
    (full_body : list tile_stmt) (next_tid : nat) (prefix rest : list tile_stmt) {struct rest}
    : option (list tile_stmt * list tile_stmt * list tile_stmt * nat) :=
  match rest with
  | [] => None
  | (TsElemBinary dst lhs rhs bop dims as st) :: tail =>
      let try_exact_licm :=
        match tr_id dst, tr_slices dst, tr_id lhs, tr_id rhs with
        | TbrTile tid tname, [], TbrTile lt _, TbrTile rt _ =>
            let ops_invar :=
              negb (Nat.eqb lt tid) && negb (Nat.eqb rt tid) &&
              negb (tile_ref_has_any_var body_vars lhs) &&
              negb (tile_ref_has_any_var body_vars rhs) &&
              negb (tile_stmts_writes_tid lt full_body) &&
              negb (tile_stmts_allocs_tid lt full_body) &&
              negb (tile_stmts_frees_tid lt full_body) &&
              negb (tile_stmts_writes_tid rt full_body) &&
              negb (tile_stmts_allocs_tid rt full_body) &&
              negb (tile_stmts_frees_tid rt full_body) in
            if ops_invar then
              (* Case 1: Fresh loop-local single-write tile allocated & freed in [full_body]. *)
              if Nat.eqb (count_writes_tid_stmts tid full_body) 1%nat &&
                 existsb (stmt_is_alloc_tid tid) full_body &&
                 existsb (stmt_is_free_tid tid) full_body &&
                 negb (tile_stmts_reads_tid tid prefix) then
                match find_flat_alloc_tid tid full_body with
                | Some (TsAllocTile tid' tn p fdims dt _) =>
                    if (tile_alloc_budget_bytes caps p fdims dt <=? 8192)%Z then
                      let pre := [TsAllocTile tid' tn p fdims dt false;
                                  TsElemBinary dst lhs rhs bop dims] in
                      let body' :=
                        filter (fun s => negb (stmt_is_alloc_tid tid s || stmt_is_free_tid tid s))
                          (prefix ++ tail) in
                      Some (pre, body', [TsFreeTile tid], next_tid)
                    else None
                | _ => None
                end
              (* Case 2: Reused scratch tile (e.g. [tmp_0 = delta * u] in scan loops). *)
              else if tile_stmts_reads_tid tid tail then
                match lookup_alloc_env aenv tid with
                | Some (tn, p, fdims, dt, _) =>
                    if (tile_alloc_budget_bytes caps p fdims dt <=? 8192)%Z then
                      let fresh_tid := next_tid in
                      let fresh_nm := (tn ++ "_licm_" ++ nat_to_str fresh_tid)%string in
                      let fresh_ref := tile_var_ref fresh_tid fresh_nm in
                      match rewrite_reads_until_overwrite tid fresh_ref tail with
                      | Some (tail', ov) =>
                          if ov || (negb (tile_stmts_reads_tid tid prefix) &&
                                    negb (nat_in_list tid live_after)) then
                            let pre := [TsAllocTile fresh_tid fresh_nm p fdims dt false;
                                        TsElemBinary fresh_ref lhs rhs bop dims] in
                            let body' := drop_dead_local_allocs_live live_after (prefix ++ tail') in
                            Some (pre, body', [TsFreeTile fresh_tid], S next_tid)
                          else None
                      | None => None
                      end
                    else None
                | None => None
                end
              else None
            else None
        | _, _, _, _ => None
        end in
      (* Case 3 (Bounded policy only): Associative pure-multiply LICM
         [(inv1 * v1) * inv2] -> [fresh := inv1 * inv2] hoisted before loop,
         replaced by [d2 := fresh * v1] (e.g., Mamba [(delta * B) * u]). *)
      let try_assoc_mul :=
        if is_bounded then
          match bop, tr_id dst, tr_slices dst with
          | TileBinMul, TbrTile d1_tid _, [] =>
              let '(al2, tail1) := peel_opt_alloc tail in
              match tail1 with
              | TsElemBinary d2 y1 y2 TileBinMul dims2 :: tail2 =>
                  match tr_id d2, tr_slices d2 with
                  | TbrTile _ _, [] =>
                      let inv1_v1 :=
                        match licm_ref_invar_whole_tid body_vars full_body lhs,
                              licm_ref_invar_whole_tid body_vars full_body rhs with
                        | Some t1, None => Some (lhs, t1, rhs)
                        | None, Some t2 => Some (rhs, t2, lhs)
                        | _, _ => None
                        end in
                      let inv2_opt :=
                        if tile_ref_eqb y1 dst then
                          match licm_ref_invar_whole_tid body_vars full_body y2 with
                          | Some t2 => Some (y2, t2)
                          | None => None
                          end
                        else if tile_ref_eqb y2 dst then
                          match licm_ref_invar_whole_tid body_vars full_body y1 with
                          | Some t1 => Some (y1, t1)
                          | None => None
                          end
                        else None in
                      match inv1_v1, inv2_opt with
                      | Some (inv1, inv1_tid, v1), Some (inv2, inv2_tid) =>
                          let d1_dead_ok :=
                            tile_ref_eqb d2 dst ||
                            (negb (tile_stmts_reads_tid d1_tid al2) &&
                             let '(dead, ov) := tid_dead_before_write d1_tid tail2 in
                             dead && (ov || (negb (tile_ref_uses_tid d1_tid v1) &&
                                             negb (tile_stmts_reads_tid d1_tid prefix) &&
                                             negb (nat_in_list d1_tid live_after)))) in
                          let v1_not_in_al2 :=
                            match tr_id v1 with
                            | TbrTile vt _ => negb (tile_stmts_uses_tid vt al2)
                            | _ => true
                            end in
                          if negb (Nat.eqb inv1_tid d1_tid) && negb (Nat.eqb inv2_tid d1_tid) &&
                             d1_dead_ok && v1_not_in_al2 then
                            match lookup_alloc_env aenv inv1_tid,
                                  lookup_alloc_env aenv inv2_tid,
                                  lookup_alloc_env aenv d1_tid with
                            | Some (tn1, p1, fdims1, dt1, _),
                              Some (_, p2, fdims2, dt2, _),
                              Some (_, pd1, fdimsd1, dt_d1, _) =>
                                if Nat.eqb p1 p2 && list_nat_eqb fdims1 fdims2 &&
                                   Nat.eqb p1 pd1 && list_nat_eqb fdims1 fdimsd1 &&
                                   tile_dtype_eqb dt1 dt2 && tile_dtype_eqb dt1 dt_d1 &&
                                   (tile_alloc_budget_bytes caps p1 fdims1 dt_d1 <=? 8192)%Z then
                                  let fresh_tid := next_tid in
                                  let fresh_nm := (tn1 ++ "_mul_licm_" ++ nat_to_str fresh_tid)%string in
                                  let fresh_ref := tile_var_ref fresh_tid fresh_nm in
                                  let pre :=
                                    [TsAllocTile fresh_tid fresh_nm p1 fdims1 dt_d1 false;
                                     TsElemBinary fresh_ref inv1 inv2 TileBinMul dims] in
                                  let body' :=
                                    drop_dead_local_allocs_live live_after
                                      (prefix ++ al2 ++
                                       [TsElemBinary d2 fresh_ref v1 TileBinMul dims2] ++ tail2) in
                                  Some (pre, body', [TsFreeTile fresh_tid], S next_tid)
                                else None
                            | _, _, _ => None
                            end
                          else None
                      | _, _ => None
                      end
                  | _, _ => None
                  end
              | _ => None
              end
          | _, _, _ => None
          end
        else None in
      let try_here :=
        match try_exact_licm with
        | Some res => Some res
        | None => try_assoc_mul
        end in
      match try_here with
      | Some res => Some res
      | None =>
          licm_pure_binary_try_one caps is_bounded aenv live_after body_vars full_body next_tid
            (prefix ++ [st]) tail
      end
  | st :: tail =>
      licm_pure_binary_try_one caps is_bounded aenv live_after body_vars full_body next_tid
        (prefix ++ [st]) tail
  end.

Fixpoint licm_pure_binary_iter (iters : nat) (caps : tile_target_caps) (is_bounded : bool)
    (aenv : tile_alloc_env) (live_after : list nat) (iv : string)
    (body : list tile_stmt) (next_tid : nat)
    : list tile_stmt * list tile_stmt * list tile_stmt * nat :=
  match iters with
  | 0%nat => ([], body, [], next_tid)
  | S iters' =>
      let body_vars := iv :: collect_let_vars_flat body in
      match licm_pure_binary_try_one caps is_bounded aenv live_after body_vars body next_tid [] body with
      | None => ([], body, [], next_tid)
      | Some (pre1, body1, post1, nt1) =>
          let '(pre2, body2, post2, nt2) :=
            licm_pure_binary_iter iters' caps is_bounded aenv live_after iv body1 nt1 in
          (pre1 ++ pre2, body2, post2 ++ post1, nt2)
      end
  end.

Fixpoint licm_pure_binary_stmts_fuel (fuel : nat) (caps : tile_target_caps) (is_bounded : bool)
    (aenv : tile_alloc_env) (live_after : list nat) (next_tid : nat) (stmts : list tile_stmt)
    {struct fuel} : list tile_stmt * nat :=
  match fuel with
  | 0%nat => (stmts, next_tid)
  | S fuel' =>
      let fix go (nt : nat) (xs : list tile_stmt) {struct xs} : list tile_stmt * nat :=
        match xs with
        | [] => ([], nt)
        | TsFor iv lo hi step kind body :: rest =>
            let loop_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
            let body_allocs := block_alloc_tids body in
            let carried_reads :=
              filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
            let child_live := dedup_nat (loop_live ++ carried_reads) in
            let '(body1, nt1) :=
              licm_pure_binary_stmts_fuel fuel' caps is_bounded aenv child_live nt body in
            let '(em, nt2) :=
              if loop_not_zero_trip lo hi step then
                let '(pre, body2, post, nt2) :=
                  licm_pure_binary_iter 4%nat caps is_bounded aenv loop_live iv body1 nt1 in
                (pre ++ [TsFor iv lo hi step kind body2] ++ post, nt2)
              else
                ([TsFor iv lo hi step kind body1], nt1) in
            let '(rest', nt3) := go nt2 rest in
            (em ++ rest', nt3)
        | TsIf c tb eb :: rest =>
            let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
            let '(tb1, nt1) :=
              licm_pure_binary_stmts_fuel fuel' caps is_bounded aenv child_live nt tb in
            let '(eb1, nt2) :=
              licm_pure_binary_stmts_fuel fuel' caps is_bounded aenv child_live nt1 eb in
            let '(rest', nt3) := go nt2 rest in
            (TsIf c tb1 eb1 :: rest', nt3)
        | st :: rest =>
            let '(rest', nt') := go nt rest in
            (st :: rest', nt')
        end in
      go next_tid stmts
  end.

Definition licm_pure_binary_body (caps : tile_target_caps) (is_bounded : bool)
    (body : list tile_stmt) : list tile_stmt :=
  if ttc_allow_scoped_allocs caps then
    let aenv := collect_alloc_env_stmts body in
    let next_tid := S (tile_stmts_max_tid body) in
    fst (licm_pure_binary_stmts_fuel (S (tile_stmts_depth body)) caps is_bounded aenv [] next_tid body)
  else body.

Definition pass_licm_pure_binary (caps : tile_target_caps) (tp : tile_program)
    : tile_program :=
  tp_with_body tp (licm_pure_binary_body caps false (tp_body tp)).

Definition pass_licm_pure_binary_pol (caps : tile_target_caps) (pol : tile_numerical_policy)
    (tp : tile_program) : tile_program :=
  let is_bounded :=
    match pol with
    | TilePolicyBounded => true
    | TilePolicyExact => false
    end in
  tp_with_body tp (licm_pure_binary_body caps is_bounded (tp_body tp)).

Definition pass_peephole_fuse (caps : tile_target_caps) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (tp : tile_program) : tile_program :=
  let is_bounded :=
    match pol with
    | TilePolicyBounded => true
    | TilePolicyExact => false
    end in
  let next_tid := S (tile_stmts_max_tid (tp_body tp)) in
  let '(body', _) :=
    peephole_fuse_stmts_fuel (S (tile_stmts_depth (tp_body tp)))
      caps is_bounded sched false next_tid (tp_body tp) in
  tp_with_body tp (if is_bounded then licm_pure_binary_body caps true body' else body').

Theorem pass_peephole_fuse_preserves_policy : forall caps pol sched tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_peephole_fuse caps pol sched tp) = true.
Proof.
  intros caps [] sched tp H; unfold pass_peephole_fuse; cbn zeta.
  - pose proof (peephole_fuse_stmts_fuel_exact
                  (S (tile_stmts_depth (tp_body tp))) caps sched false
                  (S (tile_stmts_max_tid (tp_body tp))) (tp_body tp) H) as Hex.
    destruct (peephole_fuse_stmts_fuel _ _ _ _ _ _ _) as [body' n].
    exact Hex.
  - destruct (peephole_fuse_stmts_fuel _ _ _ _ _ _ _) as [body' n].
    reflexivity.
Qed.

Local Lemma licm_pure_binary_try_one_exact :
  forall caps aenv live_after body_vars full_body next_tid prefix rest pre body' post nt',
    forallb tile_stmt_exact_okb prefix = true ->
    forallb tile_stmt_exact_okb rest = true ->
    licm_pure_binary_try_one caps false aenv live_after body_vars full_body next_tid prefix rest =
      Some (pre, body', post, nt') ->
    forallb tile_stmt_exact_okb pre = true /\
    forallb tile_stmt_exact_okb body' = true /\
    forallb tile_stmt_exact_okb post = true.
Proof.
  intros caps aenv live_after body_vars full_body next_tid prefix rest.
  revert prefix.
  induction rest as [|st tail IH];
    intros prefix pre body' post nt' Hpre Hrest H;
    cbn [licm_pure_binary_try_one] in H; [discriminate|].
  cbn in Hrest. apply Bool.andb_true_iff in Hrest as [Hst Htail].
  assert (Hpref_st : forallb tile_stmt_exact_okb (prefix ++ [st]) = true)
    by (apply forallb_app_true; [exact Hpre | cbn; rewrite Hst; reflexivity]).
  destruct st; try exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H).
  cbn zeta in H.
  destruct (tr_id dst) as [|tid tname| |], (tr_slices dst),
           (tr_id lhs) as [|lt _| |], (tr_id rhs) as [|rt _| |];
    try exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H).
  destruct (_ && _ && _ && _ && _ && _ && _ && _ && _ && _);
    [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
  destruct (_ && _ && _ && _).
  - destruct (find_flat_alloc_tid tid full_body) as [ast|];
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    destruct ast; try exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H).
    destruct (_ <=? 8192)%Z;
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    injection H as <- <- <- <-.
    cbn [tile_stmt_exact_okb] in Hst.
    repeat split; try (cbn; rewrite ?Hst; reflexivity).
    apply forallb_filter_true. apply forallb_app_true; assumption.
  - destruct (tile_stmts_reads_tid tid tail);
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    destruct (lookup_alloc_env aenv tid) as [[[[[tn p] fdims] dt] z]|];
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    destruct (_ <=? 8192)%Z;
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    destruct (rewrite_reads_until_overwrite tid _ tail) as [[tail' ov]|] eqn:Hrw;
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    destruct (ov || (negb (tile_stmts_reads_tid tid prefix) && negb (nat_in_list tid live_after)));
      [|exact (IH (prefix ++ [_]) pre body' post nt' Hpref_st Htail H)].
    injection H as <- <- <- <-.
    cbn [tile_stmt_exact_okb] in Hst.
    repeat split; try (cbn; rewrite ?Hst; reflexivity).
    apply drop_dead_local_allocs_live_exact.
    apply forallb_app_true; [exact Hpre|].
    eapply rewrite_reads_until_overwrite_exact; [exact Htail | exact Hrw].
Qed.

Local Lemma licm_pure_binary_iter_exact : forall iters caps aenv live_after iv body nt,
  forallb tile_stmt_exact_okb body = true ->
  let '(pre, body', post, _) := licm_pure_binary_iter iters caps false aenv live_after iv body nt in
  forallb tile_stmt_exact_okb pre = true /\
  forallb tile_stmt_exact_okb body' = true /\
  forallb tile_stmt_exact_okb post = true.
Proof.
  induction iters as [|iters' IH]; intros caps aenv live_after iv body nt Hok; cbn;
    [repeat split; exact Hok || reflexivity|].
  destruct (licm_pure_binary_try_one caps false aenv live_after (iv :: collect_let_vars_flat body) body nt [] body)
    as [[[[pre1 body1] post1] nt1]|] eqn:Hone.
  - apply licm_pure_binary_try_one_exact in Hone; [|reflexivity | exact Hok].
    destruct Hone as [Hp1 [Hb1 Hpt1]].
    specialize (IH caps aenv live_after iv body1 nt1 Hb1).
    destruct (licm_pure_binary_iter iters' caps false aenv live_after iv body1 nt1) as [[[pre2 body2] post2] nt2].
    destruct IH as [Hp2 [Hb2 Hpt2]].
    repeat split; try apply forallb_app_true; assumption.
  - repeat split; exact Hok || reflexivity.
Qed.

Local Lemma licm_pure_binary_stmts_fuel_exact : forall fuel caps aenv live_after nt stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (fst (licm_pure_binary_stmts_fuel fuel caps false aenv live_after nt stmts)) = true.
Proof.
  induction fuel as [|fuel' IH]; intros caps aenv live_after nt stmts Hok;
    cbn [licm_pure_binary_stmts_fuel]; [exact Hok|].
  set (go :=
    fix go (nt0 : nat) (xs : list tile_stmt) {struct xs} : list tile_stmt * nat :=
      match xs with
      | [] => ([], nt0)
      | TsFor iv lo hi step kind body :: rest =>
          let loop_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
          let body_allocs := block_alloc_tids body in
          let carried_reads :=
            filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
          let child_live := dedup_nat (loop_live ++ carried_reads) in
          let '(body1, nt1) :=
            licm_pure_binary_stmts_fuel fuel' caps false aenv child_live nt0 body in
          let '(em, nt2) :=
            if loop_not_zero_trip lo hi step then
              let '(pre, body2, post, nt2) :=
                licm_pure_binary_iter 4%nat caps false aenv loop_live iv body1 nt1 in
              (pre ++ [TsFor iv lo hi step kind body2] ++ post, nt2)
            else
              ([TsFor iv lo hi step kind body1], nt1) in
          let '(rest', nt3) := go nt2 rest in
          (em ++ rest', nt3)
      | TsIf c tb eb :: rest =>
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
          let '(tb1, nt1) :=
            licm_pure_binary_stmts_fuel fuel' caps false aenv child_live nt0 tb in
          let '(eb1, nt2) :=
            licm_pure_binary_stmts_fuel fuel' caps false aenv child_live nt1 eb in
          let '(rest', nt3) := go nt2 rest in
          (TsIf c tb1 eb1 :: rest', nt3)
      | st :: rest =>
          let '(rest', nt') := go nt0 rest in
          (st :: rest', nt')
      end).
  assert (Hgo : forall xs nt0,
            forallb tile_stmt_exact_okb xs = true ->
            forallb tile_stmt_exact_okb (fst (go nt0 xs)) = true).
  { induction xs as [|st rest IHr]; intros nt0 Hxs; cbn [go fst forallb] in *; [reflexivity|].
    apply Bool.andb_true_iff in Hxs as [Hst Hrest].
    destruct st; cbn [go tile_stmt_exact_okb] in *;
      try discriminate;
      try (specialize (IHr nt0 Hrest);
           destruct (go nt0 rest) as [r' nt']; cbn in *; rewrite ?Hst, IHr; reflexivity).
    - cbn zeta.
      set (ll := dedup_nat (live_after ++ tile_stmts_read_tids rest)) in *.
      set (cl := dedup_nat (ll ++ filter (fun t => negb (nat_in_list t (block_alloc_tids body))) (tile_stmts_read_tids body))) in *.
      pose proof (IH caps aenv cl nt0 body Hst) as Hb1.
      destruct (licm_pure_binary_stmts_fuel fuel' caps false aenv cl nt0 body) as [body1 nt1].
      cbn [fst] in Hb1. cbv beta iota.
      destruct (loop_not_zero_trip lo hi step).
      + pose proof (licm_pure_binary_iter_exact 4%nat caps aenv ll iv body1 nt1 Hb1) as Hli.
        destruct (licm_pure_binary_iter 4%nat caps false aenv ll iv body1 nt1) as [[[pre body2] post] nt2].
        destruct Hli as [Hpre [Hb2 Hpost]]. cbv beta iota.
        specialize (IHr nt2 Hrest).
        destruct (go nt2 rest) as [r' nt3].
        cbv beta iota. cbn [fst] in *. rewrite !forallb_app. cbn [forallb tile_stmt_exact_okb].
        rewrite Hpre, Hb2, Hpost, IHr. reflexivity.
      + cbv beta iota. specialize (IHr nt1 Hrest).
        destruct (go nt1 rest) as [r' nt3].
        cbv beta iota. cbn [fst] in *. cbn [app forallb tile_stmt_exact_okb]. rewrite Hb1, IHr. reflexivity.
    - apply Bool.andb_true_iff in Hst as [Ht He]. cbn zeta.
      set (cl := dedup_nat (live_after ++ tile_stmts_read_tids rest)) in *.
      pose proof (IH caps aenv cl nt0 then_b Ht) as IHt.
      destruct (licm_pure_binary_stmts_fuel fuel' caps false aenv cl nt0 then_b) as [tb1 nt1].
      cbv beta iota.
      pose proof (IH caps aenv cl nt1 else_b He) as IHe.
      destruct (licm_pure_binary_stmts_fuel fuel' caps false aenv cl nt1 else_b) as [eb1 nt2].
      cbv beta iota. specialize (IHr nt2 Hrest).
      destruct (go nt2 rest) as [r' nt3].
      cbv beta iota. cbn [fst forallb tile_stmt_exact_okb] in *. rewrite IHt, IHe, IHr. reflexivity. }
  exact (Hgo stmts nt Hok).
Qed.

Local Lemma licm_pure_binary_body_exact : forall caps body,
  forallb tile_stmt_exact_okb body = true ->
  forallb tile_stmt_exact_okb (licm_pure_binary_body caps false body) = true.
Proof.
  intros caps body H. unfold licm_pure_binary_body.
  destruct (ttc_allow_scoped_allocs caps);
    [apply licm_pure_binary_stmts_fuel_exact |]; exact H.
Qed.

Theorem pass_licm_pure_binary_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_licm_pure_binary caps tp) = true.
Proof.
  intros caps [] tp H; unfold pass_licm_pure_binary;
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body]; [|reflexivity].
  apply licm_pure_binary_body_exact. exact H.
Qed.

Theorem pass_licm_pure_binary_pol_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_licm_pure_binary_pol caps pol tp) = true.
Proof.
  intros caps [] tp H; unfold pass_licm_pure_binary_pol;
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body]; [|reflexivity].
  apply licm_pure_binary_body_exact. exact H.
Qed.

(** ** 10c. Scoped Transpose PSUM Allocation Pass ([pass_scope_transpose_accums]) *)

Fixpoint collect_alloc_accums_stmt (st : tile_stmt) {struct st}
    : list (Z * string * nat * nat) :=
  let fix go (xs : list tile_stmt) {struct xs} : list (Z * string * nat * nat) :=
    match xs with
    | [] => []
    | s :: r => collect_alloc_accums_stmt s ++ go r
    end in
  match st with
  | TsAllocAccum b nm p f => [(b, nm, p, f)]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_alloc_accums_stmts (stmts : list tile_stmt)
    : list (Z * string * nat * nat) :=
  flat_map collect_alloc_accums_stmt stmts.

Fixpoint collect_non_transpose_accum_names_stmt (st : tile_stmt) {struct st} : list string :=
  let fix go (xs : list tile_stmt) {struct xs} : list string :=
    match xs with
    | [] => []
    | s :: r => collect_non_transpose_accum_names_stmt s ++ go r
    end in
  match st with
  | TsContraction _ acc _ _ _ _ _ _ _ _ =>
      match tr_id acc with
      | TbrAccum _ nm => [nm]
      | _ => []
      end
  | TsAccumDrain _ _ nm _ _ _ _ => [nm]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_non_transpose_accum_names_stmts (stmts : list tile_stmt) : list string :=
  flat_map collect_non_transpose_accum_names_stmt stmts.

Fixpoint collect_transpose_accum_names_stmt (st : tile_stmt) {struct st} : list string :=
  let fix go (xs : list tile_stmt) {struct xs} : list string :=
    match xs with
    | [] => []
    | s :: r => collect_transpose_accum_names_stmt s ++ go r
    end in
  match st with
  | TsTranspose _ tn _ _ _ _ _ _ => [tn]
  | TsFor _ _ _ _ _ body => go body
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition collect_transpose_accum_names_stmts (stmts : list tile_stmt) : list string :=
  flat_map collect_transpose_accum_names_stmt stmts.

Fixpoint lookup_scoped_accum_dims (scoped : list (string * (nat * nat))) (nm : string)
    : option (nat * nat) :=
  match scoped with
  | [] => None
  | (k, dims) :: rest =>
      if String.eqb k nm then Some dims else lookup_scoped_accum_dims rest nm
  end.

Fixpoint scope_transpose_accums_stmt (scoped : list (string * (nat * nat)))
    (idx : nat) (st : tile_stmt) {struct st} : list tile_stmt * nat :=
  let fix go (i : nat) (xs : list tile_stmt) {struct xs} : list tile_stmt * nat :=
    match xs with
    | [] => ([], i)
    | s :: r =>
        let '(ys, i1) := scope_transpose_accums_stmt scoped i s in
        let '(zs, i2) := go i1 r in
        (ys ++ zs, i2)
    end in
  match st with
  | TsAllocAccum _ nm _ _ =>
      match lookup_scoped_accum_dims scoped nm with
      | Some _ => ([], idx)
      | None => ([st], idx)
      end
  | TsTranspose tb tn dst src r c dt be =>
      match lookup_scoped_accum_dims scoped tn with
      | Some (p, f) =>
          let fresh_tn := (tn ++ "_" ++ nat_to_str idx)%string in
          ([TsAllocAccum tb fresh_tn p f;
            TsTranspose tb fresh_tn dst src r c dt be], S idx)
      | None => ([st], idx)
      end
  | TsFor iv lo hi step kind body =>
      let '(body', idx') := go idx body in
      ([TsFor iv lo hi step kind body'], idx')
  | TsIf c tb eb =>
      let '(tb', idx1) := go idx tb in
      let '(eb', idx2) := go idx1 eb in
      ([TsIf c tb' eb'], idx2)
  | _ => ([st], idx)
  end.

Fixpoint scope_transpose_accums_stmts (scoped : list (string * (nat * nat)))
    (idx : nat) (stmts : list tile_stmt) : list tile_stmt * nat :=
  match stmts with
  | [] => ([], idx)
  | s :: rest =>
      let '(ys, idx1) := scope_transpose_accums_stmt scoped idx s in
      let '(zs, idx2) := scope_transpose_accums_stmts scoped idx1 rest in
      (ys ++ zs, idx2)
  end.

Definition scope_transpose_accums_body (caps : tile_target_caps) (body : list tile_stmt)
    : list tile_stmt :=
  if ttc_allow_scoped_allocs caps then
    let accs := collect_alloc_accums_stmts body in
    let non_tr := collect_non_transpose_accum_names_stmts body in
    let tr_nms := collect_transpose_accum_names_stmts body in
    let scoped :=
      fold_left (fun acc entry =>
        let '(_, nm, p, f) := entry in
        if str_in_list nm tr_nms && negb (str_in_list nm non_tr) &&
           negb (existsb (fun x => String.eqb (fst x) nm) acc) then
          (nm, (p, f)) :: acc
        else acc) accs [] in
    match scoped with
    | [] => body
    | _ => fst (scope_transpose_accums_stmts scoped 0%nat body)
    end
  else body.

Definition pass_scope_transpose_accums (caps : tile_target_caps) (tp : tile_program)
    : tile_program :=
  tp_with_body tp (scope_transpose_accums_body caps (tp_body tp)).

Local Fixpoint scope_transpose_accums_stmt_exact (scoped : list (string * (nat * nat)))
    (st : tile_stmt) {struct st} :
  forall idx,
    tile_stmt_exact_okb st = true ->
    forallb tile_stmt_exact_okb (fst (scope_transpose_accums_stmt scoped idx st)) = true.
Proof.
  destruct st; intros idx Hok; cbn in *; try reflexivity; try (rewrite Hok; reflexivity).
  - destruct (lookup_scoped_accum_dims scoped name); reflexivity.
  - set (go :=
      fix go (i : nat) (xs : list tile_stmt) {struct xs} : list tile_stmt * nat :=
        match xs with
        | [] => ([], i)
        | s :: r =>
            let '(ys, i1) := scope_transpose_accums_stmt scoped i s in
            let '(zs, i2) := go i1 r in
            (ys ++ zs, i2)
        end) in *.
    assert (Hgo : forall xs i,
              forallb tile_stmt_exact_okb xs = true ->
              forallb tile_stmt_exact_okb (fst (go i xs)) = true).
    { induction xs as [|hd tl IH]; intros i Hxs; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Hxs as [Hhd Htl].
      pose proof (scope_transpose_accums_stmt_exact scoped hd i Hhd) as Hys.
      destruct (scope_transpose_accums_stmt scoped i hd) as [ys i1].
      specialize (IH i1 Htl).
      destruct (go i1 tl) as [zs i2].
      cbn in *. apply forallb_app_true; assumption. }
    specialize (Hgo body idx Hok).
    destruct (go idx body) as [b' idx'].
    cbn in *. rewrite Hgo. reflexivity.
  - apply Bool.andb_true_iff in Hok as [Ht He].
    set (go :=
      fix go (i : nat) (xs : list tile_stmt) {struct xs} : list tile_stmt * nat :=
        match xs with
        | [] => ([], i)
        | s :: r =>
            let '(ys, i1) := scope_transpose_accums_stmt scoped i s in
            let '(zs, i2) := go i1 r in
            (ys ++ zs, i2)
        end) in *.
    assert (Hgo : forall xs i,
              forallb tile_stmt_exact_okb xs = true ->
              forallb tile_stmt_exact_okb (fst (go i xs)) = true).
    { induction xs as [|hd tl IH]; intros i Hxs; cbn in *; [reflexivity|].
      apply Bool.andb_true_iff in Hxs as [Hhd Htl].
      pose proof (scope_transpose_accums_stmt_exact scoped hd i Hhd) as Hys.
      destruct (scope_transpose_accums_stmt scoped i hd) as [ys i1].
      specialize (IH i1 Htl).
      destruct (go i1 tl) as [zs i2].
      cbn in *. apply forallb_app_true; assumption. }
    pose proof (Hgo then_b idx Ht) as Htb.
    destruct (go idx then_b) as [tb' idx1].
    pose proof (Hgo else_b idx1 He) as Heb.
    destruct (go idx1 else_b) as [eb' idx2].
    cbn in *. rewrite Htb, Heb. reflexivity.
  - destruct (lookup_scoped_accum_dims scoped tmp_name) as [[p f]|];
      cbn; rewrite Hok; reflexivity.
Qed.

Local Lemma scope_transpose_accums_stmts_exact : forall scoped idx stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (fst (scope_transpose_accums_stmts scoped idx stmts)) = true.
Proof.
  intros scoped idx stmts. revert idx.
  induction stmts as [|s rest IH]; intros idx Hok; cbn; [reflexivity|].
  cbn in Hok. apply Bool.andb_true_iff in Hok as [Hs Hr].
  pose proof (scope_transpose_accums_stmt_exact scoped s idx Hs) as Hys.
  destruct (scope_transpose_accums_stmt scoped idx s) as [ys idx1].
  specialize (IH idx1 Hr).
  destruct (scope_transpose_accums_stmts scoped idx1 rest) as [zs idx2].
  cbn in *. apply forallb_app_true; assumption.
Qed.

Local Lemma scope_transpose_accums_body_exact : forall caps body,
  forallb tile_stmt_exact_okb body = true ->
  forallb tile_stmt_exact_okb (scope_transpose_accums_body caps body) = true.
Proof.
  intros caps body H. unfold scope_transpose_accums_body.
  destruct (ttc_allow_scoped_allocs caps); [|exact H].
  destruct (fold_left _ _ []); [exact H|].
  apply scope_transpose_accums_stmts_exact. exact H.
Qed.

Theorem pass_scope_transpose_accums_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_scope_transpose_accums caps tp) = true.
Proof.
  intros caps [] tp H; unfold pass_scope_transpose_accums;
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body]; [|reflexivity].
  apply scope_transpose_accums_body_exact. exact H.
Qed.

(** ** 10. Pass 9: Pure-Binary LICM + First-Iteration Reduction Peeling +
           Scoped Transpose PSUM Alloc ([pass_peel_first_iter]) *)

Fixpoint peel_first_iter_stmts_fuel (fuel : nat) (caps : tile_target_caps)
    (next_tid : nat) (stmts : list tile_stmt) {struct fuel} : list tile_stmt * nat :=
  match fuel with
  | 0%nat => (stmts, next_tid)
  | S fuel' =>
      flat_map_state1
        (fun nt st =>
          match st with
          | TsFor iv lo hi step TlkReduce body =>
              let '(body1, nt_in) := peel_first_iter_stmts_fuel fuel' caps nt body in
              match tix_eval_const lo, tix_eval_const hi, tix_eval_const step with
              | Some l, Some h, Some s =>
                  if (0 <? s)%Z then
                    let trip := ((h - l + s - 1) / s)%Z in
                    if (2 <=? trip)%Z && stmts_has_acc_mode_iv iv body1 then
                      let alloc_tids := collect_alloc_tids_stmts body1 in
                      let '(ren, nt_p0) := build_fresh_tid_ren "_p0" nt_in alloc_tids in
                      let body_ov :=
                        if Z.eqb l 0%Z then body1
                        else replace_acc_mode_iv iv TamOverwrite body1 in
                      let iter0 :=
                        rename_tid_map_stmts ren (subst_tix_stmts iv (TixConst l) body_ov) in
                      let body_acc := replace_acc_mode_iv iv TamAccum body1 in
                      let rest_loop :=
                        if ttc_uses_static_tail_peel caps then
                          TsFor iv (TixConst (l + s)%Z) (TixConst h) (TixConst s)
                            TlkReduce body_acc
                        else
                          let iv_rest := (iv ++ "_rest")%string in
                          let iv_expr :=
                            TixAdd (TixConst (l + s)%Z)
                              (if Z.eqb s 1%Z then TixVar iv_rest
                               else TixMul (TixVar iv_rest) (TixConst s)) in
                          TsFor iv_rest (TixConst 0%Z) (TixConst (trip - 1)%Z) (TixConst 1%Z)
                            TlkReduce (TsLet iv iv_expr :: body_acc) in
                      (iter0 ++ [rest_loop], nt_p0)
                    else ([TsFor iv lo hi step TlkReduce body1], nt_in)
                  else ([TsFor iv lo hi step TlkReduce body1], nt_in)
              | _, _, _ => ([TsFor iv lo hi step TlkReduce body1], nt_in)
              end
          | TsFor iv lo hi step kind body =>
              let '(body1, nt_in) := peel_first_iter_stmts_fuel fuel' caps nt body in
              ([TsFor iv lo hi step kind body1], nt_in)
          | TsIf c tb eb =>
              let '(tb1, nt1) := peel_first_iter_stmts_fuel fuel' caps nt tb in
              let '(eb1, nt2) := peel_first_iter_stmts_fuel fuel' caps nt1 eb in
              ([TsIf c tb1 eb1], nt2)
          | _ => ([st], nt)
          end) next_tid stmts
  end.

Definition pass_peel_first_iter (caps : tile_target_caps) (tp : tile_program)
    : tile_program :=
  let body0 := licm_pure_binary_body caps false (tp_body tp) in
  let next_tid := S (tile_stmts_max_tid body0) in
  let '(body', _) :=
    peel_first_iter_stmts_fuel (S (tile_stmts_depth body0))
      caps next_tid body0 in
  tp_with_body tp (scope_transpose_accums_body caps body').

Local Lemma peel_first_iter_stmts_fuel_exact : forall fuel caps nt stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (fst (peel_first_iter_stmts_fuel fuel caps nt stmts)) = true.
Proof.
  induction fuel as [|fuel' IH]; intros caps nt stmts Hok; cbn; [exact Hok|].
  apply flat_map_state1_exact; [|exact Hok].
  intros nt0 st Hst.
  destruct st; cbn in *; try reflexivity; try (rewrite Hst; reflexivity).
  - pose proof (IH caps nt0 body Hst) as Hb.
    destruct (peel_first_iter_stmts_fuel fuel' caps nt0 body) as [body1 nt_in].
    cbn in Hb.
    destruct kind; try (cbn; rewrite Hb; reflexivity).
    destruct (tix_eval_const lo) as [l|], (tix_eval_const hi) as [h|], (tix_eval_const step) as [s0|];
      try (cbn; rewrite Hb; reflexivity).
    destruct (0 <? s0)%Z; [|cbn; rewrite Hb; reflexivity].
    destruct (_ && _); [|cbn; rewrite Hb; reflexivity].
    destruct (build_fresh_tid_ren "_p0" nt_in (collect_alloc_tids_stmts body1)) as [ren nt_p0].
    cbn [fst]. apply forallb_app_true.
    + change (tile_stmts_policy_okb TilePolicyExact
                (rename_tid_map_stmts ren
                   (subst_tix_stmts iv (TixConst l)
                      (if Z.eqb l 0%Z then body1 else replace_acc_mode_iv iv TamOverwrite body1))) = true).
      rewrite rename_tid_map_stmts_preserves_exact.
      rewrite subst_tix_stmts_preserves_exact.
      cbn. destruct (Z.eqb l 0%Z); [exact Hb | rewrite replace_acc_mode_iv_exact; exact Hb].
    + destruct (ttc_uses_static_tail_peel caps); cbn;
        rewrite replace_acc_mode_iv_exact, Hb; reflexivity.
  - apply Bool.andb_true_iff in Hst as [Ht He].
    pose proof (IH caps nt0 then_b Ht) as IHt.
    destruct (peel_first_iter_stmts_fuel fuel' caps nt0 then_b) as [tb1 nt1].
    pose proof (IH caps nt1 else_b He) as IHe.
    destruct (peel_first_iter_stmts_fuel fuel' caps nt1 else_b) as [eb1 nt2].
    cbn in *. rewrite IHt, IHe. reflexivity.
Qed.

Theorem pass_peel_first_iter_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_peel_first_iter caps tp) = true.
Proof.
  intros caps [] tp H; unfold pass_peel_first_iter; cbn zeta.
  - pose proof (licm_pure_binary_body_exact caps (tp_body tp) H) as Hlicm.
    pose proof (peel_first_iter_stmts_fuel_exact
                  (S (tile_stmts_depth (licm_pure_binary_body caps false (tp_body tp)))) caps
                  (S (tile_stmts_max_tid (licm_pure_binary_body caps false (tp_body tp))))
                  (licm_pure_binary_body caps false (tp_body tp)) Hlicm) as Hex.
    destruct (peel_first_iter_stmts_fuel _ _ _ _) as [body' n].
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body].
    apply scope_transpose_accums_body_exact. exact Hex.
  - destruct (peel_first_iter_stmts_fuel _ _ _ _) as [body' n].
    reflexivity.
Qed.

(** ** 11. Target Schedule Passes ([pass_tp_dual_engine_drain], [pass_tp_auto_dual_engine_drain],
           [pass_tp_offload_ve_to_se]) *)

(** Auto dual-engine PSUM drain: splits unscaled [TsAccumDrain]s 50/50 between
    VE ([use_se = false]) and SE ([use_se = true]) whenever a block contains
    [>= 4] unscaled drains. Never touches scaled drains ([scale_opt = Some _]). *)
Definition count_flat_unscaled_drains (stmts : list tile_stmt) : nat :=
  length (filter (fun s =>
    match s with
    | TsAccumDrain _ _ _ _ _ None _ => true
    | _ => false
    end) stmts).

Fixpoint tp_auto_dual_engine_drain_go
    (rec : list tile_stmt -> list tile_stmt) (do_split : bool) (idx : nat)
    (xs : list tile_stmt) {struct xs} : list tile_stmt :=
  match xs with
  | [] => []
  | TsAccumDrain dst b acc m n None use_se :: rest =>
      let new_se := if do_split then Nat.odd idx else use_se in
      TsAccumDrain dst b acc m n None new_se ::
      tp_auto_dual_engine_drain_go rec do_split (S idx) rest
  | TsFor iv lo hi step kind body :: rest =>
      TsFor iv lo hi step kind (rec body) ::
      tp_auto_dual_engine_drain_go rec do_split idx rest
  | TsIf c tb eb :: rest =>
      TsIf c (rec tb) (rec eb) ::
      tp_auto_dual_engine_drain_go rec do_split idx rest
  | s :: rest => s :: tp_auto_dual_engine_drain_go rec do_split idx rest
  end.

Fixpoint tp_auto_dual_engine_drain_stmts_fuel (fuel : nat) (stmts : list tile_stmt)
    {struct fuel} : list tile_stmt :=
  match fuel with
  | 0%nat => stmts
  | S fuel' =>
      let do_split := Nat.leb 4%nat (count_flat_unscaled_drains stmts) in
      tp_auto_dual_engine_drain_go (tp_auto_dual_engine_drain_stmts_fuel fuel') do_split 0%nat stmts
  end.

Definition pass_tp_auto_dual_engine_drain (caps : tile_target_caps) (tp : tile_program)
    : tile_program :=
  tp_with_body tp
    (if ttc_has_psum_scalar_drain caps then
       tp_auto_dual_engine_drain_stmts_fuel (S (tile_stmts_depth (tp_body tp))) (tp_body tp)
     else tp_body tp).

Local Lemma tp_auto_dual_engine_drain_go_exact : forall rec do_split xs idx,
  (forall ys, forallb tile_stmt_exact_okb ys = true ->
              forallb tile_stmt_exact_okb (rec ys) = true) ->
  forallb tile_stmt_exact_okb xs = true ->
  forallb tile_stmt_exact_okb (tp_auto_dual_engine_drain_go rec do_split idx xs) = true.
Proof.
  intros rec do_split xs.
  induction xs as [|s rest IHr]; intros idx Hrec Hxs; cbn in *; [reflexivity|].
  apply Bool.andb_true_iff in Hxs as [Hs Hr].
  destruct s; cbn in *;
    try exact Hs;
    try exact (IHr idx Hrec Hr);
    try (rewrite Hs; cbn; exact (IHr idx Hrec Hr)).
  - rewrite (Hrec body Hs), (IHr idx Hrec Hr). reflexivity.
  - apply Bool.andb_true_iff in Hs as [Ht He].
    rewrite (Hrec then_b Ht), (Hrec else_b He), (IHr idx Hrec Hr). reflexivity.
  - destruct scale_opt; cbn; [rewrite Hs; cbn; exact (IHr idx Hrec Hr) | exact (IHr (S idx) Hrec Hr)].
Qed.

Local Lemma tp_auto_dual_engine_drain_stmts_fuel_exact : forall fuel stmts,
  forallb tile_stmt_exact_okb stmts = true ->
  forallb tile_stmt_exact_okb (tp_auto_dual_engine_drain_stmts_fuel fuel stmts) = true.
Proof.
  induction fuel as [|fuel' IH]; intros stmts Hok;
    cbn [tp_auto_dual_engine_drain_stmts_fuel]; [exact Hok|].
  apply tp_auto_dual_engine_drain_go_exact; [exact IH | exact Hok].
Qed.

Theorem pass_tp_auto_dual_engine_drain_preserves_policy : forall caps pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_tp_auto_dual_engine_drain caps tp) = true.
Proof.
  intros caps [] tp H; unfold pass_tp_auto_dual_engine_drain;
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body]; [|reflexivity].
  destruct (ttc_has_psum_scalar_drain caps);
    [apply tp_auto_dual_engine_drain_stmts_fuel_exact |]; exact H.
Qed.

Fixpoint tp_dual_engine_drain_stmt (split : Z) (st : tile_stmt) {struct st} : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest => tp_dual_engine_drain_stmt split s :: go rest
    end in
  match st with
  (* Review Fix B5: SKIP scaled drains ([scale_opt = Some _]) — VE-only!
     When [split >= 8] (e.g. row-split [64]), preserve the lowered [use_se] flag. *)
  | TsAccumDrain dst b acc m n None use_se =>
      let new_se := if (split <? 8)%Z then negb (b <? split)%Z else use_se in
      TsAccumDrain dst b acc m n None new_se
  | TsFor iv lo hi step kind body => TsFor iv lo hi step kind (go body)
  | TsIf c tb eb => TsIf c (go tb) (go eb)
  | _ => st
  end.

Definition pass_tp_dual_engine_drain (split : Z) (tp : tile_program) : tile_program :=
  tp_with_body tp
    (if (split <? 0)%Z then
       tp_auto_dual_engine_drain_stmts_fuel (S (tile_stmts_depth (tp_body tp))) (tp_body tp)
     else
       map (tp_dual_engine_drain_stmt split) (tp_body tp)).

Local Fixpoint tp_dual_engine_drain_stmt_exact (split : Z) (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (tp_dual_engine_drain_stmt split st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite tp_dual_engine_drain_stmt_exact, IH. reflexivity.
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite tp_dual_engine_drain_stmt_exact, IH. reflexivity.
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite tp_dual_engine_drain_stmt_exact, IH. reflexivity.
  - destruct scale_opt; reflexivity.
Qed.

Theorem pass_tp_dual_engine_drain_preserves_policy : forall split pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_tp_dual_engine_drain split tp) = true.
Proof.
  intros split [] tp H; unfold pass_tp_dual_engine_drain;
    cbn [tile_program_policy_okb tile_stmts_policy_okb tp_with_body tp_body]; [|reflexivity].
  destruct (split <? 0)%Z.
  - apply tp_auto_dual_engine_drain_stmts_fuel_exact. exact H.
  - change (forallb tile_stmt_exact_okb (tp_body tp) = true) in H.
    generalize (tp_body tp) H. clear tp H.
    intro stmts. induction stmts as [|s rest IH]; cbn; intro Hok; [reflexivity|].
    apply Bool.andb_true_iff in Hok as [Hs Hr].
    rewrite tp_dual_engine_drain_stmt_exact, Hs, (IH Hr). reflexivity.
Qed.

Definition tp_elem_scalar_op1_se_eligibleb
    (op1_opt : option (tile_bin_op * tile_scalar)) : bool :=
  match op1_opt with
  | None => true
  | Some _ => false
  end.

Definition tp_elem_scalar_se_eligibleb
    (op0 : tile_bin_op) (c0 : tile_scalar)
    (op1_opt : option (tile_bin_op * tile_scalar)) : bool :=
  match op0, op1_opt, c0 with
  | TileBinMul, None, TscInt _
  | TileBinMul, None, TscSci _ _
  | TileBinMul, None, TscRatio _ _ => true
  | _, _, _ => false
  end.

Fixpoint tp_offload_ve_to_se_stmt (st : tile_stmt) {struct st} : tile_stmt :=
  let fix go (xs : list tile_stmt) {struct xs} : list tile_stmt :=
    match xs with
    | [] => []
    | s :: rest => tp_offload_ve_to_se_stmt s :: go rest
    end in
  match st with
  | TsElemScalar dst src op0 c0 op1_opt _ dims =>
      TsElemScalar dst src op0 c0 op1_opt (tp_elem_scalar_se_eligibleb op0 c0 op1_opt) dims
  | TsElemBinary dst s1 s2 TileBinMul dims =>
      if tile_ref_eqb s1 s2 then
        TsElemUnaryExact dst s1 TileUnarySquare true dims
      else st
  | TsElemUnaryExact dst src uop _ dims =>
      TsElemUnaryExact dst src uop (elem_unary_se_eligibleb uop) dims
  | TsElemLut dst src TileLutRecip sc dom _ dims =>
      TsElemLut dst src TileLutRecip sc dom false dims
  | TsFor iv lo hi step kind body => TsFor iv lo hi step kind (go body)
  | TsIf c tb eb => TsIf c (go tb) (go eb)
  | _ => st
  end.

Definition pass_tp_offload_ve_to_se (tp : tile_program) : tile_program :=
  tp_with_body tp (map tp_offload_ve_to_se_stmt (tp_body tp)).

Local Fixpoint tp_offload_ve_to_se_stmt_exact (st : tile_stmt) {struct st} :
  tile_stmt_exact_okb (tp_offload_ve_to_se_stmt st) = tile_stmt_exact_okb st.
Proof.
  destruct st; cbn; try reflexivity.
  - induction body as [|hd tl IH]; cbn; [reflexivity|].
    rewrite tp_offload_ve_to_se_stmt_exact, IH. reflexivity.
  - f_equal.
    + induction then_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite tp_offload_ve_to_se_stmt_exact, IH. reflexivity.
    + induction else_b as [|hd tl IH]; cbn; [reflexivity|].
      rewrite tp_offload_ve_to_se_stmt_exact, IH. reflexivity.
  - destruct bop; try reflexivity.
    destruct (tile_ref_eqb lhs rhs); reflexivity.
  - destruct lop; reflexivity.
Qed.

Theorem pass_tp_offload_ve_to_se_preserves_policy : forall pol tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (pass_tp_offload_ve_to_se tp) = true.
Proof.
  intros pol tp H.
  unfold pass_tp_offload_ve_to_se.
  apply tp_with_body_preserves_policy; [|exact H].
  intro stmts. induction stmts as [|s rest IH]; cbn; intro Hok; [reflexivity|].
  apply Bool.andb_true_iff in Hok as [Hs Hr].
  rewrite tp_offload_ve_to_se_stmt_exact, Hs, (IH Hr). reflexivity.
Qed.

(** ** 12. Composed Optimization Pipeline ([run_tile_opt_pipeline]) *)

Definition run_tile_opt_pipeline
    (caps : tile_target_caps) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (tp : tile_program) : tile_program :=
  let tp1 := pass_unroll_unit_loops tp in
  let tp2 := pass_specialize_aligned_bounds tp1 in
  let tp3 := pass_select_reuse_loop_order caps tp2 in
  let tp4 := pass_hoist_readonly_and_strips caps sched tp3 in
  let tp5 := pass_unroll_and_jam caps sched tp4 in
  let tp6 := pass_copy_slice_and_coalesce caps tp5 in
  let tp7 := pass_peephole_fuse caps pol sched tp6 in
  let tp8 := pass_sink_allocs caps tp7 in
  let tp9 := pass_peel_first_iter caps tp8 in
  let tp10a :=
    if tss_offload_ve_to_se sched && negb (Nat.eqb (ttc_accum_banks caps) 0%nat) then
      pass_tp_offload_ve_to_se tp9
    else tp9 in
  match tss_dual_engine_split sched with
  | Some split =>
      if negb (Nat.eqb (ttc_accum_banks caps) 0%nat) then
        pass_tp_dual_engine_drain split tp10a
      else tp10a
  | None => tp10a
  end.

Theorem run_tile_opt_pipeline_preserves_policy : forall caps pol sched tp,
  tile_program_policy_okb pol tp = true ->
  tile_program_policy_okb pol (run_tile_opt_pipeline caps pol sched tp) = true.
Proof.
  intros caps pol sched tp H0.
  unfold run_tile_opt_pipeline.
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
    apply pass_unroll_and_jam_preserves_policy;
    apply pass_hoist_readonly_and_strips_preserves_policy;
    apply pass_select_reuse_loop_order_preserves_policy;
    apply pass_specialize_aligned_bounds_preserves_policy;
    apply pass_unroll_unit_loops_preserves_policy;
    exact H0.
Qed.

(** Machine-checked guarantee that [tss_sbuf_ssa_unpin] NEVER alters the
    emitted IR structure or SBUF allocation count. *)
Definition sched_with_unpin (sched : tile_schedule_spec) (b : bool) : tile_schedule_spec :=
  {| tss_superblock_m := tss_superblock_m sched;
     tss_superblock_n := tss_superblock_n sched;
     tss_double_buffer := tss_double_buffer sched;
     tss_psum_banks := tss_psum_banks sched;
     tss_hoist_readonly := tss_hoist_readonly sched;
     tss_dual_engine_split := tss_dual_engine_split sched;
     tss_offload_ve_to_se := tss_offload_ve_to_se sched;
     tss_pack_128 := tss_pack_128 sched;
     tss_fuse_exp_scale := tss_fuse_exp_scale sched;
     tss_spmd_lnc2 := tss_spmd_lnc2 sched;
     tss_fp8_double_row := tss_fp8_double_row sched;
     tss_sbuf_ssa_unpin := b |}.

Local Lemma pass_hoist_readonly_and_strips_unpin : forall caps sched tp b1 b2,
  pass_hoist_readonly_and_strips caps (sched_with_unpin sched b1) tp =
  pass_hoist_readonly_and_strips caps (sched_with_unpin sched b2) tp.
Proof.
  intros caps sched tp b1 b2.
  unfold pass_hoist_readonly_and_strips, max_hoist_budget, sched_with_unpin.
  cbn [tss_hoist_readonly]. reflexivity.
Qed.

Local Lemma apply_mode_a_superblock_unpin :
  forall caps aenv sched lnc ol nt iv_o t_o op iv_i t_i ib opo b1 b2,
    apply_mode_a_superblock caps aenv (sched_with_unpin sched b1) lnc ol nt iv_o t_o op iv_i t_i ib opo =
    apply_mode_a_superblock caps aenv (sched_with_unpin sched b2) lnc ol nt iv_o t_o op iv_i t_i ib opo.
Proof.
  intros caps aenv sched lnc ol nt iv_o t_o op iv_i t_i ib opo b1 b2.
  unfold apply_mode_a_superblock, select_superblock_factors, sched_with_unpin.
  cbn [tss_psum_banks tss_superblock_m tss_superblock_n]. reflexivity.
Qed.

Local Lemma flat_map_state1_ext :
  forall {A B S : Type} (f g : S -> A -> list B * S) s xs,
    (forall s0 x, f s0 x = g s0 x) ->
    flat_map_state1 f s xs = flat_map_state1 g s xs.
Proof.
  intros A B S f g s xs Hext. revert s.
  induction xs as [|x rest IH]; intro s; cbn; [reflexivity|].
  rewrite Hext. destruct (g s x) as [ys s1].
  rewrite IH. reflexivity.
Qed.

Local Lemma map_state1_ext :
  forall {A B S : Type} (f g : S -> A -> B * S) s xs,
    (forall s0 x, f s0 x = g s0 x) ->
    map_state1 f s xs = map_state1 g s xs.
Proof.
  intros A B S f g s xs Hext. revert s.
  induction xs as [|x rest IH]; intro s; cbn; [reflexivity|].
  rewrite Hext. destruct (g s x) as [y s1].
  rewrite IH. reflexivity.
Qed.

Local Lemma unroll_and_jam_stmts_fuel_aux_unpin : forall fuel caps aenv sched lnc ol nt stmts b1 b2,
  unroll_and_jam_stmts_fuel_aux fuel caps aenv (sched_with_unpin sched b1) lnc ol nt stmts =
  unroll_and_jam_stmts_fuel_aux fuel caps aenv (sched_with_unpin sched b2) lnc ol nt stmts.
Proof.
  induction fuel as [|fuel' IH]; intros caps aenv sched lnc ol nt stmts b1 b2;
    cbn [unroll_and_jam_stmts_fuel_aux]; [reflexivity|].
  set (bl := (ol + max_live_at_for_aux caps [] 0%Z stmts)%Z).
  erewrite (flat_map_state1_ext _ _ nt stmts).
  - reflexivity.
  - intros nt0 st.
    destruct st; try reflexivity.
    + rewrite (IH caps aenv sched lnc bl nt0 body b1 b2).
      destruct kind; [|reflexivity | reflexivity].
      destruct (tix_eval_const lo) as [[| |]|]; [|reflexivity | reflexivity | reflexivity].
      destruct (tix_eval_const hi) as [h|]; [|reflexivity].
      destruct (tix_eval_const step) as [[|[| |]|]|]; [reflexivity | reflexivity | reflexivity | | reflexivity | reflexivity].
      destruct (1 <=? h)%Z; [|reflexivity].
      destruct (split_outer_par_loop body) as [[[op [[iv_i t_i] ib]] opo]|]; [|reflexivity].
      rewrite (apply_mode_a_superblock_unpin _ _ _ _ _ _ _ _ _ _ _ _ _ b1 b2).
      reflexivity.
    + rewrite (IH caps aenv sched lnc bl nt0 then_b b1 b2).
      destruct (unroll_and_jam_stmts_fuel_aux fuel' caps aenv (sched_with_unpin sched b2) lnc bl nt0 then_b)
        as [tb' nt1].
      rewrite (IH caps aenv sched lnc bl nt1 else_b b1 b2). reflexivity.
Qed.

Local Lemma unroll_and_jam_stmts_fuel_unpin : forall fuel caps sched lnc nt stmts b1 b2,
  unroll_and_jam_stmts_fuel fuel caps (sched_with_unpin sched b1) lnc nt stmts =
  unroll_and_jam_stmts_fuel fuel caps (sched_with_unpin sched b2) lnc nt stmts.
Proof.
  intros fuel caps sched lnc nt stmts b1 b2.
  unfold unroll_and_jam_stmts_fuel.
  apply unroll_and_jam_stmts_fuel_aux_unpin.
Qed.

Local Lemma pass_unroll_and_jam_unpin : forall caps sched tp b1 b2,
  pass_unroll_and_jam caps (sched_with_unpin sched b1) tp =
  pass_unroll_and_jam caps (sched_with_unpin sched b2) tp.
Proof.
  intros caps sched tp b1 b2.
  unfold pass_unroll_and_jam.
  destruct (Nat.eqb (ttc_accum_banks caps) 0%nat); [reflexivity|].
  rewrite (unroll_and_jam_stmts_fuel_unpin _ _ _ _ _ _ b1 b2). reflexivity.
Qed.

Local Lemma peephole_fuse_block_unpin :
  forall bfuel caps is_b sched nonneg lenv guards live_after tracked nt stmts b1 b2,
    peephole_fuse_block bfuel caps is_b (sched_with_unpin sched b1) nonneg lenv guards live_after tracked nt stmts =
    peephole_fuse_block bfuel caps is_b (sched_with_unpin sched b2) nonneg lenv guards live_after tracked nt stmts.
Proof.
  induction bfuel as [|bfuel' IH];
    intros caps is_b sched nonneg lenv guards live_after tracked nt [|st rest] b1 b2;
    cbn [peephole_fuse_block]; try reflexivity.
  destruct st; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
  - destruct kind; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    destruct (peel_leading_frees rest) as [frees rest1].
    destruct rest1 as [|s1 tail]; [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity|].
    destruct s1; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    destruct op0, op1_opt; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    destruct (tr_id dst), (tr_slices dst); try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    match goal with |- (if ?c then _ else _) = _ => destruct c end;
      rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
  - destruct scale_opt as [sc|], use_se; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    + destruct (peel_opt_alloc rest) as [al1 rest1].
      destruct rest1 as [|s1 tail]; [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity|].
      destruct s1; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
      destruct uop; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
      destruct to_dt; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
      match goal with |- (if ?c then _ else _) = _ => destruct c end;
        rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
    + destruct (peel_opt_alloc rest) as [al1 rest1].
      destruct rest1 as [|s1 tail]; [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity|].
      destruct s1; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
      destruct op0, op1_opt; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
      match goal with |- (if ?c then _ else _) = _ => destruct c end;
        rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
  - destruct (match bop with
              | TileBinMul =>
                  if ttc_has_act_reduce caps && is_b then
                    let '(al1, rest1) := peel_opt_alloc rest in
                    match rest1 with
                    | TsRowReduce sum sq' TileRedAdd 1%nat _ _ :: tail =>
                        if tile_ref_eqb lhs rhs && tile_ref_eqb dst sq' && ref_dead_in dst live_after tail then
                          Some (al1, sum, tail)
                        else None
                    | _ => None
                    end
                  else None
              | _ => None
              end) as [[[al1 sum] tail]|].
    + rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2). reflexivity.
    + destruct (try_fold_bf16_cast_next caps is_b live_after dst rest) as [[[al1 dst_bf] tail]|];
        rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
  - cbn zeta.
    match goal with
    | |- match ?X with Some _ => _ | None => _ end =
         match ?Y with Some _ => _ | None => _ end =>
        assert (Hbc : X = Y)
    end.
    { destruct op1_opt; [reflexivity|].
      destruct is_b; [|reflexivity].
      destruct op0; try reflexivity.
      - destruct c0; try reflexivity.
        destruct (ttc_has_act_reduce caps); [|reflexivity].
        destruct (peel_opt_alloc rest) as [al1 rest1].
        destruct rest1 as [|s1 rest2]; [reflexivity|].
        destruct s1; try reflexivity.
        destruct lop, scale_opt, domain_opt; try reflexivity.
        cbn zeta.
        destruct (if tile_ref_eqb dst dst0
                  then let '(a, r) := peel_opt_alloc rest2 in (a, [], r)
                  else peel_opt_free_and_alloc
                         (match tr_id dst with TbrTile t _ => t | _ => 0%nat end) rest2)
          as [[al2 fr_sh] rest3].
        destruct rest3 as [|s2 rest4]; [reflexivity|].
        destruct s2; try reflexivity.
        destruct rop, axis; try reflexivity.
        destruct axis; try reflexivity.
        match goal with |- (if ?c then _ else _) = _ => destruct c; [|reflexivity] end.
        match goal with
        | |- context [find_bf16_cast_of ?a ?la ?b ?c ?d ?e ?f ?g] =>
            destruct (find_bf16_cast_of a la b c d e f g) as [[[[? ?] ?] ?]|]
        end; rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
      - cbn [tss_fuse_exp_scale sched_with_unpin].
        destruct (tss_fuse_exp_scale sched); [|reflexivity].
        destruct (peel_opt_alloc rest) as [al1 rest1].
        destruct rest1 as [|s1 tail]; [reflexivity|].
        destruct s1; try reflexivity.
        destruct lop, scale_opt; try reflexivity.
        match goal with |- (if ?c then _ else _) = _ => destruct c end;
          [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2) |]; reflexivity. }
    rewrite Hbc.
    match goal with
    | |- match ?X with Some _ => _ | None => _ end = _ => destruct X; [reflexivity|]
    end.
    cbn [tss_fuse_exp_scale sched_with_unpin].
    destruct (match op1_opt with
              | None => try_fuse_two_op_scalar caps is_b (tss_fuse_exp_scale sched) live_after dst op0 c0 rest
              | Some _ => None
              end)
      as [[[[[al1 d] op1] c1] tail]|].
    + rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2). reflexivity.
    + destruct (try_fold_bf16_cast_next caps is_b live_after dst rest) as [[[al1 dst_bf] tail]|];
        rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
  - destruct (try_fold_bf16_cast_next caps is_b live_after dst rest) as [[[al1 dst_bf] tail]|];
      rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
  - destruct uop; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    destruct is_b; [|rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity].
    destruct (peel_opt_alloc rest) as [al1 rest1].
    destruct rest1 as [|s1 tail]; [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity|].
    destruct s1; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    destruct lop, scale_opt; try (rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity).
    match goal with |- (if ?c then _ else _) = _ => destruct c end;
      rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
  - destruct (is_b && is_neginf_mask_val on_false);
      [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity|].
    match goal with |- (if ?c then _ else _) = _ => destruct c end;
      [|rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity].
    destruct (ref_unsliced_tid src) as [s_tid|];
      [|rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity].
    destruct (tracked_matches s_tid width offset_expr tracked);
      [|rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity].
    destruct (tile_ref_eqb dst src);
      [rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity|].
    destruct (ref_unsliced_tid dst) as [d_tid|];
      rewrite (IH _ _ _ _ _ _ _ _ _ _ b1 b2); reflexivity.
Qed.

Local Lemma peephole_fuse_stmts_fuel_live_unpin :
  forall fuel caps is_b sched nonneg lenv guards live_after nt stmts b1 b2,
    peephole_fuse_stmts_fuel_live fuel caps is_b (sched_with_unpin sched b1) nonneg lenv guards live_after nt stmts =
    peephole_fuse_stmts_fuel_live fuel caps is_b (sched_with_unpin sched b2) nonneg lenv guards live_after nt stmts.
Proof.
  induction fuel as [|fuel' IH];
    intros caps is_b sched nonneg lenv guards live_after nt stmts b1 b2;
    cbn [peephole_fuse_stmts_fuel_live]; [reflexivity|].
  set (rc1 :=
    fix rec_children (nn : list string) (le : list (string * tix_expr))
        (gs : list tile_cond) (nt0 : nat) (xs : list tile_stmt) {struct xs}
        : list tile_stmt * nat :=
      match xs with
      | [] => ([], nt0)
      | (TsLet v e as st) :: rest =>
          let nn' := update_nonneg_let nn v e in
          let le' := update_lenv_let le v e in
          let gs' := filter (fun c => negb (tile_cond_has_any_var [v] c)) gs in
          let '(rest', nt') := rec_children nn' le' gs' nt0 rest in
          (st :: rest', nt')
      | TsFor iv lo hi s kind body :: rest =>
          let body_allocs := block_alloc_tids body in
          let carried_reads :=
            filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest ++ carried_reads) in
          let nn_base := filter (fun u => negb (String.eqb u iv)) nn in
          let child_nn :=
            if tix_provably_nonneg nn lo && tix_provably_nonneg nn s then iv :: nn_base else nn_base in
          let child_le :=
            filter (fun p => negb (String.eqb (fst p) iv) && negb (tix_has_var iv (snd p))) le in
          let child_gs := filter (fun c => negb (tile_cond_has_any_var [iv] c)) gs in
          let '(body', nt1) :=
            peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b1)
              child_nn child_le child_gs child_live nt0 body in
          let '(rest', nt2) := rec_children nn le gs nt1 rest in
          (TsFor iv lo hi s kind body' :: rest', nt2)
      | TsIf c tb eb :: rest =>
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
          let '(tb', nt1) :=
            peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b1)
              nn le (c :: gs) child_live nt0 tb in
          let '(eb', nt2) :=
            peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b1)
              nn le gs child_live nt1 eb in
          let '(rest', nt3) := rec_children nn le gs nt2 rest in
          (TsIf c tb' eb' :: rest', nt3)
      | st :: rest =>
          let '(rest', nt') := rec_children nn le gs nt0 rest in
          (st :: rest', nt')
      end).
  set (rc2 :=
    fix rec_children (nn : list string) (le : list (string * tix_expr))
        (gs : list tile_cond) (nt0 : nat) (xs : list tile_stmt) {struct xs}
        : list tile_stmt * nat :=
      match xs with
      | [] => ([], nt0)
      | (TsLet v e as st) :: rest =>
          let nn' := update_nonneg_let nn v e in
          let le' := update_lenv_let le v e in
          let gs' := filter (fun c => negb (tile_cond_has_any_var [v] c)) gs in
          let '(rest', nt') := rec_children nn' le' gs' nt0 rest in
          (st :: rest', nt')
      | TsFor iv lo hi s kind body :: rest =>
          let body_allocs := block_alloc_tids body in
          let carried_reads :=
            filter (fun t => negb (nat_in_list t body_allocs)) (tile_stmts_read_tids body) in
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest ++ carried_reads) in
          let nn_base := filter (fun u => negb (String.eqb u iv)) nn in
          let child_nn :=
            if tix_provably_nonneg nn lo && tix_provably_nonneg nn s then iv :: nn_base else nn_base in
          let child_le :=
            filter (fun p => negb (String.eqb (fst p) iv) && negb (tix_has_var iv (snd p))) le in
          let child_gs := filter (fun c => negb (tile_cond_has_any_var [iv] c)) gs in
          let '(body', nt1) :=
            peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b2)
              child_nn child_le child_gs child_live nt0 body in
          let '(rest', nt2) := rec_children nn le gs nt1 rest in
          (TsFor iv lo hi s kind body' :: rest', nt2)
      | TsIf c tb eb :: rest =>
          let child_live := dedup_nat (live_after ++ tile_stmts_read_tids rest) in
          let '(tb', nt1) :=
            peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b2)
              nn le (c :: gs) child_live nt0 tb in
          let '(eb', nt2) :=
            peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b2)
              nn le gs child_live nt1 eb in
          let '(rest', nt3) := rec_children nn le gs nt2 rest in
          (TsIf c tb' eb' :: rest', nt3)
      | st :: rest =>
          let '(rest', nt') := rec_children nn le gs nt0 rest in
          (st :: rest', nt')
      end).
  assert (Hrc : forall xs nn le gs nt0, rc1 nn le gs nt0 xs = rc2 nn le gs nt0 xs).
  { induction xs as [|s rest IHr]; intros nn le gs nt0; [reflexivity|].
    cbn [rc1 rc2]. destruct s; try (rewrite IHr; reflexivity).
    - rewrite (IH caps is_b sched _ _ _ _ nt0 body b1 b2).
      destruct (peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b2) _ _ _ _ nt0 body)
        as [b' nt1].
      rewrite IHr. reflexivity.
    - rewrite (IH caps is_b sched nn le (cond :: gs) _ nt0 then_b b1 b2).
      destruct (peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b2) nn le (cond :: gs) _ nt0 then_b)
        as [tb' nt1].
      rewrite (IH caps is_b sched nn le gs _ nt1 else_b b1 b2).
      destruct (peephole_fuse_stmts_fuel_live fuel' caps is_b (sched_with_unpin sched b2) nn le gs _ nt1 else_b)
        as [eb' nt2].
      rewrite IHr. reflexivity. }
  change ((let '(stmts1, nt1) := rc1 nonneg lenv guards nt stmts in
           let stmts1b := elim_redundant_causal_masks_block is_b nonneg lenv guards empty_causal_track stmts1 in
           let '(stmts2, nt2) :=
             peephole_fuse_block (length stmts1b) caps is_b (sched_with_unpin sched b1)
               nonneg lenv guards live_after empty_causal_track nt1 stmts1b in
           let '(stmts3, nt3) :=
             peephole_fuse_block (length stmts2) caps is_b (sched_with_unpin sched b1)
               nonneg lenv guards live_after empty_causal_track nt2 stmts2 in
           (drop_dead_local_allocs_live live_after stmts3, nt3)) =
          (let '(stmts1, nt1) := rc2 nonneg lenv guards nt stmts in
           let stmts1b := elim_redundant_causal_masks_block is_b nonneg lenv guards empty_causal_track stmts1 in
           let '(stmts2, nt2) :=
             peephole_fuse_block (length stmts1b) caps is_b (sched_with_unpin sched b2)
               nonneg lenv guards live_after empty_causal_track nt1 stmts1b in
           let '(stmts3, nt3) :=
             peephole_fuse_block (length stmts2) caps is_b (sched_with_unpin sched b2)
               nonneg lenv guards live_after empty_causal_track nt2 stmts2 in
           (drop_dead_local_allocs_live live_after stmts3, nt3))).
  rewrite Hrc.
  destruct (rc2 nonneg lenv guards nt stmts) as [stmts1 nt1].
  cbv beta iota. cbn zeta.
  set (stmts1b := elim_redundant_causal_masks_block is_b nonneg lenv guards empty_causal_track stmts1) in *.
  rewrite (peephole_fuse_block_unpin (length stmts1b) caps is_b sched nonneg lenv guards live_after empty_causal_track nt1 stmts1b b1 b2).
  destruct (peephole_fuse_block (length stmts1b) caps is_b (sched_with_unpin sched b2)
              nonneg lenv guards live_after empty_causal_track nt1 stmts1b) as [stmts2 nt2].
  cbv beta iota.
  rewrite (peephole_fuse_block_unpin (length stmts2) caps is_b sched nonneg lenv guards live_after empty_causal_track nt2 stmts2 b1 b2).
  reflexivity.
Qed.

Local Lemma peephole_fuse_stmts_fuel_unpin :
  forall fuel caps is_b sched in_utri nt stmts b1 b2,
    peephole_fuse_stmts_fuel fuel caps is_b (sched_with_unpin sched b1) in_utri nt stmts =
    peephole_fuse_stmts_fuel fuel caps is_b (sched_with_unpin sched b2) in_utri nt stmts.
Proof.
  intros fuel caps is_b sched in_utri nt stmts b1 b2.
  apply peephole_fuse_stmts_fuel_live_unpin.
Qed.

Local Lemma pass_peephole_fuse_unpin : forall caps pol sched tp b1 b2,
  pass_peephole_fuse caps pol (sched_with_unpin sched b1) tp =
  pass_peephole_fuse caps pol (sched_with_unpin sched b2) tp.
Proof.
  intros caps pol sched tp b1 b2.
  unfold pass_peephole_fuse.
  rewrite (peephole_fuse_stmts_fuel_unpin _ _ _ _ _ _ _ b1 b2). reflexivity.
Qed.

Theorem run_tile_opt_pipeline_unpin_invariant : forall caps pol sched tp b1 b2,
  run_tile_opt_pipeline caps pol (sched_with_unpin sched b1) tp =
  run_tile_opt_pipeline caps pol (sched_with_unpin sched b2) tp.
Proof.
  intros caps pol sched tp b1 b2.
  unfold run_tile_opt_pipeline.
  cbn [tss_offload_ve_to_se tss_dual_engine_split sched_with_unpin].
  rewrite (pass_hoist_readonly_and_strips_unpin caps sched _ b1 b2).
  rewrite (pass_unroll_and_jam_unpin caps sched _ b1 b2).
  rewrite (pass_peephole_fuse_unpin caps pol sched _ b1 b2).
  reflexivity.
Qed.

