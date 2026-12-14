(** * Reusable synchronous double-buffer composite in NormalizedStructured MLIR.
    Provides general MLIR builder helpers (without [arith.minui] or vector
    extensions) and the double-buffered synchronous staging skeleton:
    prologue + barrier, a peeled main loop over full windows with register-held
    prefetch and barrier (an unguarded steady-state [scf.for] over [0, split)
    followed by the guarded [scf.for] over [split, full), where [split] is
    [full - 2] clamped at [0] and computed by [sdb_split_bound] in the setup),
    tail [scf.for] loop over remaining K positions, and epilogue. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingOps
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.

(** ** Normalized MLIR type shorthands *)
Definition sb_ix : normalized_type := NormalizedIndex.
Definition sb_i1 : normalized_type := NormalizedInteger 1 Signless.
Definition sb_f32 : normalized_type := NormalizedFloating Binary32.

Definition sb_f32_bindings (ids : list nat) : list (nat * normalized_type) :=
  map (fun id => (id, sb_f32)) ids.

(** ** NormalizedStructured MLIR builder helpers *)
Definition sb_prim (name : string) (operands results : list (nat * normalized_type))
    (attributes : list (string * normalized_attribute)) (regions : nat) (site : N) : normalized_primitive :=
  {| primitive_name := name;
     primitive_operands := operands;
     primitive_results := results;
     primitive_attributes := attributes;
     primitive_region_count := regions;
     primitive_static_site := site |}.

(** The static site of a builder operation is its result id, [N.of_nat id]
    ([sb_site_spec]), computed by halving: extracted [N.of_nat] recurses once
    per unit, and the ordered-tile-sync candidate builds thousands of
    operations with ids up to about [1.5e5] (#1649). *)
Fixpoint sb_site_bits (fuel n : nat) : N :=
  match fuel with
  | O => 0%N
  | S rest => match n with O => 0%N | S _ => (2 * sb_site_bits rest (n / 2) + N.of_nat (n mod 2))%N end
  end.
Definition sb_site (id : nat) : N := sb_site_bits id id.
Lemma sb_site_bits_spec : forall fuel n, (n <= fuel)%nat -> sb_site_bits fuel n = N.of_nat n.
Proof.
  induction fuel as [|fuel IH]; intros n Bound; [assert (n = 0%nat) by lia; subst; reflexivity|].
  destruct n as [|m]; [reflexivity|].
  cbn [sb_site_bits]; rewrite IH by (pose proof (Nat.div_lt (S m) 2 ltac:(lia) ltac:(lia)); lia).
  change 2%N with (N.of_nat 2); rewrite <- Nat2N.inj_mul, <- Nat2N.inj_add; f_equal.
  pose proof (Nat.div_mod_eq (S m) 2); lia.
Qed.
Lemma sb_site_spec : forall id, sb_site id = N.of_nat id.
Proof. intros id; apply sb_site_bits_spec; lia. Qed.

Definition sb_op (id : nat) (name : string) (operands results : list (nat * normalized_type))
    (attributes : list (string * normalized_attribute)) : normalized_instruction :=
  NormalizedPrimitiveInstruction (sb_prim name operands results attributes 0 (sb_site id)).

Definition sb_region (arguments : list (nat * normalized_type)) (body : normalized_body) : normalized_region :=
  NormalizedRegion
    {| normalized_block_count := 1;
       normalized_block_arguments := arguments;
       normalized_region_attributes := [] |}
    body.

Definition sb_yield (values : list (nat * normalized_type)) : normalized_body :=
  NormalizedEnd (sb_prim "scf.yield" values [] [] 0 0).

Definition sb_return : normalized_body :=
  NormalizedEnd (sb_prim "gpu.return" [] [] [] 0 0).

Definition sb_seq (items : list normalized_instruction) (body : normalized_body) : normalized_body :=
  fold_right NormalizedDo body items.

Lemma sb_seq_app : forall first second body,
  sb_seq (first ++ second) body = sb_seq first (sb_seq second body).
Proof. intros; unfold sb_seq; apply fold_right_app. Qed.

Definition sb_const_idx (id : nat) (value : Z) : normalized_instruction :=
  sb_op id "arith.constant" [] [(id, sb_ix)] [("value", IntegerLiteral value sb_ix)].

Definition sb_const_f32 (id : nat) (bits : Z) : normalized_instruction :=
  sb_op id "arith.constant" [] [(id, sb_f32)]
    [("value", FloatingAttribute (FloatingLiteral bits sb_f32))].

Definition sb_binop (id : nat) (name : string) (ty : normalized_type) (left right : nat) : normalized_instruction :=
  sb_op id name [(left, ty); (right, ty)] [(id, ty)] [].

Definition sb_addi (id left right : nat) : normalized_instruction := sb_binop id "arith.addi" sb_ix left right.
Definition sb_subi (id left right : nat) : normalized_instruction := sb_binop id "arith.subi" sb_ix left right.
Definition sb_muli (id left right : nat) : normalized_instruction := sb_binop id "arith.muli" sb_ix left right.
Definition sb_divui (id left right : nat) : normalized_instruction := sb_binop id "arith.divui" sb_ix left right.
Definition sb_remui (id left right : nat) : normalized_instruction := sb_binop id "arith.remui" sb_ix left right.
Definition sb_andi (id left right : nat) : normalized_instruction := sb_binop id "arith.andi" sb_i1 left right.
Definition sb_mulf (id left right : nat) : normalized_instruction := sb_binop id "arith.mulf" sb_f32 left right.
Definition sb_addf (id left right : nat) : normalized_instruction := sb_binop id "arith.addf" sb_f32 left right.

Definition sb_fma (id a b c : nat) : normalized_instruction :=
  sb_op id "math.fma" [(a, sb_f32); (b, sb_f32); (c, sb_f32)] [(id, sb_f32)] [].

Definition sb_cmpi (id : nat) (pred : integer_predicate) (left right : nat) : normalized_instruction :=
  sb_op id "arith.cmpi" [(left, sb_ix); (right, sb_ix)] [(id, sb_i1)]
    [("predicate", ComparisonPredicate pred)].

Definition sb_select (id : nat) (ty : normalized_type) (cond yes no : nat) : normalized_instruction :=
  sb_op id "arith.select" [(cond, sb_i1); (yes, ty); (no, ty)] [(id, ty)] [].

Definition sb_query (id : nat) (name : string) : normalized_instruction :=
  sb_op id name [] [(id, sb_ix)] [("dimension", DimensionAttribute AxisX)].

Definition sb_load (id view : nat) (view_type : normalized_type) (index : nat) : normalized_instruction :=
  sb_op id "memref.load" [(view, view_type); (index, sb_ix)] [(id, sb_f32)] [].

Definition sb_store (value view : nat) (view_type : normalized_type) (index : nat) : normalized_instruction :=
  sb_op 0 "memref.store" [(value, sb_f32); (view, view_type); (index, sb_ix)] [] [].

Definition sb_barrier (site : N) : normalized_instruction :=
  NormalizedPrimitiveInstruction (sb_prim "gpu.barrier" [] [] [] 0 site).

Definition sb_if (cond : nat) (results : list (nat * normalized_type))
    (yes no : normalized_region) : normalized_instruction :=
  NormalizedIfInstruction (sb_prim "scf.if" [(cond, sb_i1)] results [] 2 0) yes no.

Definition sb_for (results : list (nat * normalized_type))
    (lower upper step : nat) (initial : list (nat * normalized_type))
    (body : normalized_region) : normalized_instruction :=
  NormalizedForInstruction
    (sb_prim "scf.for" ([(lower, sb_ix); (upper, sb_ix); (step, sb_ix)] ++ initial) results [] 1 0)
    body.

(** Unsigned index minimum via [arith.cmpi ult] + [arith.select] (avoids [arith.minui]). *)
Definition sb_minui (id_cmp id_res left right : nat) : list normalized_instruction :=
  [sb_cmpi id_cmp ULt left right;
   sb_select id_res sb_ix id_cmp left right].

(** ** Reusable synchronous double-buffer composite *)
Record sync_double_buffer_spec := {
  sdb_zero : nat;
  sdb_one : nat;
  sdb_full : nat;
  sdb_rem : nat;
  sdb_site_prologue : N;
  sdb_site_loop : N;
  sdb_site_steady : N;
  sdb_split : nat;
  sdb_setup : list normalized_instruction;
  sdb_prologue_stage : list normalized_instruction;
  sdb_main_iv : nat;
  sdb_main_init_accs : list nat;
  sdb_main_init_held : list nat;
  sdb_main_carry_accs : list nat;
  sdb_main_carry_held : list nat;
  sdb_main_results_accs : list nat;
  sdb_main_results_held : list nat;
  sdb_main_compute : list normalized_instruction;
  sdb_main_store_held : list normalized_instruction;
  sdb_main_fetch_next : list normalized_instruction;
  sdb_steady_fetch_next : list normalized_instruction;
  sdb_steady_results_accs : list nat;
  sdb_steady_results_held : list nat;
  sdb_main_yield_accs : list nat;
  sdb_main_yield_held : list nat;
  sdb_tail_setup : list normalized_instruction;
  sdb_tail_iv : nat;
  sdb_tail_carry_accs : list nat;
  sdb_tail_results_accs : list nat;
  sdb_tail_body : list normalized_instruction;
  sdb_tail_yield_accs : list nat;
  sdb_epilogue : list normalized_instruction
}.

(** Peel split bound [split = full >= two ? full - two : zero] via
    [arith.cmpi uge] + [arith.subi] + [arith.select]. *)
Definition sdb_split_bound (id_cmp id_sub id_res full two zero : nat) : list normalized_instruction :=
  [sb_cmpi id_cmp UGe full two;
   sb_subi id_sub full two;
   sb_select id_res sb_ix id_cmp id_sub zero].

(** Steady-state loop over [0, split): same carried values and the same body as
    the guarded loop except that the next-window fetch is unguarded. *)
Definition sdb_steady_loop (spec : sync_double_buffer_spec) : normalized_instruction :=
  sb_for
    (sb_f32_bindings (sdb_steady_results_accs spec ++ sdb_steady_results_held spec))
    (sdb_zero spec) (sdb_split spec) (sdb_one spec)
    (sb_f32_bindings (sdb_main_init_accs spec ++ sdb_main_init_held spec))
    (sb_region
      ((sdb_main_iv spec, sb_ix) :: sb_f32_bindings (sdb_main_carry_accs spec ++ sdb_main_carry_held spec))
      (sb_seq
        (sdb_main_compute spec ++
         sdb_main_store_held spec ++
         sdb_steady_fetch_next spec ++
         [sb_barrier (sdb_site_steady spec)])
        (sb_yield (sb_f32_bindings (sdb_main_yield_accs spec ++ sdb_main_yield_held spec))))).

(** Guarded loop over [split, full) (at most two iterations), carrying the
    steady-state loop's results. *)
Definition sdb_main_loop (spec : sync_double_buffer_spec) : normalized_instruction :=
  sb_for
    (sb_f32_bindings (sdb_main_results_accs spec ++ sdb_main_results_held spec))
    (sdb_split spec) (sdb_full spec) (sdb_one spec)
    (sb_f32_bindings (sdb_steady_results_accs spec ++ sdb_steady_results_held spec))
    (sb_region
      ((sdb_main_iv spec, sb_ix) :: sb_f32_bindings (sdb_main_carry_accs spec ++ sdb_main_carry_held spec))
      (sb_seq
        (sdb_main_compute spec ++
         sdb_main_store_held spec ++
         sdb_main_fetch_next spec ++
         [sb_barrier (sdb_site_loop spec)])
        (sb_yield (sb_f32_bindings (sdb_main_yield_accs spec ++ sdb_main_yield_held spec))))).

Definition sdb_tail_loop (spec : sync_double_buffer_spec) : normalized_instruction :=
  sb_for
    (sb_f32_bindings (sdb_tail_results_accs spec))
    (sdb_zero spec) (sdb_rem spec) (sdb_one spec)
    (sb_f32_bindings (sdb_main_results_accs spec))
    (sb_region
      ((sdb_tail_iv spec, sb_ix) :: sb_f32_bindings (sdb_tail_carry_accs spec))
      (sb_seq
        (sdb_tail_body spec)
        (sb_yield (sb_f32_bindings (sdb_tail_yield_accs spec))))).

Definition build_sync_double_buffer (spec : sync_double_buffer_spec) : normalized_body :=
  sb_seq
    (sdb_setup spec ++
     sdb_prologue_stage spec ++
     [sb_barrier (sdb_site_prologue spec);
      sdb_steady_loop spec;
      sdb_main_loop spec] ++
     sdb_tail_setup spec ++
     [sdb_tail_loop spec] ++
     sdb_epilogue spec)
    sb_return.

(** ** Double-buffer parity and slot disjointness lemmas *)
Lemma sdb_parity_lt : forall t : nat, (t mod 2 < 2)%nat.
Proof. intros t. apply Nat.mod_upper_bound; lia. Qed.

Lemma sdb_parity_ne : forall t : nat, (t mod 2 <> (S t) mod 2)%nat.
Proof.
  intros t.
  pose proof (Nat.div_mod t 2 ltac:(lia)) as Ht.
  pose proof (Nat.mod_upper_bound t 2 ltac:(lia)) as Hlt.
  assert (Hcases : (t mod 2 = 0 \/ t mod 2 = 1)%nat) by lia.
  destruct Hcases as [H0 | H1].
  - assert (Hst : (S t = 1 + (t / 2) * 2)%nat) by lia.
    rewrite Hst, Nat.Div0.mod_add, H0. discriminate.
  - assert (Hst : (S t = 0 + S (t / 2) * 2)%nat) by lia.
    rewrite Hst, Nat.Div0.mod_add, H1. discriminate.
Qed.

Lemma sdb_parity_involutive : forall t : nat, ((S (S t)) mod 2 = t mod 2)%nat.
Proof.
  intros t.
  replace (S (S t)) with (t + 1 * 2)%nat by lia.
  apply Nat.Div0.mod_add.
Qed.

Lemma sdb_slot_disjoint : forall t stride i j : nat,
  (i < stride)%nat -> (j < stride)%nat ->
  ((t mod 2) * stride + i <> ((S t) mod 2) * stride + j)%nat.
Proof.
  intros t stride i j Hi Hj Heq.
  pose proof (sdb_parity_lt t) as Ht.
  pose proof (sdb_parity_lt (S t)) as Hst.
  pose proof (sdb_parity_ne t) as Hne.
  nia.
Qed.

Lemma sdb_slot_disjoint_Z : forall t stride i j : Z,
  0 <= i < stride -> 0 <= j < stride ->
  (t mod 2) * stride + i <> ((t + 1) mod 2) * stride + j.
Proof.
  intros t stride i j Hi Hj Heq.
  pose proof (Z.mod_pos_bound t 2 ltac:(lia)) as Ht.
  pose proof (Z.mod_pos_bound (t + 1) 2 ltac:(lia)) as Hst.
  assert (Hne : t mod 2 <> (t + 1) mod 2).
  { intro Hsame.
    pose proof (Z.div_mod t 2 ltac:(lia)) as Hd1.
    pose proof (Z.div_mod (t + 1) 2 ltac:(lia)) as Hd2.
    lia. }
  nia.
Qed.
