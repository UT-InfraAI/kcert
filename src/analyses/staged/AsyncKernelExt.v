(** * The async kernel printer extension (KCert #1697, reviews 014 and 017)

    The staged kernel printer [print_async_kernel] (AsyncOpConsistency.v) and
    its validator [async_cfg_consistent] accept flat programs only: no
    [AsyncPrim], loops that are not nested and carry no [iter_args], and a
    signature of placeholder arguments ([%kc_smem_base], [%kc_mbar_base],
    [%kc_slot_bytes], ...) whose values the launch must supply (premise P3a,
    spec/target/PtxSmemSlots.v).  This file extends both, as approved in
    review 017.  The nine certified composites keep the legacy printer.

    1. [AsyncPrim] (2a).  The printer takes the renderer [rp] of a primitive
       as a parameter (the emit layer instantiates it with the generic-form
       printer, emit/AsyncKernelExtPrinter.v); the validator requires the
       proved guard [stmt_prims_okb] (AsyncPrimGuard.v).  Primitive values are
       named [async_ssa n = "%v<n>"].  [async_ssa_fresh_canonical] proves no
       such name is a canonical protocol name ([%smem_b..], [%desc_b..],
       [%mbar_..], [%mbar_peer_..], [%c.._i32], [%kc_..]) or any name with an
       underscore (every printer-derived temporary), and [ext_names_okb]
       checks that the names primitives define are fresh against every other
       defined and protocol name of the program ([ext_names_fresh]).

    2. Nested loops (2b, option B).  A loop with [iter_args] is a linear
       counter loop: [iter_args(%k = init) -> (index)].  The only accepted
       nest ([nest_okb]) is

         scf.for %o = %c0 to %T step %c1 iter_args(%k = %c0)
           pre; scf.for %i = %c0 to %U step %c1 iter_args(%kin = %k) { inner }; post

       with [pre] / [post] primitive-only and [inner] a ring body.  The
       printer itself ends [inner] with [%kin_next = arith.addi %kin, %c1]
       and [scf.yield %kin_next], and the outer body with
       [scf.yield %kin_out]: the counter starts at [%c0] (the outer loop) or
       at the outer carried counter (the inner loop) and advances by [%c1]
       on every innermost iteration, outside every branch
       ([print_counter_nest_spec]); no other statement may define it
       ([ext_names_okb]).  The ring ops of [inner] are printed in loop
       context [Some %kin], so their slot / mbarrier / parity indices are
       printed functions of the counter.

       The monitor checks [ext_flatten prog], where the nest becomes one
       flat ring loop over [%kin] ([ext_flatten_nest]).  [nest_word_flat]
       proves that the order in which the printed nest runs [pre], the
       [inner] instances (with their counter values) and [post] is a
       word the flat program can run: the [inner] instances see the counter
       values [c, c+1, ...] in order, and between two of them (and before
       the first, after the last) any number of [pre] / [post] instances,
       which the flat program over-approximates by the primitive-only loop
       [ext_gap].

    3. Real signature and dynamic shared memory (2c).  Kernel arguments are
       the caller's signature [sig] (plus the wgmma descriptor arguments of
       premise P3b when the program has descriptors); every free name must
       be bound by it ([ext_sig_okb]).  [%kc_smem_base] is the
       [gpu.dynamic_shared_memory] base rounded up to 1024 bytes in the
       kernel; each buffer's region offset [%kc_rb<b>] and slot size
       [%kc_sb<b>] and the mbarrier offset are printed constants of the
       [smem_plan] (per-buffer regions, review 026 Q2), and the requested
       dynamic shared memory size is printed as [kcert.dynamic_smem_bytes].
       [ext_plan_okb] checks the plan, and for every launch the printed
       layout has pairwise disjoint slots ([ext_slots_disjoint],
       [ext_slot_region_unique]), slots disjoint from mbarriers
       ([ext_slot_mbar_disjoint]), everything inside the requested size
       ([ext_inside_request]), each printed slot offset equal to the plan's
       offset of the monitor's slot id ([ext_printed_slot_off]), alignment
       ([ext_slot_aligned], [ext_mbar_aligned]: 16 bytes for cp.async /
       ldmatrix slots, 128 for TMA, 1024 for wgmma descriptors, 8 for
       mbarriers) and pairwise disjoint mbarriers ([ext_mbars_disjoint]).
       A program with wgmma descriptors needs a one-stride plan, for which
       [ext_smem_slot_args] gives the conditions of P3a.

    4. Accumulator [iter_args] (#1697, review 019).  [iter_args] is a list
       of [loop_arg] (NvvmOps.v): the counter [LaCounter k init] and
       accumulators [LaAcc arg init next out ty], printed as
       [%v<out> = scf.for ... iter_args(%v<arg> = %v<init>) -> (ty)] with
       [scf.yield %v<next>].  A flat ring loop may carry accumulators only;
       the inner loop of the nest carries them after its counter; the outer
       loop carries the counter only ([ext_loops_ok], [nest_okb]).
       [ext_accs_okb] checks each accumulator ([acc_okb_spec]): a scalar
       type that every typed occurrence of its four values agrees with
       ([typed_env]: primitive operands and results, Group 8 op values,
       accumulators, branch results), an initial value the program defines
       ([stmt_typed_defs]), and a yielded value defined on the body's
       top-level sequence ([spine_typed_defs]); its block argument and result join the
       defined names of [ext_names_okb].  The printer gives [iter_args], the
       results, the types and [scf.yield] one entry per [loop_arg]
       ([acc_loop_print_spec], [print_counter_nest_spec],
       [acc_yields_length]).  The monitor program replaces the carried
       values by register copies ([carry_prim]: a register read and a write
       per role, [carry_prim_actions]) at entry, at the end of every
       iteration and at exit ([ext_flatten_acc], [ext_flatten_nest]), so an
       accumulator living in an in-flight [wgmma] register is caught as any
       other register access is.  [mma.sync] results enter as their unpacked
       [f32] values ([NvvmMmaSyncU]); struct-typed accumulators are not
       accepted.

    5. Branches (#1697, review 031).  A value-yielding uniform branch
       [AsyncBranchIfV c rs then else] always has both arms; each
       [br_res then else out ty] is checked by [br_okb] ([br_okb_spec]) like
       an accumulator: a scalar type every typed occurrence agrees with and
       yielded values the program defines; [%v<out>] joins the defined names
       ([stmt_results]).  Its condition must be declared uniform.  The
       monitor sees each arm followed by a register carry of the yielded
       values ([brv_desugar], AsyncProtocolChecker.v).  A per-thread branch
       [AsyncLocalIf c body] needs [local_body_ok body] (AsyncPrimGuard.v):
       admitted primitives and global vector stores only, whose lowering is
       register traffic only ([local_body_ok_scalar_only]).

    The validator is [async_ext_consistent]; the gate that prints is in
    emit/AsyncKernelExtPrinter.v. *)

From Stdlib Require Import Lists.List Strings.String Strings.Ascii Arith.PeanoNat
  Bool.Bool Lia ZArith.ZArith Numbers.DecimalString.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive FloatingBits ScalarOps.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxSmemSlots.
From Stdlib Require Import Structures.OrdersEx MSets.MSetAVL.
From Kcert.Analyses.base Require Import Deciders.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncPrimGuard.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** ** 1. Primitive SSA names *)

Section Names.
  Local Open Scope string_scope.

  Definition async_ssa (n : nat) : string := "%v" ++ nvvm_nat n.

  Definition is_digit (c : ascii) : bool :=
    (48 <=? nat_of_ascii c)%nat && (nat_of_ascii c <=? 57)%nat.

  Fixpoint all_digits (s : string) : bool :=
    match s with
    | EmptyString => true
    | String c t => is_digit c && all_digits t
    end.

  (** [s] has the form [%v<digits>]. *)
  Definition is_prim_ssa (s : string) : bool :=
    match s with
    | String c1 (String c2 t) => Ascii.eqb c1 "%" && Ascii.eqb c2 "v" && all_digits t
    | _ => false
    end.

  Lemma all_digits_nvvm_nat : forall n, all_digits (nvvm_nat n) = true.
  Proof.
    assert (H : forall u, all_digits (NilEmpty.string_of_uint u) = true)
      by (induction u; cbn; auto).
    intros n. rewrite nvvm_nat_spec. unfold NilZero.string_of_uint.
    destruct (Nat.to_uint n); try reflexivity; exact (H _).
  Qed.

  Theorem async_ssa_prim : forall n, is_prim_ssa (async_ssa n) = true.
  Proof.
    intros n. unfold async_ssa.
    change (is_prim_ssa (String "%" (String "v" (nvvm_nat n))) = true).
    cbv beta iota delta [is_prim_ssa]. rewrite all_digits_nvvm_nat. reflexivity.
  Qed.

  Lemma all_digits_app : forall a b, all_digits (a ++ b) = all_digits a && all_digits b.
  Proof.
    induction a as [|c a IH]; intros b; cbn; [reflexivity|].
    rewrite IH, andb_assoc. reflexivity.
  Qed.

  (** Every printer-derived temporary has an underscore; none is a primitive name. *)
  Theorem prim_ssa_no_underscore : forall a b, is_prim_ssa (a ++ "_" ++ b) = false.
  Proof.
    intros a b. destruct a as [|c1 [|c2 t]].
    - destruct b; reflexivity.
    - cbn. destruct (Ascii.eqb c1 "%"); reflexivity.
    - cbn [append is_prim_ssa]. rewrite all_digits_app.
      destruct (Ascii.eqb c1 "%"), (Ascii.eqb c2 "v"), (all_digits t); reflexivity.
  Qed.

  Theorem canonical_names_not_prim : forall b s m v x,
    is_prim_ssa (mk_slot_ptr_ssa b s) = false /\
    is_prim_ssa (mk_wgmma_desc_ssa b s) = false /\
    is_prim_ssa (mk_mbar_ptr_ssa m) = false /\
    is_prim_ssa (mk_mbar_peer_ssa m) = false /\
    is_prim_ssa (mk_const_i32_ssa v) = false /\
    is_prim_ssa ("%kc_" ++ x) = false.
  Proof. intros; repeat split; reflexivity. Qed.

  Corollary async_ssa_fresh_canonical : forall n b s m v x a c,
    async_ssa n <> mk_slot_ptr_ssa b s /\
    async_ssa n <> mk_wgmma_desc_ssa b s /\
    async_ssa n <> mk_mbar_ptr_ssa m /\
    async_ssa n <> mk_mbar_peer_ssa m /\
    async_ssa n <> mk_const_i32_ssa v /\
    async_ssa n <> "%kc_" ++ x /\
    async_ssa n <> a ++ "_" ++ c.
  Proof.
    intros n b s m v x a c.
    pose proof (async_ssa_prim n) as P.
    destruct (canonical_names_not_prim b s m v x) as (H1 & H2 & H3 & H4 & H5 & H6).
    pose proof (prim_ssa_no_underscore a c) as H7.
    repeat split; intro E; rewrite E in P; congruence.
  Qed.
End Names.

(** ** 2. Statement classes, the counter nest, flattening and erasure *)

Definition is_acc (a : loop_arg) : bool :=
  match a with LaAcc _ _ _ _ _ | LaWgAcc _ _ _ _ _ _ => true | LaCounter _ _ => false end.
Definition all_acc (ia : list loop_arg) : bool := forallb is_acc ia.

(** Primitive-only statements: primitives, sequences and loops without
    [iter_args] over primitive-only bodies (any bounds and step). *)
Fixpoint prim_only (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncPrim _ | AsyncSkip => true
  | AsyncSeq a b => prim_only a && prim_only b
  | AsyncFor _ _ _ _ ia body => all_acc ia && prim_only body
  | AsyncLocalIf _ body => prim_only body
  | _ => false
  end.

(** A ring body: no counter loop, no ring loop; primitive-only loops allowed. *)
Fixpoint ring_body_ok (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncFor _ _ _ _ ia body => all_acc ia && prim_only body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => ring_body_ok tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      ring_body_ok tb && ring_body_ok eb
  | AsyncSeq a b => ring_body_ok a && ring_body_ok b
  | AsyncLocalIf _ body => ring_body_ok body
  | AsyncBranchIfV _ _ tb eb => ring_body_ok tb && ring_body_ok eb
  | _ => true
  end.

(** The one accepted counter nest (see the header).  The inner loop may also
    carry accumulators after its counter. *)
Definition nest_okb (iv lo st : string) (ia : list loop_arg) (body : async_mlir_stmt) : bool :=
  match ia, body with
  | [LaCounter k init], AsyncSeq pre (AsyncSeq (AsyncFor iv2 lo2 _ st2 (LaCounter kin init2 :: accs) inner) post) =>
      String.eqb lo "%c0" && String.eqb st "%c1" && String.eqb init "%c0" &&
      String.eqb lo2 "%c0" && String.eqb st2 "%c1" && String.eqb init2 k &&
      prim_only pre && prim_only post && ring_body_ok inner && all_acc accs &&
      str_nodupb [iv; iv2; k; kin]
  | _, _ => false
  end.

(** A ring loop may carry accumulators only ([all_acc]); a counter loop is
    accepted only as the nest. *)
Fixpoint ext_loops_ok (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncFor _ lo _ st [] body =>
      prim_only body || (String.eqb lo "%c0" && String.eqb st "%c1" && ring_body_ok body)
  | AsyncFor iv lo _ st ia body =>
      if all_acc ia then String.eqb lo "%c0" && String.eqb st "%c1" && ring_body_ok body
      else nest_okb iv lo st ia body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => ext_loops_ok tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      ext_loops_ok tb && ext_loops_ok eb
  | AsyncSeq a b => ext_loops_ok a && ext_loops_ok b
  | AsyncLocalIf _ body => ext_loops_ok body
  | AsyncBranchIfV _ _ tb eb => ext_loops_ok tb && ext_loops_ok eb
  | _ => true
  end.

(** Any number of [pre] / [post] instances in any order (monitor only; it is
    never printed). *)
Definition ext_gap (pre post : async_mlir_stmt) : async_mlir_stmt :=
  AsyncFor "%kc_gap" "%c0" "%kc_gap_n" "%c1" []
    (AsyncSeq (AsyncFor "%kc_gap_pre" "%c0" "%kc_gap_pre_n" "%c1" [] pre)
              (AsyncFor "%kc_gap_post" "%c0" "%kc_gap_post_n" "%c1" [] post)).

(** The register traffic of an accumulator (monitor only; never printed): a
    copy of [%v<src>] into [%v<dst>], which [lower_prim_actions] lowers to a
    register read of [src] and a register write of [dst]. *)
Definition carry_prim (src dst : nat) (ty : normalized_type) : normalized_primitive :=
  {| primitive_name := "kcert.loop_carry"%string; primitive_operands := [(src, ty)];
     primitive_results := [(dst, ty)]; primitive_attributes := []; primitive_region_count := 0;
     primitive_static_site := 0%N |}.

Definition carries (f : nat -> nat -> nat -> nat -> nat * nat) (ia : list loop_arg) : async_mlir_stmt :=
  async_seq (flat_map (fun a => match a with
                                | LaAcc arg init nx out ty => let '(x, y) := f arg init nx out in [AsyncPrim (carry_prim x y ty)]
                                | LaCounter _ _ | LaWgAcc _ _ _ _ _ _ => []
                                end) ia).

(** Entry: [init] into the block argument; each iteration's end: the yielded
    value into it; exit: the block argument into the result. *)
Definition carry_in := carries (fun arg init _ _ => (init, arg)).
Definition carry_next := carries (fun arg _ nx _ => (nx, arg)).
Definition carry_out := carries (fun arg _ _ out => (arg, out)).

(** The program the monitor checks. *)
Fixpoint ext_flatten (s : async_mlir_stmt) : async_mlir_stmt :=
  match s with
  | AsyncFor iv lo up st [] body => AsyncFor iv lo up st [] (ext_flatten body)
  | AsyncFor _ _ _ _ [LaCounter _ _]
      (AsyncSeq pre (AsyncSeq (AsyncFor _ _ up2 _ (LaCounter kin _ :: accs) inner) post)) =>
      let pre' := AsyncSeq pre (carry_in accs) in
      let post' := AsyncSeq (carry_out accs) post in
      AsyncSeq (ext_gap pre' post')
        (AsyncFor kin "%c0" up2 "%c1" [] (AsyncSeq inner (AsyncSeq (carry_next accs) (ext_gap pre' post'))))
  | AsyncFor iv lo up st ia body =>
      if all_acc ia then
        AsyncSeq (carry_in ia)
          (AsyncSeq (AsyncFor iv lo up st [] (AsyncSeq (ext_flatten body) (carry_next ia))) (carry_out ia))
      else AsyncFor iv lo up st ia (ext_flatten body)
  | AsyncRoleIf p a e tb eo =>
      AsyncRoleIf p a e (ext_flatten tb) (match eo with Some eb => Some (ext_flatten eb) | None => None end)
  | AsyncBranchIf c tb eo =>
      AsyncBranchIf c (ext_flatten tb) (match eo with Some eb => Some (ext_flatten eb) | None => None end)
  | AsyncSeq a b => AsyncSeq (ext_flatten a) (ext_flatten b)
  | AsyncLocalIf c body => AsyncLocalIf c (ext_flatten body)
  | AsyncBranchIfV c rs tb eb => AsyncBranchIfV c rs (ext_flatten tb) (ext_flatten eb)
  | other => other
  end.

Lemma ext_flatten_nest : forall iv lo up st k init pre iv2 lo2 up2 st2 kin init2 accs inner post,
  let pre' := AsyncSeq pre (carry_in accs) in
  let post' := AsyncSeq (carry_out accs) post in
  ext_flatten (AsyncFor iv lo up st [LaCounter k init]
                 (AsyncSeq pre (AsyncSeq (AsyncFor iv2 lo2 up2 st2 (LaCounter kin init2 :: accs) inner) post))) =
  AsyncSeq (ext_gap pre' post')
    (AsyncFor kin "%c0" up2 "%c1" [] (AsyncSeq inner (AsyncSeq (carry_next accs) (ext_gap pre' post')))).
Proof. reflexivity. Qed.

(** A ring loop with accumulators: the carries around a loop with no [iter_args]. *)
Lemma ext_flatten_acc : forall iv lo up st a ia body,
  all_acc (a :: ia) = true ->
  ext_flatten (AsyncFor iv lo up st (a :: ia) body) =
  AsyncSeq (carry_in (a :: ia))
    (AsyncSeq (AsyncFor iv lo up st [] (AsyncSeq (ext_flatten body) (carry_next (a :: ia))))
              (carry_out (a :: ia))).
Proof.
  intros iv lo up st a ia body H. destruct a as [k init|arg init nx out ty|arg init nx out n g]; [discriminate| |];
  cbn [ext_flatten]; rewrite H; reflexivity.
Qed.

(** Each carry is one register read and one register write per role. *)
Lemma carry_prim_actions : forall roles src dst ty,
  lower_prim_actions roles (carry_prim src dst ty) =
  flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles.
Proof. reflexivity. Qed.

(** The program the legacy validator checks: primitives and primitive-only
    loops removed (they print no protocol op; [lower_prim_actions] is
    register traffic only). *)
Fixpoint ext_erase (s : async_mlir_stmt) : async_mlir_stmt :=
  match s with
  | AsyncPrim _ => AsyncSkip
  | AsyncFor iv lo up st ia body =>
      if prim_only (AsyncFor iv lo up st ia body) then AsyncSkip
      else AsyncFor iv lo up st ia (ext_erase body)
  | AsyncRoleIf p a e tb eo =>
      AsyncRoleIf p a e (ext_erase tb) (match eo with Some eb => Some (ext_erase eb) | None => None end)
  | AsyncBranchIf c tb eo =>
      AsyncBranchIf c (ext_erase tb) (match eo with Some eb => Some (ext_erase eb) | None => None end)
  | AsyncSeq a b => AsyncSeq (ext_erase a) (ext_erase b)
  | AsyncLocalIf c body => AsyncLocalIf c (ext_erase body)
  | AsyncBranchIfV c rs tb eb => AsyncBranchIfV c rs (ext_erase tb) (ext_erase eb)
  | other => other
  end.

Definition ext_validator_prog (prog : async_mlir_stmt) : async_mlir_stmt :=
  ext_erase (ext_flatten prog).

(** Erasure keeps every protocol op occurrence, shared-memory access and role
    conditional. *)
Lemma prim_only_traversals : forall s, prim_only s = true ->
  async_mlir_nvvm_ops s = [] /\ straight_ops s = [] /\
  (forall blk ctx, stmt_occs blk ctx s = []) /\ (forall ctx, stmt_smem_occs ctx s = []) /\
  (forall roles, stmt_role_ifs roles s = []) /\ stmt_branch_conds s = [].
Proof.
  induction s; cbn; try discriminate; intros H.
  - repeat split; reflexivity.
  - apply andb_prop in H as [_ H]. destruct (IHs H) as (A & _ & C & D & E & F).
    repeat split; try reflexivity; intros; first [exact A | apply C | apply D | apply E | exact F].
  - apply andb_prop in H as [H1 H2].
    destruct (IHs1 H1) as (A1 & B1 & C1 & D1 & E1 & F1).
    destruct (IHs2 H2) as (A2 & B2 & C2 & D2 & E2 & F2).
    repeat split; intros; rewrite ?A1, ?A2, ?B1, ?B2, ?C1, ?C2, ?D1, ?D2, ?E1, ?E2, ?F1, ?F2; reflexivity.
  - repeat split; reflexivity.
  - destruct (IHs H) as (A & B & C & D & E & F).
    repeat split; intros; first [exact A | exact B | apply C | apply D | apply E | exact F].
Qed.

(** Induction with hypotheses for the [else] branches. *)
Definition async_stmt_ind' (P : async_mlir_stmt -> Prop)
  (Hprim : forall p, P (AsyncPrim p)) (Hnvvm : forall op, P (AsyncNvvm op))
  (Hld : forall d pt sl w, P (AsyncSmemLoad d pt sl w))
  (Hst : forall v pt sl w, P (AsyncSmemStore v pt sl w))
  (Hbar : forall n, P (AsyncBarrier n))
  (Hfor : forall iv lo up st ia b, P b -> P (AsyncFor iv lo up st ia b))
  (Hrole : forall p a e t eo, P t -> match eo with Some eb => P eb | None => True end ->
     P (AsyncRoleIf p a e t eo))
  (Hbr : forall c t eo, P t -> match eo with Some eb => P eb | None => True end ->
     P (AsyncBranchIf c t eo))
  (Hseq : forall a b, P a -> P b -> P (AsyncSeq a b)) (Hskip : P AsyncSkip)
  (Hlocal : forall c b, P b -> P (AsyncLocalIf c b))
  (Hbrv : forall c rs t e, P t -> P e -> P (AsyncBranchIfV c rs t e)) :
  forall s, P s :=
  fix F s := match s with
  | AsyncPrim p => Hprim p
  | AsyncNvvm op => Hnvvm op
  | AsyncSmemLoad d pt sl w => Hld d pt sl w
  | AsyncSmemStore v pt sl w => Hst v pt sl w
  | AsyncBarrier n => Hbar n
  | AsyncFor iv lo up st ia b => Hfor iv lo up st ia b (F b)
  | AsyncRoleIf p a e t eo => Hrole p a e t eo (F t)
      (match eo return match eo with Some eb => P eb | None => True end with
       | Some eb => F eb | None => I end)
  | AsyncBranchIf c t eo => Hbr c t eo (F t)
      (match eo return match eo with Some eb => P eb | None => True end with
       | Some eb => F eb | None => I end)
  | AsyncSeq a b => Hseq a b (F a) (F b)
  | AsyncSkip => Hskip
  | AsyncLocalIf c b => Hlocal c b (F b)
  | AsyncBranchIfV c rs t e => Hbrv c rs t e (F t) (F e)
  end.

Lemma ext_erase_for : forall iv lo up st ia b,
  ext_erase (AsyncFor iv lo up st ia b) =
  if prim_only (AsyncFor iv lo up st ia b) then AsyncSkip else AsyncFor iv lo up st ia (ext_erase b).
Proof. reflexivity. Qed.

Lemma ext_erase_nvvm_ops : forall s, async_mlir_nvvm_ops (ext_erase s) = async_mlir_nvvm_ops s.
Proof.
  induction s as [p|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using async_stmt_ind'; try reflexivity.
  - rewrite ext_erase_for. destruct (prim_only (AsyncFor iv lo up st ia b)) eqn:E.
    + symmetry. exact (proj1 (prim_only_traversals _ E)).
    + cbn. exact IH.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - cbn. rewrite IHa, IHb. reflexivity.
  - cbn. rewrite IHl. reflexivity.
  - cbn. rewrite IHvt, IHve. reflexivity.
Qed.

Lemma ext_erase_straight_ops : forall s, straight_ops (ext_erase s) = straight_ops s.
Proof.
  induction s as [p|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using async_stmt_ind'; try reflexivity.
  - rewrite ext_erase_for. destruct (prim_only (AsyncFor iv lo up st ia b)); reflexivity.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - cbn. rewrite IHa, IHb. reflexivity.
  - cbn. rewrite IHl. reflexivity.
  - cbn. rewrite IHvt, IHve. reflexivity.
Qed.

Lemma ext_erase_occs : forall s blk ctx, stmt_occs blk ctx (ext_erase s) = stmt_occs blk ctx s.
Proof.
  induction s as [p|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using async_stmt_ind'; intros blk ctx; try reflexivity.
  - rewrite ext_erase_for. destruct (prim_only (AsyncFor iv lo up st ia b)) eqn:E.
    + symmetry. exact (proj1 (proj2 (proj2 (prim_only_traversals _ E))) _ _).
    + cbn. rewrite ext_erase_nvvm_ops. apply IH.
  - destruct eo as [eb|]; cbn in *; destruct e; rewrite ?ext_erase_nvvm_ops, IHt; [rewrite IHe|rewrite IHe| |]; reflexivity.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - cbn. rewrite IHa, IHb. reflexivity.
  - cbn. rewrite IHl. reflexivity.
  - cbn. rewrite IHvt, IHve. reflexivity.
Qed.

Theorem ext_erase_prog_occs : forall s, prog_occs (ext_erase s) = prog_occs s.
Proof. intros s. unfold prog_occs. rewrite ext_erase_straight_ops. apply ext_erase_occs. Qed.

Theorem ext_erase_smem_occs : forall s ctx, stmt_smem_occs ctx (ext_erase s) = stmt_smem_occs ctx s.
Proof.
  induction s as [p|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using async_stmt_ind'; intros ctx; try reflexivity.
  - rewrite ext_erase_for. destruct (prim_only (AsyncFor iv lo up st ia b)) eqn:E.
    + symmetry. exact (proj1 (proj2 (proj2 (proj2 (prim_only_traversals _ E)))) _).
    + cbn. apply IH.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - cbn. rewrite IHa, IHb. reflexivity.
  - cbn. rewrite IHl. reflexivity.
  - cbn. rewrite IHvt, IHve. reflexivity.
Qed.

Theorem ext_erase_role_ifs : forall s roles, stmt_role_ifs roles (ext_erase s) = stmt_role_ifs roles s.
Proof.
  induction s as [p|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using async_stmt_ind'; intros roles; try reflexivity.
  - rewrite ext_erase_for. destruct (prim_only (AsyncFor iv lo up st ia b)) eqn:E.
    + symmetry. exact (proj1 (proj2 (proj2 (proj2 (proj2 (prim_only_traversals _ E))))) _).
    + cbn. apply IH.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - destruct eo as [eb|]; cbn in *; rewrite IHt; [rewrite IHe|]; reflexivity.
  - cbn. rewrite IHa, IHb. reflexivity.
  - cbn. rewrite IHl. reflexivity.
  - cbn. rewrite IHvt, IHve. reflexivity.
Qed.

(** *** The counter: a model of the printed nest's iteration order

    [inner_word n k]: the inner loop runs [n] times from counter [k], each
    iteration yielding [k + 1].  [nest_word ts k]: the outer loop runs once
    per element [t] of [ts] (the inner trip counts), running [pre], the inner
    loop from the carried counter, then [post], and yields the inner loop's
    result. *)
Inductive nest_event := EvPre | EvPost | EvBody (k : nat).

Fixpoint inner_word (n k : nat) : list nest_event :=
  match n with 0 => [] | S n' => EvBody k :: inner_word n' (S k) end.

Fixpoint nest_word (ts : list nat) (k : nat) : list nest_event :=
  match ts with
  | [] => []
  | t :: ts' => EvPre :: inner_word t k ++ EvPost :: nest_word ts' (k + t)
  end.

Definition gap_word (w : list nest_event) : Prop := Forall (fun e => e = EvPre \/ e = EvPost) w.

(** A word of the flat program over-approximation: a gap, then for each
    counter value [c, c+1, ..., c+n-1] in order one body instance followed by
    a gap. *)
Fixpoint flat_word (c : nat) (gs : list (list nest_event)) : list nest_event :=
  match gs with
  | [] => []
  | g :: gs' => EvBody c :: g ++ flat_word (S c) gs'
  end.

(** The inner instances of the printed nest see the counter values
    [k, k+1, ..., k + sum ts - 1] in order, and only [pre] / [post] run
    between them, before the first and after the last. *)
Theorem nest_word_flat : forall ts k,
  exists g0 gs, gap_word g0 /\ Forall gap_word gs /\ List.length gs = fold_right Nat.add 0 ts /\
    nest_word ts k = g0 ++ flat_word k gs.
Proof.
  induction ts as [|t ts IH]; intros k.
  - exists [], []. cbn. repeat split; constructor.
  - destruct (IH (k + t)) as [g0 [gs [Hg0 [Hgs [Hl He]]]]].
    cbn [nest_word].
    destruct t as [|t].
    + exists (EvPre :: EvPost :: g0), gs. cbn. rewrite Nat.add_0_r in He |- *. rewrite He.
      repeat split; auto. constructor; [auto|constructor; [auto|exact Hg0]].
    + (* the first inner instance follows [pre]; the gap after the last one
         is [post] then the next outer iteration's leading gap *)
      assert (Hgen : forall n c, exists gs1, List.length gs1 = S n /\ Forall gap_word gs1 /\
          inner_word (S n) c ++ EvPost :: g0 ++ flat_word (c + S n) gs =
          flat_word c (gs1 ++ gs)).
      { induction n as [|n IHn]; intros c.
        - exists [EvPost :: g0]. cbn. repeat split; auto.
          + constructor; [constructor; [auto|exact Hg0]|constructor].
          + rewrite Nat.add_1_r. reflexivity.
        - destruct (IHn (S c)) as [gs1 [L1 [F1 E1]]].
          exists ([] :: gs1). cbn [List.length]. repeat split; [lia|constructor; [constructor|exact F1]|].
          change (inner_word (S (S n)) c) with (EvBody c :: inner_word (S n) (S c)).
          cbn [app flat_word]. f_equal.
          replace (c + S (S n)) with (S c + S n) by lia. rewrite E1. reflexivity. }
      destruct (Hgen t k) as [gs1 [L1 [F1 E1]]].
      exists [EvPre], (gs1 ++ gs). repeat split.
      * constructor; [auto|constructor].
      * apply Forall_app. split; assumption.
      * rewrite length_app, L1, Hl. reflexivity.
      * cbn [app]. f_equal. rewrite He. exact E1.
Qed.

(** ** 3. Names *)

Definition la_counters (ia : list loop_arg) : list string :=
  flat_map (fun a => match a with LaCounter k _ => [k] | LaAcc _ _ _ _ _ | LaWgAcc _ _ _ _ _ _ => [] end) ia.

(** The names an accumulator loop defines: block arguments and results. *)
Definition la_acc_defs (ia : list loop_arg) : list string :=
  flat_map (fun a => match a with LaAcc arg _ _ out _ => [async_ssa arg; async_ssa out]
                                 | LaWgAcc arg _ _ out _ _ => [arg; out] | LaCounter _ _ => [] end) ia.

Fixpoint stmt_acc_defs (s : async_mlir_stmt) : list string :=
  match s with
  | AsyncFor _ _ _ _ ia body => la_acc_defs ia ++ stmt_acc_defs body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => stmt_acc_defs tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      stmt_acc_defs tb ++ stmt_acc_defs eb
  | AsyncSeq a b => stmt_acc_defs a ++ stmt_acc_defs b
  | AsyncLocalIf _ body => stmt_acc_defs body
  | AsyncBranchIfV _ _ tb eb => stmt_acc_defs tb ++ stmt_acc_defs eb
  | _ => []
  end.

Fixpoint stmt_counters (s : async_mlir_stmt) : list string :=
  match s with
  | AsyncFor _ _ _ _ ia body => la_counters ia ++ stmt_counters body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => stmt_counters tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      stmt_counters tb ++ stmt_counters eb
  | AsyncSeq a b => stmt_counters a ++ stmt_counters b
  | AsyncLocalIf _ body => stmt_counters body
  | AsyncBranchIfV _ _ tb eb => stmt_counters tb ++ stmt_counters eb
  | _ => []
  end.

Definition counter_derived (ks : list string) : list string :=
  flat_map (fun k => [(k ++ "_out")%string; (k ++ "_next")%string]) ks.

Definition prim_result_names (s : async_mlir_stmt) : list string :=
  map (fun r => async_ssa (fst r)) (flat_map primitive_results (stmt_prims s)).

Definition prim_operand_names (s : async_mlir_stmt) : list string :=
  map (fun r => async_ssa (fst r)) (flat_map primitive_operands (stmt_prims s)).

Definition ext_reserved_prefixes : list string := ["%kc_"; "%smem_b"; "%desc_b"; "%mbar_"]%string.

Definition vote_bases (occs : list occ) : list string :=
  flat_map (fun o => match fst (fst o) with
                     | NvvmVoteStore n _ _ _ => [n]
                     | NvvmVoteRead d _ => [d]
                     | NvvmCpAsyncSharedGlobalN t _ _ _ => [t]
                     (* #1697, Group 8: [t_s], the clamp names of [t]; [%v<d>_x/_i/_b] *)
                     | NvvmLdMatrixAt t _ _ _ _ | NvvmMmaSyncU t _ _ _ _ _ _ | NvvmSmemLoadAt t _ _ _
                     | NvvmSmemVecLoadAt t _ _ _ | NvvmGlobalAligned16 t _ _ _ _
                     | NvvmSmemLoadVec2At t _ _ _ _ | NvvmCpAsyncBulkTensorLoadN t _ _ _ _ _
                     | NvvmWgmmaMmaAsyncRs t _ _ _ _ _ _ _ _ _ _ _
                     | NvvmSmemLoadVec4At t _ _ _ _ _ _ | NvvmSmemStoreVec2At t _ _ _ _
                     | NvvmSmemStoreVec4At t _ _ _ _ _ _ | NvvmSmemStoreVec2N t _ _ _
                     | NvvmSmemStoreVec4N t _ _ _ | NvvmSmemStoreCondN t _ _ _ _
                     | NvvmStMatrixAt t _ _ _ _ => [t]
                     | NvvmMbarArriveStage t _ _ _ | NvvmMbarArriveRemoteWarps t _ _ _ _ _
                     | NvvmCpAsyncBulkTensorLoadOff t _ _ _ _ _ _ _ => [t]
                     | NvvmSmemStoreN t _ _ _ | NvvmSmemVecStoreN t _ _ _ => [t]
                     | NvvmGlobalPtr d _ _ _ _ | NvvmTmapPtr d _ | NvvmSmemDescSw128 d _ _ _ => [vreg d]
                     | _ => []
                     end) occs.

(** Names the program itself defines (not the printer). *)
Definition ext_user_defs (sig : list (string * string)) (prog : async_mlir_stmt) : list string :=
  map fst sig ++ stmt_results prog ++ stmt_counters prog ++ prim_result_names prog ++ stmt_acc_defs prog.

Definition vote_store_temp_names (occs : list occ) : list string :=
  flat_map (fun o => match fst (fst o) with
                     | NvvmVoteStore n _ _ _ => [(n ++ "_v")%string; (n ++ "_l0")%string]
                     | _ => []
                     end) occs.

(** Names the printer defines for the protocol. *)
Definition ext_protocol_names (rs : ring_spec) (vp : async_mlir_stmt) : list string :=
  let occs := prog_occs vp in
  map fst (const_table vp) ++ map fst (role_table (stmt_role_ifs (rs_roles rs) vp)) ++
  parity_names occs ++ vote_store_temp_names occs.

(** Bases [b] of printer temporaries [b_...]. *)
Definition ext_derived_bases (rs : ring_spec) (vp prog : async_mlir_stmt) : list string :=
  let occs := prog_occs vp in
  map fst (role_table (stmt_role_ifs (rs_roles rs) vp)) ++ parity_names occs ++
  stmt_counters prog ++ vote_bases occs.

Definition ext_names_okb (rs : ring_spec) (sig : list (string * string)) (vp prog : async_mlir_stmt) : bool :=
  let defs := (ext_user_defs sig prog ++ counter_derived (stmt_counters prog))%list in
  str_nodupb defs &&
  str_disjointb defs (ext_protocol_names rs vp) &&
  forallb (fun x => forallb (fun p => negb (String.prefix p x)) ext_reserved_prefixes) defs &&
  forallb (fun x => forallb (fun b => negb (String.prefix (b ++ "_")%string x)) (ext_derived_bases rs vp prog))
    (ext_user_defs sig prog).

Lemma str_nodupb_NoDup : forall xs, str_nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [|a xs IH]; cbn; intros H; constructor.
  - apply andb_prop in H as [H _]. apply negb_true_iff in H. intros Hin.
    assert (existsb (String.eqb a) xs = true)
      by (apply existsb_exists; exists a; split; [exact Hin|apply String.eqb_refl]).
    congruence.
  - apply andb_prop in H as [_ H]. exact (IH H).
Qed.

Lemma nodup_app_r : forall (A B : list string), NoDup (A ++ B) -> NoDup B.
Proof. induction A as [|a A IH]; cbn; intros B H; [exact H|]. inversion H; subst. exact (IH B H3). Qed.

Lemma nodup_app_disj : forall (A B : list string) x, NoDup (A ++ B) -> In x A -> In x B -> False.
Proof.
  induction A as [|a A IH]; cbn; intros B x H Ha Hb; [exact Ha|].
  inversion H; subst. destruct Ha as [<-|Ha].
  - apply H2. apply in_or_app. right. exact Hb.
  - exact (IH B x H3 Ha Hb).
Qed.

Lemma nodup_split : forall (L M N : list string) x, NoDup (L ++ M ++ N) -> In x M -> ~ In x L /\ ~ In x N.
Proof.
  intros L M N x H Hx. split.
  - intros HL. apply (nodup_app_disj L (M ++ N) x H HL). apply in_or_app. left. exact Hx.
  - intros HN. apply nodup_app_r in H. exact (nodup_app_disj M N x H Hx HN).
Qed.

Lemma str_nodupb_app_l : forall xs ys x, str_nodupb (xs ++ ys) = true -> In x xs -> ~ In x ys.
Proof.
  induction xs as [|a xs IH]; intros ys x H Hin; [destruct Hin|].
  cbn in H. apply andb_prop in H as [Hn H].
  destruct Hin as [<-|Hin]; [|exact (IH ys x H Hin)].
  intros Hy. apply negb_true_iff in Hn.
  assert (existsb (String.eqb a) (xs ++ ys) = true)
    by (apply existsb_exists; exists a; split; [apply in_or_app; right; exact Hy|apply String.eqb_refl]).
  congruence.
Qed.

Lemma str_disjointb_spec : forall xs ys x, str_disjointb xs ys = true -> In x xs -> ~ In x ys.
Proof.
  intros xs ys x H Hx Hy. unfold str_disjointb in H. rewrite forallb_forall in H.
  specialize (H x Hx). apply negb_true_iff in H.
  assert (existsb (String.eqb x) ys = true)
    by (apply existsb_exists; exists x; split; [exact Hy|apply String.eqb_refl]).
  congruence.
Qed.

(** Every name a primitive defines differs from every protocol name, from
    every other name the program defines (signature, op results, induction
    variables, counters and their printed [_out] / [_next]), and carries no
    reserved prefix. *)
Theorem ext_names_fresh : forall rs sig vp prog,
  ext_names_okb rs sig vp prog = true ->
  forall x, In x (prim_result_names prog) ->
    ~ In x (ext_protocol_names rs vp) /\
    ~ In x (map fst sig ++ stmt_results prog ++ stmt_counters prog ++ stmt_acc_defs prog ++
            counter_derived (stmt_counters prog)) /\
    forall p, In p ext_reserved_prefixes -> String.prefix p x = false.
Proof.
  intros rs sig vp prog H x Hx. unfold ext_names_okb in H.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  assert (Hd : In x (ext_user_defs sig prog ++ counter_derived (stmt_counters prog)))
    by (apply in_or_app; left; unfold ext_user_defs; rewrite !in_app_iff; auto).
  split; [exact (str_disjointb_spec _ _ _ H2 Hd)|]. split.
  - apply str_nodupb_NoDup in H1. unfold ext_user_defs in H1.
    assert (E : (map fst sig ++ stmt_results prog ++ stmt_counters prog ++ prim_result_names prog ++
                 stmt_acc_defs prog) ++ counter_derived (stmt_counters prog) =
                (map fst sig ++ stmt_results prog ++ stmt_counters prog) ++ prim_result_names prog ++
                (stmt_acc_defs prog ++ counter_derived (stmt_counters prog)))
      by (rewrite <- !app_assoc; reflexivity).
    rewrite E in H1. destruct (nodup_split _ _ _ x H1 Hx) as [HL HN].
    intros Hin. rewrite !in_app_iff in Hin.
    destruct Hin as [H0|[H0|[H0|[H0|H0]]]];
      solve [apply HL; rewrite !in_app_iff; auto | apply HN; rewrite !in_app_iff; auto].
  - intros p Hp. rewrite forallb_forall in H3. specialize (H3 x Hd).
    rewrite forallb_forall in H3. specialize (H3 p Hp). apply negb_true_iff in H3. exact H3.
Qed.

(** ** 4. The shared-memory plan

    Per-buffer regions (#1697, review 026 Q2).  Buffer [b] owns the region
    [[off, off + depth b * slot_bytes)] from the aligned base, and its ring
    position [p < depth b] (slot id [rs_slot_base b + p]) is the slot
    [[off + p * slot_bytes, off + (p + 1) * slot_bytes)].  The mbarriers
    are [[mbar_off, mbar_off + 8 n)].  [ext_plan_okb] checks that every
    used buffer has exactly one region, the per-buffer alignment each use
    needs, that the regions are pairwise disjoint (bytes and slot ids) and
    disjoint from the mbarrier area, that each use fits its buffer's slot,
    and that everything fits inside [sp_smem_bytes] after aligning the base
    up to 1024.  The theorems [ext_slots_disjoint], [ext_slot_mbar_disjoint],
    [ext_slot_aligned], [ext_inside_request] and [ext_printed_slot_off]
    state this layout for every launch without premise P3a.  A program with
    wgmma descriptors (premise P3b, stated for one stride) additionally
    needs a uniform plan ([ext_uniform_okb]), for which
    [ext_smem_slot_args] gives P3a as before.  spec/target/PtxSmemSlots.v is
    unchanged. *)

Record smem_region : Type := mk_smem_region {
  rg_buf : nat;          (* buffer id *)
  rg_off : nat;          (* offset of the buffer's position 0 from the aligned base *)
  rg_slot_bytes : nat    (* bytes per slot of the buffer ([%kc_sb<b>]) *)
}.

Record smem_plan : Type := mk_smem_plan {
  sp_regions : list smem_region;
  sp_mbar_off : nat;     (* offset of mbarrier 0 from the aligned base *)
  sp_smem_bytes : nat    (* requested dynamic shared memory bytes *)
}.

(** The end of the last sub-range of a multi-copy [cp.async]. *)
Definition cp_lines_end (ls : list cp_line) : nat := fold_right Nat.max 0 (map (fun l => cl_base l + cl_span l) ls).

(** (slot, bytes the op touches from the slot pointer, alignment it needs). *)
Definition op_slot_uses (op : nvvm_op) : list (smem_slot_ref * nat * nat) :=
  match op with
  | NvvmCpAsyncSharedGlobal r _ bytes _ _ => [(r, bytes, 16)]
  | NvvmCpAsyncSharedGlobalN _ r ls _ => [(r, cp_lines_end ls, 16)]
  | NvvmLdMatrix _ r num _ => [(r, 128 * num, 16)]
  (* #1697, G1: each thread's 16-byte row lies in the line's sub-range ([cp_clamp_spec]) *)
  | NvvmLdMatrixAt _ _ r l _ | NvvmSmemVecLoadAt _ _ r l => [(r, cl_base l + cl_span l, 16)]
  | NvvmSmemLoadAt _ _ r l => [(r, cl_base l + cl_span l, 4)]
  | NvvmSmemLoadVec2At _ _ _ r l | NvvmSmemStoreVec2At _ _ _ r l => [(r, cl_base l + cl_span l, 8)]
  | NvvmSmemLoadVec4At _ _ _ _ _ r l | NvvmSmemStoreVec4At _ _ _ _ _ r l
  | NvvmStMatrixAt _ _ r l _ => [(r, cl_base l + cl_span l, 16)]
  | NvvmSmemStoreN _ r w0 ws => [(r, cp_lines_end (map snd (smem_store_words w0 ws)), 16)]
  | NvvmSmemVecStoreN _ r w0 ws => [(r, cp_lines_end (map snd (smem_vec_store_words w0 ws)), 16)]
  | NvvmSmemStoreVec2N _ r w0 ws => [(r, cp_lines_end (map snd (w0 :: ws)), 8)]
  | NvvmSmemStoreVec4N _ r w0 ws => [(r, cp_lines_end (map snd (w0 :: ws)), 16)]
  | NvvmSmemStoreCondN _ _ r w0 ws => [(r, cp_lines_end (map snd (smem_store_words w0 ws)), 4)]
  | NvvmCpAsyncBulkTensorLoad r _ _ _ _ b => [(r, b, 128)]
  | NvvmCpAsyncBulkTensorLoadOff _ r _ _ _ _ _ b => [(r, b, 128)]
  | NvvmCpAsyncBulkTensorLoadN _ r _ _ s0 ss =>
      [(r, fold_right (fun x acc => Nat.max (fst (fst x) + snd x) acc) 0 (tma_sub_list s0 ss), 128)]
  | NvvmTmaIm2colLoad r _ _ _ _ px => [(r, im2col_box_bytes px, 128)]
  | NvvmCpAsyncBulkTensorStore _ r _ => [(r, 0, 128)]
  | NvvmWgmmaMmaAsync _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncBf16 _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8 _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp16 _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8Fmt _ _ _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncDesc _ _ _ da db _ _ _ _ _ _ => [(da, 0, 1024); (db, 0, 1024)]
  | NvvmWgmmaMmaAsyncRs _ _ _ _ _ _ _ _ sb _ _ _ => [(sb, 0, 1024)]
  | NvvmSmemDescSw128 _ slot _ _ => [(slot, 0, 1024)]
  | NvvmVoteStore _ bank warps _ => [(bank, 4 * warps, 4)]
  | NvvmVoteRead _ banks => map (fun b => (fst b, 4 * snd b, 4)) banks
  | _ => map (fun r => (r, 0, 4)) (nvvm_op_smem_slots op)
  end.

Definition smem_access_bytes (w : nat) : nat :=
  match w with 16 => 16 | 8 => 8 | _ => 4 end.

(** Typed shared-memory loads and stores: (slot, access bytes, alignment). *)
Fixpoint stmt_smem_uses (s : async_mlir_stmt) : list (smem_slot_ref * nat * nat) :=
  match s with
  | AsyncSmemLoad _ _ r w | AsyncSmemStore _ _ r w => [(r, smem_access_bytes w, smem_access_bytes w)]
  | AsyncFor _ _ _ _ _ body => stmt_smem_uses body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => stmt_smem_uses tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      stmt_smem_uses tb ++ stmt_smem_uses eb
  | AsyncSeq a b => stmt_smem_uses a ++ stmt_smem_uses b
  | AsyncLocalIf _ body => stmt_smem_uses body
  | AsyncBranchIfV _ _ tb eb => stmt_smem_uses tb ++ stmt_smem_uses eb
  | _ => []
  end.

Definition prog_slot_uses (vp : async_mlir_stmt) : list (smem_slot_ref * nat * nat) :=
  flat_map (fun o => op_slot_uses (fst (fst o))) (prog_occs vp) ++ stmt_smem_uses vp.

Definition max_list (xs : list nat) : nat := fold_right Nat.max 0 xs.

(** Number of slot ids / mbarrier ids the program can address. *)
Definition ext_n_slots (rs : ring_spec) (vp : async_mlir_stmt) : nat :=
  max_list (map (fun r => rs_slot_base rs r.(ssr_buf) + rs_slot_depth rs r.(ssr_buf)) (prog_slot_refs vp)).

Definition ext_n_mbars (rs : ring_spec) (vp : async_mlir_stmt) : nat :=
  max_list (flat_map (fun o => match nvvm_op_mbar_ref (fst (fst o)) with
                               | Some m => [m.(mr_id) + rs_mbar_depth rs]
                               | None => []
                               end) (prog_occs vp)).

Definition ext_has_desc (vp : async_mlir_stmt) : bool :=
  existsb snd (flat_map (fun o => op_slot_refs (fst (fst o))) (prog_occs vp)).

Section Regions.
  Variable rs : ring_spec.

  Definition rg_lo (g : smem_region) : nat := rs_slot_base rs (rg_buf g).
  Definition rg_depth (g : smem_region) : nat := rs_slot_depth rs (rg_buf g).
  Definition rg_end (g : smem_region) : nat := rg_off g + rg_depth g * rg_slot_bytes g.

  (** Slot id [s] of region [g] and its offset from the aligned base. *)
  Definition rg_has (g : smem_region) (s : nat) : Prop := rg_lo g <= s < rg_lo g + rg_depth g.
  Definition ext_slot_off (g : smem_region) (s : nat) : nat := rg_off g + (s - rg_lo g) * rg_slot_bytes g.

  (** Two regions of distinct buffers: disjoint bytes and disjoint slot ids. *)
  Definition regions_apartb (g h : smem_region) : bool :=
    Nat.eqb (rg_buf g) (rg_buf h) ||
    ((rg_end g <=? rg_off h) || (rg_end h <=? rg_off g)) &&
    ((rg_lo g + rg_depth g <=? rg_lo h) || (rg_lo h + rg_depth h <=? rg_lo g)).
End Regions.

Fixpoint find_region (rgs : list smem_region) (b : nat) : option smem_region :=
  match rgs with
  | [] => None
  | g :: rest => if Nat.eqb (rg_buf g) b then Some g else find_region rest b
  end.

Definition plan_region (plan : smem_plan) (b : nat) : option smem_region := find_region (sp_regions plan) b.

Definition use_okb (plan : smem_plan) (u : smem_slot_ref * nat * nat) : bool :=
  let '(r, bytes, al) := u in
  match plan_region plan r.(ssr_buf) with
  | Some g => (bytes <=? rg_slot_bytes g) && (0 <? al) && Nat.eqb (rg_slot_bytes g mod al) 0 &&
              Nat.eqb (rg_off g mod al) 0 && Nat.eqb (1024 mod al) 0
  | None => false
  end.

(** One stride: every slot id [s] at [s * sb], all before the mbarriers (the form of premises P3a / P3b). *)
Definition ext_uniform_sb (plan : smem_plan) : nat :=
  match sp_regions plan with [] => 1 | g :: _ => rg_slot_bytes g end.

Definition ext_uniform_okb (rs : ring_spec) (plan : smem_plan) : bool :=
  let sb := ext_uniform_sb plan in
  (0 <? sb) &&
  forallb (fun g => Nat.eqb (rg_slot_bytes g) sb && Nat.eqb (rg_off g) (rg_lo rs g * sb) &&
                    (rg_end rs g <=? sp_mbar_off plan)) (sp_regions plan).

Definition ext_desc_bufs (vp : async_mlir_stmt) : list nat :=
  map (fun rd : smem_slot_ref * bool => ssr_buf (fst rd))
    (filter snd (flat_map (fun o => op_slot_refs (fst (fst o))) (prog_occs vp))).

Definition ext_desc_uniform_okb (rs : ring_spec) (plan : smem_plan) (vp : async_mlir_stmt) : bool :=
  let sb := ext_uniform_sb plan in
  let dbs := ext_desc_bufs vp in
  (0 <? sb) &&
  forallb (fun g => negb (nat_in_list (rg_buf g) dbs) ||
                    (Nat.eqb (rg_slot_bytes g) sb && Nat.eqb (rg_off g) (rg_lo rs g * sb) &&
                     (rg_end rs g <=? sp_mbar_off plan))) (sp_regions plan).

Definition ext_plan_okb (rs : ring_spec) (plan : smem_plan) (vp : async_mlir_stmt) : bool :=
  let rgs := sp_regions plan in
  let nm := ext_n_mbars rs vp in
  nat_nodupb (map rg_buf rgs) &&
  forallb (fun g => (0 <? rg_slot_bytes g) && (0 <? rg_depth rs g) &&
                    (rg_end rs g + 1023 <=? sp_smem_bytes plan) &&
                    ((rg_end rs g <=? sp_mbar_off plan) || (sp_mbar_off plan + 8 * nm <=? rg_off g))) rgs &&
  forallb (fun g => forallb (regions_apartb rs g) rgs) rgs &&
  forallb (use_okb plan) (prog_slot_uses vp) &&
  forallb (fun r => match plan_region plan r.(ssr_buf) with Some _ => true | None => false end) (prog_slot_refs vp) &&
  Nat.eqb (sp_mbar_off plan mod 8) 0 &&
  (sp_mbar_off plan + 8 * nm + 1023 <=? sp_smem_bytes plan) &&
  (negb (ext_has_desc vp) || ext_desc_uniform_okb rs plan vp).

(** *** Facts of the plan *)

Lemma find_region_spec : forall rgs b g, find_region rgs b = Some g -> In g rgs /\ rg_buf g = b.
Proof.
  induction rgs as [|h rest IH]; cbn; intros b g H; [discriminate|].
  destruct (Nat.eqb (rg_buf h) b) eqn:E.
  - injection H as <-. split; [left; reflexivity|apply Nat.eqb_eq; exact E].
  - destruct (IH b g H) as [Hin Hb]. split; [right; exact Hin|exact Hb].
Qed.

Lemma nodup_map_inj : forall (A : Type) (f : A -> nat) (l : list A) x y,
  NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros A f l. induction l as [|a l IH]; cbn; intros x y Hnd Hx Hy Hf; [destruct Hx|].
  inversion Hnd as [|? ? Hnin Hnd']; subst.
  destruct Hx as [<-|Hx], Hy as [<-|Hy]; try reflexivity.
  - exfalso. apply Hnin. rewrite Hf. apply in_map. exact Hy.
  - exfalso. apply Hnin. rewrite <- Hf. apply in_map. exact Hx.
  - exact (IH x y Hnd' Hx Hy Hf).
Qed.

Record plan_facts (rs : ring_spec) (plan : smem_plan) (vp : async_mlir_stmt) : Prop := {
  pf_nodup : NoDup (map rg_buf (sp_regions plan));
  pf_region : forall g, In g (sp_regions plan) ->
    0 < rg_slot_bytes g /\ 0 < rg_depth rs g /\ rg_end rs g + 1023 <= sp_smem_bytes plan /\
    (rg_end rs g <= sp_mbar_off plan \/ sp_mbar_off plan + 8 * ext_n_mbars rs vp <= rg_off g);
  pf_apart : forall g h, In g (sp_regions plan) -> In h (sp_regions plan) -> rg_buf g <> rg_buf h ->
    (rg_end rs g <= rg_off h \/ rg_end rs h <= rg_off g) /\
    (rg_lo rs g + rg_depth rs g <= rg_lo rs h \/ rg_lo rs h + rg_depth rs h <= rg_lo rs g);
  pf_use : forall r bytes al, In (r, bytes, al) (prog_slot_uses vp) ->
    exists g, plan_region plan r.(ssr_buf) = Some g /\
      bytes <= rg_slot_bytes g /\ 0 < al /\ rg_slot_bytes g mod al = 0 /\ rg_off g mod al = 0 /\ 1024 mod al = 0;
  pf_ref : forall r, In r (prog_slot_refs vp) -> exists g, plan_region plan r.(ssr_buf) = Some g;
  pf_mbar8 : sp_mbar_off plan mod 8 = 0;
  pf_mbar_fit : sp_mbar_off plan + 8 * ext_n_mbars rs vp + 1023 <= sp_smem_bytes plan;
  pf_desc : ext_has_desc vp = true -> ext_desc_uniform_okb rs plan vp = true
}.

Lemma ext_plan_okb_parts : forall rs plan vp, ext_plan_okb rs plan vp = true -> plan_facts rs plan vp.
Proof.
  intros rs plan vp H. unfold ext_plan_okb in H.
  apply andb_prop in H as [H Hdesc]. apply andb_prop in H as [H Hfit]. apply andb_prop in H as [H Hm8].
  apply andb_prop in H as [H Href]. apply andb_prop in H as [H Huse]. apply andb_prop in H as [H Hap].
  apply andb_prop in H as [Hnd Hreg].
  constructor.
  - apply nat_nodupb_spec. exact Hnd.
  - intros g Hg. rewrite forallb_forall in Hreg. specialize (Hreg g Hg).
    apply andb_prop in Hreg as [Hreg Hm]. apply andb_prop in Hreg as [Hreg Hf]. apply andb_prop in Hreg as [Hs Hd].
    apply Nat.ltb_lt in Hs. apply Nat.ltb_lt in Hd. apply Nat.leb_le in Hf.
    apply orb_prop in Hm as [Hm|Hm]; apply Nat.leb_le in Hm; auto.
  - intros g h Hg Hh Hne. rewrite forallb_forall in Hap. specialize (Hap g Hg).
    rewrite forallb_forall in Hap. specialize (Hap h Hh). unfold regions_apartb in Hap.
    apply orb_prop in Hap as [E|Hap]; [apply Nat.eqb_eq in E; contradiction|].
    apply andb_prop in Hap as [A B].
    split; [apply orb_prop in A as [A|A]|apply orb_prop in B as [B|B]]; apply Nat.leb_le in A || apply Nat.leb_le in B; auto.
  - intros r bytes al Hin. rewrite forallb_forall in Huse. specialize (Huse _ Hin). unfold use_okb in Huse.
    destruct (plan_region plan r.(ssr_buf)) as [g|]; [|discriminate]. exists g. split; [reflexivity|].
    apply andb_prop in Huse as [Huse H3]. apply andb_prop in Huse as [Huse H2]. apply andb_prop in Huse as [Huse H1].
    apply andb_prop in Huse as [Huse H0].
    apply Nat.leb_le in Huse. apply Nat.ltb_lt in H0. apply Nat.eqb_eq in H1, H2, H3. auto.
  - intros r Hin. rewrite forallb_forall in Href. specialize (Href _ Hin).
    destruct (plan_region plan r.(ssr_buf)) as [g|]; [exists g; reflexivity|discriminate].
  - apply Nat.eqb_eq. exact Hm8.
  - apply Nat.leb_le. exact Hfit.
  - intros Hd. rewrite Hd in Hdesc. exact Hdesc.
Qed.

(** Every ring position of a referenced buffer is a slot of its region. *)
Theorem ext_ref_region : forall rs plan vp r, ext_plan_okb rs plan vp = true -> In r (prog_slot_refs vp) ->
  exists g, plan_region plan r.(ssr_buf) = Some g /\ In g (sp_regions plan) /\ rg_buf g = r.(ssr_buf) /\
    forall it, rg_has rs g (rs_slot_index rs r it).
Proof.
  intros rs plan vp r H Hin. pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (pf_ref _ _ _ F r Hin) as [g Hg]. destruct (find_region_spec _ _ _ Hg) as [Hgin Hb].
  exists g. split; [exact Hg|]. split; [exact Hgin|]. split; [exact Hb|].
  intros it. destruct (pf_region _ _ _ F g Hgin) as (_ & Hd & _).
  unfold rg_has, rg_lo, rg_depth, rs_slot_index in *. rewrite Hb in *.
  pose proof (Nat.mod_upper_bound (it + ssr_stage r) (rs_slot_depth rs (ssr_buf r)) ltac:(lia)). lia.
Qed.

Lemma slot_in_region : forall rs g s, rg_has rs g s -> ext_slot_off rs g s + rg_slot_bytes g <= rg_end rs g.
Proof.
  intros rs g s [H1 H2]. unfold ext_slot_off, rg_end.
  assert ((s - rg_lo rs g) * rg_slot_bytes g + rg_slot_bytes g <= rg_depth rs g * rg_slot_bytes g).
  { replace ((s - rg_lo rs g) * rg_slot_bytes g + rg_slot_bytes g) with (S (s - rg_lo rs g) * rg_slot_bytes g) by lia.
    apply Nat.mul_le_mono_r. lia. }
  lia.
Qed.

(** Distinct slot ids are disjoint byte ranges. *)
Theorem ext_slots_disjoint : forall rs plan vp g1 g2 s1 s2 x,
  ext_plan_okb rs plan vp = true -> In g1 (sp_regions plan) -> In g2 (sp_regions plan) ->
  rg_has rs g1 s1 -> rg_has rs g2 s2 -> s1 <> s2 ->
  ext_slot_off rs g1 s1 <= x < ext_slot_off rs g1 s1 + rg_slot_bytes g1 ->
  ~ (ext_slot_off rs g2 s2 <= x < ext_slot_off rs g2 s2 + rg_slot_bytes g2).
Proof.
  intros rs plan vp g1 g2 s1 s2 x H Hg1 Hg2 Hs1 Hs2 Hne Hx1 Hx2.
  pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (Nat.eq_dec (rg_buf g1) (rg_buf g2)) as [Eb|Nb].
  - pose proof (nodup_map_inj _ rg_buf _ g1 g2 (pf_nodup _ _ _ F) Hg1 Hg2 Eb) as <-.
    unfold ext_slot_off, rg_has in *. set (sb := rg_slot_bytes g1) in *. set (lo := rg_lo rs g1) in *.
    destruct (Nat.lt_ge_cases s1 s2) as [Hlt|Hge].
    + assert (S (s1 - lo) * sb <= (s2 - lo) * sb) by (apply Nat.mul_le_mono_r; lia). cbn in *. lia.
    + assert (S (s2 - lo) * sb <= (s1 - lo) * sb) by (apply Nat.mul_le_mono_r; lia). cbn in *. lia.
  - destruct (pf_apart _ _ _ F g1 g2 Hg1 Hg2 Nb) as [[A|A] _];
      pose proof (slot_in_region rs g1 s1 Hs1); pose proof (slot_in_region rs g2 s2 Hs2);
      unfold ext_slot_off in *; nia.
Qed.

(** A slot id belongs to one region only. *)
Theorem ext_slot_region_unique : forall rs plan vp g1 g2 s,
  ext_plan_okb rs plan vp = true -> In g1 (sp_regions plan) -> In g2 (sp_regions plan) ->
  rg_has rs g1 s -> rg_has rs g2 s -> g1 = g2.
Proof.
  intros rs plan vp g1 g2 s H Hg1 Hg2 Hs1 Hs2. pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (Nat.eq_dec (rg_buf g1) (rg_buf g2)) as [Eb|Nb].
  - exact (nodup_map_inj _ rg_buf _ g1 g2 (pf_nodup _ _ _ F) Hg1 Hg2 Eb).
  - destruct (pf_apart _ _ _ F g1 g2 Hg1 Hg2 Nb) as [_ [A|A]]; unfold rg_has in *; lia.
Qed.

(** No slot overlaps an mbarrier. *)
Theorem ext_slot_mbar_disjoint : forall rs plan vp g s m x,
  ext_plan_okb rs plan vp = true -> In g (sp_regions plan) -> rg_has rs g s -> m < ext_n_mbars rs vp ->
  ext_slot_off rs g s <= x < ext_slot_off rs g s + rg_slot_bytes g ->
  ~ (sp_mbar_off plan + 8 * m <= x < sp_mbar_off plan + 8 * m + 8).
Proof.
  intros rs plan vp g s m x H Hg Hs Hm Hx Hy. pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (pf_region _ _ _ F g Hg) as (_ & _ & _ & [A|A]);
    pose proof (slot_in_region rs g s Hs); unfold ext_slot_off in *; nia.
Qed.

(** *** The printed base and layout

    The kernel prints [%kc_smem_base = (dsm + 1023) & -1024] for the
    dynamic shared memory base [dsm] (a shared-window byte offset), the
    slot of buffer [b] at ring position [p] at
    [%kc_smem_base + %kc_rb<b> + p * %kc_sb<b>] and mbarrier [m] at
    [%kc_smem_base + mbar_off + 8 m]. *)
Definition ext_align_add : Z := 1023%Z.
Definition ext_align_mask : Z := (-1024)%Z.
Definition ext_aligned_base (r : Z) : Z := Z.land (r + ext_align_add) ext_align_mask.

Lemma ext_aligned_base_spec : forall r, (0 <= r)%Z ->
  ext_aligned_base r = ((r + 1023) / 1024 * 1024)%Z /\
  (r <= ext_aligned_base r <= r + 1023)%Z /\ (ext_aligned_base r mod 1024 = 0)%Z.
Proof.
  intros r Hr. unfold ext_aligned_base, ext_align_add, ext_align_mask.
  assert (E : Z.land (r + 1023) (-1024) = ((r + 1023) / 1024 * 1024)%Z).
  { change (-1024)%Z with (Z.lnot (Z.ones 10)). rewrite <- Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
    reflexivity. }
  rewrite E. split; [reflexivity|].
  pose proof (Z.div_mod (r + 1023) 1024 ltac:(lia)) as D.
  pose proof (Z.mod_pos_bound (r + 1023) 1024 ltac:(lia)) as B.
  split; [lia|]. apply Z.mod_mul. lia.
Qed.

Lemma nat_mod0_mul : forall a b, b mod a = 0 -> exists q, b = q * a.
Proof. intros a b H. exists (b / a). pose proof (Nat.div_mod_eq b a). lia. Qed.

(** The ring position of a slot ref, printed without the buffer's first slot id. *)
Definition ext_local_ix (rs : ring_spec) (ctx : option string) (r : smem_slot_ref) : ix_expr :=
  match ctx with
  | None => IxConst (r.(ssr_stage) mod rs_slot_depth rs r.(ssr_buf))
  | Some _ => IxMod (IxAdd IxIv (IxConst r.(ssr_stage))) (rs_slot_depth rs r.(ssr_buf))
  end.

Lemma ext_local_ix_sound : forall rs ctx r it,
  rs_slot_index rs r (ctx_it ctx it) = rs_slot_base rs r.(ssr_buf) + ix_eval it (ext_local_ix rs ctx r).
Proof. intros rs [iv|] r it; reflexivity. Qed.

(** The printed offset [%kc_rb<b> + p * %kc_sb<b>] of a slot ref, in every
    loop context and iteration, is the plan's offset of the slot id the
    monitor gives the ref. *)
Theorem ext_printed_slot_off : forall rs plan vp r g ctx it,
  ext_plan_okb rs plan vp = true -> In r (prog_slot_refs vp) -> plan_region plan r.(ssr_buf) = Some g ->
  rg_off g + ix_eval it (ext_local_ix rs ctx r) * rg_slot_bytes g =
  ext_slot_off rs g (rs_slot_index rs r (ctx_it ctx it)) /\
  rg_has rs g (rs_slot_index rs r (ctx_it ctx it)).
Proof.
  intros rs plan vp r g ctx it H Hin Hg.
  destruct (ext_ref_region rs plan vp r H Hin) as (g' & Hg' & _ & Hb & Hhas).
  rewrite Hg in Hg'. injection Hg' as <-. split; [|apply Hhas].
  unfold ext_slot_off, rg_lo. rewrite ext_local_ix_sound, Hb. f_equal. f_equal. lia.
Qed.

(** Every use of a slot is aligned as the op requires and fits the slot, for every launch. *)
Theorem ext_slot_aligned : forall rs plan vp r bytes al ctx it base,
  ext_plan_okb rs plan vp = true -> (0 <= base)%Z -> In (r, bytes, al) (prog_slot_uses vp) ->
  exists g, plan_region plan r.(ssr_buf) = Some g /\ bytes <= rg_slot_bytes g /\
    ((ext_aligned_base base + Z.of_nat (rg_off g + ix_eval it (ext_local_ix rs ctx r) * rg_slot_bytes g))
       mod Z.of_nat al = 0)%Z.
Proof.
  intros rs plan vp r bytes al ctx it base H Hr Hin. pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (pf_use _ _ _ F r bytes al Hin) as (g & Hg & Hby & Hal & Hsb & Hoff & H1024).
  exists g. split; [exact Hg|]. split; [exact Hby|].
  pose proof (proj2 (proj2 (ext_aligned_base_spec base Hr))) as Ha.
  apply Z.mod_divide; [lia|]. apply Z.divide_add_r.
  - apply Z.mod_divide in Ha; [|lia]. apply (Z.divide_trans _ 1024); [|exact Ha].
    destruct (nat_mod0_mul _ _ H1024) as [q Hq]. exists (Z.of_nat q).
    change 1024%Z with (Z.of_nat 1024). rewrite Hq at 1. rewrite Nat2Z.inj_mul. reflexivity.
  - destruct (nat_mod0_mul _ _ Hoff) as [q1 Hq1]. destruct (nat_mod0_mul _ _ Hsb) as [q2 Hq2].
    exists (Z.of_nat (q1 + ix_eval it (ext_local_ix rs ctx r) * q2)).
    rewrite Hq1, Hq2. lia.
Qed.

Theorem ext_mbar_aligned : forall rs plan vp base m,
  ext_plan_okb rs plan vp = true -> (0 <= base)%Z ->
  ((ext_aligned_base base + Z.of_nat (sp_mbar_off plan) + 8 * Z.of_nat m) mod 8 = 0)%Z.
Proof.
  intros rs plan vp base m H Hr. pose proof (pf_mbar8 _ _ _ (ext_plan_okb_parts _ _ _ H)) as Hm8.
  pose proof (proj2 (proj2 (ext_aligned_base_spec base Hr))) as Ha.
  apply Z.mod_divide; [lia|].
  apply Z.divide_add_r; [apply Z.divide_add_r|].
  - apply Z.mod_divide in Ha; [|lia]. apply (Z.divide_trans _ 1024); [exists 128%Z; lia|exact Ha].
  - destruct (nat_mod0_mul _ _ Hm8) as [q Hq]. exists (Z.of_nat q).
    rewrite Hq at 1. rewrite Nat2Z.inj_mul. reflexivity.
  - apply Z.divide_factor_l.
Qed.

(** Every slot and mbarrier lies inside the dynamic shared memory the kernel requests. *)
Theorem ext_inside_request : forall rs plan vp base,
  ext_plan_okb rs plan vp = true -> (0 <= base)%Z ->
  (base <= ext_aligned_base base)%Z /\
  (forall g s, In g (sp_regions plan) -> rg_has rs g s ->
     (ext_aligned_base base + Z.of_nat (ext_slot_off rs g s + rg_slot_bytes g) <=
      base + Z.of_nat (sp_smem_bytes plan))%Z) /\
  (ext_aligned_base base + Z.of_nat (sp_mbar_off plan) + 8 * Z.of_nat (ext_n_mbars rs vp) <=
   base + Z.of_nat (sp_smem_bytes plan))%Z.
Proof.
  intros rs plan vp base H Hr. pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (ext_aligned_base_spec base Hr) as (_ & Hb & _).
  split; [lia|]. split.
  - intros g s Hg Hs. destruct (pf_region _ _ _ F g Hg) as (_ & _ & Hfit & _).
    pose proof (slot_in_region rs g s Hs). lia.
  - pose proof (pf_mbar_fit _ _ _ F). lia.
Qed.

(** Distinct mbarriers are disjoint 8-byte ranges. *)
Theorem ext_mbars_disjoint : forall (mb : Z) m1 m2 x, m1 <> m2 ->
  (mb + 8 * Z.of_nat m1 <= x < mb + 8 * Z.of_nat m1 + 8)%Z -> ~ (mb + 8 * Z.of_nat m2 <= x < mb + 8 * Z.of_nat m2 + 8)%Z.
Proof. intros mb m1 m2 x Hne H1 H2. lia. Qed.

(** *** The lines of a multi-copy [cp.async] (review 029 Q2)

    Line [l] writes [cl_bytes l] bytes at [cp_clamp l u] from the slot
    pointer, where [u] is the unsigned value of its offset operand:
    [cl_base + (minui(u, cl_span - cl_bytes) & -cl_bytes)], as printed by
    [print_cp_clamp].  For every offset value the line stays in its own
    sub-range, aligned to its size ([cp_clamp_spec]); two lines of one op
    write disjoint bytes ([cp_lines_disjoint]); every sub-range lies in the
    slot ([cp_line_in_slot], with [ext_plan_okb] through [op_slot_uses]). *)
Definition cp_clamp (l : cp_line) (u : Z) : Z :=
  (Z.of_nat (cl_base l) + Z.land (Z.min u (Z.of_nat (cl_span l - cl_bytes l))) (- Z.of_nat (cl_bytes l)))%Z.

Lemma land_neg_pow2 : forall v k, (0 <= v)%Z -> (0 <= k)%Z -> Z.land v (- 2 ^ k) = (v / 2 ^ k * 2 ^ k)%Z.
Proof.
  intros v k Hv Hk.
  assert (E : (- 2 ^ k)%Z = Z.lnot (Z.ones k)) by (rewrite Z.ones_equiv; unfold Z.lnot; lia).
  rewrite E, <- Z.ldiff_land, Z.ldiff_ones_r by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Lemma cp_line_okb_parts : forall cache l, cp_line_okb cache l = true ->
  (exists k, (0 <= k <= 4)%Z /\ Z.of_nat (cl_bytes l) = (2 ^ k)%Z) /\ 0 < cl_bytes l /\ cl_bytes l <= cl_span l /\
  cl_base l mod cl_bytes l = 0.
Proof.
  intros cache l H. unfold cp_line_okb in H. apply andb_prop in H as [H Hm]. apply andb_prop in H as [H Hs].
  apply andb_prop in H as [Hb _]. apply Nat.leb_le in Hs. apply Nat.eqb_eq in Hm.
  repeat split; try assumption.
  - apply orb_prop in Hb as [Hb|Hb]; [apply orb_prop in Hb as [Hb|Hb]|]; apply Nat.eqb_eq in Hb; rewrite Hb;
      [exists 2%Z|exists 3%Z|exists 4%Z]; split; try lia; reflexivity.
  - apply orb_prop in Hb as [Hb|Hb]; [apply orb_prop in Hb as [Hb|Hb]|]; apply Nat.eqb_eq in Hb; lia.
Qed.

Theorem cp_clamp_spec : forall cache l u, cp_line_okb cache l = true -> (0 <= u)%Z ->
  (Z.of_nat (cl_base l) <= cp_clamp l u)%Z /\
  (cp_clamp l u + Z.of_nat (cl_bytes l) <= Z.of_nat (cl_base l + cl_span l))%Z /\
  (cp_clamp l u mod Z.of_nat (cl_bytes l) = 0)%Z.
Proof.
  intros cache l u H Hu. destruct (cp_line_okb_parts cache l H) as ([k [Hk Eb]] & Hpos & Hsp & Hbm).
  unfold cp_clamp. rewrite Eb.
  set (cap := Z.of_nat (cl_span l - cl_bytes l)).
  assert (Hcap : (cap = Z.of_nat (cl_span l) - 2 ^ k)%Z) by (unfold cap; rewrite Nat2Z.inj_sub by lia; lia).
  set (v := Z.min u cap).
  assert (Hv : (0 <= v <= cap)%Z) by (unfold v; lia).
  assert (Hp : (0 < 2 ^ k)%Z) by (apply Z.pow_pos_nonneg; lia).
  rewrite (land_neg_pow2 v k) by lia.
  pose proof (Z.mul_div_le v (2 ^ k) Hp) as Hd.
  assert (Hd0 : (0 <= v / 2 ^ k * 2 ^ k)%Z) by (apply Z.mul_nonneg_nonneg; [apply Z.div_pos|]; lia).
  split; [lia|]. split; [rewrite Nat2Z.inj_add; lia|].
  rewrite Z.add_mod, Z.mod_mul by lia.
  assert (Hb : (Z.of_nat (cl_base l) mod 2 ^ k = 0)%Z).
  { rewrite <- Eb. change 0%Z with (Z.of_nat 0). rewrite <- Hbm, Nat2Z.inj_mod. reflexivity. }
  rewrite Hb. reflexivity.
Qed.

Lemma cp_lines_pairwise_nth : forall ls i j a b, cp_lines_pairwiseb ls = true -> i <> j ->
  nth_error ls i = Some a -> nth_error ls j = Some b -> cp_lines_apartb a b = true.
Proof.
  induction ls as [|x ls IH]; intros i j a b H Hne Ha Hb; [destruct i; discriminate|].
  cbn in H. apply andb_prop in H as [Hx H]. rewrite forallb_forall in Hx.
  destruct i as [|i], j as [|j]; cbn in Ha, Hb.
  - contradiction.
  - injection Ha as <-. apply Hx. eapply nth_error_In. exact Hb.
  - injection Hb as <-. pose proof (Hx a (nth_error_In _ _ Ha)) as Hab. unfold cp_lines_apartb in *.
    rewrite orb_comm. exact Hab.
  - exact (IH i j a b H (fun E => Hne (f_equal S E)) Ha Hb).
Qed.

(** Two lines of one multi-copy [cp.async] never write the same byte, whatever their offset values. *)
Theorem cp_lines_disjoint : forall cache ls i j a b ua ub x,
  cp_lines_okb cache ls = true -> i <> j -> nth_error ls i = Some a -> nth_error ls j = Some b ->
  (0 <= ua)%Z -> (0 <= ub)%Z ->
  (cp_clamp a ua <= x < cp_clamp a ua + Z.of_nat (cl_bytes a))%Z ->
  ~ (cp_clamp b ub <= x < cp_clamp b ub + Z.of_nat (cl_bytes b))%Z.
Proof.
  intros cache ls i j a b ua ub x H Hne Ha Hb Hua Hub Hx Hy.
  unfold cp_lines_okb in H. apply andb_prop in H as [H Hpw]. apply andb_prop in H as [_ Hall].
  rewrite forallb_forall in Hall.
  destruct (cp_clamp_spec cache a ua (Hall a (nth_error_In _ _ Ha)) Hua) as (A1 & A2 & _).
  destruct (cp_clamp_spec cache b ub (Hall b (nth_error_In _ _ Hb)) Hub) as (B1 & B2 & _).
  pose proof (cp_lines_pairwise_nth ls i j a b Hpw Hne Ha Hb) as Hap. unfold cp_lines_apartb in Hap.
  rewrite Nat2Z.inj_add in A2, B2.
  apply orb_prop in Hap as [Hap|Hap]; apply Nat.leb_le in Hap; lia.
Qed.

Lemma cp_lines_end_ge : forall ls l, In l ls -> cl_base l + cl_span l <= cp_lines_end ls.
Proof.
  induction ls as [|x ls IH]; cbn; intros l Hl; [destruct Hl|].
  destruct Hl as [<-|Hl]; [lia|]. specialize (IH l Hl). unfold cp_lines_end in IH. lia.
Qed.

(** Every line of a multi-copy [cp.async] the plan accepts writes inside the
    op's slot, aligned to its size, for every offset value. *)
Theorem cp_line_in_slot : forall rs plan vp r ls cache l u g,
  ext_plan_okb rs plan vp = true -> In (r, cp_lines_end ls, 16) (prog_slot_uses vp) ->
  cp_lines_okb cache ls = true -> In l ls -> plan_region plan r.(ssr_buf) = Some g -> (0 <= u)%Z ->
  (0 <= cp_clamp l u)%Z /\ (cp_clamp l u + Z.of_nat (cl_bytes l) <= Z.of_nat (rg_slot_bytes g))%Z /\
  (cp_clamp l u mod Z.of_nat (cl_bytes l) = 0)%Z /\ 16 mod cl_bytes l = 0.
Proof.
  intros rs plan vp r ls cache l u g H Huse Hls Hl Hg Hu.
  destruct (pf_use _ _ _ (ext_plan_okb_parts _ _ _ H) r _ _ Huse) as (g' & Hg' & Hby & _).
  rewrite Hg in Hg'. injection Hg' as <-.
  unfold cp_lines_okb in Hls. apply andb_prop in Hls as [Hls _]. apply andb_prop in Hls as [_ Hall].
  rewrite forallb_forall in Hall. pose proof (Hall l Hl) as Hok.
  destruct (cp_clamp_spec cache l u Hok Hu) as (C1 & C2 & C3).
  pose proof (cp_lines_end_ge ls l Hl).
  split; [lia|]. split; [rewrite Nat2Z.inj_add in C2; lia|]. split; [exact C3|].
  unfold cp_line_okb in Hok. apply andb_prop in Hok as [Hok _]. apply andb_prop in Hok as [Hok _].
  apply andb_prop in Hok as [Hb _].
  apply orb_prop in Hb as [Hb|Hb]; [apply orb_prop in Hb as [Hb|Hb]|]; apply Nat.eqb_eq in Hb; rewrite Hb; reflexivity.
Qed.

(** *** Staging stores (#1697 S1): the multi-copy guardrails, for [NvvmSmemStoreN]

    An accepted [NvvmSmemStoreN] has the line checks of a multi-copy [cp.async] on its lines
    ([cp_lines_okb "ca"]), so its stores never write the same byte twice and each lies inside the slot, for every
    offset value.  Disjointness between the threads of one line is the existing trusted compute-text fact, as
    for [cp.async]. *)
Theorem smem_store_lines_disjoint : forall (words : list (nat * cp_line)) i j a b ua ub x,
  cp_lines_okb "ca" (map snd words) = true -> i <> j ->
  nth_error (map snd words) i = Some a -> nth_error (map snd words) j = Some b ->
  (0 <= ua)%Z -> (0 <= ub)%Z ->
  (cp_clamp a ua <= x < cp_clamp a ua + Z.of_nat (cl_bytes a))%Z ->
  ~ (cp_clamp b ub <= x < cp_clamp b ub + Z.of_nat (cl_bytes b))%Z.
Proof.
  intros words i j a b ua ub x H Hij Ha Hb Hua Hub Hx.
  exact (cp_lines_disjoint "ca" (map snd words) i j a b ua ub x H Hij Ha Hb Hua Hub Hx).
Qed.

Theorem smem_store_line_in_slot : forall rs plan vp r (words : list (nat * cp_line)) l u g,
  ext_plan_okb rs plan vp = true -> In (r, cp_lines_end (map snd words), 16) (prog_slot_uses vp) ->
  cp_lines_okb "ca" (map snd words) = true -> In l (map snd words) -> plan_region plan r.(ssr_buf) = Some g ->
  (0 <= u)%Z ->
  (0 <= cp_clamp l u)%Z /\ (cp_clamp l u + Z.of_nat (cl_bytes l) <= Z.of_nat (rg_slot_bytes g))%Z /\
  (cp_clamp l u mod Z.of_nat (cl_bytes l) = 0)%Z.
Proof.
  intros rs plan vp r words l u g H Hu Hls Hl Hg H0.
  destruct (cp_line_in_slot rs plan vp r (map snd words) "ca" l u g H Hu Hls Hl Hg H0) as (A & B & C & _).
  exact (conj A (conj B C)).
Qed.

(** *** Split lines (review 034)

    A split line of an accepted multi-copy [cp.async] is a 16-byte [.ca] line of
    exactly four words ([cp_split_shape]); its word [w] (printed by
    [print_cp_split_line], NvvmOps.v) writes the 4 bytes at [cp_clamp l u + 4 w].
    For [w < 4] these are 4-byte aligned, inside the line's sub-range
    ([cp_split_word_in_line]) and pairwise disjoint ([cp_split_words_disjoint]);
    with [cp_lines_disjoint] and [cp_line_in_slot] they are therefore apart from
    every other line's bytes and inside the slot. *)
Theorem cp_split_shape : forall cache ls l, cp_lines_okb cache ls = true -> In l ls -> cl_words l <> [] ->
  cl_bytes l = 16 /\ List.length (cl_words l) = 4 /\ cache = "ca"%string /\ cl_pred l = None /\
  cp_line_okb cache l = true.
Proof.
  intros cache ls l H Hl Hw. unfold cp_lines_okb in H. apply andb_prop in H as [H _].
  apply andb_prop in H as [H Hall]. apply andb_prop in H as [_ Hwd].
  rewrite forallb_forall in Hall, Hwd. pose proof (Hwd l Hl) as W. pose proof (Hall l Hl) as Ok.
  unfold cp_words_okb, cp_words_nil in W. destruct (cl_words l) as [|w ws]; [contradiction|]. cbn [orb] in W.
  apply andb_prop in W as [W Hp]. apply andb_prop in W as [W Hc]. apply andb_prop in W as [Hb Hn].
  apply Nat.eqb_eq in Hb, Hn. apply String.eqb_eq in Hc.
  destruct (cl_pred l); [discriminate|]. repeat split; assumption.
Qed.

Theorem cp_split_word_in_line : forall cache ls l u w, cp_lines_okb cache ls = true -> In l ls -> cl_words l <> [] ->
  (0 <= u)%Z -> w < 4 ->
  (Z.of_nat (cl_base l) <= cp_clamp l u + 4 * Z.of_nat w)%Z /\
  (cp_clamp l u + 4 * Z.of_nat w + 4 <= Z.of_nat (cl_base l + cl_span l))%Z /\
  ((cp_clamp l u + 4 * Z.of_nat w) mod 4 = 0)%Z.
Proof.
  intros cache ls l u w H Hl Hw Hu Hw4.
  destruct (cp_split_shape cache ls l H Hl Hw) as (Hb & _ & _ & _ & Ok).
  destruct (cp_clamp_spec cache l u Ok Hu) as (C1 & C2 & C3). rewrite Hb in C2, C3. cbn in C2, C3.
  split; [lia|]. split; [lia|].
  rewrite Z.add_mod, Z.mul_comm, Z.mod_mul by lia.
  assert (E : (cp_clamp l u mod 4 = 0)%Z).
  { destruct (Z.mod_divide (cp_clamp l u) 16 ltac:(lia)) as [D _]. destruct (D C3) as [c Hc]. rewrite Hc.
    replace (c * 16)%Z with ((c * 4) * 4)%Z by lia. apply Z.mod_mul. lia. }
  rewrite E. reflexivity.
Qed.

Lemma cp_split_words_disjoint : forall (q : Z) w1 w2 x, w1 <> w2 ->
  (q + 4 * Z.of_nat w1 <= x < q + 4 * Z.of_nat w1 + 4)%Z -> ~ (q + 4 * Z.of_nat w2 <= x < q + 4 * Z.of_nat w2 + 4)%Z.
Proof. intros q w1 w2 x Hne H1 H2. lia. Qed.

(** *** The uniform plan: premise P3a for wgmma descriptor programs *)

Definition ext_layout (rs : ring_spec) (plan : smem_plan) (vp : async_mlir_stmt) : smem_layout :=
  mk_smem_layout (ext_n_slots rs vp) (fun _ => Z.of_nat (ext_uniform_sb plan)) (ext_n_mbars rs vp).

(** The argument values of a uniform plan for a launch whose dynamic shared
    memory starts at [r] (the descriptor arguments [d1] / [d2] stay kernel
    arguments, premise P3b). *)
Definition ext_printed_args (plan : smem_plan) (r d1 d2 : Z) : smem_kernel_args :=
  mk_smem_kernel_args (ext_aligned_base r) (Z.of_nat (ext_uniform_sb plan)) d1 d2
    (ext_aligned_base r + Z.of_nat (sp_mbar_off plan)) (r + Z.of_nat (sp_smem_bytes plan)).

Definition ext_launch (plan : smem_plan) (a : smem_kernel_args) : Prop :=
  exists r d1 d2, (0 <= r)%Z /\ a = ext_printed_args plan r d1 d2.

Lemma max_list_le : forall xs n, (forall x, In x xs -> x <= n) -> max_list xs <= n.
Proof.
  induction xs as [|x xs IH]; cbn; intros n H; [lia|].
  apply Nat.max_lub; [apply H; left; reflexivity|apply IH; intros; apply H; right; assumption].
Qed.

Lemma ext_uniform_parts : forall rs plan, ext_uniform_okb rs plan = true ->
  0 < ext_uniform_sb plan /\
  forall g, In g (sp_regions plan) -> rg_slot_bytes g = ext_uniform_sb plan /\
    rg_off g = rg_lo rs g * ext_uniform_sb plan /\ rg_end rs g <= sp_mbar_off plan.
Proof.
  intros rs plan H. unfold ext_uniform_okb in H. apply andb_prop in H as [H0 H].
  split; [apply Nat.ltb_lt; exact H0|]. intros g Hg. rewrite forallb_forall in H. specialize (H g Hg).
  apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1]. apply Nat.eqb_eq in H, H1. apply Nat.leb_le in H2. auto.
Qed.

(** With a uniform plan the slot of id [s] is [%kc_smem_base + s * sb]: the
    printed layout satisfies the shared-memory slot conditions of P3a for
    every launch, so P3a is not a premise on these arguments. *)
Theorem ext_uniform_slot_address : forall rs plan vp g s r d1 d2,
  ext_plan_okb rs plan vp = true -> ext_uniform_okb rs plan = true -> In g (sp_regions plan) -> rg_has rs g s ->
  (ext_aligned_base r + Z.of_nat (ext_slot_off rs g s) = slot_address (ext_printed_args plan r d1 d2) s)%Z.
Proof.
  intros rs plan vp g s r d1 d2 _ U Hg Hs. destruct (ext_uniform_parts _ _ U) as (_ & Hu).
  destruct (Hu g Hg) as (Hsb & Hoff & _). unfold slot_address, ext_printed_args, ext_slot_off, rg_has in *.
  cbn [ka_smem_base ka_slot_bytes]. rewrite Hsb, Hoff.
  assert (E : rg_lo rs g * ext_uniform_sb plan + (s - rg_lo rs g) * ext_uniform_sb plan = s * ext_uniform_sb plan) by nia.
  rewrite E, Nat2Z.inj_mul. reflexivity.
Qed.

Theorem ext_smem_slot_args : forall rs plan vp,
  ext_plan_okb rs plan vp = true -> ext_uniform_okb rs plan = true ->
  ptx_smem_slot_args (ext_layout rs plan vp) (ext_launch plan).
Proof.
  intros rs plan vp H U a [r [d1 [d2 [Hr ->]]]]. pose proof (ext_plan_okb_parts _ _ _ H) as F.
  destruct (ext_uniform_parts _ _ U) as (Hsb & Hu).
  destruct (ext_aligned_base_spec r Hr) as (_ & Hb & Ha).
  set (sb := ext_uniform_sb plan) in *.
  (* every referenced slot id is below the mbarriers and inside the request *)
  assert (Hn : ext_n_slots rs vp * sb <= sp_mbar_off plan /\ ext_n_slots rs vp * sb + 1023 <= sp_smem_bytes plan).
  { assert (Hmax : forall n, (forall rf, In rf (prog_slot_refs vp) ->
                    (rs_slot_base rs rf.(ssr_buf) + rs_slot_depth rs rf.(ssr_buf)) * sb <= n) ->
                   ext_n_slots rs vp * sb <= n).
    { intros n Hall. unfold ext_n_slots.
      destruct (Nat.eq_dec sb 0) as [E|E]; [lia|].
      assert (max_list (map (fun r0 => rs_slot_base rs (ssr_buf r0) + rs_slot_depth rs (ssr_buf r0)) (prog_slot_refs vp))
              <= n / sb).
      { apply max_list_le. intros x Hx. apply in_map_iff in Hx as (rf & <- & Hrf).
        apply Nat.div_le_lower_bound; [exact E|]. rewrite Nat.mul_comm. apply Hall. exact Hrf. }
      pose proof (Nat.Div0.mul_div_le n sb). nia. }
    assert (Hrg : forall rf, In rf (prog_slot_refs vp) ->
                  (rs_slot_base rs rf.(ssr_buf) + rs_slot_depth rs rf.(ssr_buf)) * sb <= sp_mbar_off plan /\
                  (rs_slot_base rs rf.(ssr_buf) + rs_slot_depth rs rf.(ssr_buf)) * sb + 1023 <= sp_smem_bytes plan).
    { intros rf Hrf. destruct (pf_ref _ _ _ F rf Hrf) as [g Hg]. destruct (find_region_spec _ _ _ Hg) as [Hgin Hgb].
      destruct (Hu g Hgin) as (Hs & Ho & He). destruct (pf_region _ _ _ F g Hgin) as (_ & _ & Hfit & _).
      unfold rg_end, rg_lo, rg_depth in *. rewrite Hgb, Hs, Ho in *. nia. }
    split; [apply Hmax; intros rf Hrf; apply (proj1 (Hrg rf Hrf))|].
    enough (ext_n_slots rs vp * sb <= sp_smem_bytes plan - 1023) by (pose proof (pf_mbar_fit _ _ _ F); lia).
    apply Hmax. intros rf Hrf. pose proof (proj2 (Hrg rf Hrf)). lia. }
  destruct Hn as [Hn1 Hn2].
  assert (Ha8 : (ext_aligned_base r mod 8 = 0)%Z).
  { apply Z.mod_divide in Ha; [|lia]. apply Z.mod_divide; [lia|].
    destruct Ha as [q Hq]. exists (q * 128)%Z. lia. }
  assert (Hm : (Z.of_nat (sp_mbar_off plan) mod 8 = 0)%Z).
  { change 8%Z with (Z.of_nat 8). rewrite <- Nat2Z.inj_mod, (pf_mbar8 _ _ _ F). reflexivity. }
  assert (Hslz : (Z.of_nat (ext_n_slots rs vp) * Z.of_nat sb <= Z.of_nat (sp_mbar_off plan))%Z)
    by (rewrite <- Nat2Z.inj_mul; apply Nat2Z.inj_le; exact Hn1).
  assert (Hslz2 : (Z.of_nat (ext_n_slots rs vp) * Z.of_nat sb + 1023 <= Z.of_nat (sp_smem_bytes plan))%Z)
    by (rewrite <- Nat2Z.inj_mul; lia).
  pose proof (pf_mbar_fit _ _ _ F) as Hmf.
  unfold ext_printed_args, mbar_address, ext_layout;
    cbn [ka_smem_base ka_slot_bytes ka_mbar_base ka_smem_size sl_slots sl_slot_size sl_mbars].
  fold sb. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - lia.
  - intros s _. lia.
  - lia.
  - lia.
  - rewrite Z.add_mod by lia. rewrite Ha8, Hm. reflexivity.
  - lia.
  - left. lia.
Qed.

(** ** 5. Signature *)

Definition ext_defined (rs : ring_spec) (vp prog : async_mlir_stmt) : list string :=
  stmt_results prog ++ stmt_counters prog ++ prim_result_names prog ++ stmt_acc_defs prog ++
  ext_protocol_names rs vp.

Definition ext_kernel_args (sig : list (string * string)) (vp : async_mlir_stmt) : list (string * string) :=
  sig ++ (if ext_has_desc vp then [("%kc_desc_base", "i64"); ("%kc_desc_stride", "i64")]%string else []).

(** Every free name is a signature argument (with its type, for the
    protocol ops' operands). *)
Definition ext_sig_okb (rs : ring_spec) (sig : list (string * string)) (vp prog : async_mlir_stmt) : bool :=
  let defd := ext_defined rs vp prog in
  forallb (fun nt => existsb (String.eqb (fst nt)) defd ||
                     existsb (fun a => String.eqb (fst a) (fst nt) && String.eqb (snd a) (snd nt)) sig)
          (stmt_free prog) &&
  forallb (fun x => existsb (String.eqb x) defd || existsb (fun a => String.eqb (fst a) x) sig)
          (prim_operand_names prog).

(** ** 5b. Accumulators

    An [LaAcc arg init next out ty] of a loop with body [body]:
    - [ty] is an integer, [index] or floating type;
    - every primitive operand or result named [%v<arg>], [%v<init>],
      [%v<next>] or [%v<out>] has type [ty] (so the printed [iter_args],
      result and [scf.yield] types agree with every use);
    - [%v<init>] is a primitive result of the program, and [%v<next>] the
      result of a primitive on the top-level sequence of [body] (outside every
      branch and inner loop, so every iteration defines it);
    - [%v<arg>] and [%v<out>] are defined by the loop only ([ext_names_okb]
      puts them with every other defined name).
    The arity of [iter_args], results, types and [scf.yield] agree by
    construction of the printer ([acc_loop_print_spec]).  Dominance (an
    initial value defined before the loop, a result used after it) is left
    to the MLIR verifier, as for every other name. *)

Definition acc_ty_okb (ty : normalized_type) : bool :=
  match ty with NormalizedInteger _ _ | NormalizedIndex | NormalizedFloating _ => true | _ => false end.

Definition ty_eqb (a b : normalized_type) : bool := if normalized_type_eq_dec a b then true else false.

Lemma ty_eqb_eq : forall a b, ty_eqb a b = true -> a = b.
Proof. intros a b. unfold ty_eqb. destruct (normalized_type_eq_dec a b); [auto|discriminate]. Qed.

Definition prim_env (s : async_mlir_stmt) : list (nat * normalized_type) :=
  flat_map (fun p => primitive_operands p ++ primitive_results p) (stmt_prims s).

Fixpoint spine_prims (s : async_mlir_stmt) : list normalized_primitive :=
  match s with
  | AsyncPrim p => [p]
  | AsyncSeq a b => spine_prims a ++ spine_prims b
  | _ => []
  end.

(** #1697: the typed register values of the Group 8 ops ([mma.sync] results
    unpacked into [f32] values, [ldmatrix] results into [i32] values). *)
Definition i1_ty : normalized_type := NormalizedInteger 1 Signless.
Definition i32_ty : normalized_type := NormalizedInteger 32 Signless.
Definition f32_ty : normalized_type := NormalizedFloating Binary32.
Definition i64_ty : normalized_type := NormalizedInteger 64 Signless.

Definition op_typed_defs (op : nvvm_op) : list (nat * normalized_type) :=
  match op with
  | NvvmLdMatrixAt _ dsts _ _ _ => map (fun d => (d, i32_ty)) dsts
  | NvvmSmemLoadAt _ d _ _ => [(d, i32_ty)]
  | NvvmSmemLoadVec2At _ d0 d1 _ _ => [(d0, i32_ty); (d1, i32_ty)]
  | NvvmSmemLoadVec4At _ d0 d1 d2 d3 _ _ => [(d0, i32_ty); (d1, i32_ty); (d2, i32_ty); (d3, i32_ty)]
  | NvvmShflSyncBfly d _ _ _ _ | NvvmShflSyncIdx d _ _ _ _ | NvvmReduxSync d _ _ => [(d, i32_ty)]
  | NvvmHwEx2Approx d _ | NvvmHwRcpApprox d _ | NvvmHwTanhApprox d _ | NvvmHwRsqrtApprox d _
  | NvvmHwSinF32 d _ | NvvmHwCosF32 d _ => [(d, f32_ty)]
  | NvvmSmemDescSw128 d _ _ _ => [(d, i64_ty)]
  | NvvmMmaSyncU _ dsts _ _ _ _ _ => map (fun d => (d, f32_ty)) dsts
  | NvvmWgmmaAccRead _ _ _ d0 ds => map (fun d => (d, f32_ty)) (d0 :: ds)
  | NvvmHwExpF32 dst _ | NvvmHwDivF32 dst _ _ | NvvmShflBflyF32 dst _ _ => [(dst, f32_ty)]
  | NvvmSqrtRnF d _ => [(d, f32_ty)]
  | NvvmGlobalVecLoad _ dsts _ _ _ _ _ | NvvmSmemVecLoadAt _ dsts _ _
  | NvvmGlobalSelectVecLoad4 _ dsts _ _ _ _ _ _ _ _ _ _ => map (fun d => (d, f32_ty)) dsts
  | NvvmGlobalAligned16 _ d _ _ _ => [(d, i1_ty)]
  | NvvmClusterCtaRankReg d => [(d, i32_ty)]
  | _ => []
  end.

Definition op_typed_uses (op : nvvm_op) : list (nat * normalized_type) :=
  match op with
  | NvvmMmaSyncU _ _ a b c _ _ => map (fun x => (x, i32_ty)) (a ++ b) ++ map (fun x => (x, f32_ty)) c
  | NvvmGlobalPtr _ mref mty _ off => [(mref, mty); (off, i64_ty)]
  | NvvmGlobalVecStore _ vals mref mty _ ix _ => map (fun x => (x, f32_ty)) vals ++ [(mref, mty); (ix, NormalizedIndex)]
  | NvvmGlobalVecLoad _ _ mref mty _ ix _ => [(mref, mty); (ix, NormalizedIndex)]
  | NvvmGlobalSelectVecLoad4 _ _ c_hi c_lo m0 m1 m2 m3 mty _ ix _ =>
      [(c_hi, i1_ty); (c_lo, i1_ty); (m0, mty); (m1, mty); (m2, mty); (m3, mty); (ix, NormalizedIndex)]
  | NvvmGlobalAligned16 _ _ mref mty _ => [(mref, mty)]
  | NvvmSmemStoreN _ _ w0 ws => map (fun w => (fst w, i32_ty)) (smem_store_words w0 ws)
  | NvvmHwExpF32 _ src | NvvmShflBflyF32 _ src _ => [(src, f32_ty)]
  | NvvmHwDivF32 _ num den => [(num, f32_ty); (den, f32_ty)]
  | NvvmSmemVecStoreN _ _ w0 ws => flat_map (fun w => map (fun v => (v, f32_ty)) (fst w)) (smem_vec_store_words w0 ws)
  | NvvmSqrtRnF _ s => [(s, f32_ty)]
  | NvvmTmapPtr _ mref => [(mref, NormalizedMemref 32 GlobalSpace [Some 32%Z] NormalizedIdentity)]
  | NvvmSmemDescSw128 _ _ off _ => [(off, i64_ty)]
  | NvvmWgmmaMmaAsyncDesc _ da db _ _ _ _ _ _ _ _ => [(da, i64_ty); (db, i64_ty)]
  | NvvmWgmmaMmaAsyncRs _ _ a0 a1 a2 a3 db one _ _ _ _ =>
      [(a0, i32_ty); (a1, i32_ty); (a2, i32_ty); (a3, i32_ty); (db, i64_ty); (one, i32_ty)]
  | NvvmShflSyncBfly _ mask val off cl | NvvmShflSyncIdx _ mask val off cl => [(mask, i32_ty); (val, i32_ty); (off, i32_ty); (cl, i32_ty)]
  | NvvmHwEx2Approx _ src | NvvmHwRcpApprox _ src | NvvmHwTanhApprox _ src | NvvmHwRsqrtApprox _ src
  | NvvmHwSinF32 _ src | NvvmHwCosF32 _ src => [(src, f32_ty)]
  | NvvmReduxSync _ src _ => [(src, i32_ty)]
  | NvvmStMatrixAt _ srcs _ _ _ => map (fun v => (v, i32_ty)) srcs
  | NvvmSmemStoreVec2At _ v0 v1 _ _ => [(v0, f32_ty); (v1, f32_ty)]
  | NvvmSmemStoreVec4At _ v0 v1 v2 v3 _ _ => [(v0, i32_ty); (v1, i32_ty); (v2, i32_ty); (v3, i32_ty)]
  | NvvmSmemStoreVec2N _ _ w0 ws =>
      flat_map (fun x => [(fst (fst x), f32_ty); (snd (fst x), f32_ty)]) (w0 :: ws)
  | NvvmSmemStoreVec4N _ _ w0 ws =>
      flat_map (fun x => let '(v0, v1, v2, v3) := fst x in
        [(v0, i32_ty); (v1, i32_ty); (v2, i32_ty); (v3, i32_ty)]) (w0 :: ws)
  | NvvmSmemStoreCondN _ cond _ w0 ws =>
      (cond, NormalizedInteger 1 Signless) :: map (fun w => (fst w, i32_ty)) (smem_store_words w0 ws)
  | _ => []
  end.

Definition la_typed (ia : list loop_arg) : list (nat * normalized_type) :=
  flat_map (fun a => match a with LaAcc arg init nx out ty => [(arg, ty); (init, ty); (nx, ty); (out, ty)]
                                 | LaCounter _ _ | LaWgAcc _ _ _ _ _ _ => [] end) ia.

Definition br_typed (rs : list br_res) : list (nat * normalized_type) :=
  flat_map (fun r => [(br_then r, br_ty r); (br_else r, br_ty r); (br_out r, br_ty r)]) rs.

(** Values a statement defines, with their types: primitive results, Group 8
    op results, accumulator block arguments and results, branch results. *)
Fixpoint stmt_typed_defs (s : async_mlir_stmt) : list (nat * normalized_type) :=
  match s with
  | AsyncPrim p => primitive_results p
  | AsyncNvvm op => op_typed_defs op
  | AsyncFor _ _ _ _ ia body =>
      flat_map (fun a => match a with LaAcc arg _ _ out ty => [(arg, ty); (out, ty)]
                                     | LaCounter _ _ | LaWgAcc _ _ _ _ _ _ => [] end) ia ++
      stmt_typed_defs body
  | AsyncRoleIf _ _ _ t e | AsyncBranchIf _ t e =>
      stmt_typed_defs t ++ match e with Some e => stmt_typed_defs e | None => [] end
  | AsyncSeq a b => stmt_typed_defs a ++ stmt_typed_defs b
  | AsyncLocalIf _ body => stmt_typed_defs body
  | AsyncBranchIfV _ rs t e => map (fun r => (br_out r, br_ty r)) rs ++ stmt_typed_defs t ++ stmt_typed_defs e
  | _ => []
  end.

(** Values defined on the top-level sequence of a body: by every iteration. *)
Fixpoint spine_typed_defs (s : async_mlir_stmt) : list (nat * normalized_type) :=
  match s with
  | AsyncPrim p => primitive_results p
  | AsyncNvvm op => op_typed_defs op
  | AsyncSeq a b => spine_typed_defs a ++ spine_typed_defs b
  | AsyncBranchIfV _ rs _ _ => map (fun r => (br_out r, br_ty r)) rs
  | _ => []
  end.

Fixpoint stmt_brs (s : async_mlir_stmt) : list br_res :=
  match s with
  | AsyncFor _ _ _ _ _ body | AsyncLocalIf _ body => stmt_brs body
  | AsyncRoleIf _ _ _ t e | AsyncBranchIf _ t e =>
      stmt_brs t ++ match e with Some e => stmt_brs e | None => [] end
  | AsyncSeq a b => stmt_brs a ++ stmt_brs b
  | AsyncBranchIfV _ rs t e => rs ++ stmt_brs t ++ stmt_brs e
  | _ => []
  end.

Fixpoint stmt_las (s : async_mlir_stmt) : list loop_arg :=
  match s with
  | AsyncFor _ _ _ _ ia body => ia ++ stmt_las body
  | AsyncLocalIf _ body => stmt_las body
  | AsyncRoleIf _ _ _ t e | AsyncBranchIf _ t e =>
      stmt_las t ++ match e with Some e => stmt_las e | None => [] end
  | AsyncSeq a b => stmt_las a ++ stmt_las b
  | AsyncBranchIfV _ _ t e => stmt_las t ++ stmt_las e
  | _ => []
  end.

(** Every typed occurrence of a value: primitive operands and results, Group 8
    operands and results, accumulators and branch results. *)
Definition typed_env (prog : async_mlir_stmt) : list (nat * normalized_type) :=
  prim_env prog ++ flat_map (fun op => op_typed_defs op ++ op_typed_uses op) (async_mlir_nvvm_ops prog) ++
  la_typed (stmt_las prog) ++ br_typed (stmt_brs prog).

Definition defines_in (ds : list (nat * normalized_type)) (n : nat) : bool :=
  existsb (fun r => Nat.eqb (fst r) n) ds.

Definition env_agrees (prog : async_mlir_stmt) (ns : list nat) (ty : normalized_type) : bool :=
  forallb (fun e => negb (existsb (Nat.eqb (fst e)) ns) || ty_eqb (snd e) ty) (typed_env prog).

(** #1697, S1 (review 041 D1): the [wgmma] accumulators.  A use [(name, n, group)] is an accumulator name of
    a [wgmma] (its input and its result), of an [NvvmWgmmaAccZero] or [NvvmWgmmaAccRead], or of an [LaWgAcc]. *)
Definition wgu : Type := (string * nat * nat)%type.
Definition wgu_eqb (a b : wgu) : bool :=
  String.eqb (fst (fst a)) (fst (fst b)) && Nat.eqb (snd (fst a)) (snd (fst b)) && Nat.eqb (snd a) (snd b).

Definition op_wg_uses (op : nvvm_op) : list wgu :=
  match op with
  | NvvmWgmmaMmaAsync acc _ _ _ n _ _ _ _
  | NvvmWgmmaMmaAsyncBf16 acc _ _ _ n _ _ _ _
  | NvvmWgmmaMmaAsyncFp8 acc _ _ _ n _ _ _ _
  | NvvmWgmmaMmaAsyncFp16 acc _ _ _ n _ _ _ _
  | NvvmWgmmaMmaAsyncFp8Fmt _ _ acc _ _ _ n _ _ _ _
  | NvvmWgmmaMmaAsyncDesc acc _ _ _ _ _ n _ _ _ _
  | NvvmWgmmaMmaAsyncRs _ acc _ _ _ _ _ _ _ _ n _ => [(arr_acc_ssa acc, n, arr_reg_group acc); (arr_dst_ssa acc, n, arr_reg_group acc)]
  | NvvmWgmmaAccZero d n g => [(d, n, g)]
  | NvvmWgmmaAccRead src n g _ _ => [(src, n, g)]
  | _ => []
  end.
Definition la_wg_uses (a : loop_arg) : list wgu :=
  match a with LaWgAcc arg init nx out n g => [(arg, n, g); (init, n, g); (nx, n, g); (out, n, g)] | _ => [] end.
Definition stmt_wg_uses (prog : async_mlir_stmt) : list wgu :=
  flat_map op_wg_uses (async_mlir_nvvm_ops prog) ++ flat_map la_wg_uses (stmt_las prog).

Definition op_wg_zero (op : nvvm_op) : list wgu :=
  match op with NvvmWgmmaAccZero d n g => [(d, n, g)] | _ => [] end.
Definition wg_zero_defs (prog : async_mlir_stmt) : list wgu := flat_map op_wg_zero (async_mlir_nvvm_ops prog).

(** The [wgmma] results on the top-level sequence of a body: defined by every iteration. *)
Fixpoint spine_wg_defs (s : async_mlir_stmt) : list wgu :=
  match s with
  | AsyncNvvm (NvvmWgmmaMmaAsync acc _ _ _ n _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncBf16 acc _ _ _ n _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp8 acc _ _ _ n _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp16 acc _ _ _ n _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncFp8Fmt _ _ acc _ _ _ n _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncDesc acc _ _ _ _ _ n _ _ _ _)
  | AsyncNvvm (NvvmWgmmaMmaAsyncRs _ acc _ _ _ _ _ _ _ _ n _) => [(arr_dst_ssa acc, n, arr_reg_group acc)]
  | AsyncSeq a b => spine_wg_defs a ++ spine_wg_defs b
  | _ => []
  end.

(** An [LaWgAcc arg init next out n group] of a loop with body [body] in a program with uses [U] and zero
    definitions [Z]: [n] is positive and even; every use of its four names is at [(n, group)] (one carry, one
    group, the [wgmma]'s [n]); [init] is an [NvvmWgmmaAccZero] at [(n, group)]; [next] is a [wgmma] result at
    [(n, group)] on the body's top-level sequence. *)
Definition wgacc_check (U Z : list wgu) (body : async_mlir_stmt) (a : loop_arg) : bool :=
  match a with
  | LaWgAcc arg init nx out n g =>
      Nat.ltb 0 n && Nat.even n &&
      forallb (fun u => negb (existsb (String.eqb (fst (fst u))) [arg; init; nx; out]) ||
                        (Nat.eqb (snd (fst u)) n && Nat.eqb (snd u) g)) U &&
      existsb (wgu_eqb (init, n, g)) Z && existsb (wgu_eqb (nx, n, g)) (spine_wg_defs body)
  | _ => true
  end.

Definition acc_okb (prog body : async_mlir_stmt) (a : loop_arg) : bool :=
  match a with
  | LaCounter _ _ => true
  | LaAcc arg init nx out ty =>
      acc_ty_okb ty && env_agrees prog [arg; init; nx; out] ty &&
      defines_in (stmt_typed_defs prog) init && defines_in (spine_typed_defs body) nx
  | LaWgAcc _ _ _ _ _ _ => wgacc_check (stmt_wg_uses prog) (wg_zero_defs prog) body a
  end.

(** Review 031 Q5: a result of a value-yielding branch.  Its type is scalar,
    every typed occurrence of its three values agrees with it, and both
    yielded values are defined in the program.  Both arms exist and each
    result has one yielded value per arm by construction of [br_res]. *)
Definition br_okb (prog : async_mlir_stmt) (r : br_res) : bool :=
  acc_ty_okb (br_ty r) && env_agrees prog [br_then r; br_else r; br_out r] (br_ty r) &&
  defines_in (stmt_typed_defs prog) (br_then r) && defines_in (stmt_typed_defs prog) (br_else r).

Fixpoint ext_accs_go (prog s : async_mlir_stmt) : bool :=
  match s with
  | AsyncFor _ _ _ _ ia body => forallb (acc_okb prog body) ia && ext_accs_go prog body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => ext_accs_go prog tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) => ext_accs_go prog tb && ext_accs_go prog eb
  | AsyncSeq a b => ext_accs_go prog a && ext_accs_go prog b
  | AsyncLocalIf _ body => ext_accs_go prog body
  | AsyncBranchIfV _ rs tb eb => forallb (br_okb prog) rs && ext_accs_go prog tb && ext_accs_go prog eb
  | _ => true
  end.

Definition ext_accs_okb (prog : async_mlir_stmt) : bool := ext_accs_go prog prog.

Lemma defines_in_spec : forall ds n, defines_in ds n = true -> exists t, In (n, t) ds.
Proof.
  intros ds n H. unfold defines_in in H. apply existsb_exists in H as [[m t] [Hm Heq]].
  cbn in Heq. apply Nat.eqb_eq in Heq. subst m. eauto.
Qed.

Lemma env_agrees_spec : forall prog ns ty, env_agrees prog ns ty = true ->
  forall n t, In (n, t) (typed_env prog) -> In n ns -> t = ty.
Proof.
  intros prog ns ty He n t Hin Hn. unfold env_agrees in He. rewrite forallb_forall in He.
  specialize (He _ Hin). cbn [fst snd] in He.
  apply orb_prop in He as [He|He]; [|exact (ty_eqb_eq _ _ He)].
  apply negb_true_iff in He. exfalso.
  assert (existsb (Nat.eqb n) ns = true)
    by (apply existsb_exists; exists n; split; [exact Hn|apply Nat.eqb_refl]).
  congruence.
Qed.

Theorem acc_okb_spec : forall prog body arg init nx out ty,
  acc_okb prog body (LaAcc arg init nx out ty) = true ->
  acc_ty_okb ty = true /\
  (forall n t, In (n, t) (typed_env prog) -> In n [arg; init; nx; out] -> t = ty) /\
  (exists t, In (init, t) (stmt_typed_defs prog)) /\
  (exists t, In (nx, t) (spine_typed_defs body)).
Proof.
  intros prog body arg init nx out ty H. cbn [acc_okb] in H.
  apply andb_prop in H as [H Hn]. apply andb_prop in H as [H Hi]. apply andb_prop in H as [Ht He].
  exact (conj Ht (conj (env_agrees_spec _ _ _ He) (conj (defines_in_spec _ _ Hi) (defines_in_spec _ _ Hn)))).
Qed.

Theorem br_okb_spec : forall prog r,
  br_okb prog r = true ->
  acc_ty_okb (br_ty r) = true /\
  (forall n t, In (n, t) (typed_env prog) -> In n [br_then r; br_else r; br_out r] -> t = br_ty r) /\
  (exists t, In (br_then r, t) (stmt_typed_defs prog)) /\
  (exists t, In (br_else r, t) (stmt_typed_defs prog)).
Proof.
  intros prog r H. unfold br_okb in H.
  apply andb_prop in H as [H Hn]. apply andb_prop in H as [H Hi]. apply andb_prop in H as [Ht He].
  exact (conj Ht (conj (env_agrees_spec _ _ _ He) (conj (defines_in_spec _ _ Hi) (defines_in_spec _ _ Hn)))).
Qed.

(** ** 5c. Fast name checks (#1697, G6)

    [ext_names_okb] and [ext_sig_okb] compare every pair of names: a 14k-line
    kernel defines about 12k names, which takes seconds.  The validator runs
    the same checks through balanced string sets ([SS], MSetAVL) and proves
    that each fast check implies the slow one ([ext_names_fastb_okb],
    [ext_sig_fastb_okb]). *)
Module SS := MSetAVL.Make String_as_OT.

Definition ss_of (xs : list string) : SS.t := fold_left (fun s x => SS.add x s) xs SS.empty.

Lemma ss_of_go : forall xs s x, SS.In x (fold_left (fun s x => SS.add x s) xs s) <-> SS.In x s \/ In x xs.
Proof.
  induction xs as [|y xs IH]; intros s x; cbn; [tauto|].
  rewrite IH, SS.add_spec. intuition (subst; auto).
Qed.

Lemma ss_of_spec : forall xs x, SS.mem x (ss_of xs) = true <-> In x xs.
Proof.
  intros xs x. rewrite SS.mem_spec. unfold ss_of. rewrite ss_of_go.
  split; [intros [H|H]; [apply SS.empty_spec in H; contradiction|exact H]|auto].
Qed.

Fixpoint nodup_fast_go (seen : SS.t) (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (SS.mem x seen) && nodup_fast_go (SS.add x seen) rest
  end.

Lemma nodup_fast_go_spec : forall xs seen, nodup_fast_go seen xs = true ->
  NoDup xs /\ forall x, In x xs -> ~ SS.In x seen.
Proof.
  induction xs as [|x xs IH]; intros seen H; cbn in H; [split; [constructor|intros _ []]|].
  apply andb_prop in H as [Hn H]. apply negb_true_iff in Hn. destruct (IH _ H) as [Hd Hs].
  split.
  - constructor; [|exact Hd]. intros Hin. apply (Hs x Hin). apply SS.add_spec. left. reflexivity.
  - intros y [<-|Hy] Hy'.
    + apply SS.mem_spec in Hy'. congruence.
    + apply (Hs y Hy). apply SS.add_spec. right. exact Hy'.
Qed.

Lemma str_nodupb_of_NoDup : forall xs, NoDup xs -> str_nodupb xs = true.
Proof.
  induction xs as [|x xs IH]; intros H; [reflexivity|]. inversion H; subst. cbn.
  rewrite (IH H3), andb_true_r. apply negb_true_iff.
  destruct (existsb (String.eqb x) xs) eqn:E; [|reflexivity].
  apply existsb_exists in E as [y [Hy Ey]]. apply String.eqb_eq in Ey. subst. contradiction.
Qed.

Definition nodup_fastb (xs : list string) : bool := nodup_fast_go SS.empty xs.

Lemma nodup_fastb_okb : forall xs, nodup_fastb xs = true -> str_nodupb xs = true.
Proof. intros xs H. apply str_nodupb_of_NoDup. exact (proj1 (nodup_fast_go_spec _ _ H)). Qed.

Definition disjoint_fastb (xs ys : list string) : bool :=
  let s := ss_of ys in forallb (fun x => negb (SS.mem x s)) xs.

Lemma disjoint_fastb_okb : forall xs ys, disjoint_fastb xs ys = true -> str_disjointb xs ys = true.
Proof.
  intros xs ys H. unfold disjoint_fastb in H. unfold str_disjointb. rewrite forallb_forall in H |- *.
  intros x Hx. specialize (H x Hx). apply negb_true_iff in H. apply negb_true_iff.
  destruct (existsb (String.eqb x) ys) eqn:E; [|reflexivity].
  apply existsb_exists in E as [y [Hy Ey]]. apply String.eqb_eq in Ey. subst.
  apply ss_of_spec in Hy. congruence.
Qed.

(** The prefixes [q] of [x] with [x = q ++ "_" ++ rest]. *)
Fixpoint us_prefixes (x : string) : list string :=
  match x with
  | EmptyString => []
  | String c r =>
      let rest := map (String c) (us_prefixes r) in
      if Ascii.eqb c "_"%char then EmptyString :: rest else rest
  end.

Lemma prefix_app_ex : forall a x, String.prefix a x = true -> exists r, x = (a ++ r)%string.
Proof.
  induction a as [|c a IH]; intros x H; [exists x; reflexivity|].
  destruct x as [|c' x]; [discriminate|]. cbn [String.prefix] in H.
  destruct (Ascii.ascii_dec c c') as [E|E]; [|discriminate]. subst c'.
  destruct (IH x H) as [r ->]. exists r. reflexivity.
Qed.

Lemma us_prefixes_app : forall b r, In b (us_prefixes (b ++ String "_"%char r)).
Proof.
  induction b as [|c b IH]; intros r; cbn [append us_prefixes].
  - rewrite Ascii.eqb_refl. left. reflexivity.
  - assert (Hm : In (String c b) (map (String c) (us_prefixes (b ++ String "_"%char r)))) by (apply in_map, IH).
    destruct (Ascii.eqb c "_"%char); [right|]; exact Hm.
Qed.

Lemma us_prefixes_spec : forall b x, String.prefix (b ++ "_") x = true -> In b (us_prefixes x).
Proof.
  intros b x H. destruct (prefix_app_ex _ _ H) as [r ->].
  assert (E : forall b, ((b ++ "_") ++ r)%string = (b ++ String "_"%char r)%string)
    by (induction b0 as [|c b0 IHb]; [reflexivity|cbn; rewrite IHb; reflexivity]).
  rewrite E. apply us_prefixes_app.
Qed.

Definition prefix_fastb (bases defs : list string) : bool :=
  let s := ss_of bases in
  forallb (fun x => negb (existsb (fun q => SS.mem q s) (us_prefixes x))) defs.

Lemma prefix_fastb_okb : forall bases defs, prefix_fastb bases defs = true ->
  forallb (fun x => forallb (fun b => negb (String.prefix (b ++ "_")%string x)) bases) defs = true.
Proof.
  intros bases defs H. unfold prefix_fastb in H. rewrite forallb_forall in H |- *. intros x Hx.
  specialize (H x Hx). apply negb_true_iff in H. apply forallb_forall. intros b Hb.
  apply negb_true_iff. destruct (String.prefix (b ++ "_") x) eqn:E; [|reflexivity].
  exfalso. apply us_prefixes_spec in E.
  assert (existsb (fun q => SS.mem q (ss_of bases)) (us_prefixes x) = true)
    by (apply existsb_exists; exists b; split; [exact E|apply ss_of_spec; exact Hb]).
  congruence.
Qed.

Definition ext_names_fastb (rs : ring_spec) (sig : list (string * string)) (vp prog : async_mlir_stmt) : bool :=
  let defs := (ext_user_defs sig prog ++ counter_derived (stmt_counters prog))%list in
  nodup_fastb defs &&
  disjoint_fastb defs (ext_protocol_names rs vp) &&
  forallb (fun x => forallb (fun p => negb (String.prefix p x)) ext_reserved_prefixes) defs &&
  prefix_fastb (ext_derived_bases rs vp prog) (ext_user_defs sig prog).

Lemma ext_names_fastb_okb : forall rs sig vp prog,
  ext_names_fastb rs sig vp prog = true -> ext_names_okb rs sig vp prog = true.
Proof.
  intros rs sig vp prog H. unfold ext_names_fastb in H. unfold ext_names_okb.
  apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  rewrite (nodup_fastb_okb _ H1), (disjoint_fastb_okb _ _ H2), H3, (prefix_fastb_okb _ _ H4). reflexivity.
Qed.

Definition ext_sig_fastb (rs : ring_spec) (sig : list (string * string)) (vp prog : async_mlir_stmt) : bool :=
  let ds := ss_of (ext_defined rs vp prog) in
  forallb (fun nt => SS.mem (fst nt) ds ||
                     existsb (fun a => String.eqb (fst a) (fst nt) && String.eqb (snd a) (snd nt)) sig)
          (stmt_free prog) &&
  forallb (fun x => SS.mem x ds || existsb (fun a => String.eqb (fst a) x) sig) (prim_operand_names prog).

Lemma ss_mem_existsb : forall xs x, SS.mem x (ss_of xs) = true -> existsb (String.eqb x) xs = true.
Proof.
  intros xs x H. apply ss_of_spec in H. apply existsb_exists. exists x. split; [exact H|apply String.eqb_refl].
Qed.

Lemma ext_sig_fastb_okb : forall rs sig vp prog,
  ext_sig_fastb rs sig vp prog = true -> ext_sig_okb rs sig vp prog = true.
Proof.
  intros rs sig vp prog H. unfold ext_sig_fastb in H. unfold ext_sig_okb.
  apply andb_prop in H as [H1 H2]. apply andb_true_intro. split.
  - rewrite forallb_forall in H1 |- *. intros nt Hnt. specialize (H1 nt Hnt).
    apply orb_prop in H1 as [H|H]; apply orb_true_intro; [left; apply ss_mem_existsb; exact H|right; exact H].
  - rewrite forallb_forall in H2 |- *. intros x Hx. specialize (H2 x Hx).
    apply orb_prop in H2 as [H|H]; apply orb_true_intro; [left; apply ss_mem_existsb; exact H|right; exact H].
Qed.

(** ** 6. The validator *)

(** *** The accumulator checks through balanced sets of value numbers (#1697, G6)

    [ext_accs_okb] scans the whole typed environment for every loop-carried value and every branch result,
    which is quadratic on the 30k-value Tf32MmaGemm composite.  [ext_accs_fastb] checks the same facts with
    [NS] (MSetAVL over [nat]): the claimed values of each type in one set per type ([claim_groups]), one pass
    of the environment against them ([env_groups_okb]), and the defined values in sets.  It implies
    [ext_accs_okb] ([ext_accs_fastb_okb]) for any grouping, so the grouping needs no proof. *)
Module NS := MSetAVL.Make Nat_as_OT.
Definition ns_of (xs : list nat) : NS.t := fold_left (fun s x => NS.add x s) xs NS.empty.

Lemma ns_of_go : forall xs s x, NS.In x (fold_left (fun s x => NS.add x s) xs s) <-> NS.In x s \/ In x xs.
Proof.
  induction xs as [|y xs IH]; intros s x; cbn; [tauto|].
  rewrite IH, NS.add_spec. intuition (subst; auto).
Qed.

Lemma ns_of_spec : forall xs x, NS.mem x (ns_of xs) = true <-> In x xs.
Proof.
  intros xs x. rewrite NS.mem_spec. unfold ns_of. rewrite ns_of_go.
  split; [intros [H|H]; [apply NS.empty_spec in H; contradiction|exact H]|auto].
Qed.

Lemma ns_defines_in : forall ds n, NS.mem n (ns_of (map fst ds)) = true -> defines_in ds n = true.
Proof.
  intros ds n H. apply ns_of_spec in H. apply in_map_iff in H as [[m t] [Hm Hin]]. cbn in Hm. subst m.
  unfold defines_in. apply existsb_exists. exists (n, t). split; [exact Hin|apply Nat.eqb_refl].
Qed.

Definition claim_of_la (a : loop_arg) : list (normalized_type * list nat) :=
  match a with LaAcc arg init nx out ty => [(ty, [arg; init; nx; out])] | LaCounter _ _ | LaWgAcc _ _ _ _ _ _ => [] end.
Definition acc_claims (prog : async_mlir_stmt) : list (normalized_type * list nat) :=
  flat_map claim_of_la (stmt_las prog) ++ map (fun r => (br_ty r, [br_then r; br_else r; br_out r])) (stmt_brs prog).
Fixpoint add_claim (ty : normalized_type) (ids : list nat) (gs : list (normalized_type * NS.t))
    : list (normalized_type * NS.t) :=
  match gs with
  | [] => [(ty, ns_of ids)]
  | g :: r => if ty_eqb (fst g) ty then (fst g, fold_left (fun s x => NS.add x s) ids (snd g)) :: r
              else g :: add_claim ty ids r
  end.
Definition claim_groups (prog : async_mlir_stmt) : list (normalized_type * NS.t) :=
  fold_left (fun gs c => add_claim (fst c) (snd c) gs) (acc_claims prog) [].

Definition env_groups_okb (prog : async_mlir_stmt) (gs : list (normalized_type * NS.t)) : bool :=
  forallb (fun e : nat * normalized_type =>
             forallb (fun g => negb (NS.mem (fst e) (snd g)) || ty_eqb (snd e) (fst g)) gs) (typed_env prog).
Definition ids_claimed (gs : list (normalized_type * NS.t)) (ids : list nat) (ty : normalized_type) : bool :=
  existsb (fun g => ty_eqb (fst g) ty && forallb (fun n => NS.mem n (snd g)) ids) gs.

Lemma ids_claimed_agrees : forall prog gs ids ty, env_groups_okb prog gs = true -> ids_claimed gs ids ty = true ->
  env_agrees prog ids ty = true.
Proof.
  intros prog gs ids ty He Hc. unfold ids_claimed in Hc. apply existsb_exists in Hc as [g [Hg Hgt]].
  apply andb_prop in Hgt as [Ht Hall]. apply ty_eqb_eq in Ht. rewrite forallb_forall in Hall.
  unfold env_agrees. apply forallb_forall. intros e He'. unfold env_groups_okb in He. rewrite forallb_forall in He.
  specialize (He e He'). rewrite forallb_forall in He. specialize (He g Hg). cbv beta in He.
  destruct (existsb (Nat.eqb (fst e)) ids) eqn:Ei; [|reflexivity]. cbn.
  apply existsb_exists in Ei as [n [Hn Hne]]. apply Nat.eqb_eq in Hne.
  pose proof (Hall _ Hn) as Hm. cbv beta in Hm. rewrite Hne in He. rewrite Hm in He. cbn in He.
  rewrite <- Ht. exact He.
Qed.

Definition acc_fokb (gs : list (normalized_type * NS.t)) (D B : NS.t) (a : loop_arg) : bool :=
  match a with
  | LaCounter _ _ => true
  | LaAcc arg init nx out ty => acc_ty_okb ty && ids_claimed gs [arg; init; nx; out] ty && NS.mem init D && NS.mem nx B
  | LaWgAcc _ _ _ _ _ _ => false
  end.
Definition br_fokb (gs : list (normalized_type * NS.t)) (D : NS.t) (r : br_res) : bool :=
  acc_ty_okb (br_ty r) && ids_claimed gs [br_then r; br_else r; br_out r] (br_ty r) &&
  NS.mem (br_then r) D && NS.mem (br_else r) D.

(** A loop's argument: a [wgmma] accumulator by [wgacc_check] on the program's uses [U] and zero definitions [Z],
    the others by [acc_fokb]. *)
Definition la_fokb (gs : list (normalized_type * NS.t)) (U Z : list wgu) (D B : NS.t) (body : async_mlir_stmt)
    (a : loop_arg) : bool :=
  match a with LaWgAcc _ _ _ _ _ _ => wgacc_check U Z body a | _ => acc_fokb gs D B a end.

Fixpoint ext_accs_fgo (gs : list (normalized_type * NS.t)) (U Z : list wgu) (D : NS.t) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncFor _ _ _ _ ia body =>
      let B := ns_of (map fst (spine_typed_defs body)) in forallb (la_fokb gs U Z D B body) ia && ext_accs_fgo gs U Z D body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => ext_accs_fgo gs U Z D tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) => ext_accs_fgo gs U Z D tb && ext_accs_fgo gs U Z D eb
  | AsyncSeq a b => ext_accs_fgo gs U Z D a && ext_accs_fgo gs U Z D b
  | AsyncLocalIf _ body => ext_accs_fgo gs U Z D body
  | AsyncBranchIfV _ rs tb eb => forallb (br_fokb gs D) rs && ext_accs_fgo gs U Z D tb && ext_accs_fgo gs U Z D eb
  | _ => true
  end.

Definition ext_accs_fastb (prog : async_mlir_stmt) : bool :=
  let gs := claim_groups prog in
  env_groups_okb prog gs && ext_accs_fgo gs (stmt_wg_uses prog) (wg_zero_defs prog) (ns_of (map fst (stmt_typed_defs prog))) prog.

Lemma ext_accs_fgo_go : forall prog gs, env_groups_okb prog gs = true -> forall s,
  ext_accs_fgo gs (stmt_wg_uses prog) (wg_zero_defs prog) (ns_of (map fst (stmt_typed_defs prog))) s = true ->
  ext_accs_go prog s = true.
Proof.
  intros prog gs He.
  assert (A : forall body a, la_fokb gs (stmt_wg_uses prog) (wg_zero_defs prog) (ns_of (map fst (stmt_typed_defs prog)))
    (ns_of (map fst (spine_typed_defs body))) body a = true -> acc_okb prog body a = true).
  { intros body [k i|arg init nx out ty|arg init nx out n g] H; [reflexivity| |exact H]. cbn in H |- *.
    apply andb_prop in H as [H Hn]. apply andb_prop in H as [H Hi]. apply andb_prop in H as [Ht Hc].
    rewrite Ht, (ids_claimed_agrees prog gs _ _ He Hc), (ns_defines_in _ _ Hi), (ns_defines_in _ _ Hn). reflexivity. }
  assert (R : forall r, br_fokb gs (ns_of (map fst (stmt_typed_defs prog))) r = true -> br_okb prog r = true).
  { intros r H. unfold br_fokb in H. unfold br_okb.
    apply andb_prop in H as [H H2]. apply andb_prop in H as [H H1]. apply andb_prop in H as [Ht Hc].
    rewrite Ht, (ids_claimed_agrees prog gs _ _ He Hc), (ns_defines_in _ _ H1), (ns_defines_in _ _ H2). reflexivity. }
  induction s as [p|op|d pt sl w|v pt sl w|n|iv lo up st ia b IH|pr a e t eo IHt IHe|c t eo IHt IHe|a b IHa IHb| |lc lb IHl|vc vrs vt ve IHvt IHve]
    using async_stmt_ind'; intros H; cbn in H |- *; try reflexivity.
  - apply andb_prop in H as [H1 H2]. rewrite (IH H2), andb_true_r. rewrite forallb_forall in H1 |- *.
    intros x Hx. apply A. exact (H1 x Hx).
  - destruct eo as [eb|]; [apply andb_prop in H as [H1 H2]; rewrite (IHt H1), (IHe H2); reflexivity|exact (IHt H)].
  - destruct eo as [eb|]; [apply andb_prop in H as [H1 H2]; rewrite (IHt H1), (IHe H2); reflexivity|exact (IHt H)].
  - apply andb_prop in H as [H1 H2]. rewrite (IHa H1), (IHb H2). reflexivity.
  - exact (IHl H).
  - apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. rewrite (IHvt H2), (IHve H3), !andb_true_r.
    rewrite forallb_forall in H1 |- *. intros x Hx. apply R. exact (H1 x Hx).
Qed.

Theorem ext_accs_fastb_okb : forall prog, ext_accs_fastb prog = true -> ext_accs_okb prog = true.
Proof.
  intros prog H. unfold ext_accs_fastb in H. apply andb_prop in H as [He H].
  unfold ext_accs_okb. exact (ext_accs_fgo_go prog _ He prog H).
Qed.

Definition async_ext_consistent (rs : ring_spec) (threads : role_id -> nat) (uc : list string)
    (sig : list (string * string)) (plan : smem_plan) (prog : async_mlir_stmt) : bool :=
  let fp := ext_flatten prog in
  let vp := ext_erase fp in
  ext_loops_ok prog && stmt_prims_okb prog && stmt_local_ifs_ok prog && stmt_elected_ok false fp &&
  async_cfg_consistent rs threads uc vp &&
  ext_names_fastb rs sig vp prog && ext_sig_fastb rs sig vp prog && ext_plan_okb rs plan vp &&
  ext_accs_okb prog.

Theorem async_ext_consistent_parts : forall rs threads uc sig plan prog,
  async_ext_consistent rs threads uc sig plan prog = true ->
  ext_loops_ok prog = true /\
  (forall p, In p (stmt_prims prog) -> async_prim_okb p = true) /\
  stmt_local_ifs_ok prog = true /\
  stmt_elected_ok false (ext_flatten prog) = true /\
  async_cfg_consistent rs threads uc (ext_validator_prog prog) = true /\
  ext_names_okb rs sig (ext_validator_prog prog) prog = true /\
  ext_sig_okb rs sig (ext_validator_prog prog) prog = true /\
  ext_plan_okb rs plan (ext_validator_prog prog) = true /\
  ext_accs_okb prog = true.
Proof.
  intros rs threads uc sig plan prog H. unfold async_ext_consistent in H.
  repeat (apply andb_prop in H as [H ?]).
  repeat split; try assumption;
    try (apply ext_names_fastb_okb; assumption); try (apply ext_sig_fastb_okb; assumption).
  apply stmt_prims_okb_spec. assumption.
Qed.

(** ** 7. The printer *)

Section ExtPrinter.
  Local Open Scope string_scope.

  Definition ext_prim_line (rp : normalized_primitive -> option string) (ind : string)
      (p : normalized_primitive) : string :=
    match rp p with Some t => t | None => "" end.

  (** Address definitions go at the head of the innermost body (the one in
      counter / induction context); an outer counter loop prints none. *)
  Definition ext_ty_text (rt : normalized_type -> option string) (t : normalized_type) : string :=
    match rt t with Some x => x | None => "" end.

  (** The address of slot ref [r] (non-descriptor): its ring position
      [ext_local_ix] times [%kc_sb<b>] plus [%kc_rb<b>] for its buffer [b]
      ([ext_printed_slot_off]).  Descriptors keep the one-stride form of
      premise P3b. *)
  Definition ext_rb (b : nat) : string := "%kc_rb" ++ nvvm_nat b.
  Definition ext_sb (b : nat) : string := "%kc_sb" ++ nvvm_nat b.

  (** [nm : index = a mod d] for a ring depth [d] that is not a power of two, on 32-bit words (#1362): the backend
      lowers an index (64-bit) remainder by such a constant to a 64-bit multiply-high sequence whose registers made
      the 3-stage TF32 GEMM main loop spill.  With [a = h 2^32 + l] ([h], [l] the high and low words),
      [a mod d = ((h mod d) (2^32 mod d) + l mod d) mod d], and for [d < 2^16] the inner sum is below [d^2 < 2^32],
      so every step is exact on 32-bit words for every 64-bit [a]: no range premise. *)
  Definition print_mod32 (ind nm : string) (d : nat) : string :=
    ix_print_mod32 ind nm d.

  (** The ring position [ext_local_ix] of slot ref [r] as an i64 [nm_i64]: [(iv + stage) mod depth], the remainder on
      32-bit words ([print_mod32]) when the depth is not a power of two and below [2^16]. *)
  Definition ext_print_local_ix (rs : ring_spec) (ind : string) (ctx : option string) (r : smem_slot_ref) (n : string)
      : string :=
    let d := rs_slot_depth rs r.(ssr_buf) in
    match ctx with
    | Some iv =>
        if negb (Nat.eqb (Nat.land d (d - 1)) 0) && Nat.ltb d 65536 then
          print_ix ind iv (n ++ "_ix_a") (IxAdd IxIv (IxConst r.(ssr_stage))) ++
          print_mod32 ind (n ++ "_ix") d ++
          ind ++ n ++ "_i64 = arith.index_cast " ++ n ++ "_ix : index to i64" ++ knl
        else print_ix_i64 ind iv n (ext_local_ix rs ctx r)
    | None => print_ix_i64 ind (ctx_iv ctx) n (ext_local_ix rs ctx r)
    end.

  Definition ext_print_slot_def (rs : ring_spec) (ind : string) (ctx : option string)
      (r : smem_slot_ref) (desc : bool) : string :=
    if desc then print_slot_def rs ind ctx r true else
    let n := kslot ctx r in
    ext_print_local_ix rs ind ctx r n ++
    ind ++ n ++ "_pos = arith.muli " ++ n ++ "_i64, " ++ ext_sb r.(ssr_buf) ++ " : i64" ++ knl ++
    ind ++ n ++ "_off = arith.addi " ++ n ++ "_pos, " ++ ext_rb r.(ssr_buf) ++ " : i64" ++ knl ++
    ind ++ n ++ " = llvm.getelementptr %kc_smem_base[" ++ n ++
      "_off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ knl ++
    ind ++ kslot_cl ctx r ++ " = llvm.addrspacecast " ++ n ++
      " : !llvm.ptr<3> to !llvm.ptr<7>" ++ knl.

  Definition ext_print_ref_defs (rs : ring_spec) (ind : string) (ctx : option string)
      (s : async_mlir_stmt) : string :=
    String.concat "" (map (fun x => ext_print_slot_def rs ind ctx (fst (snd x)) (snd (snd x)))
                          (ctx_slot_refs ctx s)) ++
    String.concat "" (map (fun x => print_mbar_def rs ind ctx (snd x)) (ctx_mbar_refs ctx s)).

  Definition ext_kernel_hook_gep (elem_gep : bool) (rp : normalized_primitive -> option string)
      (rt : normalized_type -> option string) (rs : ring_spec) : async_print_hook :=
    mk_async_print_hook kslot kslot_cl kmbar (kernel_op_pre rs)
      (fun ind k body => match async_inner_counter body with
                         | Some _ => ""
                         | None => ext_print_ref_defs rs ind (Some k) body
                         end)
      (ext_prim_line rp) (ext_ty_text rt) elem_gep.

  Definition ext_kernel_hook (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (rs : ring_spec) : async_print_hook :=
    ext_kernel_hook_gep false rp rt rs.

  Definition ext_kernel_hook_elem (rp : normalized_primitive -> option string) (rt : normalized_type -> option string)
      (rs : ring_spec) : async_print_hook :=
    ext_kernel_hook_gep true rp rt rs.

  Definition ext_dsm_lines (plan : smem_plan) (ind : string) : string :=
    ind ++ "%kc_dsm = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>" ++ knl ++
    ind ++ "%kc_dsm_ix = memref.extract_aligned_pointer_as_index %kc_dsm : memref<?xi8, #gpu.address_space<workgroup>> -> index" ++ knl ++
    ind ++ "%kc_dsm_raw = arith.index_cast %kc_dsm_ix : index to i64" ++ knl ++
    ind ++ "%kc_al_add = arith.constant " ++ nvvm_Z ext_align_add ++ " : i64" ++ knl ++
    ind ++ "%kc_al_mask = arith.constant " ++ nvvm_Z ext_align_mask ++ " : i64" ++ knl ++
    ind ++ "%kc_dsm_up = arith.addi %kc_dsm_raw, %kc_al_add : i64" ++ knl ++
    ind ++ "%kc_dsm_al = arith.andi %kc_dsm_up, %kc_al_mask : i64" ++ knl ++
    ind ++ "%kc_smem_base = llvm.inttoptr %kc_dsm_al : i64 to !llvm.ptr<3>" ++ knl ++
    String.concat "" (map (fun g =>
      ind ++ ext_rb (rg_buf g) ++ " = arith.constant " ++ nvvm_nat (rg_off g) ++ " : i64" ++ knl ++
      ind ++ ext_sb (rg_buf g) ++ " = arith.constant " ++ nvvm_nat (rg_slot_bytes g) ++ " : i64" ++ knl)
      (sp_regions plan)) ++
    ind ++ "%kc_mbar_off = arith.constant " ++ nvvm_nat (sp_mbar_off plan) ++ " : i64" ++ knl ++
    ind ++ "%kc_mbar_base = llvm.getelementptr %kc_smem_base[%kc_mbar_off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ knl.

  Definition ext_preamble (rs : ring_spec) (threads : role_id -> nat) (plan : smem_plan)
      (ind : string) (vp prog : async_mlir_stmt) : string :=
    ind ++ "%kc_tid = nvvm.read.ptx.sreg.tid.x : i32" ++ knl ++
    ext_dsm_lines plan ind ++
    String.concat "" (map (fun c => ind ++ fst c ++ " = arith.constant " ++
                                    nvvm_nat (fst (snd c)) ++ " : " ++ snd (snd c) ++ knl)
                          (dedup_by_name [] (const_table vp))) ++
    String.concat "" (map (fun x => print_role_pred threads ind (fst x) (fst (snd x)) (snd (snd x)))
                          (dedup_by_name [] (role_table (stmt_role_ifs (rs_roles rs) vp)))) ++
    ext_print_ref_defs rs ind None prog.

  Definition print_async_kernel_ext (rp : normalized_primitive -> option string)
      (rt : normalized_type -> option string) (name : string)
      (rs : ring_spec) (threads : role_id -> nat) (sig : list (string * string)) (plan : smem_plan)
      (prog : async_mlir_stmt) : string :=
    let vp := ext_validator_prog prog in
    "gpu.module @kcert_async {" ++ knl ++
    "  gpu.func @" ++ name ++ "(" ++
      nvvm_join ", " (map (fun a => fst a ++ ": " ++ snd a) (ext_kernel_args sig vp)) ++
      ") kernel attributes {kcert.dynamic_smem_bytes = " ++ nvvm_nat (sp_smem_bytes plan) ++ " : i64} {" ++ knl ++
    ext_preamble rs threads plan "    " vp prog ++
    print_async_mlir_stmt_with (ext_kernel_hook rp rt rs) None "    " prog ++
    "    gpu.return" ++ knl ++
    "  }" ++ knl ++
    "}" ++ knl.

  (** The printed nest: the counter's increment and yields are the last lines
      of the bodies, outside every branch, and the innermost body is printed
      in counter context [Some kin], exactly as the flat loop over [kin] of
      the monitor program ([ext_flatten_nest]) is. *)
  (** A loop head with the counter only prints [k_out = scf.for ... iter_args(k = init) -> (index) {]. *)
  Lemma loop_head_counter : forall tyr ind iv lo up st k init,
    loop_head tyr ind iv lo up st [LaCounter k init] =
    ind ++ k ++ "_out = scf.for " ++ iv ++ " = " ++ lo ++ " to " ++ up ++ " step " ++ st ++
      " iter_args(" ++ k ++ " = " ++ init ++ ") -> (index) {" ++ nvvm_newline.
  Proof. intros. unfold loop_head. cbn [map nvvm_join la_result la_arg la_init la_type]. rewrite !nvvm_append_assoc. reflexivity. Qed.

  (** The printed nest: the counter's increment and yields are the last lines
      of the bodies, outside every branch, and the innermost body is printed
      in counter context [Some kin], exactly as the flat loop over [kin] of
      the monitor program ([ext_flatten_nest]) is.  The inner loop's
      accumulators are yielded after the counter, one [%v<next>] each. *)
  Theorem print_counter_nest_spec : forall h ctx ind iv lo up st k init pre iv2 lo2 up2 st2 kin init2 accs inner post,
    async_inner_counter pre = None -> async_inner_counter inner = None ->
    let body := AsyncSeq pre (AsyncSeq (AsyncFor iv2 lo2 up2 st2 (LaCounter kin init2 :: accs) inner) post) in
    let ind1 := ind ++ "  " in
    let ind2 := ind1 ++ "  " in
    let ys := String.concat "" (map (fun y => ", " ++ y) (acc_yields accs)) in
    let tys := String.concat "" (map (fun a => ", " ++ la_type (aph_ty h) a) accs) in
    print_async_mlir_stmt_with h ctx ind (AsyncFor iv lo up st [LaCounter k init] body) =
    loop_head (aph_ty h) ind iv lo up st [LaCounter k init] ++
    aph_loop_pre h ind1 k body ++
    (print_async_mlir_stmt_with h (Some k) ind1 pre ++
     ((loop_head (aph_ty h) ind1 iv2 lo2 up2 st2 (LaCounter kin init2 :: accs) ++
       aph_loop_pre h ind2 kin inner ++
       print_async_mlir_stmt_with h (Some kin) ind2 inner ++
       (ind2 ++ kin ++ "_next = arith.addi " ++ kin ++ ", " ++ st2 ++ " : index" ++ nvvm_newline ++
        ind2 ++ "scf.yield " ++ kin ++ "_next" ++ ys ++ " : index" ++ tys ++ nvvm_newline) ++
       ind1 ++ "}" ++ nvvm_newline) ++
      print_async_mlir_stmt_with h (Some k) ind1 post)) ++
    (ind1 ++ "scf.yield " ++ kin ++ "_out : index" ++ nvvm_newline) ++
    ind ++ "}" ++ nvvm_newline.
  Proof.
    intros h ctx ind iv lo up st k init pre iv2 lo2 up2 st2 kin init2 accs inner post Hpre Hinner body ind1 ind2 ys tys.
    subst body ind1 ind2 ys tys. unfold print_async_mlir_stmt_with. cbn [print_async_mlir_stmt_with_la]. unfold counter_yield.
    cbn [async_inner_counter]. rewrite Hpre, Hinner. rewrite !nvvm_append_assoc. reflexivity.
  Qed.

  (** A ring loop with accumulators [ia]: one result, block argument,
      initial value and type per accumulator, and one [scf.yield] operand
      per accumulator, its [%v<next>], after the body. *)
  Theorem acc_loop_print_spec : forall h ctx ind iv lo up st a ia body,
    all_acc (a :: ia) = true ->
    print_async_mlir_stmt_with h ctx ind (AsyncFor iv lo up st (a :: ia) body) =
    loop_head (aph_ty h) ind iv lo up st (a :: ia) ++
    aph_loop_pre h (ind ++ "  ") iv body ++
    print_async_mlir_stmt_with h (Some iv) (ind ++ "  ") body ++
    ind ++ "  scf.yield " ++ nvvm_join ", " (acc_yields (a :: ia)) ++ " : " ++
      nvvm_join ", " (map (la_type (aph_ty h)) (a :: ia)) ++ nvvm_newline ++
    ind ++ "}" ++ nvvm_newline.
  Proof.
    intros h ctx ind iv lo up st a ia body H. unfold print_async_mlir_stmt_with.
    destruct a as [k init|arg init nx out ty|arg init nx out n g]; [discriminate| |];
    cbn [print_async_mlir_stmt_with_la]; rewrite ?nvvm_append_assoc; reflexivity.
  Qed.

  Lemma acc_yields_length : forall ia, all_acc ia = true -> List.length (acc_yields ia) = List.length ia.
  Proof.
    induction ia as [|a ia IH]; cbn; intros H; [reflexivity|].
    apply andb_prop in H as [Ha H]. destruct a; [discriminate|..]; cbn; f_equal; exact (IH H).
  Qed.
End ExtPrinter.

(** ** 8. An example and refusals

    A one-role, two-stage cp.async ring inside a persistent tile loop: the
    ring counter [%kin] continues across tiles.  [pre] makes a constant,
    the ring body loads the landed word, adds the constant and stores it to
    global memory, and [post] stores the constant.  The printed kernel is
    run through mlir-opt by test/nvvm_print_mlir_opt. *)
Module ExtExample.
  Local Open Scope string_scope.

  Definition i32 : normalized_type := NormalizedInteger 32 Signless.
  Definition gmem : normalized_type := NormalizedMemref 32 GlobalSpace [None] NormalizedIdentity.

  Definition prim (name : string) (ops res : list (nat * normalized_type))
      (attrs : list (string * normalized_attribute)) : normalized_primitive :=
    {| primitive_name := name; primitive_operands := ops; primitive_results := res;
       primitive_attributes := attrs; primitive_region_count := 0; primitive_static_site := 0%N |}.

  Definition p_const : normalized_primitive :=
    prim "arith.constant" [] [(1, i32)] [("value", IntegerLiteral 7 i32)].
  Definition p_add : normalized_primitive :=
    prim "arith.addi" [(20, i32); (1, i32)] [(21, i32)] [("overflowFlags", IntegerOverflowFlags false false)].
  Definition p_store (v ix : nat) : normalized_primitive :=
    prim "memref.store" [(v, i32); (0, gmem); (ix, NormalizedIndex)] [] [].

  Definition inner : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmCpAsyncSharedGlobal (mk_smem_slot_ref 0 0) "%gsrc" 16 "cg" None);
        AsyncNvvm NvvmCpAsyncCommitGroup;
        AsyncNvvm (NvvmCpAsyncWaitGroup 0);
        AsyncBarrier 0%N;
        AsyncSmemLoad "%v20" "%p" (mk_smem_slot_ref 0 0) 4;
        AsyncPrim p_add;
        AsyncPrim (p_store 21 2);
        AsyncBarrier 0%N ].

  Definition nest (init2 : string) (pre post body : async_mlir_stmt) : async_mlir_stmt :=
    AsyncFor "%t" "%c0" "%T" "%c1" [LaCounter "%k" "%c0"]
      (AsyncSeq pre (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" [LaCounter "%kin" init2] body) post)).

  Definition prog : async_mlir_stmt := nest "%k" (AsyncPrim p_const) (AsyncPrim (p_store 1 3)) inner.

  Definition spec : ring_spec :=
    mk_ring_spec [0] 2 (fun _ => 2) (fun b => b * 2) 2 false (fun _ => false) (fun _ => 0).
  Definition threads (_ : role_id) : nat := 128.
  Definition sig : list (string * string) :=
    [("%v0", "memref<?xi32>"); ("%v2", "index"); ("%v3", "index");
     ("%gsrc", "!llvm.ptr<1>"); ("%T", "index"); ("%K", "index")].
  Definition plan : smem_plan := mk_smem_plan [mk_smem_region 0 0 16] 32 2048.

  Definition ok (p : async_mlir_stmt) (sg : list (string * string)) (pl : smem_plan) : bool :=
    async_ext_consistent spec threads [] sg pl p.

  Example accepted : ok prog sig plan = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Refused: the inner counter not carried from the outer one; the outer
      counter not starting at [%c0]; a protocol op in [pre]; a primitive
      defining the name of the shared-memory load's result; a workgroup
      memref in a primitive; a counter named like a primitive value that a
      primitive defines; too little dynamic shared memory; slots not 16-byte
      aligned for cp.async; a free name missing from the signature. *)
  Definition p_shadow : normalized_primitive :=
    prim "arith.addi" [(1, i32); (1, i32)] [(20, i32)] [("overflowFlags", IntegerOverflowFlags false false)].
  Definition p_smem : normalized_primitive :=
    prim "memref.store" [(1, i32); (9, NormalizedMemref 32 WorkgroupSpace [None] NormalizedIdentity); (2, NormalizedIndex)] [] [].

  Example refused :
    [ ok (nest "%c0" (AsyncPrim p_const) (AsyncPrim (p_store 1 3)) inner) sig plan;
      ok (AsyncFor "%t" "%c0" "%T" "%c1" [LaCounter "%k" "%c1"]
            (AsyncSeq (AsyncPrim p_const) (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" [LaCounter "%kin" "%k"] inner)
              (AsyncPrim (p_store 1 3))))) sig plan;
      ok (nest "%k" (AsyncNvvm NvvmCpAsyncCommitGroup) (AsyncPrim (p_store 1 3)) inner) sig plan;
      ok (nest "%k" (AsyncPrim p_const) (AsyncPrim (p_store 1 3)) (AsyncSeq inner (AsyncPrim p_shadow))) sig plan;
      ok (nest "%k" (AsyncPrim p_const) (AsyncPrim p_smem) inner) sig plan;
      ok (AsyncFor "%t" "%c0" "%T" "%c1" [LaCounter "%v1" "%c0"]
            (AsyncSeq (AsyncPrim p_const) (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" [LaCounter "%kin" "%v1"] inner)
              (AsyncPrim (p_store 1 3))))) sig plan;
      ok prog sig (mk_smem_plan [mk_smem_region 0 0 16] 32 1000);
      ok prog sig (mk_smem_plan [mk_smem_region 0 0 8] 32 2048);
      ok prog (List.tl sig) plan ] = repeat false 9.
  Proof. vm_compute. reflexivity. Qed.

  (** Per-buffer regions (review 026 Q2): buffer 1 has 64-byte slots in its
      own region.  Accepted with both regions; refused when the regions
      overlap, when buffer 1 has no region, when buffer 0 has two, when
      buffer 1's offset is not 16-byte aligned, and when buffer 1's region
      covers the mbarriers. *)
  Definition inner2 : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmCpAsyncSharedGlobal (mk_smem_slot_ref 0 0) "%gsrc" 16 "cg" None);
        AsyncNvvm (NvvmCpAsyncSharedGlobal (mk_smem_slot_ref 1 0) "%gsrc" 16 "cg" None);
        AsyncNvvm NvvmCpAsyncCommitGroup;
        AsyncNvvm (NvvmCpAsyncWaitGroup 0);
        AsyncBarrier 0%N;
        AsyncSmemLoad "%v20" "%p" (mk_smem_slot_ref 0 0) 4;
        AsyncSmemLoad "%v22" "%q" (mk_smem_slot_ref 1 0) 16;
        AsyncPrim p_add;
        AsyncPrim (p_store 21 2);
        AsyncBarrier 0%N ].
  Definition prog2 : async_mlir_stmt := nest "%k" (AsyncPrim p_const) (AsyncPrim (p_store 1 3)) inner2.
  Definition plan2 : smem_plan := mk_smem_plan [mk_smem_region 0 0 16; mk_smem_region 1 1024 64] 2048 4096.

  Example regions_accepted : ok prog2 sig plan2 = true.
  Proof. vm_compute. reflexivity. Qed.

  Example regions_refused :
    [ ok prog2 sig (mk_smem_plan [mk_smem_region 0 0 16; mk_smem_region 1 16 64] 2048 4096);
      ok prog2 sig (mk_smem_plan [mk_smem_region 0 0 16] 2048 4096);
      ok prog2 sig (mk_smem_plan [mk_smem_region 0 0 16; mk_smem_region 0 512 16; mk_smem_region 1 1024 64] 2048 4096);
      ok prog2 sig (mk_smem_plan [mk_smem_region 0 0 16; mk_smem_region 1 1032 64] 2048 4096);
      ok prog2 sig (mk_smem_plan [mk_smem_region 0 0 16; mk_smem_region 1 1024 64] 1056 4096) ] = repeat false 5.
  Proof. vm_compute. reflexivity. Qed.

  (** A multi-copy [cp.async] (review 029): two 16-byte lines of thread
      offset [%v40] into the 32-byte halves of buffer 1's 64-byte slot.
      Refused: no line; overlapping sub-ranges; a sub-range past the slot;
      a 12-byte line; [.cg] with 8 bytes; a sub-range shorter than its
      line; inside an elected conditional; an offset not in the signature. *)
  Definition cpl (base : nat) (bytes span : nat) : cp_line := mk_cp_line "%v40" base span "%gsrc" bytes None [].
  Definition inner_n (ls : list cp_line) (cache : string) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmCpAsyncSharedGlobal (mk_smem_slot_ref 0 0) "%gsrc" 16 "cg" None);
        AsyncNvvm (NvvmCpAsyncSharedGlobalN "%cpn" (mk_smem_slot_ref 1 0) ls cache);
        AsyncNvvm NvvmCpAsyncCommitGroup;
        AsyncNvvm (NvvmCpAsyncWaitGroup 0);
        AsyncBarrier 0%N;
        AsyncSmemLoad "%v20" "%p" (mk_smem_slot_ref 0 0) 4;
        AsyncSmemLoad "%v22" "%q" (mk_smem_slot_ref 1 0) 16;
        AsyncPrim p_add;
        AsyncPrim (p_store 21 2);
        AsyncBarrier 0%N ].
  Definition prog_n (ls : list cp_line) (cache : string) : async_mlir_stmt :=
    nest "%k" (AsyncPrim p_const) (AsyncPrim (p_store 1 3)) (inner_n ls cache).
  Definition sig_n : list (string * string) := sig ++ [("%v40", "i64")].
  Definition lines2 : list cp_line := [cpl 0 16 32; cpl 32 16 32].

  Example cp_lines_accepted : ok (prog_n lines2 "cg") sig_n plan2 = true.
  Proof. vm_compute. reflexivity. Qed.

  Example cp_lines_refused :
    [ ok (prog_n [] "cg") sig_n plan2;
      ok (prog_n [cpl 0 16 32; cpl 16 16 32] "cg") sig_n plan2;
      ok (prog_n [cpl 0 16 32; cpl 48 16 32] "cg") sig_n plan2;
      ok (prog_n [cpl 0 12 32] "ca") sig_n plan2;
      ok (prog_n [cpl 0 8 32] "cg") sig_n plan2;
      ok (prog_n [cpl 0 16 8] "cg") sig_n plan2;
      ok (nest "%k" (AsyncPrim p_const) (AsyncPrim (p_store 1 3))
            (AsyncSeq (AsyncRoleIf "%e" [0] true (AsyncNvvm (NvvmCpAsyncSharedGlobalN "%cpn" (mk_smem_slot_ref 1 0) lines2 "cg")) None)
                      (inner_n lines2 "cg"))) sig_n plan2;
      ok (prog_n lines2 "cg") sig plan2 ] = repeat false 8.
  Proof. vm_compute. reflexivity. Qed.

  (** Split lines (review 034): a 16-byte [.ca] line of four 4-byte words, each
      with its own source.  Refused: three words; [.cg]; an 8-byte line; a
      line-level zero-fill size; a word source not in the signature. *)
  Definition ws4 : list (string * option string) := [("%gsrc", None); ("%gsrc", Some "%gsz"); ("%gsrc", None); ("%gsrc", None)].
  Definition spl (bytes : nat) (pred : option string) (ws : list (string * option string)) : cp_line :=
    mk_cp_line "%v40" 0 32 "%gsrc" bytes pred ws.
  Definition sig_w : list (string * string) := sig_n ++ [("%gsz", "i32")].

  Example cp_split_accepted : ok (prog_n [spl 16 None ws4; cpl 32 16 32] "ca") sig_w plan2 = true.
  Proof. vm_compute. reflexivity. Qed.

  Example cp_split_refused :
    [ ok (prog_n [spl 16 None (firstn 3 ws4)] "ca") sig_w plan2;
      ok (prog_n [spl 16 None ws4] "cg") sig_w plan2;
      ok (prog_n [spl 8 None ws4] "ca") sig_w plan2;
      ok (prog_n [spl 16 (Some "%gsz") ws4] "ca") sig_w plan2;
      ok (prog_n [spl 16 None ws4] "ca") sig_n plan2 ] = repeat false 5.
  Proof. vm_compute. reflexivity. Qed.

  (** Accumulators.  [acc_prog]: the nest whose inner loop also carries a
      per-tile sum [%v31] of the words it adds ([%v32 = %v31 + %v21]),
      started at [%v30 = 0] in [pre] and stored from its result [%v33] in
      [post].  [acc_flat_prog]: the same sum over one flat ring loop. *)
  Definition p_zero : normalized_primitive :=
    prim "arith.constant" [] [(30, i32)] [("value", IntegerLiteral 0 i32)].
  Definition p_acc (arg nx : nat) : normalized_primitive :=
    prim "arith.addi" [(arg, i32); (21, i32)] [(nx, i32)] [("overflowFlags", IntegerOverflowFlags false false)].

  Definition acc_nest (accs : list loop_arg) (pre post body : async_mlir_stmt) : async_mlir_stmt :=
    AsyncFor "%t" "%c0" "%T" "%c1" [LaCounter "%k" "%c0"]
      (AsyncSeq pre (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" (LaCounter "%kin" "%k" :: accs) body) post)).

  Definition sum_acc : loop_arg := LaAcc 31 30 32 33 i32.
  Definition acc_pre : async_mlir_stmt := AsyncSeq (AsyncPrim p_const) (AsyncPrim p_zero).
  Definition acc_inner : async_mlir_stmt := AsyncSeq inner (AsyncPrim (p_acc 31 32)).
  Definition acc_post : async_mlir_stmt := AsyncPrim (p_store 33 3).

  Definition acc_prog : async_mlir_stmt := acc_nest [sum_acc] acc_pre acc_post acc_inner.

  Definition acc_flat_prog : async_mlir_stmt :=
    async_seq [AsyncPrim p_const; AsyncPrim p_zero;
               AsyncFor "%i" "%c0" "%K" "%c1" [sum_acc] acc_inner;
               AsyncPrim (p_store 33 3)].

  Example acc_accepted : ok acc_prog sig plan = true /\ ok acc_flat_prog sig plan = true.
  Proof. split; vm_compute; reflexivity. Qed.

  (** The monitor program of [acc_flat_prog]: entry carry, the ring loop with
      the yield carry at the end of each iteration, exit carry. *)
  Example acc_flat_monitor :
    ext_flatten (AsyncFor "%i" "%c0" "%K" "%c1" [sum_acc] acc_inner) =
    AsyncSeq (AsyncSeq (AsyncPrim (carry_prim 30 31 i32)) AsyncSkip)
      (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" []
                  (AsyncSeq (ext_flatten acc_inner) (AsyncSeq (AsyncPrim (carry_prim 32 31 i32)) AsyncSkip)))
                (AsyncSeq (AsyncPrim (carry_prim 31 33 i32)) AsyncSkip)).
  Proof. reflexivity. Qed.

  (** Refused: the accumulator's type disagrees with its primitives; a
      memref accumulator; the yielded value not defined in the body; the
      yielded value defined only inside an inner loop; the initial value
      not defined; the block argument defined by a primitive; the result
      named like a primitive value; two accumulators with one result; an
      accumulator on the outer counter loop; the counter after an
      accumulator. *)
  Definition idx : normalized_type := NormalizedIndex.
  Example acc_refused :
    [ ok (acc_nest [LaAcc 31 30 32 33 idx] acc_pre acc_post acc_inner) sig plan;
      ok (acc_nest [LaAcc 31 30 32 33 gmem] acc_pre acc_post acc_inner) sig plan;
      ok (acc_nest [LaAcc 31 30 40 33 i32] acc_pre acc_post acc_inner) sig plan;
      ok (acc_nest [sum_acc] acc_pre acc_post
            (AsyncSeq inner (AsyncFor "%j" "%c0" "%J" "%c1" [] (AsyncPrim (p_acc 31 32))))) (sig ++ [("%J", "index")]) plan;
      ok (acc_nest [LaAcc 31 41 32 33 i32] acc_pre acc_post acc_inner) sig plan;
      ok (acc_nest [LaAcc 21 30 32 33 i32] acc_pre acc_post acc_inner) sig plan;
      ok (acc_nest [LaAcc 31 30 32 1 i32] acc_pre acc_post acc_inner) sig plan;
      ok (acc_nest [sum_acc; LaAcc 34 30 32 33 i32] acc_pre acc_post acc_inner) sig plan;
      ok (AsyncFor "%t" "%c0" "%T" "%c1" [LaCounter "%k" "%c0"; sum_acc]
            (AsyncSeq acc_pre (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" [LaCounter "%kin" "%k"] acc_inner) acc_post))) sig plan;
      ok (AsyncFor "%t" "%c0" "%T" "%c1" [LaCounter "%k" "%c0"]
            (AsyncSeq acc_pre (AsyncSeq (AsyncFor "%i" "%c0" "%K" "%c1" [sum_acc; LaCounter "%kin" "%k"] acc_inner) acc_post))) sig plan
    ] = repeat false 10.
  Proof. vm_compute. reflexivity. Qed.
  (** #1697, review 031: the Group 8 ops and the two new branches.  After the
      multi-copy body, an [ldmatrix.x4] at the clamped line of [%v40] in
      buffer 1, an [mma.sync] on its results, the Q1 primitives, a uniform
      branch yielding [%v71] (then [%v65], else [%v54]), a global pointer and
      a per-thread vector store of [%v71], [%v63] into the FP32 memref
      [%v5]. *)
  Definition f32 : normalized_type := NormalizedFloating Binary32.
  Definition i1 : normalized_type := NormalizedInteger 1 Signless.
  Definition i64 : normalized_type := NormalizedInteger 64 Signless.
  Definition gmemf : normalized_type := NormalizedFloatingMemref Binary32 GlobalSpace [None] NormalizedIdentity.
  Definition p1 (name : string) (a : nat) (ta : normalized_type) (r : nat) (tr : normalized_type) :=
    prim name [(a, ta)] [(r, tr)] [].
  Definition p2 (name : string) (a b : nat) (t : normalized_type) (r : nat) :=
    prim name [(a, t); (b, t)] [(r, t)] [].
  Definition p_ult (a b r : nat) :=
    prim "arith.cmpi" [(a, idx); (b, idx)] [(r, i1)] [("predicate", ComparisonPredicate ULt)].

  Definition g8_tail (ldd : list nat) (brs : list br_res) (local : async_mlir_stmt) (vty : normalized_type)
      (align : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmLdMatrixAt "%ldA" ldd (mk_smem_slot_ref 1 0) (cpl 0 16 32) false);
        AsyncNvvm (NvvmSmemLoadAt "%lbw" 58 (mk_smem_slot_ref 1 0) (cpl 32 4 32));
        AsyncPrim (p1 "arith.sitofp" 1 i32 54 f32);
        AsyncNvvm (NvvmMmaSyncU "%mm" [60; 61; 62; 63] [50; 51; 52; 53] [50; 51] [54; 54; 54; 54]
                     "m = 16, n = 8, k = 8" "tf32");
        AsyncPrim (p1 "math.absf" 60 f32 64 f32);
        AsyncPrim (p2 "arith.minui" 2 3 idx 66);
        AsyncPrim (p2 "arith.maxui" 66 3 idx 67);
        AsyncPrim (p1 "arith.index_cast" 67 idx 68 i64);
        AsyncPrim (p_ult 2 3 70);
        AsyncBranchIfV "%v70" brs (AsyncPrim (p2 "arith.maximumf" 64 61 f32 65)) AsyncSkip;
        AsyncNvvm (NvvmGlobalPtr 72 5 vty "memref<?xf32>" 68);
        AsyncPrim (p_ult 66 3 73);
        AsyncLocalIf "%v73" local;
        AsyncNvvm (NvvmGlobalVecStore "%vs2" [71; 63] 5 vty "memref<?xf32>" 66 align);
        AsyncBarrier 0%N ].
  Definition g8_store : async_mlir_stmt := AsyncNvvm (NvvmGlobalVecStore "%vs" [71; 63] 5 gmemf "memref<?xf32>" 66 8).
  Definition g8_res : list br_res := [mk_br_res 65 54 71 f32].
  Definition g8_prog' (ldd : list nat) (brs : list br_res) (local : async_mlir_stmt) (vty : normalized_type)
      (align : nat) : async_mlir_stmt :=
    nest "%k" (AsyncPrim p_const) (AsyncPrim (p_store 1 3))
      (AsyncSeq (inner_n lines2 "cg") (g8_tail ldd brs local vty align)).
  Definition g8_prog : async_mlir_stmt := g8_prog' [50; 51; 52; 53] g8_res g8_store gmemf 8.
  Definition g8_sig : list (string * string) := sig_n ++ [("%v5", "memref<?xf32>")].
  Definition g8_uc : list string := ["%v70"].
  Definition ok_uc (p : async_mlir_stmt) (sg : list (string * string)) : bool :=
    async_ext_consistent spec threads g8_uc sg plan2 p.

  Example g8_accepted : ok_uc g8_prog g8_sig = true.
  Proof. vm_compute. reflexivity. Qed.

  (** Refused: an [ldmatrix] with two results; the branch condition not
      declared uniform; a branch result type that disagrees with the yielded
      value; a yielded value no statement defines; an [ldmatrix] inside the
      per-thread branch; a barrier inside it; a workgroup memref for the
      vector store and pointer; a free-text layout; a 2-wide store with
      4-byte alignment. *)
  Example g8_refused :
    [ ok_uc (g8_prog' [50; 51] g8_res g8_store gmemf 8) g8_sig;
      async_ext_consistent spec threads [] g8_sig plan2 g8_prog;
      ok_uc (g8_prog' [50; 51; 52; 53] [mk_br_res 65 54 71 i32] g8_store gmemf 8) g8_sig;
      ok_uc (g8_prog' [50; 51; 52; 53] [mk_br_res 65 99 71 f32] g8_store gmemf 8) g8_sig;
      ok_uc (g8_prog' [50; 51; 52; 53] g8_res
               (AsyncNvvm (NvvmLdMatrixAt "%ldB" [80; 81; 82; 83] (mk_smem_slot_ref 1 0) (cpl 0 16 32) false)) gmemf 8) g8_sig;
      ok_uc (g8_prog' [50; 51; 52; 53] g8_res (AsyncSeq g8_store (AsyncBarrier 0%N)) gmemf 8) g8_sig;
      ok_uc (g8_prog' [50; 51; 52; 53] g8_res g8_store
               (NormalizedFloatingMemref Binary32 WorkgroupSpace [None] NormalizedIdentity) 8) g8_sig;
      ok_uc (g8_prog' [50; 51; 52; 53] g8_res g8_store
               (NormalizedFloatingMemref Binary32 GlobalSpace [None] (UnsupportedLayout "affine_map<(d0) -> (d0)>")) 8) g8_sig;
      ok_uc (g8_prog' [50; 51; 52; 53] g8_res g8_store gmemf 4) g8_sig ] = repeat false 9.
  Proof. vm_compute. reflexivity. Qed.
End ExtExample.
