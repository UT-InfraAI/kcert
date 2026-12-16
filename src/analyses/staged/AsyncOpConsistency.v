(** * Printed-op / monitor-input consistency for the async composites (KCert #1649)

    The protocol monitor ([lower_nvvm_op] / [exec_stmt]) takes some of its
    inputs from the typed op and some from the checker configuration
    [async_check_cfg]: the slot id behind a slot ref, the mbarrier id behind an
    mbarrier ref, the try-wait parity and the expect-tx token count, all as
    functions of the loop iteration.  This file ties every such input to text
    that is actually printed.

    1. [ring_spec] is a first-order description of a ring layout (per-buffer
       depth and base slot, mbarrier ring depth, parity phase/flip, tx tokens
       per mbarrier).  [ring_spec_cfg] derives the checker configuration from
       it, and [print_async_kernel] prints, for every slot / mbarrier operand,
       the address computation [base + index * stride] whose index is the
       printed [arith] expression [slot_ix] / [mbar_ix] of the loop induction
       variable, and for every [try_wait.parity] the printed parity
       computation [parity_ix].  [ix_eval] is the semantics of those printed
       expressions, and [slot_ix_sound] / [mbar_ix_sound] / [parity_ix_sound]
       show the configuration's inputs equal them.  Arbitrary function-valued
       configurations cannot be compared decidably at every iteration, so the
       real composites' configurations are related to the derived ones by the
       pointwise [cfg_agree] ([wgmma_ring_cfg_agree], [cp_async_ring_cfg_agree]),
       which transports executions ([exec_stmt_cfg_agree]).

    2. [async_cfg_consistent rs threads uc prog] is a decidable validator
       checking: a warp-aligned role layout ([layout_okb]); every
       [AsyncBranchIf] condition is in the declared block-uniform list [uc]
       and is not the result of a bare [nvvm.vote.sync]; canonical slot / mbarrier SSA names and ring positions;
       injectivity of the printed slot layout; the printed constants that
       carry the mbarrier init count, the arrive count, the expect-tx byte
       count and the named-barrier id / thread count are bound to one value
       each (the kernel prints them as [arith.constant]s); for each
       expect-tx the tx tokens equal the number of TMA loads issued on that
       mbarrier in the same loop body (at every ring position) and its byte
       count equals the sum of the printed [kcert.box_bytes] of those loads;
       loops start at [%c0] with step [%c1] and are not nested (so the printed
       induction variable equals the monitor's iteration); every role
       conditional has a non-empty, duplicate-free active set inside the
       enclosing roles, its predicate name is bound to one (active set,
       elected) pair, and an elected conditional with an [else] branch only
       elects single-thread roles; an op whose lowering ignores the elected
       flag is on the right side of an elected conditional ([elected_op_ok]).

    3. Soundness: [async_cfg_consistent_op_sound] (per op kind, every lowering
       input is a function of printed fields) with the concrete corollaries
       [lower_*_from_print], and [async_cfg_consistent_role_sound] (the printed
       role predicate holds exactly on the threads of the active roles, or on
       their leaders when elected).

    4. Acceptance of the real composites, by computation:
       [wgmma_two_ring_program R ...] with [wgmma_ring_spec R] for
       [R = 2, 3, 4], and [cp_async_ring_program stages] with
       [cp_async_ring_spec stages] for [stages = 3, 4, 5].  Rejections of
       mutated programs are in [ConsistencyCex].

    The printed MLIR of these instances is extracted by
    [test/nvvm_print_mlir_opt/PrintKernels.v] and run through the pinned
    [mlir-opt] by [test/nvvm_print_mlir_opt/run.sh]. *)

From Stdlib Require Import Lists.List Strings.String Strings.Ascii Arith.PeanoNat
  NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes FloatingBits.
From Kcert.Spec.machine Require Import Memref EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncWgmmaTwoRingBase.
Import ListNotations.
Local Open Scope nat_scope.

(** ** Ring layout specifications and the derived checker configuration *)

Record ring_spec : Type := mk_ring_spec {
  rs_roles : list role_id;
  rs_num_stages : nat;
  rs_slot_depth : nat -> nat;      (* buffer -> ring depth *)
  rs_slot_base : nat -> nat;       (* buffer -> first slot id *)
  rs_mbar_depth : nat;             (* mbarrier ring depth *)
  rs_parity_phased : bool;         (* parity flips with the ring phase *)
  rs_parity_flip : nat -> bool;    (* static mbarrier id -> parity flip *)
  rs_tokens : nat -> nat           (* mbarrier id -> expected TMA tokens *)
}.

Definition rs_slot_index (rs : ring_spec) (r : smem_slot_ref) (it : nat) : nat :=
  rs_slot_base rs r.(ssr_buf) + (it + r.(ssr_stage)) mod rs_slot_depth rs r.(ssr_buf).

Definition rs_mbar_index (rs : ring_spec) (m : mbar_ref) (it : nat) : nat :=
  m.(mr_id) + it mod rs_mbar_depth rs.

Definition rs_parity (rs : ring_spec) (m : mbar_ref) (it : nat) : bool :=
  if rs_parity_phased rs
  then xorb (rs_parity_flip rs m.(mr_id)) (Nat.odd (it / rs_mbar_depth rs))
  else rs_parity_flip rs m.(mr_id).

Definition ring_spec_cfg (rs : ring_spec) : async_check_cfg :=
  mk_async_check_cfg (rs_num_stages rs) (rs_roles rs) (rs_tokens rs)
    (rs_slot_index rs) (rs_mbar_index rs) (rs_parity rs).

Definition cfg_agree (c1 c2 : async_check_cfg) : Prop :=
  acc_num_stages c1 = acc_num_stages c2 /\
  acc_all_roles c1 = acc_all_roles c2 /\
  (forall m, acc_mbar_tokens c1 m = acc_mbar_tokens c2 m) /\
  (forall r it, acc_slot_index c1 r it = acc_slot_index c2 r it) /\
  (forall m it, acc_mbar_index c1 m it = acc_mbar_index c2 m it) /\
  (forall m it, acc_mbar_parity c1 m it = acc_mbar_parity c2 m it).

Lemma lower_nvvm_op_cfg_agree : forall c1 c2 roles el it op,
  cfg_agree c1 c2 ->
  lower_nvvm_op c1 roles el it op = lower_nvvm_op c2 roles el it op.
Proof.
  intros c1 c2 roles el it op (_ & _ & Ht & Hs & Hm & Hp).
  destruct op; cbn [lower_nvvm_op]; rewrite ?Hs, ?Hm, ?Hp, ?Ht; try reflexivity.
  apply flat_map_ext. intros r. apply map_ext. intros b. rewrite Hs. reflexivity.
Qed.

(** Executions only depend on a configuration pointwise. *)
Lemma exec_stmt_cfg_agree : forall c1 c2,
  cfg_agree c1 c2 ->
  forall roles el it s st o,
    exec_stmt c1 roles el it s st o -> exec_stmt c2 roles el it s st o.
Proof.
  intros c1 c2 Hag. pose proof Hag as (_ & _ & _ & Hs & _ & _).
  induction 1; try (econstructor; eassumption).
  - constructor. rewrite <- (lower_nvvm_op_cfg_agree c1 c2) by exact Hag. assumption.
  - constructor. rewrite <- Hs. assumption.
  - constructor. rewrite <- Hs. assumption.
Qed.

Lemma cfg_agree_sym : forall c1 c2, cfg_agree c1 c2 -> cfg_agree c2 c1.
Proof.
  intros c1 c2 (H1 & H2 & H3 & H4 & H5 & H6).
  repeat split; intros; symmetry; auto.
Qed.

(** ** Printed index expressions and their semantics *)

Inductive ix_expr : Type :=
| IxIv
| IxConst (n : nat)
| IxAdd (a b : ix_expr)
| IxMod (a : ix_expr) (d : nat)
| IxDiv (a : ix_expr) (d : nat).

Fixpoint ix_eval (it : nat) (e : ix_expr) : nat :=
  match e with
  | IxIv => it
  | IxConst n => n
  | IxAdd a b => ix_eval it a + ix_eval it b
  | IxMod a d => ix_eval it a mod d
  | IxDiv a d => ix_eval it a / d
  end.

(** The iteration the monitor uses for an op in loop context [ctx]: the
    induction variable inside a loop body, [0] outside loops. *)
Definition ctx_it (ctx : option string) (it : nat) : nat :=
  match ctx with None => 0 | Some _ => it end.

Definition slot_ix (rs : ring_spec) (ctx : option string) (r : smem_slot_ref) : ix_expr :=
  match ctx with
  | None => IxConst (rs_slot_base rs r.(ssr_buf) + r.(ssr_stage) mod rs_slot_depth rs r.(ssr_buf))
  | Some _ => IxAdd (IxConst (rs_slot_base rs r.(ssr_buf)))
                    (IxMod (IxAdd IxIv (IxConst r.(ssr_stage))) (rs_slot_depth rs r.(ssr_buf)))
  end.

Definition mbar_ix (rs : ring_spec) (ctx : option string) (m : mbar_ref) : ix_expr :=
  match ctx with
  | None => IxConst m.(mr_id)
  | Some _ => IxAdd (IxConst m.(mr_id)) (IxMod IxIv (rs_mbar_depth rs))
  end.

Definition parity_ix (rs : ring_spec) (ctx : option string) (m : mbar_ref) : ix_expr :=
  let f := if rs_parity_flip rs m.(mr_id) then 1 else 0 in
  match ctx, rs_parity_phased rs with
  | Some _, true => IxMod (IxAdd (IxDiv IxIv (rs_mbar_depth rs)) (IxConst f)) 2
  | _, _ => IxConst f
  end.

Lemma mod_zero_l_any : forall d, 0 mod d = 0.
Proof. intros d. apply Nat.Div0.mod_0_l. Qed.

Lemma div_zero_l_any : forall d, 0 / d = 0.
Proof. intros d. apply Nat.Div0.div_0_l. Qed.

Lemma mod2_odd : forall n, (n mod 2 =? 1) = Nat.odd n.
Proof.
  intros n.
  pose proof (Nat.div_mod_eq n 2) as Hd.
  pose proof (Nat.mod_upper_bound n 2 ltac:(lia)) as Hb.
  destruct (Nat.odd n) eqn:E.
  - apply Nat.odd_spec in E as [k Hk]. apply Nat.eqb_eq. lia.
  - assert (Ev : Nat.even n = true) by (rewrite <- Nat.negb_odd, E; reflexivity).
    apply Nat.even_spec in Ev as [k Hk]. apply Nat.eqb_neq. lia.
Qed.

Theorem slot_ix_sound : forall rs ctx r it,
  acc_slot_index (ring_spec_cfg rs) r (ctx_it ctx it) = ix_eval it (slot_ix rs ctx r).
Proof. intros rs [iv|] r it; reflexivity. Qed.

Theorem mbar_ix_sound : forall rs ctx m it,
  acc_mbar_index (ring_spec_cfg rs) m (ctx_it ctx it) = ix_eval it (mbar_ix rs ctx m).
Proof.
  intros rs [iv|] m it; cbn; unfold rs_mbar_index; [reflexivity|].
  rewrite mod_zero_l_any. lia.
Qed.

Theorem parity_ix_sound : forall rs ctx m it,
  acc_mbar_parity (ring_spec_cfg rs) m (ctx_it ctx it) =
  Nat.eqb (ix_eval it (parity_ix rs ctx m)) 1.
Proof.
  intros rs ctx m it. cbn [acc_mbar_parity ring_spec_cfg]. unfold rs_parity, parity_ix.
  destruct ctx as [iv|]; destruct (rs_parity_phased rs);
    destruct (rs_parity_flip rs (mr_id m)); cbn [ctx_it ix_eval xorb]; try reflexivity.
  all: try (rewrite div_zero_l_any; reflexivity).
  all: try (rewrite mod2_odd, Nat.add_1_r, Nat.odd_succ, <- Nat.negb_odd; reflexivity).
  all: rewrite Nat.add_0_r, mod2_odd; reflexivity.
Qed.

(** ** Program traversals: op occurrences, constants, role conditionals *)

(** An op occurrence: the op, its loop context, and the ops of its block
    (the enclosing loop body, or the straight-line part of the program). *)
Definition occ : Type := (nvvm_op * option string * list nvvm_op)%type.

Fixpoint straight_ops (s : async_mlir_stmt) : list nvvm_op :=
  match s with
  | AsyncNvvm op => [op]
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => straight_ops tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      straight_ops tb ++ straight_ops eb
  | AsyncSeq a b => straight_ops a ++ straight_ops b
  | AsyncLocalIf _ body => straight_ops body
  | AsyncBranchIfV _ _ tb eb => straight_ops tb ++ straight_ops eb
  | _ => []
  end.

Fixpoint stmt_occs (blk : list nvvm_op) (ctx : option string) (s : async_mlir_stmt)
  : list occ :=
  match s with
  | AsyncNvvm op => [(op, ctx, blk)]
  | AsyncFor iv _ _ _ _ body => stmt_occs (async_mlir_nvvm_ops body) (Some iv) body
  | AsyncRoleIf _ _ el tb None =>
      stmt_occs (if el then async_mlir_nvvm_ops tb else blk) ctx tb
  | AsyncRoleIf _ _ el tb (Some eb) =>
      stmt_occs (if el then async_mlir_nvvm_ops tb else blk) ctx tb ++ stmt_occs blk ctx eb
  | AsyncBranchIf _ tb None => stmt_occs blk ctx tb
  | AsyncBranchIf _ tb (Some eb) =>
      stmt_occs blk ctx tb ++ stmt_occs blk ctx eb
  | AsyncSeq a b => stmt_occs blk ctx a ++ stmt_occs blk ctx b
  | AsyncLocalIf _ body => stmt_occs blk ctx body
  | AsyncBranchIfV _ _ tb eb => stmt_occs blk ctx tb ++ stmt_occs blk ctx eb
  | _ => []
  end.

Definition prog_occs (prog : async_mlir_stmt) : list occ :=
  stmt_occs (straight_ops prog) None prog.

(** Shared-memory slot refs of the first-class loads / stores, with context. *)
Fixpoint stmt_smem_occs (ctx : option string) (s : async_mlir_stmt)
  : list (smem_slot_ref * option string) :=
  match s with
  | AsyncSmemLoad _ _ slot _ | AsyncSmemStore _ _ slot _ => [(slot, ctx)]
  | AsyncFor iv _ _ _ _ body => stmt_smem_occs (Some iv) body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => stmt_smem_occs ctx tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      stmt_smem_occs ctx tb ++ stmt_smem_occs ctx eb
  | AsyncSeq a b => stmt_smem_occs ctx a ++ stmt_smem_occs ctx b
  | AsyncLocalIf _ body => stmt_smem_occs ctx body
  | AsyncBranchIfV _ _ tb eb => stmt_smem_occs ctx tb ++ stmt_smem_occs ctx eb
  | _ => []
  end.

(** Slot operands of an op; [true] marks a wgmma descriptor operand. *)
Definition op_slot_refs (op : nvvm_op) : list (smem_slot_ref * bool) :=
  match op with
  | NvvmWgmmaMmaAsync _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncBf16 _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8 _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp16 _ da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8Fmt _ _ _ da db _ _ _ _ _ _ => [(da, true); (db, true)]
  | _ => map (fun r => (r, false)) (nvvm_op_smem_slots op)
  end.

Definition mbar_ref_eqb (a b : mbar_ref) : bool :=
  String.eqb a.(mr_ptr_ssa) b.(mr_ptr_ssa) && Nat.eqb a.(mr_id) b.(mr_id).

Definition tma_loads_on (blk : list nvvm_op) (m : mbar_ref) : list nvvm_op :=
  filter (fun op => match op with
                    | NvvmCpAsyncBulkTensorLoad _ _ m' _ _ _ => mbar_ref_eqb m m'
                    | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ m' _ _ _ => mbar_ref_eqb m m'
                    | NvvmCpAsyncBulkTensorLoadN _ _ _ m' _ _ => mbar_ref_eqb m m'
                    | NvvmTmaIm2colLoad _ _ m' _ _ _ => mbar_ref_eqb m m'
                    | _ => false
                    end) blk.

(** Printed constants: (SSA name, (value, MLIR type)).  The kernel printer
    defines each of them once as an [arith.constant]. *)
Definition op_consts (op : nvvm_op) : list (string * (nat * string)) :=
  match op with
  | NvvmMbarInit _ cs cnt => [(cs, (cnt, "i32"%string))]
  | NvvmMbarArrive _ _ (Some c) | NvvmMbarArriveStage _ _ _ (Some c) | NvvmMbarArriveRemote _ (Some c) => [(c, (1, "i32"%string))]
  | NvvmMbarArriveExpectTx _ tx bytes => [(tx, (bytes, "i32"%string))]
  | NvvmNamedBarrier ids cs bid cnt => [(ids, (bid, "i32"%string)); (cs, (cnt, "i32"%string))]
  | NvvmMbarTryWaitParityConst _ par _ parity => [(par, (if parity then 1 else 0, "i32"%string))]
  | _ => []
  end.

Fixpoint stmt_loop_consts (s : async_mlir_stmt) : list (string * (nat * string)) :=
  match s with
  | AsyncFor _ lo _ st _ body =>
      (lo, (0, "index"%string)) :: (st, (1, "index"%string)) :: stmt_loop_consts body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => stmt_loop_consts tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      stmt_loop_consts tb ++ stmt_loop_consts eb
  | AsyncSeq a b => stmt_loop_consts a ++ stmt_loop_consts b
  | AsyncLocalIf _ body => stmt_loop_consts body
  | AsyncBranchIfV _ _ tb eb => stmt_loop_consts tb ++ stmt_loop_consts eb
  | _ => []
  end.

Definition const_table (prog : async_mlir_stmt) : list (string * (nat * string)) :=
  flat_map (fun o => op_consts (fst (fst o))) (prog_occs prog) ++ stmt_loop_consts prog.

Fixpoint lookup_str {A : Type} (tbl : list (string * A)) (n : string) : option A :=
  match tbl with
  | [] => None
  | (k, v) :: rest => if String.eqb k n then Some v else lookup_str rest n
  end.

Definition const_val_eqb (a b : nat * string) : bool :=
  Nat.eqb (fst a) (fst b) && String.eqb (snd a) (snd b).

Definition table_functional {A : Type} (eqb : A -> A -> bool) (tbl : list (string * A)) : bool :=
  forallb (fun kv => match lookup_str tbl (fst kv) with
                     | Some v => eqb (snd kv) v
                     | None => false
                     end) tbl.

(** Role conditionals: (predicate, active roles, elected, has else, enclosing roles). *)
Definition role_if_occ : Type := (string * list role_id * bool * bool * list role_id)%type.

Fixpoint stmt_role_ifs (roles : list role_id) (s : async_mlir_stmt) : list role_if_occ :=
  match s with
  | AsyncRoleIf p act el tb None => (p, act, el, false, roles) :: stmt_role_ifs act tb
  | AsyncRoleIf p act el tb (Some eb) =>
      (p, act, el, true, roles) :: stmt_role_ifs act tb ++
      stmt_role_ifs (complement_roles roles act) eb
  | AsyncFor _ _ _ _ _ body => stmt_role_ifs roles body
  | AsyncBranchIf _ tb None => stmt_role_ifs roles tb
  | AsyncBranchIf _ tb (Some eb) => stmt_role_ifs roles tb ++ stmt_role_ifs roles eb
  | AsyncSeq a b => stmt_role_ifs roles a ++ stmt_role_ifs roles b
  | AsyncLocalIf _ body => stmt_role_ifs roles body
  | AsyncBranchIfV _ _ tb eb => stmt_role_ifs roles tb ++ stmt_role_ifs roles eb
  | _ => []
  end.

Definition role_table (ifs : list role_if_occ) : list (string * (list role_id * bool)) :=
  map (fun x => let '(p, act, el, _, _) := x in (p, (act, el))) ifs.

Definition role_val_eqb (a b : list role_id * bool) : bool :=
  nat_list_eqb (fst a) (fst b) && Bool.eqb (snd a) (snd b).

Fixpoint stmt_branch_conds (s : async_mlir_stmt) : list string :=
  match s with
  | AsyncBranchIf c tb None => c :: stmt_branch_conds tb
  | AsyncBranchIf c tb (Some eb) => c :: stmt_branch_conds tb ++ stmt_branch_conds eb
  | AsyncFor _ _ _ _ _ body => stmt_branch_conds body
  | AsyncRoleIf _ _ _ tb None => stmt_branch_conds tb
  | AsyncRoleIf _ _ _ tb (Some eb) => stmt_branch_conds tb ++ stmt_branch_conds eb
  | AsyncSeq a b => stmt_branch_conds a ++ stmt_branch_conds b
  (* a per-thread condition decides only register work and global stores ([local_body_ok]) *)
  | AsyncLocalIf _ body => stmt_branch_conds body
  | AsyncBranchIfV c _ tb eb => c :: stmt_branch_conds tb ++ stmt_branch_conds eb
  | _ => []
  end.

Definition parity_names (occs : list occ) : list string :=
  flat_map (fun o => match fst (fst o) with
                     | NvvmMbarTryWaitParity _ p _ => [p]
                     | _ => []
                     end) occs.

(** Results of [nvvm.vote.sync] itself, warp-uniform only, and the lane-0 test
    [NvvmVoteStore] prints, true in one lane of each warp: they may not decide
    a branch.  A block decision goes through [NvvmVoteStore], a barrier
    and [NvvmVoteRead]. *)
Definition warp_vote_names (occs : list occ) : list string :=
  flat_map (fun o => match fst (fst o) with
                     | NvvmVoteSync d _ _ _ => [d]
                     | NvvmVoteStore n _ _ _ => [(n ++ "_v")%string; (n ++ "_l0")%string]
                     | _ => []
                     end) occs.

(** Which side of an elected conditional an op may be on ([el]: inside one).
    [lower_nvvm_op] passes [elected] on only for arrivals, expect-tx, mbarrier
    waits, proxy fences and vote stores.  Every other op lowers to the same
    actions on both sides, so the monitor and [thread_settled] cannot see how
    many threads did it:
    - an mbarrier init or its fence, a TMA load and the bulk-store ops are one
      thread's, so they must be inside.  For the bulk group this also rules out
      a store issued by all threads and waited for by one;
    - the rest is done by all threads of a role, so it must be outside: one
      thread's [cp.async] or [wgmma] wait would stand for the groups of the
      others, and one thread would stand for its role at a barrier or a vote. *)
Definition elected_op_ok (el : bool) (op : nvvm_op) : bool :=
  match op with
  | NvvmMbarArrive _ _ _ | NvvmMbarArriveStage _ _ _ _ | NvvmMbarArriveRemote _ _ | NvvmMbarArriveExpectTx _ _ _
  | NvvmMbarTryWaitParity _ _ _ | NvvmMbarTryWaitParityConst _ _ _ _ | NvvmFenceProxyAsync _ => true
  | NvvmMbarInit _ _ _ | NvvmFenceMbarInit
  | NvvmCpAsyncBulkTensorLoad _ _ _ _ _ _ | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ _ _ _ _
  | NvvmCpAsyncBulkTensorLoadN _ _ _ _ _ _ | NvvmTmaIm2colLoad _ _ _ _ _ _
  | NvvmCpAsyncBulkTensorStore _ _ _ | NvvmCpAsyncBulkCommitGroup | NvvmCpAsyncBulkWaitGroup _ _ => el
  | NvvmCpAsyncSharedGlobal _ _ _ _ _ | NvvmCpAsyncSharedGlobalN _ _ _ _ | NvvmCpAsyncCommitGroup | NvvmCpAsyncWaitGroup _
  | NvvmLdMatrix _ _ _ _ | NvvmMmaSync _ _ _ _ _ _ | NvvmVoteSync _ _ _ _
  | NvvmWgmmaFenceAligned | NvvmWgmmaMmaAsync _ _ _ _ _ _ _ _ _ | NvvmWgmmaCommitGroup | NvvmWgmmaWaitGroup _
  | NvvmNamedBarrier _ _ _ _ | NvvmBarWarpSync _ | NvvmSetMaxRegister _ _ | NvvmDynamicSharedMemory _
  | NvvmInlineAsmStoreCs _ _ | NvvmClusterArrive | NvvmClusterWait | NvvmMapa _ _ _ | NvvmClusterCtaRank _
  | NvvmVoteStore _ _ _ _ | NvvmVoteRead _ _
  | NvvmLdMatrixAt _ _ _ _ _ | NvvmMmaSyncU _ _ _ _ _ _ _ | NvvmSmemLoadAt _ _ _ _ | NvvmSmemStoreN _ _ _ _
  | NvvmGlobalPtr _ _ _ _ _ | NvvmGlobalVecStore _ _ _ _ _ _ _
  | NvvmWgmmaAccZero _ _ _ | NvvmWgmmaAccRead _ _ _ _ _
  | NvvmHwExpF32 _ _ | NvvmHwDivF32 _ _ _ | NvvmShflBflyF32 _ _ _
  | NvvmWgmmaMmaAsyncBf16 _ _ _ _ _ _ _ _ _
  | NvvmSqrtRnF _ _ | NvvmTrap | NvvmGlobalVecLoad _ _ _ _ _ _ _
  | NvvmGlobalSelectVecLoad4 _ _ _ _ _ _ _ _ _ _ _ _
  | NvvmSmemVecLoadAt _ _ _ _ | NvvmSmemVecStoreN _ _ _ _ | NvvmGlobalAligned16 _ _ _ _ _
  | NvvmTmapPtr _ _ | NvvmWgmmaMmaAsyncFp8 _ _ _ _ _ _ _ _ _
  | NvvmSmemDescSw128 _ _ _ _ | NvvmWgmmaMmaAsyncDesc _ _ _ _ _ _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncRs _ _ _ _ _ _ _ _ _ _ _ _ | NvvmSmemLoadVec2At _ _ _ _ _
  | NvvmShflSyncBfly _ _ _ _ _ | NvvmShflSyncIdx _ _ _ _ _
  | NvvmHwEx2Approx _ _ | NvvmHwRcpApprox _ _ | NvvmHwTanhApprox _ _ | NvvmHwRsqrtApprox _ _
  | NvvmSmemLoadVec4At _ _ _ _ _ _ _ | NvvmSmemStoreVec2At _ _ _ _ _
  | NvvmSmemStoreVec4At _ _ _ _ _ _ _ | NvvmSmemStoreVec2N _ _ _ _
  | NvvmSmemStoreVec4N _ _ _ _ | NvvmSmemStoreCondN _ _ _ _ _
  | NvvmClusterSync | NvvmMbarArriveRemoteWarps _ _ _ _ _ _ | NvvmClusterCtaRankReg _
  | NvvmStMatrixAt _ _ _ _ _ | NvvmReduxSync _ _ _
  | NvvmWgmmaMmaAsyncFp16 _ _ _ _ _ _ _ _ _ | NvvmWgmmaMmaAsyncFp8Fmt _ _ _ _ _ _ _ _ _ _ _
  | NvvmHwSinF32 _ _ | NvvmHwCosF32 _ _ => negb el
  end.

(** A role conditional inside an elected one is elected too.  The monitor takes
    [elected] from the innermost conditional, but one thread stays one thread:
    otherwise a single thread could stand for a whole role at a barrier or a
    warp vote. *)
Fixpoint stmt_elected_ok (el : bool) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncNvvm op => elected_op_ok el op
  (* Guarded [AsyncPrim] ops (admitted by [stmt_prims_okb]) are thread-local scalar ops
     with no barrier, SMEM, or warp-vote effects, so an elected thread may run them. *)
  | AsyncPrim _ => true
  | AsyncSmemLoad _ _ _ _ | AsyncSmemStore _ _ _ _ | AsyncBarrier _ => negb el
  | AsyncRoleIf _ _ e tb eo =>
      (negb el || e) && stmt_elected_ok e tb &&
      match eo with Some eb => negb el && stmt_elected_ok false eb | None => true end
  | AsyncBranchIf _ tb eo =>
      stmt_elected_ok el tb && match eo with Some eb => stmt_elected_ok el eb | None => true end
  | AsyncFor _ _ _ _ _ body => stmt_elected_ok el body
  | AsyncSeq a b => stmt_elected_ok el a && stmt_elected_ok el b
  | AsyncSkip => true
  | AsyncLocalIf _ body => stmt_elected_ok el body
  (* the result carries are done by all threads, like a primitive *)
  | AsyncBranchIfV _ rs tb eb =>
      (match rs with [] => true | _ => negb el end) && stmt_elected_ok el tb && stmt_elected_ok el eb
  end.

(** Loops start at [%c0], step by [%c1], carry no iter_args and are not
    nested; [AsyncPrim] has no MLIR rendering and is rejected. *)
Fixpoint stmt_loops_ok (in_loop : bool) (s : async_mlir_stmt) : bool :=
  match s with
  | AsyncPrim _ => false
  | AsyncFor _ lo _ st ia body =>
      negb in_loop && String.eqb lo "%c0" && String.eqb st "%c1" &&
      (match ia with [] => true | _ => false end) && stmt_loops_ok true body
  | AsyncRoleIf _ _ _ tb None | AsyncBranchIf _ tb None => stmt_loops_ok in_loop tb
  | AsyncRoleIf _ _ _ tb (Some eb) | AsyncBranchIf _ tb (Some eb) =>
      stmt_loops_ok in_loop tb && stmt_loops_ok in_loop eb
  | AsyncSeq a b => stmt_loops_ok in_loop a && stmt_loops_ok in_loop b
  | AsyncLocalIf _ body => stmt_loops_ok in_loop body
  | AsyncBranchIfV _ _ tb eb => stmt_loops_ok in_loop tb && stmt_loops_ok in_loop eb
  | _ => true
  end.

(** ** The validator *)

Definition slot_ref_okb (rs : ring_spec) (desc : bool) (r : smem_slot_ref) : bool :=
  String.eqb r.(ssr_ptr_ssa)
    ((if desc then mk_wgmma_desc_ssa else mk_slot_ptr_ssa) r.(ssr_buf) r.(ssr_stage)) &&
  (r.(ssr_stage) <? rs_slot_depth rs r.(ssr_buf)).

Definition mbar_ref_okb (peer_ok : bool) (m : mbar_ref) : bool :=
  String.eqb m.(mr_ptr_ssa) (mk_mbar_ptr_ssa m.(mr_id)) ||
  (peer_ok && String.eqb m.(mr_ptr_ssa) (mk_mbar_peer_ssa m.(mr_id))).

Definition op_is_remote (op : nvvm_op) : bool :=
  match op with NvvmMbarArriveRemote _ _ => true | _ => false end.

Definition ctx_positions (rs : ring_spec) (ctx : option string) : list nat :=
  match ctx with None => [0] | Some _ => seq 0 (rs_mbar_depth rs) end.

(** The im2col premises (spec/target/TmaIm2col.v, TmaIm2col5.v) cover rank 4
    with two offsets and rank 5 with three, and 1 to 256 pixels. *)
Definition im2col_shape_okb (coords offsets : list string) (pixels : nat) : bool :=
  ((Nat.eqb (List.length coords) 4 && Nat.eqb (List.length offsets) 2) ||
   (Nat.eqb (List.length coords) 5 && Nat.eqb (List.length offsets) 3)) &&
  (0 <? pixels) && (pixels <=? 256).

(** A multi-copy [cp.async] (#1697, review 029): at least one line; each
    line copies 4, 8 or 16 bytes ([.cg] only for 16) into its own constant
    sub-range [[cl_base, cl_base + cl_span)], at least [cl_bytes] long and
    [cl_bytes]-aligned; the sub-ranges are pairwise disjoint.  The plan
    checks that they lie in the slot ([op_slot_uses], AsyncKernelExt.v). *)
Definition cp_line_okb (cache : string) (l : cp_line) : bool :=
  (Nat.eqb l.(cl_bytes) 4 || Nat.eqb l.(cl_bytes) 8 || Nat.eqb l.(cl_bytes) 16) &&
  (String.eqb cache "ca" || (String.eqb cache "cg" && Nat.eqb l.(cl_bytes) 16)) &&
  (l.(cl_bytes) <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod l.(cl_bytes)) 0.

Definition cp_lines_apartb (l m : cp_line) : bool :=
  (l.(cl_base) + l.(cl_span) <=? m.(cl_base)) || (m.(cl_base) + m.(cl_span) <=? l.(cl_base)).

Fixpoint cp_lines_pairwiseb (ls : list cp_line) : bool :=
  match ls with
  | [] => true
  | l :: rest => forallb (cp_lines_apartb l) rest && cp_lines_pairwiseb rest
  end.

(** Review 034: a line with no words is copied whole; a split line is a 16-byte
    [.ca] line of exactly four 4-byte words and no line-level zero-fill size. *)
Definition cp_words_nil (l : cp_line) : bool := match l.(cl_words) with [] => true | _ => false end.

Definition cp_words_okb (cache : string) (l : cp_line) : bool :=
  cp_words_nil l ||
  (Nat.eqb l.(cl_bytes) 16 && Nat.eqb (List.length l.(cl_words)) 4 && String.eqb cache "ca" &&
   match l.(cl_pred) with None => true | Some _ => false end).

Definition cp_lines_okb (cache : string) (ls : list cp_line) : bool :=
  negb (match ls with [] => true | _ => false end) && forallb (cp_words_okb cache) ls &&
  forallb (cp_line_okb cache) ls && cp_lines_pairwiseb ls.

(** The line of an [NvvmLdMatrixAt] (#1697, G1): each thread gives one 16-byte row
    address, clamped into the line's constant sub-range like a [.ca] copy line. *)
Definition ld_line_okb (l : cp_line) : bool :=
  cp_words_nil l && Nat.eqb l.(cl_bytes) 16 && (16 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 16) 0.

Lemma ld_line_okb_cp : forall l, ld_line_okb l = true -> cp_line_okb "ca" l = true.
Proof.
  intros l H. unfold ld_line_okb in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H H2].
  apply andb_prop in H as [_ H1].
  apply Nat.eqb_eq in H1. unfold cp_line_okb. rewrite H1 in *. rewrite H2, H3. reflexivity.
Qed.

(** Review 031 Q2/Q3: the memref of a global pointer or vector store is a
    [GlobalSpace] identity-layout memref, never a workgroup memref and never a
    free-text layout; a vector store's is an FP32 one. *)
Definition global_memref_okb (ty : normalized_type) : bool :=
  match ty with
  | NormalizedMemref _ GlobalSpace _ NormalizedIdentity
  | NormalizedFloatingMemref _ GlobalSpace _ NormalizedIdentity => true
  | _ => false
  end.

Definition global_f32_memref_okb (ty : normalized_type) : bool :=
  match ty with
  | NormalizedFloatingMemref Binary32 GlobalSpace _ NormalizedIdentity => true
  | _ => false
  end.

Lemma global_memref_okb_spec : forall ty, global_memref_okb ty = true ->
  (exists w e, ty = NormalizedMemref w GlobalSpace e NormalizedIdentity) \/
  (exists f e, ty = NormalizedFloatingMemref f GlobalSpace e NormalizedIdentity).
Proof.
  intros ty H. destruct ty; try discriminate; destruct space; try discriminate;
    destruct layout; try discriminate; eauto.
Qed.

Lemma global_f32_memref_okb_spec : forall ty, global_f32_memref_okb ty = true ->
  exists e, ty = NormalizedFloatingMemref Binary32 GlobalSpace e NormalizedIdentity.
Proof.
  intros ty H. destruct ty; try discriminate; destruct format; try discriminate;
    destruct space; try discriminate; destruct layout; try discriminate; eauto.
Qed.

Lemma global_f32_memref_global : forall ty, global_f32_memref_okb ty = true -> global_memref_okb ty = true.
Proof. intros ty H. destruct (global_f32_memref_okb_spec ty H) as [e ->]. reflexivity. Qed.

Definition tma_subs_disjointb (subs : list (nat * list string * nat)) : bool :=
  let ok1 x :=
    let '(off, coords, bytes) := x in
    negb (match coords with [] => true | _ => false end) &&
    Nat.ltb 0 bytes && Nat.eqb (off mod 128) 0 && Nat.eqb (bytes mod 128) 0 in
  let rec := fix go (xs : list (nat * list string * nat)) : bool :=
    match xs with
    | [] => true
    | (o1, _, b1) :: rest =>
        forallb (fun '(o2, _, b2) => Nat.leb (o1 + b1) o2 || Nat.leb (o2 + b2) o1) rest && go rest
    end in
  negb (match subs with [] => true | _ => false end) && forallb ok1 subs && rec subs.

Definition occ_okb (rs : ring_spec) (o : occ) : bool :=
  let '(op, ctx, blk) := o in
  forallb (fun rd => slot_ref_okb rs (snd rd) (fst rd)) (op_slot_refs op) &&
  match nvvm_op_mbar_ref op with
  | Some m => mbar_ref_okb (op_is_remote op) m
  | None => true
  end &&
  match op with
  | NvvmMbarArrive _ _ (Some c) | NvvmMbarArriveStage _ _ _ (Some c) =>
      String.eqb c (mk_const_i32_ssa 1)
  (* #1702 Part 2: refused until the machine has a cluster.  [lower_nvvm_op] turns a remote arrive into an arrival on
     the LOCAL mbarrier of the same id and ignores a multicast mask, so the peer CTA's mbarrier and slots would be
     invisible to the monitor ([cex_remote_arrive_counted_locally], AsyncOpExamples.v). *)
  | NvvmMbarArriveRemote _ _ | NvvmCpAsyncBulkTensorLoad _ _ _ _ (Some _) _
  | NvvmClusterSync | NvvmMbarArriveRemoteWarps _ _ _ _ _ _
  | NvvmCpAsyncBulkTensorLoadOff _ _ _ _ _ _ (Some _) _ => false
  | NvvmMbarArriveExpectTx m _ bytes =>
      let loads := tma_loads_on blk m in
      Nat.eqb bytes (sum_tma_box_bytes loads) &&
      forallb (fun p => Nat.eqb (rs_tokens rs (m.(mr_id) + p)) (List.length loads))
              (ctx_positions rs ctx)
  | NvvmTmaIm2colLoad _ _ _ coords offsets pixels => im2col_shape_okb coords offsets pixels
  (* #1697, review 020: the bridge amendment covers [ldmatrix.sync.aligned.m8n8.x4[.trans].shared.b16] only
     (docs/validation/ldmatrix_bridge); [.x1] and [.x2] were not tested. *)
  | NvvmLdMatrix _ _ num _ => Nat.eqb num 4
  | NvvmCpAsyncSharedGlobalN _ _ ls cache => cp_lines_okb cache ls
  (* #1697, Group 8: the x4 / m16n8k8 TF32 forms only *)
  | NvvmLdMatrixAt _ dsts _ l _ => Nat.eqb (List.length dsts) 4 && ld_line_okb l
  | NvvmSmemLoadAt _ _ _ l => cp_words_nil l && Nat.eqb l.(cl_bytes) 4 && cp_line_okb "ca" l
  (* #1697 S1, the guardrails of [NvvmCpAsyncSharedGlobalN] (reviews 029, 031): a non-empty list of unsplit
     4-byte lines, each in its own constant sub-range, pairwise disjoint ([smem_store_lines_disjoint]). *)
  | NvvmSmemStoreN _ _ w0 ws =>
      cp_lines_okb "ca" (map snd (smem_store_words w0 ws)) &&
      forallb (fun w => cp_words_nil (snd w) && Nat.eqb (snd w).(cl_bytes) 4) (smem_store_words w0 ws)
  | NvvmSmemVecStoreN _ _ w0 ws =>
      cp_lines_okb "ca" (map snd (smem_vec_store_words w0 ws)) &&
      forallb (fun w => Nat.eqb (List.length (fst w)) 4 && ld_line_okb (snd w)) (smem_vec_store_words w0 ws)
  | NvvmMmaSyncU _ dsts a b c shape dtype =>
      Nat.eqb (List.length dsts) 4 && Nat.eqb (List.length a) 4 && Nat.eqb (List.length b) 2 &&
      Nat.eqb (List.length c) 4 &&
      ((String.eqb shape "m = 16, n = 8, k = 8" && String.eqb dtype "tf32") ||
       (String.eqb shape "m = 16, n = 8, k = 16" && String.eqb dtype "bf16"))
  | NvvmShflBflyF32 _ _ delta => existsb (Nat.eqb delta) [1; 2; 4; 8; 16]
  | NvvmGlobalPtr _ _ mty _ _ => global_memref_okb mty
  | NvvmGlobalVecStore _ vals _ mty _ _ align =>
      global_f32_memref_okb mty &&
      (Nat.eqb (List.length vals) 2 || Nat.eqb (List.length vals) 4) &&
      Nat.eqb align (4 * List.length vals)
  | NvvmGlobalVecLoad _ dsts _ mty _ _ align =>
      global_f32_memref_okb mty &&
      (Nat.eqb (List.length dsts) 2 || Nat.eqb (List.length dsts) 4) &&
      Nat.eqb align (4 * List.length dsts)
  | NvvmGlobalSelectVecLoad4 _ dsts _ _ _ _ _ _ mty _ _ align =>
      global_f32_memref_okb mty &&
      Nat.eqb (List.length dsts) 4 &&
      Nat.eqb align 16
  | NvvmSmemVecLoadAt _ dsts _ l => Nat.eqb (List.length dsts) 4 && ld_line_okb l
  | NvvmGlobalAligned16 _ _ _ mty _ => global_memref_okb mty
  (* #1697 S1 (review 041 D1): a positive even [n]; a read gives one value per accumulator register. *)
  | NvvmWgmmaAccZero _ n _ => Nat.ltb 0 n && Nat.even n
  | NvvmWgmmaAccRead _ n _ d0 ds => Nat.ltb 0 n && Nat.even n && Nat.eqb (List.length (d0 :: ds)) (n / 2)
  | NvvmCpAsyncBulkTensorLoadN _ _ _ _ s0 ss => tma_subs_disjointb (tma_sub_list s0 ss)
  | NvvmSmemLoadVec2At _ _ _ _ l =>
      cp_words_nil l && Nat.eqb l.(cl_bytes) 8 && (8 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 8) 0
  | NvvmSmemLoadVec4At _ _ _ _ _ _ l | NvvmSmemStoreVec4At _ _ _ _ _ _ l =>
      cp_words_nil l && Nat.eqb l.(cl_bytes) 16 && (16 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 16) 0
  | NvvmSmemStoreVec2At _ _ _ _ l =>
      cp_words_nil l && Nat.eqb l.(cl_bytes) 8 && (8 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 8) 0
  | NvvmSmemStoreVec2N _ _ w0 ws =>
      forallb (fun x =>
        let l := snd x in
        cp_words_nil l && Nat.eqb l.(cl_bytes) 8 && (8 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 8) 0)
        (w0 :: ws)
  | NvvmSmemStoreVec4N _ _ w0 ws =>
      forallb (fun x =>
        let l := snd x in
        cp_words_nil l && Nat.eqb l.(cl_bytes) 16 && (16 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 16) 0)
        (w0 :: ws)
  | NvvmSmemStoreCondN _ _ _ w0 ws =>
      forallb (fun w =>
        let l := snd w in
        cp_words_nil l && Nat.eqb l.(cl_bytes) 4 && (4 <=? l.(cl_span)) && Nat.eqb (l.(cl_base) mod 4) 0)
        (smem_store_words w0 ws)
  | NvvmWgmmaMmaAsyncRs _ _ _ _ _ _ _ _ _ _ n _ => Nat.ltb 0 n && Nat.even n
  | NvvmStMatrixAt _ srcs _ l _ =>
      (Nat.eqb (List.length srcs) 2 || Nat.eqb (List.length srcs) 4) && ld_line_okb l
  | NvvmReduxSync _ _ op_kind =>
      existsb (String.eqb op_kind)
        ["add.s32"; "min.s32"; "max.s32"; "add.u32"; "min.u32"; "max.u32"]
  | NvvmWgmmaMmaAsyncFp8Fmt a_fmt b_fmt _ _ _ _ _ _ _ _ _ =>
      (String.eqb a_fmt "e4m3" || String.eqb a_fmt "e5m2") &&
      (String.eqb b_fmt "e4m3" || String.eqb b_fmt "e5m2")
  | _ => true
  end.

Fixpoint nat_nodupb (xs : list nat) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (nat_in_list x rest) && nat_nodupb rest
  end.

Fixpoint str_nodupb (xs : list string) : bool :=
  match xs with
  | [] => true
  | x :: rest => negb (existsb (String.eqb x) rest) && str_nodupb rest
  end.

Definition str_disjointb (xs ys : list string) : bool :=
  forallb (fun x => negb (existsb (String.eqb x) ys)) xs.

Definition role_if_okb (threads : role_id -> nat) (x : role_if_occ) : bool :=
  let '(_, act, el, has_else, ctxr) := x in
  negb (match act with [] => true | _ => false end) && nat_nodupb act &&
  forallb (fun r => nat_in_list r ctxr) act &&
  (negb (el && has_else) || forallb (fun r => Nat.eqb (threads r) 1) act).

Fixpoint nat_dedup (xs : list nat) : list nat :=
  match xs with
  | [] => []
  | x :: rest => if nat_in_list x rest then nat_dedup rest else x :: nat_dedup rest
  end.

Definition prog_slot_refs (prog : async_mlir_stmt) : list smem_slot_ref :=
  flat_map (fun o => map fst (op_slot_refs (fst (fst o)))) (prog_occs prog) ++
  map fst (stmt_smem_occs None prog).

(** Distinct (buffer, ring position) pairs of the used buffers get distinct
    slot ids, so distinct printed addresses are distinct monitor slots. *)
Definition slot_layout_injectiveb (rs : ring_spec) (bufs : list nat) : bool :=
  forallb (fun b1 => forallb (fun b2 =>
    forallb (fun p1 => forallb (fun p2 =>
      negb (Nat.eqb (rs_slot_base rs b1 + p1) (rs_slot_base rs b2 + p2)) ||
      (Nat.eqb b1 b2 && Nat.eqb p1 p2))
      (seq 0 (rs_slot_depth rs b2))) (seq 0 (rs_slot_depth rs b1))) bufs) bufs.

(** [uc] lists the [AsyncBranchIf] condition names declared block-uniform:
    [exec_stmt] sends ALL executing roles down one arm of a branch, which is
    faithful only when every thread evaluates the condition identically, so
    the validator only accepts branches on declared-uniform conditions.  The
    role layout [threads] must be warp-aligned ([layout_okb], the
    [roles_layout_ok] check of every [epoch_step]). *)
Definition async_cfg_consistent (rs : ring_spec) (threads : role_id -> nat)
    (uc : list string) (prog : async_mlir_stmt) : bool :=
  let occs := prog_occs prog in
  let tbl := const_table prog in
  let ifs := stmt_role_ifs (rs_roles rs) prog in
  let preds := map fst (role_table ifs) in
  nat_list_eqb (rs_roles rs) (seq 0 (List.length (rs_roles rs))) &&
  (0 <? rs_mbar_depth rs) &&
  (stmt_loops_ok false prog && stmt_elected_ok false prog) &&
  forallb (occ_okb rs) occs &&
  forallb (fun rc => slot_ref_okb rs false (fst rc)) (stmt_smem_occs None prog) &&
  slot_layout_injectiveb rs (nat_dedup (map ssr_buf (prog_slot_refs prog))) &&
  table_functional const_val_eqb tbl &&
  forallb (role_if_okb threads) ifs &&
  table_functional role_val_eqb (role_table ifs) &&
  str_disjointb preds (map fst tbl) &&
  str_disjointb (stmt_branch_conds prog) (preds ++ warp_vote_names occs) &&
  str_nodupb (parity_names occs) &&
  str_disjointb (parity_names occs) (preds ++ map fst tbl) &&
  layout_okb (List.length (rs_roles rs)) threads &&
  forallb (fun c => existsb (String.eqb c) uc) (stmt_branch_conds prog).

(** The accepted layout is warp-aligned and every branch condition is
    declared uniform. *)
Lemma async_cfg_consistent_layout : forall rs threads uc prog,
  async_cfg_consistent rs threads uc prog = true ->
  layout_okb (List.length (rs_roles rs)) threads = true.
Proof.
  intros rs threads uc prog H. unfold async_cfg_consistent in H.
  apply andb_prop in H as [H _]. apply andb_prop in H as [_ H]. exact H.
Qed.

Lemma async_cfg_consistent_uniform : forall rs threads uc prog,
  async_cfg_consistent rs threads uc prog = true ->
  forall c, In c (stmt_branch_conds prog) -> In c uc.
Proof.
  intros rs threads uc prog H c Hc. unfold async_cfg_consistent in H.
  apply andb_prop in H as [_ H]. rewrite forallb_forall in H.
  specialize (H c Hc). apply existsb_exists in H as [c' [Hin Heq]].
  apply String.eqb_eq in Heq. subst. exact Hin.
Qed.

(** ** Soundness: every lowering input is a function of printed fields *)

Definition printed_arrive_count (tbl : list (string * (nat * string)))
    (c : option string) : option nat :=
  match c with
  | None => Some 1   (* [nvvm.mbarrier.arrive] without count arrives once *)
  | Some s => option_map fst (lookup_str tbl s)
  end.

Definition op_inputs_from_print (rs : ring_spec) (tbl : list (string * (nat * string)))
    (ctx : option string) (blk : list nvvm_op) (op : nvvm_op) : Prop :=
  let cfg := ring_spec_cfg rs in
  (forall r d, In (r, d) (op_slot_refs op) ->
     smem_slot_ref_canonical r /\
     r.(ssr_ptr_ssa) = (if d then mk_wgmma_desc_ssa else mk_slot_ptr_ssa) r.(ssr_buf) r.(ssr_stage) /\
     r.(ssr_stage) < rs_slot_depth rs r.(ssr_buf) /\
     forall it, acc_slot_index cfg r (ctx_it ctx it) = ix_eval it (slot_ix rs ctx r)) /\
  (forall m, nvvm_op_mbar_ref op = Some m ->
     mbar_ref_canonical m /\
     forall it, acc_mbar_index cfg m (ctx_it ctx it) = ix_eval it (mbar_ix rs ctx m)) /\
  match op with
  | NvvmMbarInit _ cs cnt => lookup_str tbl cs = Some (cnt, "i32"%string)
  | NvvmMbarArrive _ _ c | NvvmMbarArriveRemote _ c => printed_arrive_count tbl c = Some 1
  | NvvmMbarArriveExpectTx m tx bytes =>
      lookup_str tbl tx = Some (bytes, "i32"%string) /\
      bytes = sum_tma_box_bytes (tma_loads_on blk m) /\
      forall it, acc_mbar_tokens cfg (acc_mbar_index cfg m (ctx_it ctx it)) =
                 List.length (tma_loads_on blk m)
  | NvvmMbarTryWaitParity m _ _ =>
      forall it, acc_mbar_parity cfg m (ctx_it ctx it) =
                 Nat.eqb (ix_eval it (parity_ix rs ctx m)) 1
  | NvvmNamedBarrier ids cs bid cnt =>
      lookup_str tbl ids = Some (bid, "i32"%string) /\
      lookup_str tbl cs = Some (cnt, "i32"%string)
  | _ => True
  end.

Lemma const_val_eqb_eq : forall a b, const_val_eqb a b = true -> a = b.
Proof.
  intros [a1 a2] [b1 b2] H. unfold const_val_eqb in H. simpl in H.
  apply andb_prop in H as [H1 H2]. apply Nat.eqb_eq in H1. apply String.eqb_eq in H2.
  subst. reflexivity.
Qed.

Lemma table_functional_lookup : forall {A} (eqb : A -> A -> bool) tbl k v,
  (forall a b, eqb a b = true -> a = b) ->
  table_functional eqb tbl = true -> In (k, v) tbl -> lookup_str tbl k = Some v.
Proof.
  intros A eqb tbl k v Heq Hf Hin.
  unfold table_functional in Hf. rewrite forallb_forall in Hf.
  specialize (Hf (k, v) Hin). simpl in Hf.
  destruct (lookup_str tbl k) as [v'|]; [|discriminate].
  apply Heq in Hf. subst. reflexivity.
Qed.

Lemma in_stmt_occs_blk_consts : forall s blk ctx op ctx' blk',
  In (op, ctx', blk') (stmt_occs blk ctx s) ->
  incl (op_consts op) (flat_map (fun o => op_consts (fst (fst o))) (stmt_occs blk ctx s)).
Proof.
  intros s blk ctx op ctx' blk' Hin x Hx.
  apply in_flat_map. exists (op, ctx', blk'). split; assumption.
Qed.

Lemma mbar_ref_okb_canonical : forall p m,
  mbar_ref_okb p m = true -> mbar_ref_canonical m.
Proof.
  intros p m H. unfold mbar_ref_okb in H. apply orb_prop in H as [H|H].
  - left. apply String.eqb_eq. exact H.
  - apply andb_prop in H as [_ H]. right. apply String.eqb_eq. exact H.
Qed.

Lemma slot_ref_okb_spec : forall rs d r,
  slot_ref_okb rs d r = true ->
  r.(ssr_ptr_ssa) = (if d then mk_wgmma_desc_ssa else mk_slot_ptr_ssa) r.(ssr_buf) r.(ssr_stage) /\
  r.(ssr_stage) < rs_slot_depth rs r.(ssr_buf).
Proof.
  intros rs d r H. unfold slot_ref_okb in H. apply andb_prop in H as [H1 H2].
  apply String.eqb_eq in H1. apply Nat.ltb_lt in H2. auto.
Qed.

Lemma tokens_at_positions : forall rs ctx m it n,
  0 < rs_mbar_depth rs ->
  forallb (fun p => Nat.eqb (rs_tokens rs (m.(mr_id) + p)) n) (ctx_positions rs ctx) = true ->
  acc_mbar_tokens (ring_spec_cfg rs)
    (acc_mbar_index (ring_spec_cfg rs) m (ctx_it ctx it)) = n.
Proof.
  intros rs ctx m it n HD H. rewrite forallb_forall in H.
  cbn [acc_mbar_tokens acc_mbar_index ring_spec_cfg]. unfold rs_mbar_index.
  destruct ctx as [iv|]; cbn [ctx_it ctx_positions] in *.
  - apply Nat.eqb_eq, H, in_seq. pose proof (Nat.mod_upper_bound it (rs_mbar_depth rs)). lia.
  - rewrite mod_zero_l_any. apply Nat.eqb_eq, H. left. reflexivity.
Qed.

Theorem async_cfg_consistent_op_sound : forall rs threads uc prog,
  async_cfg_consistent rs threads uc prog = true ->
  forall op ctx blk, In (op, ctx, blk) (prog_occs prog) ->
    op_inputs_from_print rs (const_table prog) ctx blk op.
Proof.
  intros rs threads uc prog Hok op ctx blk Hin.
  unfold async_cfg_consistent in Hok.
  repeat (apply andb_prop in Hok as [Hok ?]).
  match goal with H : forallb (occ_okb rs) _ = true |- _ => rename H into Hocc end.
  match goal with H : (0 <? rs_mbar_depth rs) = true |- _ => rename H into HD end.
  match goal with H : table_functional const_val_eqb _ = true |- _ => rename H into Htbl end.
  rewrite forallb_forall in Hocc. specialize (Hocc _ Hin).
  unfold occ_okb in Hocc. apply andb_prop in Hocc as [Hocc Hkind].
  apply andb_prop in Hocc as [Hslots Hmbar].
  apply Nat.ltb_lt in HD.
  assert (Hc : forall k v, In (k, v) (op_consts op) -> lookup_str (const_table prog) k = Some v).
  { intros k v Hkv. apply table_functional_lookup with (eqb := const_val_eqb);
      [exact const_val_eqb_eq | exact Htbl |].
    unfold const_table. apply in_or_app. left.
    apply in_flat_map. exists (op, ctx, blk). split; [exact Hin | exact Hkv]. }
  split; [|split].
  - intros r d Hrd. rewrite forallb_forall in Hslots.
    pose proof (Hslots _ Hrd) as Hs. cbn [fst snd] in Hs.
    apply slot_ref_okb_spec in Hs as [Hn Hst].
    split; [destruct d; [right|left]; exact Hn|].
    split; [exact Hn|]. split; [exact Hst|].
    intros it. apply slot_ix_sound.
  - intros m Hm. rewrite Hm in Hmbar. split.
    + eapply mbar_ref_okb_canonical. exact Hmbar.
    + intros it. apply mbar_ix_sound.
  - destruct op; cbn [op_inputs_from_print]; try exact I.
    + (* MbarInit *) apply Hc. left. reflexivity.
    + (* MbarArrive *) destruct count_ssa as [c|]; [|reflexivity].
      cbn. rewrite (Hc c (1, "i32"%string)); [reflexivity|left; reflexivity].
    + (* MbarArriveRemote *) destruct count_ssa as [c|]; [|reflexivity].
      cbn. rewrite (Hc c (1, "i32"%string)); [reflexivity|left; reflexivity].
    + (* ExpectTx *)
      apply andb_prop in Hkind as [Hb Ht]. apply Nat.eqb_eq in Hb.
      split; [apply Hc; left; reflexivity|]. split; [exact Hb|].
      intros it. apply tokens_at_positions; assumption.
    + (* TryWait *) intros it. apply parity_ix_sound.
    + (* NamedBarrier *) split; apply Hc; [left|right; left]; reflexivity.
Qed.

(** #1697, review 020: every accepted [ldmatrix] is the [.x4] form, the only one the [ptx_epoch_bridge] amendment
    covers (an [ActGenericRead] of the slot, spec/target/PtxEpochBridge.v). *)
Theorem async_cfg_consistent_ldmatrix_x4 : forall rs threads uc prog d src num tr ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmLdMatrix d src num tr, ctx, blk) (prog_occs prog) -> num = 4.
Proof.
  intros rs threads uc prog d src num tr ctx blk Hok Hin.
  unfold async_cfg_consistent in Hok. repeat (apply andb_prop in Hok as [Hok ?]).
  match goal with H : forallb (occ_okb rs) _ = true |- _ => rewrite forallb_forall in H; specialize (H _ Hin); rename H into Ho end.
  cbn [occ_okb] in Ho. apply andb_prop in Ho as [_ Ho]. apply Nat.eqb_eq in Ho. exact Ho.
Qed.

(** An [ldmatrix] is done by every thread of its role: never inside an elected conditional. *)
Lemma elected_ldmatrix_refused : forall d src num tr,
  elected_op_ok true (NvvmLdMatrix d src num tr) = false /\
  stmt_elected_ok true (AsyncNvvm (NvvmLdMatrix d src num tr)) = false.
Proof. intros; split; reflexivity. Qed.

(** Concrete corollaries: the lowering of each mbarrier op, written with
    printed quantities only. *)
Corollary lower_mbar_init_from_print : forall rs threads uc prog mbar cs cnt ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmMbarInit mbar cs cnt, ctx, blk) (prog_occs prog) ->
  lookup_str (const_table prog) cs = Some (cnt, "i32"%string) /\
  forall roles el it,
    lower_nvvm_op (ring_spec_cfg rs) roles el (ctx_it ctx it) (NvvmMbarInit mbar cs cnt) =
    map (fun r => ActMbarInit r (ix_eval it (mbar_ix rs ctx mbar)) cnt) roles.
Proof.
  intros rs threads uc prog mbar cs cnt ctx blk Hok Hin.
  pose proof (async_cfg_consistent_op_sound _ _ _ _ Hok _ _ _ Hin) as (_ & Hm & Hk).
  split; [exact Hk|]. intros roles el it. cbn [lower_nvvm_op].
  rewrite <- mbar_ix_sound. reflexivity.
Qed.

Corollary lower_expect_tx_from_print : forall rs threads uc prog mbar tx bytes ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmMbarArriveExpectTx mbar tx bytes, ctx, blk) (prog_occs prog) ->
  lookup_str (const_table prog) tx = Some (bytes, "i32"%string) /\
  bytes = sum_tma_box_bytes (tma_loads_on blk mbar) /\
  forall roles el it,
    lower_nvvm_op (ring_spec_cfg rs) roles el (ctx_it ctx it)
      (NvvmMbarArriveExpectTx mbar tx bytes) =
    map (fun r => ActMbarExpectTx r (ix_eval it (mbar_ix rs ctx mbar))
                    (List.length (tma_loads_on blk mbar)) el) roles.
Proof.
  intros rs threads uc prog mbar tx bytes ctx blk Hok Hin.
  pose proof (async_cfg_consistent_op_sound _ _ _ _ Hok _ _ _ Hin) as (_ & _ & Htx & Hb & Ht).
  split; [exact Htx|]. split; [exact Hb|]. intros roles el it. cbn [lower_nvvm_op].
  rewrite Ht, <- mbar_ix_sound. reflexivity.
Qed.

Corollary lower_try_wait_from_print : forall rs threads uc prog mbar par ticks ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmMbarTryWaitParity mbar par ticks, ctx, blk) (prog_occs prog) ->
  forall roles el it,
    lower_nvvm_op (ring_spec_cfg rs) roles el (ctx_it ctx it)
      (NvvmMbarTryWaitParity mbar par ticks) =
    map (fun r => ActMbarTryWait r (ix_eval it (mbar_ix rs ctx mbar))
                    (Nat.eqb (ix_eval it (parity_ix rs ctx mbar)) 1) el) roles.
Proof.
  intros. cbn [lower_nvvm_op]. rewrite <- mbar_ix_sound, <- parity_ix_sound. reflexivity.
Qed.

Corollary lower_tma_load_from_print : forall rs threads uc prog slot tmap mbar coords mask bytes ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords mask bytes, ctx, blk) (prog_occs prog) ->
  smem_slot_ref_canonical slot /\ mbar_ref_canonical mbar /\
  forall roles el it,
    lower_nvvm_op (ring_spec_cfg rs) roles el (ctx_it ctx it)
      (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords mask bytes) =
    map (fun r => ActMbarTmaIssue r (ix_eval it (mbar_ix rs ctx mbar))
                    [ix_eval it (slot_ix rs ctx slot)]) roles.
Proof.
  intros rs threads uc prog slot tmap mbar coords mask bytes ctx blk Hok Hin.
  pose proof (async_cfg_consistent_op_sound _ _ _ _ Hok _ _ _ Hin) as (Hs & Hm & _).
  destruct (Hs slot false ltac:(left; reflexivity)) as [Hsc _].
  destruct (Hm mbar eq_refl) as [Hmc _].
  split; [exact Hsc|]. split; [exact Hmc|]. intros roles el it. cbn [lower_nvvm_op].
  rewrite <- mbar_ix_sound, <- slot_ix_sound. reflexivity.
Qed.

Corollary lower_named_barrier_from_print : forall rs threads uc prog ids cs bid cnt ctx blk,
  async_cfg_consistent rs threads uc prog = true ->
  In (NvvmNamedBarrier ids cs bid cnt, ctx, blk) (prog_occs prog) ->
  lookup_str (const_table prog) ids = Some (bid, "i32"%string) /\
  lookup_str (const_table prog) cs = Some (cnt, "i32"%string) /\
  forall roles el it,
    lower_nvvm_op (ring_spec_cfg rs) roles el it (NvvmNamedBarrier ids cs bid cnt) =
    [ActBarSync bid roles cnt].
Proof.
  intros rs threads uc prog ids cs bid cnt ctx blk Hok Hin.
  pose proof (async_cfg_consistent_op_sound _ _ _ _ Hok _ _ _ Hin) as (_ & _ & H1 & H2).
  repeat split; assumption.
Qed.

(** ** Role predicates: printed thread-id intervals *)

(** Roles occupy consecutive thread ranges in role-id order. *)
Fixpoint role_start (threads : role_id -> nat) (r : role_id) : nat :=
  match r with
  | O => 0
  | S q => role_start threads q + threads q
  end.

Definition role_interval (threads : role_id -> nat) (el : bool) (r : role_id) : nat * nat :=
  (role_start threads r, role_start threads r + (if el then 1 else threads r)).

Definition role_pred_intervals (threads : role_id -> nat) (act : list role_id) (el : bool)
  : list (nat * nat) :=
  map (role_interval threads el) act.

(** Semantics of the printed predicate (an [arith.ori] of
    [uge tid lo] [andi] [ult tid hi] tests) at thread id [t]. *)
Definition role_pred_holds (threads : role_id -> nat) (act : list role_id) (el : bool)
    (t : nat) : bool :=
  existsb (fun iv => (fst iv <=? t) && (t <? snd iv)) (role_pred_intervals threads act el).

Lemma role_pred_holds_spec : forall threads act el t,
  role_pred_holds threads act el t = true <->
  exists r, In r act /\ role_start threads r <= t < role_start threads r + (if el then 1 else threads r).
Proof.
  intros threads act el t. unfold role_pred_holds, role_pred_intervals.
  rewrite existsb_exists. split.
  - intros [iv [Hin Hiv]]. apply in_map_iff in Hin as [r [<- Hr]].
    exists r. split; [exact Hr|]. cbn in Hiv.
    apply andb_prop in Hiv as [H1 H2]. apply Nat.leb_le in H1. apply Nat.ltb_lt in H2. lia.
  - intros [r [Hr Ht]]. exists (role_interval threads el r). split.
    + apply in_map. exact Hr.
    + cbn. apply andb_true_intro. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia.
Qed.

Lemma role_start_mono : forall threads a b, a <= b ->
  role_start threads a + threads a <= role_start threads b \/ a = b.
Proof.
  intros threads a b Hab. induction Hab as [|b Hab IH]; [right; reflexivity|].
  left. cbn [role_start]. destruct IH as [IH|IH]; [lia|subst; lia].
Qed.

(** Thread ranges of distinct roles are disjoint, so a thread id determines
    its role. *)
Lemma role_ranges_disjoint : forall threads r1 r2 t,
  role_start threads r1 <= t < role_start threads r1 + threads r1 ->
  role_start threads r2 <= t < role_start threads r2 + threads r2 ->
  r1 = r2.
Proof.
  intros threads r1 r2 t H1 H2.
  destruct (Nat.le_ge_cases r1 r2) as [H|H];
    [destruct (role_start_mono threads r1 r2 H) as [Hm|Hm]
    |destruct (role_start_mono threads r2 r1 H) as [Hm|Hm]]; auto; lia.
Qed.

Lemma nat_nodupb_spec : forall xs, nat_nodupb xs = true -> NoDup xs.
Proof.
  induction xs as [|x rest IH]; intros H; [constructor|].
  cbn in H. apply andb_prop in H as [H1 H2]. constructor; [|auto].
  intros Hin. apply nat_in_list_true_iff in Hin. rewrite Hin in H1. discriminate.
Qed.

Lemma role_val_eqb_eq : forall a b, role_val_eqb a b = true -> a = b.
Proof.
  intros [a1 a2] [b1 b2] H. unfold role_val_eqb in H. cbn in H.
  apply andb_prop in H as [H1 H2]. apply nat_list_eqb_eq in H1. apply Bool.eqb_prop in H2.
  subst. reflexivity.
Qed.

Theorem async_cfg_consistent_role_sound : forall rs threads uc prog,
  async_cfg_consistent rs threads uc prog = true ->
  forall p act el has_else ctxr,
    In (p, act, el, has_else, ctxr) (stmt_role_ifs (rs_roles rs) prog) ->
    act <> [] /\ NoDup act /\ incl act ctxr /\
    lookup_str (role_table (stmt_role_ifs (rs_roles rs) prog)) p = Some (act, el) /\
    (el = true -> has_else = true -> forall r, In r act -> threads r = 1) /\
    (forall t, role_pred_holds threads act el t = true <->
       exists r, In r act /\
         role_start threads r <= t < role_start threads r + (if el then 1 else threads r)).
Proof.
  intros rs threads uc prog Hok p act el has_else ctxr Hin.
  unfold async_cfg_consistent in Hok.
  repeat (apply andb_prop in Hok as [Hok ?]).
  match goal with H : forallb (role_if_okb threads) _ = true |- _ => rename H into Hifs end.
  match goal with H : table_functional role_val_eqb _ = true |- _ => rename H into Hrt end.
  rewrite forallb_forall in Hifs. pose proof (Hifs _ Hin) as Hx.
  unfold role_if_okb in Hx.
  apply andb_prop in Hx as [Hx Hel]. apply andb_prop in Hx as [Hx Hsub].
  apply andb_prop in Hx as [Hne Hnd].
  split; [destruct act; [discriminate|discriminate]|].
  split; [apply nat_nodupb_spec; exact Hnd|].
  split; [intros r Hr; rewrite forallb_forall in Hsub;
          apply nat_in_list_true_iff, Hsub, Hr|].
  split.
  { apply table_functional_lookup with (eqb := role_val_eqb);
      [exact role_val_eqb_eq | exact Hrt |].
    unfold role_table. apply in_map_iff. exists (p, act, el, has_else, ctxr). split; auto. }
  split; [|apply role_pred_holds_spec].
  intros -> -> r Hr. cbn in Hel. rewrite forallb_forall in Hel.
  apply Nat.eqb_eq, Hel, Hr.
Qed.

(** ** Kernel printer: a complete [gpu.module] whose text carries the inputs *)

Section KernelPrinter.
  Local Open Scope string_scope.

  Definition knl := nvvm_newline.

  Definition ssa_tail (s : string) : string :=
    match s with
    | String c t => if Ascii.eqb c "%"%char then t else s
    | EmptyString => s
    end.

  Definition kref_name (ctx : option string) (base : string) : string :=
    match ctx with None => base | Some iv => base ++ "_" ++ ssa_tail iv end.

  Definition kslot (ctx : option string) (r : smem_slot_ref) : string :=
    kref_name ctx r.(ssr_ptr_ssa).
  Definition kslot_cl (ctx : option string) (r : smem_slot_ref) : string :=
    kslot ctx r ++ "_cl".
  Definition kmbar (ctx : option string) (m : mbar_ref) : string :=
    kref_name ctx m.(mr_ptr_ssa).

  (** Exact 64-bit unsigned remainder [a mod d] using 32-bit word arithmetic for non-power-of-two [0 < d < 2^16].
      With [a = h 2^32 + l], [a mod d = ((h mod d) (2^32 mod d) + (l mod d)) mod d]; since [d < 2^16],
      [(d - 1)^2 + (d - 1) < 2^32], so every 32-bit operation is exact for every 64-bit [a]. *)
  Definition ix_print_mod32 (ind nm : string) (d : nat) : string :=
    let a := nm ++ "_a" in
    let dn := N.of_nat d in
    let m32 := N.to_nat (4294967296 mod dn)%N in
    ind ++ nm ++ "_w = arith.index_cast " ++ a ++ " : index to i64" ++ knl ++
    ind ++ nm ++ "_c32 = arith.constant 32 : i64" ++ knl ++
    ind ++ nm ++ "_h = arith.shrui " ++ nm ++ "_w, " ++ nm ++ "_c32 : i64" ++ knl ++
    ind ++ nm ++ "_h32 = arith.trunci " ++ nm ++ "_h : i64 to i32" ++ knl ++
    ind ++ nm ++ "_l32 = arith.trunci " ++ nm ++ "_w : i64 to i32" ++ knl ++
    ind ++ nm ++ "_d32 = arith.constant " ++ nvvm_nat d ++ " : i32" ++ knl ++
    ind ++ nm ++ "_rh = arith.remui " ++ nm ++ "_h32, " ++ nm ++ "_d32 : i32" ++ knl ++
    ind ++ nm ++ "_rl = arith.remui " ++ nm ++ "_l32, " ++ nm ++ "_d32 : i32" ++ knl ++
    (if Nat.eqb m32 1 then
       ind ++ nm ++ "_t = arith.addi " ++ nm ++ "_rh, " ++ nm ++ "_rl : i32" ++ knl ++
       ind ++ nm ++ "_ge = arith.cmpi uge, " ++ nm ++ "_t, " ++ nm ++ "_d32 : i32" ++ knl ++
       ind ++ nm ++ "_td = arith.subi " ++ nm ++ "_t, " ++ nm ++ "_d32 : i32" ++ knl ++
       ind ++ nm ++ "_r = arith.select " ++ nm ++ "_ge, " ++ nm ++ "_td, " ++ nm ++ "_t : i32" ++ knl
     else
       ind ++ nm ++ "_m32 = arith.constant " ++ nvvm_nat m32 ++ " : i32" ++ knl ++
       ind ++ nm ++ "_s = arith.muli " ++ nm ++ "_rh, " ++ nm ++ "_m32 : i32" ++ knl ++
       ind ++ nm ++ "_t = arith.addi " ++ nm ++ "_s, " ++ nm ++ "_rl : i32" ++ knl ++
       ind ++ nm ++ "_r = arith.remui " ++ nm ++ "_t, " ++ nm ++ "_d32 : i32" ++ knl) ++
    ind ++ nm ++ " = arith.index_castui " ++ nm ++ "_r : i32 to index" ++ knl.

  (** Exact 64-bit quotient parity [((iv / d) + f) mod 2] using 32-bit arithmetic for non-power-of-two [0 < d < 2^16].
      With [iv = h 2^32 + l], [h = qh d + rh], [l = ql d + rl], [2^32 = K d + m32]:
      [iv / d = qh 2^32 + ql + rh K + (rh m32 + rl) / d], so modulo 2 the even term [qh 2^32] drops and
      [((iv / d) + f) mod 2 = (ql xor (rh * (K mod 2)) xor ((rh m32 + rl) / d) xor (f mod 2)) and 1]. *)
  Definition ix_print_div_mod2_32 (ind iv nm : string) (d f : nat) : string :=
    let dn := N.of_nat d in
    let m32 := N.to_nat (4294967296 mod dn)%N in
    let kodd := N.eqb ((4294967296 / dn) mod 2)%N 1%N in
    let fodd := Nat.odd f in
    ind ++ nm ++ "_w = arith.index_cast " ++ iv ++ " : index to i64" ++ knl ++
    ind ++ nm ++ "_c32 = arith.constant 32 : i64" ++ knl ++
    ind ++ nm ++ "_h = arith.shrui " ++ nm ++ "_w, " ++ nm ++ "_c32 : i64" ++ knl ++
    ind ++ nm ++ "_h32 = arith.trunci " ++ nm ++ "_h : i64 to i32" ++ knl ++
    ind ++ nm ++ "_l32 = arith.trunci " ++ nm ++ "_w : i64 to i32" ++ knl ++
    ind ++ nm ++ "_d32 = arith.constant " ++ nvvm_nat d ++ " : i32" ++ knl ++
    ind ++ nm ++ "_ql = arith.divui " ++ nm ++ "_l32, " ++ nm ++ "_d32 : i32" ++ knl ++
    ind ++ nm ++ "_rl = arith.remui " ++ nm ++ "_l32, " ++ nm ++ "_d32 : i32" ++ knl ++
    ind ++ nm ++ "_rh = arith.remui " ++ nm ++ "_h32, " ++ nm ++ "_d32 : i32" ++ knl ++
    (if Nat.eqb m32 1 then
       ind ++ nm ++ "_t = arith.addi " ++ nm ++ "_rh, " ++ nm ++ "_rl : i32" ++ knl ++
       ind ++ nm ++ "_ge = arith.cmpi uge, " ++ nm ++ "_t, " ++ nm ++ "_d32 : i32" ++ knl ++
       ind ++ nm ++ "_qt = arith.extui " ++ nm ++ "_ge : i1 to i32" ++ knl
     else
       ind ++ nm ++ "_m32 = arith.constant " ++ nvvm_nat m32 ++ " : i32" ++ knl ++
       ind ++ nm ++ "_s = arith.muli " ++ nm ++ "_rh, " ++ nm ++ "_m32 : i32" ++ knl ++
       ind ++ nm ++ "_t = arith.addi " ++ nm ++ "_s, " ++ nm ++ "_rl : i32" ++ knl ++
       ind ++ nm ++ "_qt = arith.divui " ++ nm ++ "_t, " ++ nm ++ "_d32 : i32" ++ knl) ++
    ind ++ nm ++ "_p0 = arith.xori " ++ nm ++ "_ql, " ++ nm ++ "_qt : i32" ++ knl ++
    (if kodd then
       ind ++ nm ++ "_p1 = arith.xori " ++ nm ++ "_p0, " ++ nm ++ "_rh : i32" ++ knl
     else
       ind ++ nm ++ "_z0 = arith.constant 0 : i32" ++ knl ++
       ind ++ nm ++ "_p1 = arith.xori " ++ nm ++ "_p0, " ++ nm ++ "_z0 : i32" ++ knl) ++
    ind ++ nm ++ "_c1 = arith.constant 1 : i32" ++ knl ++
    (if fodd then
       ind ++ nm ++ "_p2 = arith.xori " ++ nm ++ "_p1, " ++ nm ++ "_c1 : i32" ++ knl ++
       ind ++ nm ++ "_r = arith.andi " ++ nm ++ "_p2, " ++ nm ++ "_c1 : i32" ++ knl
     else
       ind ++ nm ++ "_r = arith.andi " ++ nm ++ "_p1, " ++ nm ++ "_c1 : i32" ++ knl) ++
    ind ++ nm ++ " = arith.index_castui " ++ nm ++ "_r : i32 to index" ++ knl.

  (** Prints [nm : index = e] where [IxIv] is the induction variable [iv]. *)
  Fixpoint print_ix (ind iv nm : string) (e : ix_expr) : string :=
    match e with
    | IxIv =>
        ind ++ nm ++ "_z = arith.constant 0 : index" ++ knl ++
        ind ++ nm ++ " = arith.addi " ++ iv ++ ", " ++ nm ++ "_z : index" ++ knl
    | IxConst n =>
        ind ++ nm ++ " = arith.constant " ++ nvvm_nat n ++ " : index" ++ knl
    | IxAdd a b =>
        print_ix ind iv (nm ++ "_a") a ++ print_ix ind iv (nm ++ "_b") b ++
        ind ++ nm ++ " = arith.addi " ++ nm ++ "_a, " ++ nm ++ "_b : index" ++ knl
    | IxMod a d =>
        match d, a with
        | 2, IxAdd (IxDiv IxIv d0) (IxConst f) =>
            if negb (Nat.eqb (Nat.land d0 (d0 - 1)) 0) && Nat.ltb d0 65536 then
              ix_print_div_mod2_32 ind iv nm d0 f
            else
              print_ix ind iv (nm ++ "_a") a ++
              ind ++ nm ++ "_d = arith.constant 2 : index" ++ knl ++
              ind ++ nm ++ " = arith.remui " ++ nm ++ "_a, " ++ nm ++ "_d : index" ++ knl
        | _, _ =>
            print_ix ind iv (nm ++ "_a") a ++
            if negb (Nat.eqb (Nat.land d (d - 1)) 0) && Nat.ltb d 65536 then
              ix_print_mod32 ind nm d
            else
              ind ++ nm ++ "_d = arith.constant " ++ nvvm_nat d ++ " : index" ++ knl ++
              ind ++ nm ++ " = arith.remui " ++ nm ++ "_a, " ++ nm ++ "_d : index" ++ knl
        end
    | IxDiv a d =>
        print_ix ind iv (nm ++ "_a") a ++
        ind ++ nm ++ "_d = arith.constant " ++ nvvm_nat d ++ " : index" ++ knl ++
        ind ++ nm ++ " = arith.divui " ++ nm ++ "_a, " ++ nm ++ "_d : index" ++ knl
    end.

  Definition print_ix_i64 (ind iv nm : string) (e : ix_expr) : string :=
    print_ix ind iv (nm ++ "_ix") e ++
    ind ++ nm ++ "_i64 = arith.index_cast " ++ nm ++ "_ix : index to i64" ++ knl.

  Definition ctx_iv (ctx : option string) : string :=
    match ctx with Some iv => iv | None => "%c0" end.

  (** Address of slot [r] (or wgmma descriptor when [desc]) in context [ctx]:
      [smem_base + slot_ix * slot_bytes] / [desc_base + slot_ix * desc_stride]. *)
  Definition print_slot_def (rs : ring_spec) (ind : string) (ctx : option string)
      (r : smem_slot_ref) (desc : bool) : string :=
    let n := kslot ctx r in
    print_ix_i64 ind (ctx_iv ctx) n (slot_ix rs ctx r) ++
    if desc then
      ind ++ n ++ "_off = arith.muli " ++ n ++ "_i64, %kc_desc_stride : i64" ++ knl ++
      ind ++ n ++ " = arith.addi %kc_desc_base, " ++ n ++ "_off : i64" ++ knl
    else
      ind ++ n ++ "_off = arith.muli " ++ n ++ "_i64, %kc_slot_bytes : i64" ++ knl ++
      ind ++ n ++ " = llvm.getelementptr %kc_smem_base[" ++ n ++
        "_off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ knl ++
      ind ++ kslot_cl ctx r ++ " = llvm.addrspacecast " ++ n ++
        " : !llvm.ptr<3> to !llvm.ptr<7>" ++ knl.

  Definition print_mbar_def (rs : ring_spec) (ind : string) (ctx : option string)
      (m : mbar_ref) : string :=
    let n := kmbar ctx m in
    print_ix_i64 ind (ctx_iv ctx) n (mbar_ix rs ctx m) ++
    ind ++ n ++ " = llvm.getelementptr %kc_mbar_base[" ++ n ++
      "_i64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i64" ++ knl.

  Fixpoint dedup_by_name {A : Type} (seen : list string) (xs : list (string * A))
    : list (string * A) :=
    match xs with
    | [] => []
    | (k, v) :: rest =>
        if existsb (String.eqb k) seen then dedup_by_name seen rest
        else (k, v) :: dedup_by_name (k :: seen) rest
    end.

  (** Refs used directly in [s] in context [ctx] (the loop body for a loop
      context, the straight-line program otherwise). *)
  Definition ctx_slot_refs (ctx : option string) (s : async_mlir_stmt)
    : list (string * (smem_slot_ref * bool)) :=
    let occs := match ctx with
                | None => filter (fun o => match snd (fst o) with None => true | _ => false end)
                            (stmt_occs [] None s)
                | Some iv => stmt_occs [] (Some iv) s
                end in
    let smem := match ctx with
                | None => filter (fun rc => match snd rc with None => true | _ => false end)
                            (stmt_smem_occs None s)
                | Some iv => stmt_smem_occs (Some iv) s
                end in
    dedup_by_name []
      (map (fun rd => ((fst rd).(ssr_ptr_ssa), rd))
           (flat_map (fun o => op_slot_refs (fst (fst o))) occs ++
            map (fun rc => (fst rc, false)) smem)%list).

  Definition ctx_mbar_refs (ctx : option string) (s : async_mlir_stmt)
    : list (string * mbar_ref) :=
    let occs := match ctx with
                | None => filter (fun o => match snd (fst o) with None => true | _ => false end)
                            (stmt_occs [] None s)
                | Some iv => stmt_occs [] (Some iv) s
                end in
    dedup_by_name []
      (flat_map (fun o => match nvvm_op_mbar_ref (fst (fst o)) with
                          | Some m => [(m.(mr_ptr_ssa), m)]
                          | None => []
                          end) occs).

  Definition print_ref_defs (rs : ring_spec) (ind : string) (ctx : option string)
      (s : async_mlir_stmt) : string :=
    String.concat "" (map (fun x => print_slot_def rs ind ctx (fst (snd x)) (snd (snd x)))
                          (ctx_slot_refs ctx s)) ++
    String.concat "" (map (fun x => print_mbar_def rs ind ctx (snd x)) (ctx_mbar_refs ctx s)).

  Definition kernel_op_pre (rs : ring_spec) (ind : string) (ctx : option string)
      (op : nvvm_op) : string :=
    match op with
    | NvvmMbarTryWaitParity m par _ =>
        print_ix ind (ctx_iv ctx) (par ++ "_ix") (parity_ix rs ctx m) ++
        ind ++ par ++ " = arith.index_cast " ++ par ++ "_ix : index to i32" ++ knl
    | NvvmMbarArriveStage dst_tok m stage_off _ =>
        print_ix_i64 ind (ctx_iv ctx) (dst_tok ++ "_mp")
          (IxAdd (IxConst m.(mr_id)) (IxMod (IxAdd IxIv (IxConst stage_off)) (rs_mbar_depth rs))) ++
        ind ++ dst_tok ++ "_mp = llvm.getelementptr %kc_mbar_base[" ++ dst_tok ++
          "_mp_i64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i64" ++ knl
    | NvvmMbarArriveRemoteWarps tag m stage_off _ _ _ =>
        print_ix_i64 ind (ctx_iv ctx) (tag ++ "_mp")
          (IxAdd (IxConst m.(mr_id)) (IxMod (IxAdd IxIv (IxConst stage_off)) (rs_mbar_depth rs))) ++
        ind ++ tag ++ "_mp = llvm.getelementptr %kc_mbar_base[" ++ tag ++
          "_mp_i64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i64" ++ knl
    | _ => ""
    end.

  Definition kernel_hook (rs : ring_spec) : async_print_hook :=
    mk_async_print_hook kslot kslot_cl kmbar (kernel_op_pre rs)
      (fun ind iv body => print_ref_defs rs ind (Some iv) body) prim_name_line no_type_text false.

  (** Printed role predicate [p]: OR over the active roles' thread intervals
      of [lo <= tid < hi] (see [role_pred_holds]). *)
  Fixpoint print_role_intervals (ind p : string) (k : nat) (ivs : list (nat * nat)) : string :=
    match ivs with
    | [] => ind ++ p ++ " = arith.ori " ++ p ++ "_acc" ++ nvvm_nat k ++ ", " ++ p ++ "_f : i1" ++ knl
    | (lo, hi) :: rest =>
        let q := p ++ "_" ++ nvvm_nat k in
        ind ++ q ++ "_lo = arith.constant " ++ nvvm_nat lo ++ " : i32" ++ knl ++
        ind ++ q ++ "_hi = arith.constant " ++ nvvm_nat hi ++ " : i32" ++ knl ++
        ind ++ q ++ "_ge = arith.cmpi uge, %kc_tid, " ++ q ++ "_lo : i32" ++ knl ++
        ind ++ q ++ "_lt = arith.cmpi ult, %kc_tid, " ++ q ++ "_hi : i32" ++ knl ++
        ind ++ q ++ " = arith.andi " ++ q ++ "_ge, " ++ q ++ "_lt : i1" ++ knl ++
        ind ++ p ++ "_acc" ++ nvvm_nat (S k) ++ " = arith.ori " ++ p ++ "_acc" ++
          nvvm_nat k ++ ", " ++ q ++ " : i1" ++ knl ++
        print_role_intervals ind p (S k) rest
    end.

  Definition print_role_pred (threads : role_id -> nat) (ind p : string)
      (act : list role_id) (el : bool) : string :=
    ind ++ p ++ "_f = arith.constant false" ++ knl ++
    ind ++ p ++ "_acc0 = arith.constant false" ++ knl ++
    print_role_intervals ind p 0 (role_pred_intervals threads act el).

  (** Free operands (name, MLIR type) of ops / statements. *)
  Definition op_free_operands (op : nvvm_op) : list (string * string) :=
    match op with
    | NvvmCpAsyncSharedGlobal _ src _ _ pred =>
        (src, "!llvm.ptr<1>") :: match pred with Some sz => [(sz, "i32")] | None => [] end
    | NvvmCpAsyncSharedGlobalN _ _ ls _ =>
        flat_map (fun l => (l.(cl_off), "i64") ::
                           (match l.(cl_guard) with Some g => [(g, "i1")] | None => [] end ++
                            match l.(cl_words) with
                            | [] => (l.(cl_src), "!llvm.ptr<1>") ::
                                    match l.(cl_pred) with Some sz => [(sz, "i32")] | None => [] end
                            | ws => flat_map (fun w => (fst w, "!llvm.ptr<1>") ::
                                      match snd w with Some sz => [(sz, "i32")] | None => [] end) ws
                            end)) ls
    | NvvmMmaSync _ a b c _ _ =>
        (map (fun x => (x, "i32")) a ++ map (fun x => (x, "i32")) b ++ map (fun x => (x, "f32")) c)%list
    | NvvmVoteSync _ _ mask pred => [(mask, "i32"); (pred, "i1")]
    | NvvmWgmmaMmaAsync acc _ _ _ n _ _ _ _
    | NvvmWgmmaMmaAsyncBf16 acc _ _ _ n _ _ _ _
    | NvvmWgmmaMmaAsyncFp8 acc _ _ _ n _ _ _ _
    | NvvmWgmmaMmaAsyncFp16 acc _ _ _ n _ _ _ _
    | NvvmWgmmaMmaAsyncFp8Fmt _ _ acc _ _ _ n _ _ _ _ => [(acc.(arr_acc_ssa), nvvm_repeat_type "f32" (n / 2))]
    | NvvmMbarTryWaitParity _ _ ticks
    | NvvmMbarTryWaitParityConst _ _ ticks _ => [(ticks, "i32")]
    | NvvmCpAsyncBulkTensorLoad _ tmap _ coords mask _ =>
        (tmap, "!llvm.ptr") :: (map (fun x => (x, "i32")) coords ++
        match mask with Some m => [(m, "i16")] | None => [] end)%list
    | NvvmCpAsyncBulkTensorStore tmap _ coords =>
        (tmap, "!llvm.ptr") :: map (fun x => (x, "i32")) coords
    | NvvmBarWarpSync mask => [(mask, "i32")]
    | NvvmVoteStore _ _ _ pred => [(pred, "i1")]
    | NvvmTmaIm2colLoad _ tmap _ coords offsets _ =>
        (tmap, "!llvm.ptr") :: map (fun x => (x, "i32")) coords ++ map (fun x => (x, "i16")) offsets
    | NvvmInlineAsmStoreCs ptr vals => (ptr, "!llvm.ptr<1>") :: map (fun x => (x, "i32")) vals
    | NvvmMapa _ ptr rank => [(ptr, "!llvm.ptr<3>"); (rank, "i32")]
    (* #1697, Group 8: register operands are primitive values [%v<n>] *)
    | NvvmLdMatrixAt _ _ _ l _ | NvvmSmemLoadAt _ _ _ l | NvvmSmemVecLoadAt _ _ _ l => [(l.(cl_off), "i64")]
    | NvvmSmemStoreN _ _ w0 ws => flat_map (fun w => [((snd w).(cl_off), "i64"); (vreg (fst w), "i32")]) (smem_store_words w0 ws)
    | NvvmSmemVecStoreN _ _ w0 ws => flat_map (fun w => ((snd w).(cl_off), "i64") :: map (fun v => (vreg v, "f32")) (fst w)) (smem_vec_store_words w0 ws)
    | NvvmWgmmaAccRead src n _ _ _ => [(src, wg_acc_type n)]
    | NvvmMmaSyncU _ _ a b c _ _ =>
        (map (fun x => (vreg x, "i32")) a ++ map (fun x => (vreg x, "i32")) b ++ map (fun x => (vreg x, "f32")) c)%list
    | NvvmGlobalPtr _ mref _ mtext off => [(vreg mref, mtext); (vreg off, "i64")]
    | NvvmGlobalVecStore _ vals mref _ mtext ix _ =>
        (map (fun x => (vreg x, "f32")) vals ++ [(vreg mref, mtext); (vreg ix, "index")])%list
    | NvvmHwExpF32 _ src => [(vreg src, "f32")]
    | NvvmHwDivF32 _ num den => [(vreg num, "f32"); (vreg den, "f32")]
    | NvvmShflBflyF32 _ src _ => [(vreg src, "f32")]
    | NvvmGlobalVecLoad _ _ mref _ mtext ix _ => [(vreg mref, mtext); (vreg ix, "index")]
    | NvvmGlobalSelectVecLoad4 _ _ c_hi c_lo m0 m1 m2 m3 _ mtext ix _ =>
        [(vreg c_hi, "i1"); (vreg c_lo, "i1");
         (vreg m0, mtext); (vreg m1, mtext); (vreg m2, mtext); (vreg m3, mtext);
         (vreg ix, "index")]
    | NvvmGlobalAligned16 _ _ mref _ mtext => [(vreg mref, mtext)]
    | NvvmSqrtRnF _ src => [(vreg src, "f32")]
    | NvvmTmapPtr _ mref => [(vreg mref, "memref<32xi32>")]
    | NvvmCpAsyncBulkTensorLoadN _ _ tmap _ s0 ss =>
        (tmap, "!llvm.ptr") :: flat_map (fun x => map (fun c => (c, "i32")) (snd (fst x))) (tma_sub_list s0 ss)
    | NvvmSmemDescSw128 _ _ off _ => [(vreg off, "i64")]
    | NvvmWgmmaMmaAsyncDesc acc da db _ _ _ n _ _ _ _ =>
        [(acc.(arr_acc_ssa), nvvm_repeat_type "f32" (n / 2)); (vreg da, "i64"); (vreg db, "i64")]
    | NvvmWgmmaMmaAsyncRs _ acc a0 a1 a2 a3 db one _ _ n _ =>
        [(acc.(arr_acc_ssa), nvvm_repeat_type "f32" (n / 2));
         (vreg a0, "i32"); (vreg a1, "i32"); (vreg a2, "i32"); (vreg a3, "i32");
         (vreg db, "i64"); (vreg one, "i32")]
    | NvvmSmemLoadVec2At _ _ _ _ l | NvvmSmemLoadVec4At _ _ _ _ _ _ l => [(l.(cl_off), "i64")]
    | NvvmSmemStoreVec2At _ v0 v1 _ l => [(l.(cl_off), "i64"); (vreg v0, "f32"); (vreg v1, "f32")]
    | NvvmSmemStoreVec4At _ v0 v1 v2 v3 _ l =>
        [(l.(cl_off), "i64"); (vreg v0, "i32"); (vreg v1, "i32"); (vreg v2, "i32"); (vreg v3, "i32")]
    | NvvmSmemStoreVec2N _ _ w0 ws =>
        flat_map (fun x => [((snd x).(cl_off), "i64"); (vreg (fst (fst x)), "f32"); (vreg (snd (fst x)), "f32")]) (w0 :: ws)
    | NvvmSmemStoreVec4N _ _ w0 ws =>
        flat_map (fun x =>
          let '(v0, v1, v2, v3) := fst x in
          [((snd x).(cl_off), "i64"); (vreg v0, "i32"); (vreg v1, "i32"); (vreg v2, "i32"); (vreg v3, "i32")]) (w0 :: ws)
    | NvvmSmemStoreCondN _ cond _ w0 ws =>
        (vreg cond, "i1") ::
        flat_map (fun w => [((snd w).(cl_off), "i64"); (vreg (fst w), "i32")]) (smem_store_words w0 ws)
    | NvvmShflSyncBfly _ mask val off cl | NvvmShflSyncIdx _ mask val off cl =>
        [(vreg mask, "i32"); (vreg val, "i32"); (vreg off, "i32"); (vreg cl, "i32")]
    | NvvmHwEx2Approx _ src | NvvmHwRcpApprox _ src
    | NvvmHwTanhApprox _ src | NvvmHwRsqrtApprox _ src
    | NvvmHwSinF32 _ src | NvvmHwCosF32 _ src => [(vreg src, "f32")]
    | NvvmStMatrixAt _ srcs _ l _ => (l.(cl_off), "i64") :: map (fun v => (vreg v, "i32")) srcs
    | NvvmReduxSync _ src _ => [(vreg src, "i32")]
    | NvvmMbarArriveRemoteWarps _ _ _ wm l0 rk => [(wm, "i32"); (l0, "i1"); (rk, "i32")]
    | NvvmCpAsyncBulkTensorLoadOff _ _ off tmap _ cs mk _ =>
        (off, "i64") :: (tmap, "!llvm.ptr") :: map (fun c => (c, "i32")) cs ++
        match mk with Some m => [(m, "i16")] | None => [] end
    | _ => []
    end.

  Definition op_results (op : nvvm_op) : list string :=
    match op with
    | NvvmLdMatrix dst _ _ _ | NvvmMmaSync dst _ _ _ _ _ | NvvmVoteSync dst _ _ _
    | NvvmMbarArrive dst _ _ | NvvmMbarArriveStage dst _ _ _ | NvvmDynamicSharedMemory dst | NvvmMapa dst _ _
    | NvvmClusterCtaRank dst | NvvmVoteRead dst _ => [dst]
    | NvvmWgmmaMmaAsync acc _ _ _ _ _ _ _ _
    | NvvmWgmmaMmaAsyncBf16 acc _ _ _ _ _ _ _ _
    | NvvmWgmmaMmaAsyncFp8 acc _ _ _ _ _ _ _ _
    | NvvmWgmmaMmaAsyncFp16 acc _ _ _ _ _ _ _ _
    | NvvmWgmmaMmaAsyncFp8Fmt _ _ acc _ _ _ _ _ _ _ _
    | NvvmWgmmaMmaAsyncDesc acc _ _ _ _ _ _ _ _ _ _
    | NvvmWgmmaMmaAsyncRs _ acc _ _ _ _ _ _ _ _ _ _ => [acc.(arr_dst_ssa)]
    | NvvmLdMatrixAt _ dsts _ _ _ | NvvmMmaSyncU _ dsts _ _ _ _ _
    | NvvmSmemVecLoadAt _ dsts _ _ | NvvmGlobalSelectVecLoad4 _ dsts _ _ _ _ _ _ _ _ _ _ => map vreg dsts
    | NvvmGlobalPtr dst _ _ _ _ | NvvmSmemLoadAt _ dst _ _
    | NvvmHwExpF32 dst _ | NvvmHwDivF32 dst _ _ | NvvmShflBflyF32 dst _ _
    | NvvmSqrtRnF dst _ | NvvmGlobalAligned16 _ dst _ _ _
    | NvvmTmapPtr dst _ | NvvmSmemDescSw128 dst _ _ _
    | NvvmShflSyncBfly dst _ _ _ _ | NvvmShflSyncIdx dst _ _ _ _
    | NvvmHwEx2Approx dst _ | NvvmHwRcpApprox dst _ | NvvmHwTanhApprox dst _ | NvvmHwRsqrtApprox dst _
    | NvvmHwSinF32 dst _ | NvvmHwCosF32 dst _ | NvvmReduxSync dst _ _
    | NvvmClusterCtaRankReg dst => [vreg dst]
    | NvvmSmemLoadVec2At _ d0 d1 _ _ => [vreg d0; vreg d1]
    | NvvmSmemLoadVec4At _ d0 d1 d2 d3 _ _ => [vreg d0; vreg d1; vreg d2; vreg d3]
    | NvvmGlobalVecStore t _ _ _ _ _ _ => [t]
    | NvvmGlobalVecLoad t dsts _ _ _ _ _ => t :: map vreg dsts
    | NvvmWgmmaAccZero d _ _ => [d]
    | NvvmWgmmaAccRead _ _ _ d0 ds => map vreg (d0 :: ds)
    | _ => []
    end.

  Fixpoint stmt_free (s : async_mlir_stmt) : list (string * string) :=
    match s with
    | AsyncNvvm op => op_free_operands op
    | AsyncSmemStore v _ _ w => [(v, smem_access_type w)]
    | AsyncFor _ _ up _ _ body => (up, "index") :: stmt_free body
    | AsyncBranchIf c tb None => (c, "i1") :: stmt_free tb
    | AsyncBranchIf c tb (Some eb) => (c, "i1") :: (stmt_free tb ++ stmt_free eb)%list
    | AsyncRoleIf _ _ _ tb None => stmt_free tb
    | AsyncRoleIf _ _ _ tb (Some eb) => (stmt_free tb ++ stmt_free eb)%list
    | AsyncSeq a b => (stmt_free a ++ stmt_free b)%list
    | AsyncLocalIf c body => (c, "i1") :: stmt_free body
    | AsyncBranchIfV c _ tb eb => (c, "i1") :: (stmt_free tb ++ stmt_free eb)%list
    | _ => []
    end.

  Fixpoint stmt_results (s : async_mlir_stmt) : list string :=
    match s with
    | AsyncNvvm op => op_results op
    | AsyncSmemLoad d _ _ _ => [d]
    | AsyncFor iv _ _ _ _ body => iv :: stmt_results body
    | AsyncBranchIf _ tb None | AsyncRoleIf _ _ _ tb None => stmt_results tb
    | AsyncBranchIf _ tb (Some eb) | AsyncRoleIf _ _ _ tb (Some eb) =>
        (stmt_results tb ++ stmt_results eb)%list
    | AsyncSeq a b => (stmt_results a ++ stmt_results b)%list
    | AsyncLocalIf _ body => stmt_results body
    (* review 031 Q5: the branch defines its outputs *)
    | AsyncBranchIfV _ rs tb eb => (map (fun r => vreg (br_out r)) rs ++ stmt_results tb ++ stmt_results eb)%list
    | _ => []
    end.

  Definition kernel_args (rs : ring_spec) (prog : async_mlir_stmt) : list (string * string) :=
    let defined := (stmt_results prog ++ map fst (const_table prog) ++
                   map fst (role_table (stmt_role_ifs (rs_roles rs) prog)) ++
                   parity_names (prog_occs prog))%list in
    ([("%kc_mbar_base", "!llvm.ptr<3>"); ("%kc_smem_base", "!llvm.ptr<3>");
     ("%kc_slot_bytes", "i64"); ("%kc_desc_base", "i64"); ("%kc_desc_stride", "i64")] ++
    dedup_by_name []
      (filter (fun nt => negb (existsb (String.eqb (fst nt)) defined)) (stmt_free prog)))%list.

  Definition print_kernel_preamble (rs : ring_spec) (threads : role_id -> nat)
      (ind : string) (prog : async_mlir_stmt) : string :=
    ind ++ "%kc_tid = nvvm.read.ptx.sreg.tid.x : i32" ++ knl ++
    String.concat "" (map (fun c => ind ++ fst c ++ " = arith.constant " ++
                                    nvvm_nat (fst (snd c)) ++ " : " ++ snd (snd c) ++ knl)
                          (dedup_by_name [] (const_table prog))) ++
    String.concat "" (map (fun x => print_role_pred threads ind (fst x) (fst (snd x)) (snd (snd x)))
                          (dedup_by_name [] (role_table (stmt_role_ifs (rs_roles rs) prog)))) ++
    print_ref_defs rs ind None prog.

  Definition print_async_kernel (name : string) (rs : ring_spec) (threads : role_id -> nat)
      (prog : async_mlir_stmt) : string :=
    "gpu.module @kcert_async {" ++ knl ++
    "  gpu.func @" ++ name ++ "(" ++
      nvvm_join ", " (map (fun a => fst a ++ ": " ++ snd a) (kernel_args rs prog)) ++
      ") kernel {" ++ knl ++
    print_kernel_preamble rs threads "    " prog ++
    print_async_mlir_stmt_with (kernel_hook rs) None "    " prog ++
    "    gpu.return" ++ knl ++
    "  }" ++ knl ++
    "}" ++ knl.

  (** The kernel prints every op with the names of the address computations
      above, which [print_slot_def] / [print_mbar_def] / [kernel_op_pre]
      define from [slot_ix] / [mbar_ix] / [parity_ix]. *)
  Lemma print_kernel_op_spec : forall rs ctx ind op,
    print_async_mlir_stmt_with (kernel_hook rs) ctx ind (AsyncNvvm op) =
    kernel_op_pre rs ind ctx op ++ ind ++
    print_nvvm_op_at (kslot ctx) (kslot_cl ctx) (kmbar ctx) op ++ nvvm_newline.
  Proof. reflexivity. Qed.
End KernelPrinter.

(** ** The real composites *)

Definition wgmma_ring_spec (R : nat) : ring_spec :=
  mk_ring_spec [RoleProd; RoleCons0; RoleCons1] R
    (fun b => if (b <? 3)%nat then R else 2)
    (fun b => if (b <? 3)%nat then b * R else 3 * R + 2 * (b - 3))
    R true (fun id => negb (id <? R)) (fun mid => if (mid <? R)%nat then 3 else 0).

Definition cp_async_ring_spec (stages : nat) : ring_spec :=
  mk_ring_spec [RoleT0; RoleT1] stages (fun _ => stages) (fun b => b * stages)
    stages false (fun _ => false) (fun _ => 1).

Theorem wgmma_ring_cfg_agree : forall R,
  cfg_agree (wgmma_ring_cfg R) (ring_spec_cfg (wgmma_ring_spec R)).
Proof.
  intros R. unfold cfg_agree, wgmma_ring_cfg, ring_spec_cfg, wgmma_ring_spec,
    rs_slot_index, rs_mbar_index, rs_parity.
  cbn [acc_num_stages acc_all_roles acc_mbar_tokens acc_slot_index acc_mbar_index
       acc_mbar_parity rs_roles rs_num_stages rs_slot_depth rs_slot_base rs_mbar_depth
       rs_parity_phased rs_parity_flip rs_tokens].
  repeat split.
  - intros r it. destruct (ssr_buf r <? 3); reflexivity.
  - intros m it. destruct (mr_id m <? R), (Nat.odd (it / R)); reflexivity.
Qed.

Theorem cp_async_ring_cfg_agree : forall stages,
  cfg_agree (cp_async_ring_cfg stages) (ring_spec_cfg (cp_async_ring_spec stages)).
Proof.
  intros stages. unfold cfg_agree. repeat split.
Qed.

(** The composites' proved executions are executions under the printed
    (derived) configuration and back. *)
Corollary wgmma_exec_printed_cfg : forall R roles el it s st o,
  exec_stmt (wgmma_ring_cfg R) roles el it s st o <->
  exec_stmt (ring_spec_cfg (wgmma_ring_spec R)) roles el it s st o.
Proof.
  intros. split; apply exec_stmt_cfg_agree;
    [|apply cfg_agree_sym]; apply wgmma_ring_cfg_agree.
Qed.

Corollary cp_async_exec_printed_cfg : forall stages roles el it s st o,
  exec_stmt (cp_async_ring_cfg stages) roles el it s st o <->
  exec_stmt (ring_spec_cfg (cp_async_ring_spec stages)) roles el it s st o.
Proof.
  intros. split; apply exec_stmt_cfg_agree;
    [|apply cfg_agree_sym]; apply cp_async_ring_cfg_agree.
Qed.

(** Thread counts used for the role predicates are the composites' own. *)
Lemma wgmma_threads_state : forall R, es_role_threads (wgmma_init_state R) = wgmma_threads.
Proof. reflexivity. Qed.
Lemma cp_async_threads_state : forall s, es_role_threads (cp_async_init_state s) = cp_async_threads.
Proof. reflexivity. Qed.

(** Representative TMA box sizes (bytes) of the A halves and B tile. *)
Definition wgmma_box_a : nat := 8 * 1024.
Definition wgmma_box_b : nat := 16 * 1024.

(** Declared block-uniform branch conditions.  [wgmma_two_ring_program] has
    no [AsyncBranchIf].  The cp.async ring's [%wfull] (issue the next stage
    or only commit an empty group) is computed from the loop index [%k] and
    the uniform kernel argument [%K] only, so every thread of the block
    evaluates it identically. *)
Definition wgmma_uniform_conds : list string := [].
Definition cp_async_uniform_conds : list string := ["%wfull"%string].

Definition wgmma_program_inst (R : nat) : async_mlir_stmt :=
  wgmma_two_ring_program R wgmma_box_a wgmma_box_a wgmma_box_b.

Theorem wgmma_two_ring_consistent_2 :
  async_cfg_consistent (wgmma_ring_spec 2) wgmma_threads wgmma_uniform_conds (wgmma_program_inst 2) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem wgmma_two_ring_consistent_3 :
  async_cfg_consistent (wgmma_ring_spec 3) wgmma_threads wgmma_uniform_conds (wgmma_program_inst 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem wgmma_two_ring_consistent_4 :
  async_cfg_consistent (wgmma_ring_spec 4) wgmma_threads wgmma_uniform_conds (wgmma_program_inst 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem cp_async_ring_consistent_3 :
  async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds (cp_async_ring_program 3) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cp_async_ring_consistent_4 :
  async_cfg_consistent (cp_async_ring_spec 4) cp_async_threads cp_async_uniform_conds (cp_async_ring_program 4) = true.
Proof. vm_compute. reflexivity. Qed.
Theorem cp_async_ring_consistent_5 :
  async_cfg_consistent (cp_async_ring_spec 5) cp_async_threads cp_async_uniform_conds (cp_async_ring_program 5) = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Rejections of mutated programs / configurations *)

Module ConsistencyCex.
  Local Open Scope string_scope.

  (** The first thread of role 0 does [ops]. *)
  Definition by_lead (ops : list async_mlir_stmt) : async_mlir_stmt :=
    AsyncRoleIf "%lead_t0" [RoleT0] true (async_seq ops) None.

  (** Expect-tx byte count that is not the sum of the printed box bytes. *)
  Definition bad_tx_prog : async_mlir_stmt :=
    by_lead
      [ AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) "%tx" 100);
        AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) "%tmap"
                     (mk_mbar_ref 0) ["%x"] None 64) ].
  Theorem cex_tx_bytes_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_tx_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** The same for an im2col load, whose byte count is derived: 64 pixels are
      8192 bytes, and 128 bytes less, or the 64-byte-per-pixel count, is
      refused.  So are 257 pixels and a rank-4 load with three offsets. *)
  Definition im2col_prog (bytes pixels : nat) (offsets : list string) : async_mlir_stmt :=
    by_lead
      [ AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) "%tx" bytes);
        AsyncNvvm (NvvmTmaIm2colLoad (mk_smem_slot_ref 0 0) "%tmap" (mk_mbar_ref 0)
                     ["%c"; "%w"; "%h"; "%n"] offsets pixels) ].
  Theorem cex_im2col_rejected :
    map (async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds)
      [im2col_prog (64 * 128) 64 ["%ow"; "%oh"]; im2col_prog (63 * 128) 64 ["%ow"; "%oh"];
       im2col_prog (64 * 64) 64 ["%ow"; "%oh"]; im2col_prog (257 * 128) 257 ["%ow"; "%oh"];
       im2col_prog (64 * 128) 64 ["%ow"; "%oh"; "%od"]] = [true; false; false; false; false].
  Proof. vm_compute. reflexivity. Qed.

  (** Tokens (1 per mbarrier in [cp_async_ring_spec]) disagree with the two
      printed loads on the mbarrier. *)
  Definition bad_tokens_prog : async_mlir_stmt :=
    by_lead
      [ AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) "%tx" 128);
        AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) "%tmap"
                     (mk_mbar_ref 0) ["%x"] None 64);
        AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 1 0) "%tmap"
                     (mk_mbar_ref 0) ["%y"] None 64) ].
  Theorem cex_tokens_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_tokens_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** A slot pointer whose SSA name does not encode its (buffer, stage). *)
  Definition bad_slot_prog : async_mlir_stmt :=
    AsyncNvvm (NvvmLdMatrix "%f" {| ssr_ptr_ssa := "%smem_b1_s0"; ssr_buf := 0; ssr_stage := 0 |}
                 4 false).
  Theorem cex_slot_name_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_slot_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** The same printed init-count constant bound to two different counts. *)
  Definition bad_count_prog : async_mlir_stmt :=
    by_lead
      [ AsyncNvvm (NvvmMbarInit (mk_mbar_ref 0) "%cnt" 1);
        AsyncNvvm (NvvmMbarInit (mk_mbar_ref 1) "%cnt" 256) ].
  Theorem cex_init_count_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_count_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** One printed role predicate used for two different active sets. *)
  Definition bad_role_prog : async_mlir_stmt :=
    async_seq
      [ AsyncRoleIf "%is_t0" [RoleT0] false AsyncSkip None;
        AsyncRoleIf "%is_t0" [RoleT1] false AsyncSkip None ].
  Theorem cex_role_pred_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_role_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** An elected conditional with an [else] branch over a 64-thread role:
      the non-elected threads of the role would run the [else] branch. *)
  Definition bad_elect_prog : async_mlir_stmt :=
    AsyncRoleIf "%lead_t0" [RoleT0] true AsyncSkip (Some AsyncSkip).
  Theorem cex_elected_else_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_elect_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** A non-elected conditional inside an elected one: one thread would stand
      for the whole role. *)
  Definition bad_nested_elect_prog : async_mlir_stmt :=
    AsyncRoleIf "%lead_t0" [RoleT0] true (AsyncRoleIf "%is_t0" [RoleT0] false AsyncSkip None) None.
  Theorem cex_elected_nesting_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_nested_elect_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** Real composites with one kind of op moved into an elected conditional of
      the roles that run it.  The lowering does not change, so without
      [elected_op_ok] every check would accept them. *)
  Section ElectedOps.
    Variable sel : async_mlir_stmt -> bool.
    Fixpoint lead_name (rs : list role_id) : string :=
      match rs with [] => "%lead_" | r :: rest => lead_name rest ++ nvvm_nat r end%string.
    Fixpoint elect_ops (rs : list role_id) (s : async_mlir_stmt) : async_mlir_stmt :=
      if sel s then AsyncRoleIf (lead_name rs) rs true s None else
      match s with
      | AsyncSeq a b => AsyncSeq (elect_ops rs a) (elect_ops rs b)
      | AsyncFor iv lo hi st args body => AsyncFor iv lo hi st args (elect_ops rs body)
      | AsyncRoleIf p act false tb None => AsyncRoleIf p act false (elect_ops act tb) None
      | AsyncRoleIf p act false tb (Some eb) =>
          AsyncRoleIf p act false (elect_ops act tb) (Some (elect_ops (complement_roles rs act) eb))
      | AsyncBranchIf c tb None => AsyncBranchIf c (elect_ops rs tb) None
      | AsyncBranchIf c tb (Some eb) => AsyncBranchIf c (elect_ops rs tb) (Some (elect_ops rs eb))
      | _ => s
      end.
  End ElectedOps.
  Definition sel_op (f : nvvm_op -> bool) (s : async_mlir_stmt) : bool := match s with AsyncNvvm op => f op | _ => false end.
  Definition wgmma_elected (f : async_mlir_stmt -> bool) : bool :=
    async_cfg_consistent (wgmma_ring_spec 2) wgmma_threads wgmma_uniform_conds (elect_ops f [0; 1; 2] (wgmma_program_inst 2)).
  Definition cp_async_elected (f : async_mlir_stmt -> bool) : bool :=
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds (elect_ops f [0; 1] (cp_async_ring_program 3)).
  (** [wgmma] wait, fence, issue and commit, named barrier, [gpu.barrier], shared-memory store and load. *)
  Theorem cex_elected_wgmma_ops_rejected : map wgmma_elected
    [sel_op (fun o => match o with NvvmWgmmaWaitGroup _ => true | _ => false end);
     sel_op (fun o => match o with NvvmWgmmaFenceAligned => true | _ => false end);
     sel_op (fun o => match o with NvvmWgmmaMmaAsync _ _ _ _ _ _ _ _ _ => true | _ => false end);
     sel_op (fun o => match o with NvvmWgmmaCommitGroup => true | _ => false end);
     sel_op (fun o => match o with NvvmNamedBarrier _ _ _ _ => true | _ => false end);
     (fun s => match s with AsyncBarrier _ => true | _ => false end);
     (fun s => match s with AsyncSmemStore _ _ _ _ => true | _ => false end);
     (fun s => match s with AsyncSmemLoad _ _ _ _ => true | _ => false end)] = repeat false 8.
  Proof. vm_compute. reflexivity. Qed.
  (** [cp.async] wait, issue and commit. *)
  Theorem cex_elected_cp_async_ops_rejected : map cp_async_elected
    [sel_op (fun o => match o with NvvmCpAsyncWaitGroup _ => true | _ => false end);
     sel_op (fun o => match o with NvvmCpAsyncSharedGlobal _ _ _ _ _ => true | _ => false end);
     sel_op (fun o => match o with NvvmCpAsyncCommitGroup => true | _ => false end);
     sel_op (fun o => match o with NvvmLdMatrix _ _ _ _ => true | _ => false end)] = repeat false 4.
  Proof. vm_compute. reflexivity. Qed.

  (** #1697, review 020: [ldmatrix .x1] and [.x2] are refused; [.x4] (either layout) passes. *)
  Definition ldm_prog (num : nat) (tr : bool) : async_mlir_stmt :=
    AsyncNvvm (NvvmLdMatrix "%f" (mk_smem_slot_ref 0 0) num tr).
  Theorem cex_ldmatrix_not_x4_rejected :
    map (fun p => async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds
                    (ldm_prog (fst p) (snd p)))
      [(1, false); (2, false); (2, true); (8, false); (4, false); (4, true)] =
    [false; false; false; false; true; true].
  Proof. vm_compute. reflexivity. Qed.
  (** The same rewriting of nothing, and of the proxy fences and waits, passes
      the validator: the flag carries those to [thread_settled] (or, for the
      fence, to the monitor), which refuse them (emit/AsyncCompositePrinter.v). *)
  Theorem elected_flagged_ops_consistent : map wgmma_elected
    [(fun _ => false); sel_op (fun o => match o with NvvmFenceProxyAsync _ => true | _ => false end);
     sel_op (fun o => match o with NvvmMbarTryWaitParity _ _ _ => true | _ => false end)] = repeat true 3.
  Proof. vm_compute. reflexivity. Qed.
  (** One-thread ops outside an elected conditional. *)
  Definition outside (ops : list nvvm_op) : bool := stmt_elected_ok false (async_seq (map AsyncNvvm ops)).
  Theorem cex_one_thread_ops_rejected : map (fun op => outside [op])
    [NvvmMbarInit (mk_mbar_ref 0) "%one" 1; NvvmFenceMbarInit;
     NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) "%t" (mk_mbar_ref 0) [] None 16;
     NvvmCpAsyncBulkTensorStore "%t" (mk_smem_slot_ref 0 0) []; NvvmCpAsyncBulkCommitGroup; NvvmCpAsyncBulkWaitGroup 0 true]%string =
    repeat false 6.
  Proof. reflexivity. Qed.

  (** A loop that does not start at [%c0]: its printed induction variable
      would not be the monitor's iteration. *)
  Definition bad_loop_prog : async_mlir_stmt :=
    AsyncFor "%i" "%c1" "%n" "%c1" [] AsyncSkip.
  Theorem cex_loop_start_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_loop_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** A branch on a condition not declared block-uniform (e.g. a per-thread
      value): [exec_stmt]'s one-arm-for-all-roles rule would not be
      faithful. *)
  Definition bad_branch_prog : async_mlir_stmt :=
    AsyncBranchIf "%lane_pred" AsyncSkip None.
  Theorem cex_nonuniform_branch_rejected :
    async_cfg_consistent (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds bad_branch_prog = false.
  Proof. vm_compute. reflexivity. Qed.

  (** A role layout that is not warp-aligned (the former 1-thread producer). *)
  Definition bad_layout_threads (r : role_id) : nat := if (r =? 0)%nat then 1 else 128.
  Theorem cex_unaligned_layout_rejected :
    async_cfg_consistent (wgmma_ring_spec 2) bad_layout_threads wgmma_uniform_conds
      (wgmma_program_inst 2) = false.
  Proof. vm_compute. reflexivity. Qed.
End ConsistencyCex.
