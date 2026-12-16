(** * Async Protocol Checker & Concurrent Interleaving Semantics (KCert #1649, Phase 2 v2.1)

    Separates:
    1. Outcome-typed non-deterministic execution semantics ([exec_outcome]:
       [ExecOk] / [ExecBlocked] / [ExecErr]) over [EpochState] / [EpochStep]:
       - Uses [epoch_step_outcome] so incomplete [try_wait] produces
         [ExecBlocked], while races, proxy violations, over-arrivals,
         uninitialized barriers, subset [gpu.barrier], and [wgmma] scalar
         register clobbers produce [ExecErr].
       - [AsyncPrim] lowers operand reads to [ActScalarRegRead] and result
         writes to [ActScalarRegWrite].
       - [AsyncBarrier] ([gpu.barrier]) requires full-CTA role scope
         ([roles = seq 0 (es_n_roles st)]) and is hardware barrier 0: it
         lowers to [ActBarSync 0 roles (role_threads_sum st roles)] whatever
         its site number, so it binds / must match barrier 0's record
         ([es_bars st 0]); a named barrier on id 0 used by a role subset is
         then rejected.
       - [AsyncBranchIf] branches nondeterministically ([ExecBranchTrue],
         [ExecBranchFalseSome], [ExecBranchFalseNone]).
         PREMISE (block-uniform conditions): ALL executing roles take the
         SAME arm of an [AsyncBranchIf].  This models only conditions that
         are uniform across the executing roles' threads; a divergent
         condition (some threads take the then arm, others the else arm) is
         NOT modelled and must be excluded by a separate validator (the
         uniform-condition list of the item-4 validator).
       - [AsyncFor] / [exec_for] supports any trip count [n >= 0] (including [0]).
    2. Universal (non-existential) soundness theorems:
       - [async_check_sound] / [async_check_complete]: the path-sensitive
         checker lists exactly the [ExecOk] outcomes of an accepted
         loop-free statement, and no outcome is an error or a block.
       - [check_loop_inv] & [async_check_loop_no_err]: explicit loop-invariant
         rule proving [o <> ExecErr] for every trip count [n >= 0] and every
         outcome [o] (replacing any bounded unrolling heuristic).
    3. True concurrent interleaving semantics ([exec_concurrent]) over
       [(st : epoch_state, pcs : role_pcs)] with local role steps, synchronous
       [ActBarSync], and nondeterministic environment [ActMbarTmaComplete],
       together with the universal interleaving soundness theorem
       [concurrent_no_err].  Completion ([conc_complete]) additionally
       requires every user role's [cp.async] / [wgmma] / bulk queues and
       pending groups to be empty ([roles_drained]). *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Checker Configuration & Operation Lowering *)

Record async_check_cfg : Type := mk_async_check_cfg {
  acc_num_stages : nat;
  acc_all_roles : list role_id;
  acc_mbar_tokens : mbar_id -> nat;
  acc_slot_index : smem_slot_ref -> nat -> slot_id;
  acc_mbar_index : mbar_ref -> nat -> mbar_id;
  acc_mbar_parity : mbar_ref -> nat -> bool
}.

Definition mk_static_cfg (num_stages : nat) (all_roles : list role_id)
    (mbar_toks : mbar_id -> nat)
    (mbar_par : mbar_id -> bool) : async_check_cfg :=
  mk_async_check_cfg
    num_stages
    all_roles
    mbar_toks
    (fun r _ => smem_slot_id num_stages r)
    (fun m _ => m.(mr_id))
    (fun m _ => mbar_par m.(mr_id)).

Definition mk_ring_cfg (ring_depth : nat) (all_roles : list role_id)
    (mbar_toks : mbar_id -> nat)
    (mbar_par : mbar_ref -> nat -> bool) : async_check_cfg :=
  mk_async_check_cfg
    ring_depth
    all_roles
    mbar_toks
    (fun r it => (r.(ssr_buf) * ring_depth + (it + r.(ssr_stage)) mod ring_depth)%nat)
    (fun m it => (m.(mr_id) + (it mod ring_depth))%nat)
    mbar_par.

Definition complement_roles (all_roles active : list role_id) : list role_id :=
  filter (fun r => negb (nat_in_list r active)) all_roles.

Fixpoint nat_list_eqb (xs ys : list nat) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xs', y :: ys' => Nat.eqb x y && nat_list_eqb xs' ys'
  | _, _ => false
  end.

Lemma nat_list_eqb_eq : forall xs ys,
  nat_list_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [|x xs' IH]; intros [|y ys']; simpl; split; intro H;
    try reflexivity; try discriminate.
  - apply andb_prop in H as [Hxy Hrest].
    apply Nat.eqb_eq in Hxy. apply IH in Hrest. congruence.
  - inversion H; subst. rewrite Nat.eqb_refl. apply IH. reflexivity.
Qed.

(** Lower [AsyncPrim] operand reads to [ActScalarRegRead] and result writes to
    [ActScalarRegWrite] so in-flight [wgmma] register clobbers are caught. *)
Definition lower_prim_actions (roles : list role_id) (p : normalized_primitive)
  : list epoch_action :=
  flat_map
    (fun r =>
       map (fun op => ActScalarRegRead r (fst op)) (primitive_operands p) ++
       map (fun res => ActScalarRegWrite r (fst res)) (primitive_results p))
    roles.

(** Lower a single [nvvm_op] to [epoch_action]s under active [roles], [elected],
    and loop iteration index [it].
    Crucially, [NvvmCpAsyncBulkTensorLoad] emits ONLY [ActMbarTmaIssue] and
    NEVER attaches [ActMbarTmaComplete]. *)
Definition lower_nvvm_op (cfg : async_check_cfg) (roles : list role_id)
    (elected : bool) (it : nat) (op : nvvm_op) : list epoch_action :=
  match op with
  | NvvmCpAsyncSharedGlobal dst _ _ _ _ =>
      map (fun r => ActCpAsyncIssue r (acc_slot_index cfg dst it)) roles
  (* the N copies of one thread go to one slot in one commit group: one issue (#1697, review 029) *)
  | NvvmCpAsyncSharedGlobalN _ dst _ _ =>
      map (fun r => ActCpAsyncIssue r (acc_slot_index cfg dst it)) roles
  | NvvmCpAsyncCommitGroup =>
      map ActCpAsyncCommit roles
  | NvvmCpAsyncWaitGroup keep =>
      map (fun r => ActCpAsyncWait r keep) roles
  | NvvmLdMatrix _ src _ _ =>
      map (fun r => ActGenericRead r (acc_slot_index cfg src it)) roles
  | NvvmWgmmaFenceAligned =>
      map ActWgmmaFence roles
  | NvvmWgmmaMmaAsync acc da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncBf16 acc da db _ _ _ _ _ _ =>
      map (fun r => ActWgmmaIssue r
             [acc_slot_index cfg da it; acc_slot_index cfg db it]
             [acc.(arr_reg_group)]) roles
  | NvvmWgmmaCommitGroup =>
      map ActWgmmaCommit roles
  | NvvmWgmmaWaitGroup keep =>
      map (fun r => ActWgmmaWait r keep) roles
  | NvvmMbarInit mbar _ cnt =>
      map (fun r => ActMbarInit r (acc_mbar_index cfg mbar it) cnt) roles
  | NvvmMbarArrive _ mbar _ =>
      map (fun r => ActMbarArrive r (acc_mbar_index cfg mbar it) 1 elected) roles
  | NvvmMbarArriveRemote mbar _ =>
      map (fun r => ActMbarArrive r (acc_mbar_index cfg mbar it) 1 elected) roles
  | NvvmMbarArriveExpectTx mbar _ _ =>
      let mid := acc_mbar_index cfg mbar it in
      map (fun r => ActMbarExpectTx r mid (acc_mbar_tokens cfg mid) elected) roles
  | NvvmMbarTryWaitParity mbar _ _ =>
      map (fun r => ActMbarTryWait r (acc_mbar_index cfg mbar it)
             (acc_mbar_parity cfg mbar it) elected) roles
  | NvvmFenceMbarInit =>
      map ActFenceMbarInit roles
  | NvvmCpAsyncBulkTensorLoad slot _ mbar _ _ _ =>
      map (fun r => ActMbarTmaIssue r (acc_mbar_index cfg mbar it)
             [acc_slot_index cfg slot it]) roles
  | NvvmCpAsyncBulkTensorStore _ slot _ =>
      map (fun r => ActBulkStoreIssue r [acc_slot_index cfg slot it]) roles
  | NvvmCpAsyncBulkCommitGroup =>
      map ActBulkCommit roles
  | NvvmCpAsyncBulkWaitGroup keep _ =>
      map (fun r => ActBulkWait r keep) roles
  | NvvmFenceProxyAsync _ =>
      map (fun r => ActFenceProxyAsync r elected) roles
  | NvvmNamedBarrier _ _ bid count =>
      (* The participants of a named barrier are exactly the roles executing
         it, and its printed thread count must equal their total thread count
         (checked by [act_wf]); a barrier reached by a role subset therefore
         orders only that subset. *)
      [ActBarSync bid roles count]
  | NvvmTmaIm2colLoad slot _ mbar _ _ _ =>
      (* Same ownership and token rule as a tile-mode load. *)
      map (fun r => ActMbarTmaIssue r (acc_mbar_index cfg mbar it)
             [acc_slot_index cfg slot it]) roles
  | NvvmVoteStore _ bank warps _ =>
      (* The evaluation number of a vote is the loop iteration. *)
      map (fun r => ActVoteStore r (acc_slot_index cfg bank it) warps it elected) roles
  | NvvmVoteRead _ banks =>
      flat_map (fun r => map (fun b => ActVoteRead r (acc_slot_index cfg (fst b) it) (snd b) it) banks) roles
  (* #1697: the Group 8 ops read and write their register values like a primitive. *)
  | NvvmLdMatrixAt _ dsts src _ _ =>
      flat_map (fun r => ActGenericRead r (acc_slot_index cfg src it) :: map (ActScalarRegWrite r) dsts) roles
  | NvvmSmemLoadAt _ dst src _ =>
      flat_map (fun r => [ActGenericRead r (acc_slot_index cfg src it); ActScalarRegWrite r dst]) roles
  (* #1697, S1: a staging store reads its values and writes the slot once. *)
  | NvvmSmemStoreN _ dst w0 ws =>
      flat_map (fun r => map (ActScalarRegRead r) (map fst (smem_store_words w0 ws)) ++
                         [ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmSmemVecStoreN _ dst w0 ws =>
      flat_map (fun r => map (ActScalarRegRead r) (flat_map fst (smem_vec_store_words w0 ws)) ++
                         [ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  (* #1697, S1 (review 041 D1): the accumulator's zero is a write of its register group; reading it out is a
     read of the group (refused while a [wgmma] on it is in flight) and a write of each value. *)
  | NvvmWgmmaAccZero _ _ g => map (fun r => ActScalarRegWrite r g) roles
  | NvvmWgmmaAccRead _ _ g d0 ds => flat_map (fun r => ActScalarRegRead r g :: map (ActScalarRegWrite r) (d0 :: ds)) roles
  | NvvmMmaSyncU _ dsts a b c _ _ =>
      flat_map (fun r => map (ActScalarRegRead r) (a ++ b ++ c) ++ map (ActScalarRegWrite r) dsts) roles
  | NvvmGlobalPtr dst mref _ _ off =>
      flat_map (fun r => [ActScalarRegRead r mref; ActScalarRegRead r off; ActScalarRegWrite r dst]) roles
  | NvvmGlobalVecStore _ vals mref _ _ ix _ =>
      flat_map (fun r => map (ActScalarRegRead r) (vals ++ [mref; ix])) roles
  | NvvmHwExpF32 dst src =>
      flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles
  | NvvmHwDivF32 dst num den =>
      flat_map (fun r => [ActScalarRegRead r num; ActScalarRegRead r den; ActScalarRegWrite r dst]) roles
  | NvvmShflBflyF32 dst src _ =>
      flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles
  | NvvmSqrtRnF dst src =>
      flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles
  | NvvmTrap => []
  | NvvmGlobalVecLoad _ dsts mref _ _ ix _ =>
      flat_map (fun r => [ActScalarRegRead r mref; ActScalarRegRead r ix] ++ map (ActScalarRegWrite r) dsts) roles
  | NvvmGlobalSelectVecLoad4 _ dsts c_hi c_lo m0 m1 m2 m3 _ _ ix _ =>
      flat_map (fun r =>
        map (ActScalarRegRead r) [c_hi; c_lo; m0; m1; m2; m3; ix] ++
        map (ActScalarRegWrite r) dsts) roles
  | NvvmSmemVecLoadAt _ dsts src _ =>
      flat_map (fun r => ActGenericRead r (acc_slot_index cfg src it) :: map (ActScalarRegWrite r) dsts) roles
  | NvvmGlobalAligned16 _ dst mref _ _ =>
      flat_map (fun r => [ActScalarRegRead r mref; ActScalarRegWrite r dst]) roles
  | NvvmTmapPtr dst mref =>
      flat_map (fun r => [ActScalarRegRead r mref; ActScalarRegWrite r dst]) roles
  | NvvmMbarTryWaitParityConst mbar _ _ parity =>
      map (fun r => ActMbarTryWait r (acc_mbar_index cfg mbar it) parity elected) roles
  | NvvmWgmmaMmaAsyncFp8 acc da db _ _ _ _ _ _ =>
      map (fun r => ActWgmmaIssue r
             [acc_slot_index cfg da it; acc_slot_index cfg db it]
             [acc.(arr_reg_group)]) roles
  | NvvmMbarArriveStage _ mbar stage_off _ =>
      map (fun r => ActMbarArrive r (acc_mbar_index cfg mbar (it + stage_off)) 1 elected) roles
  | NvvmCpAsyncBulkTensorLoadN _ slot _ mbar _ _ =>
      map (fun r => ActMbarTmaIssue r (acc_mbar_index cfg mbar it)
             [acc_slot_index cfg slot it]) roles
  | NvvmSmemDescSw128 dst _ byte_off _ =>
      flat_map (fun r => [ActScalarRegRead r byte_off; ActScalarRegWrite r dst]) roles
  | NvvmWgmmaMmaAsyncDesc acc da db sa sb _ _ _ _ _ _ =>
      flat_map (fun r => [ActScalarRegRead r da; ActScalarRegRead r db;
                          ActWgmmaIssue r [acc_slot_index cfg sa it; acc_slot_index cfg sb it]
                            [acc.(arr_reg_group)]]) roles
  | NvvmWgmmaMmaAsyncRs _ acc a0 a1 a2 a3 db one sb _ _ _ =>
      flat_map (fun r => [ActScalarRegRead r a0; ActScalarRegRead r a1;
                          ActScalarRegRead r a2; ActScalarRegRead r a3;
                          ActScalarRegRead r db; ActScalarRegRead r one;
                          ActWgmmaIssue r [acc_slot_index cfg sb it]
                            [acc.(arr_reg_group)]]) roles
  | NvvmSmemLoadVec2At _ d0 d1 src _ =>
      flat_map (fun r => [ActGenericRead r (acc_slot_index cfg src it);
                          ActScalarRegWrite r d0; ActScalarRegWrite r d1]) roles
  | NvvmShflSyncBfly dst mask val off cl
  | NvvmShflSyncIdx dst mask val off cl =>
      flat_map (fun r => [ActScalarRegRead r mask; ActScalarRegRead r val;
                          ActScalarRegRead r off; ActScalarRegRead r cl;
                          ActScalarRegWrite r dst]) roles
  | NvvmHwEx2Approx dst src | NvvmHwRcpApprox dst src
  | NvvmHwTanhApprox dst src | NvvmHwRsqrtApprox dst src =>
      flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles
  | NvvmSmemLoadVec4At _ d0 d1 d2 d3 src _ =>
      flat_map (fun r => [ActGenericRead r (acc_slot_index cfg src it);
                          ActScalarRegWrite r d0; ActScalarRegWrite r d1;
                          ActScalarRegWrite r d2; ActScalarRegWrite r d3]) roles
  | NvvmSmemStoreVec2At _ v0 v1 dst _ =>
      flat_map (fun r => [ActScalarRegRead r v0; ActScalarRegRead r v1;
                          ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmSmemStoreVec4At _ v0 v1 v2 v3 dst _ =>
      flat_map (fun r => [ActScalarRegRead r v0; ActScalarRegRead r v1;
                          ActScalarRegRead r v2; ActScalarRegRead r v3;
                          ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmSmemStoreVec2N _ dst w0 ws =>
      flat_map (fun r =>
        flat_map (fun x => [ActScalarRegRead r (fst (fst x)); ActScalarRegRead r (snd (fst x))]) (w0 :: ws) ++
        [ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmSmemStoreVec4N _ dst w0 ws =>
      flat_map (fun r =>
        flat_map (fun x =>
          let '(v0, v1, v2, v3) := fst x in
          [ActScalarRegRead r v0; ActScalarRegRead r v1; ActScalarRegRead r v2; ActScalarRegRead r v3]) (w0 :: ws) ++
        [ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmSmemStoreCondN _ cond dst w0 ws =>
      flat_map (fun r =>
        ActScalarRegRead r cond ::
        map (fun w => ActScalarRegRead r (fst w)) (smem_store_words w0 ws) ++
        [ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmMbarArriveRemoteWarps _ mbar stage_off _ _ _ =>
      map (fun r => ActMbarArriveWarps r (acc_mbar_index cfg mbar (it + stage_off))) roles
  | NvvmCpAsyncBulkTensorLoadOff _ slot _ _ mbar _ _ _ =>
      map (fun r => ActMbarTmaIssue r (acc_mbar_index cfg mbar it) [acc_slot_index cfg slot it]) roles
  | NvvmClusterCtaRankReg dst =>
      map (fun r => ActScalarRegWrite r dst) roles
  | NvvmStMatrixAt _ srcs dst _ _ =>
      flat_map (fun r => map (ActScalarRegRead r) srcs ++
                         [ActGenericWrite r (acc_slot_index cfg dst it)]) roles
  | NvvmReduxSync dst src _ =>
      flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles
  | NvvmWgmmaMmaAsyncFp16 acc da db _ _ _ _ _ _
  | NvvmWgmmaMmaAsyncFp8Fmt _ _ acc da db _ _ _ _ _ _ =>
      map (fun r => ActWgmmaIssue r
             [acc_slot_index cfg da it; acc_slot_index cfg db it]
             [acc.(arr_reg_group)]) roles
  | NvvmHwSinF32 dst src | NvvmHwCosF32 dst src =>
      flat_map (fun r => [ActScalarRegRead r src; ActScalarRegWrite r dst]) roles
  | _ => []
  end.

Lemma lower_nvvm_op_tma_no_complete : forall cfg roles elected it slot tmap mbar coords mask bytes,
  ~ In (ActMbarTmaComplete (acc_mbar_index cfg mbar it))
       (lower_nvvm_op cfg roles elected it
          (NvvmCpAsyncBulkTensorLoad slot tmap mbar coords mask bytes)).
Proof.
  intros cfg roles elected it slot tmap mbar coords mask bytes Hin.
  simpl in Hin.
  apply in_map_iff in Hin.
  destruct Hin as [r [Heq _]].
  discriminate.
Qed.

(** ** Outcome-Typed Execution Semantics *)

Inductive exec_outcome : Type :=
| ExecOk (st : epoch_state)
| ExecBlocked
| ExecErr.

Definition step_to_exec_outcome (o : step_outcome) : exec_outcome :=
  match o with
  | StepOk st => ExecOk st
  | StepBlocked => ExecBlocked
  | StepErr => ExecErr
  end.

Fixpoint run_actions_outcome (st : epoch_state) (acts : list epoch_action)
  : exec_outcome :=
  match acts with
  | [] => ExecOk st
  | a :: rest =>
      match epoch_step_outcome st a with
      | StepOk st' => run_actions_outcome st' rest
      | StepBlocked => ExecBlocked
      | StepErr => ExecErr
      end
  end.

Lemma run_actions_outcome_compat : forall st acts,
  run_actions st acts =
  match run_actions_outcome st acts with
  | ExecOk st' => Some st'
  | ExecBlocked | ExecErr => None
  end.
Proof.
  intros st acts. induction acts as [|a rest IH] in st |- *; simpl.
  - reflexivity.
  - rewrite epoch_step_outcome_compat.
    destruct (epoch_step_outcome st a) as [st'| |]; simpl; auto.
Qed.

Lemma run_actions_some_outcome : forall st acts st',
  run_actions st acts = Some st' ->
  run_actions_outcome st acts = ExecOk st'.
Proof.
  intros st acts st' H.
  rewrite run_actions_outcome_compat in H.
  destruct (run_actions_outcome st acts); congruence.
Qed.

(** Full-CTA [AsyncBarrier] ([gpu.barrier]) requires [roles = seq 0 (es_n_roles st)].
    Every [gpu.barrier] is hardware barrier 0 ([bar.sync 0]), so it lowers to
    [ActBarSync 0 roles (role_threads_sum st roles)]; the [site] number is
    only a source location and is NOT the barrier id.  Under the guard
    [roles = seq 0 (es_n_roles st)] the action binds / must match
    [es_bars st 0 = Some (seq 0 (es_n_roles st), total threads)]. *)
Definition exec_barrier_outcome (st : epoch_state) (roles : list role_id) (site : N)
  : exec_outcome :=
  if nat_list_eqb roles (seq 0 (es_n_roles st))
  then step_to_exec_outcome
         (epoch_step_outcome st (ActBarSync 0 roles (role_threads_sum st roles)))
  else ExecErr.

Definition exec_barrier_opt (st : epoch_state) (roles : list role_id) (site : N)
  : option epoch_state :=
  if nat_list_eqb roles (seq 0 (es_n_roles st))
  then epoch_step st (ActBarSync 0 roles (role_threads_sum st roles))
  else None.

Lemma exec_barrier_some_outcome : forall st roles site st',
  exec_barrier_opt st roles site = Some st' ->
  exec_barrier_outcome st roles site = ExecOk st'.
Proof.
  intros st roles site st' H.
  unfold exec_barrier_opt, exec_barrier_outcome in *.
  destruct (nat_list_eqb roles (seq 0 (es_n_roles st))); [|discriminate].
  rewrite epoch_step_outcome_compat in H.
  destruct (epoch_step_outcome st (ActBarSync 0 roles (role_threads_sum st roles)));
    simpl; congruence.
Qed.

(** A successful [gpu.barrier] is the full-CTA barrier-0 step. *)
Lemma exec_barrier_opt_inv : forall st roles site st',
  exec_barrier_opt st roles site = Some st' ->
  roles = seq 0 (es_n_roles st) /\
  epoch_step st (ActBarSync 0 roles (role_threads_sum st roles)) = Some st'.
Proof.
  intros st roles site st' H. unfold exec_barrier_opt in H.
  destruct (nat_list_eqb roles (seq 0 (es_n_roles st))) eqn:E; [|discriminate].
  apply nat_list_eqb_eq in E. split; assumption.
Qed.

(** Outcome-typed non-deterministic operational semantics for [async_mlir_stmt].
    Covers all three outcomes ([ExecOk], [ExecBlocked], [ExecErr]), including
    nondeterministic [AsyncBranchIf] and arbitrary-trip-count [AsyncFor].

    PREMISE ([AsyncBranchIf], rules [ExecBranchTrue] / [ExecBranchFalseSome] /
    [ExecBranchFalseNone]): the WHOLE executing role list [roles] is sent
    down ONE arm.  This is faithful only for block-uniform conditions (every
    thread of every executing role evaluates the condition identically).
    Thread-divergent conditions are outside this semantics; their absence is
    a separate obligation discharged by the uniform-condition validator. *)
(** The monitor-only register carry of a value-yielding branch arm (#1697, review
    031 Q5): a primitive (never printed) whose operands are the arm's yielded values
    and whose results are the branch results, so every role reads [%v<pick r>] and
    writes [%v<br_out r>] for each result [r]. *)
Definition brv_carry_prim (pick : br_res -> nat) (rs : list br_res) : normalized_primitive :=
  {| primitive_name := "kcert.branch_carry"; primitive_operands := map (fun r => (pick r, br_ty r)) rs;
     primitive_results := map (fun r => (br_out r, br_ty r)) rs; primitive_attributes := [];
     primitive_region_count := 0; primitive_static_site := 0%N |}.

Definition br_carry (roles : list role_id) (pick : br_res -> nat) (rs : list br_res) : list epoch_action :=
  lower_prim_actions roles (brv_carry_prim pick rs).

(** A value-yielding branch is the uniform branch whose arms end with their carries. *)
Definition brv_desugar (cond : string) (rs : list br_res) (tb eb : async_mlir_stmt) : async_mlir_stmt :=
  AsyncBranchIf cond (AsyncSeq tb (AsyncPrim (brv_carry_prim br_then rs)))
    (Some (AsyncSeq eb (AsyncPrim (brv_carry_prim br_else rs)))).

Inductive exec_stmt (cfg : async_check_cfg)
  : list role_id -> bool -> nat -> async_mlir_stmt -> epoch_state -> exec_outcome -> Prop :=
| ExecSkip : forall roles elected it st,
    exec_stmt cfg roles elected it AsyncSkip st (ExecOk st)
| ExecPrim : forall roles elected it p st o,
    run_actions_outcome st (lower_prim_actions roles p) = o ->
    exec_stmt cfg roles elected it (AsyncPrim p) st o
| ExecNvvm : forall roles elected it op st o,
    run_actions_outcome st (lower_nvvm_op cfg roles elected it op) = o ->
    exec_stmt cfg roles elected it (AsyncNvvm op) st o
| ExecSmemLoad : forall roles elected it dst ptr slot w st o,
    run_actions_outcome st (map (fun r => ActGenericRead r (acc_slot_index cfg slot it)) roles) = o ->
    exec_stmt cfg roles elected it (AsyncSmemLoad dst ptr slot w) st o
| ExecSmemStore : forall roles elected it val ptr slot w st o,
    run_actions_outcome st (map (fun r => ActGenericWrite r (acc_slot_index cfg slot it)) roles) = o ->
    exec_stmt cfg roles elected it (AsyncSmemStore val ptr slot w) st o
| ExecBarrier : forall roles elected it site st o,
    exec_barrier_outcome st roles site = o ->
    exec_stmt cfg roles elected it (AsyncBarrier site) st o
| ExecSeqOk : forall roles elected it s1 s2 st st1 o,
    exec_stmt cfg roles elected it s1 st (ExecOk st1) ->
    exec_stmt cfg roles elected it s2 st1 o ->
    exec_stmt cfg roles elected it (AsyncSeq s1 s2) st o
| ExecSeqBlocked : forall roles elected it s1 s2 st,
    exec_stmt cfg roles elected it s1 st ExecBlocked ->
    exec_stmt cfg roles elected it (AsyncSeq s1 s2) st ExecBlocked
| ExecSeqErr : forall roles elected it s1 s2 st,
    exec_stmt cfg roles elected it s1 st ExecErr ->
    exec_stmt cfg roles elected it (AsyncSeq s1 s2) st ExecErr
(* [AsyncBranchIf]: block-uniform condition premise -- all [roles] take the
   same arm (see the comment above [exec_stmt]). *)
| ExecBranchTrue : forall roles elected it cond tb eo st o,
    exec_stmt cfg roles elected it tb st o ->
    exec_stmt cfg roles elected it (AsyncBranchIf cond tb eo) st o
| ExecBranchFalseSome : forall roles elected it cond tb eb st o,
    exec_stmt cfg roles elected it eb st o ->
    exec_stmt cfg roles elected it (AsyncBranchIf cond tb (Some eb)) st o
| ExecBranchFalseNone : forall roles elected it cond tb st,
    exec_stmt cfg roles elected it (AsyncBranchIf cond tb None) st (ExecOk st)
| ExecRoleIfNone : forall roles elected it pred active el tb st o,
    exec_stmt cfg active el it tb st o ->
    exec_stmt cfg roles elected it (AsyncRoleIf pred active el tb None) st o
| ExecRoleIfSomeOk : forall roles elected it pred active el tb eb st st1 o,
    exec_stmt cfg active el it tb st (ExecOk st1) ->
    exec_stmt cfg (complement_roles roles active) false it eb st1 o ->
    exec_stmt cfg roles elected it (AsyncRoleIf pred active el tb (Some eb)) st o
| ExecRoleIfSomeBlocked : forall roles elected it pred active el tb eb st,
    exec_stmt cfg active el it tb st ExecBlocked ->
    exec_stmt cfg roles elected it (AsyncRoleIf pred active el tb (Some eb)) st ExecBlocked
| ExecRoleIfSomeErr : forall roles elected it pred active el tb eb st,
    exec_stmt cfg active el it tb st ExecErr ->
    exec_stmt cfg roles elected it (AsyncRoleIf pred active el tb (Some eb)) st ExecErr
| ExecForZero : forall roles elected it iv lo hi step iargs body st,
    exec_stmt cfg roles elected it (AsyncFor iv lo hi step iargs body) st (ExecOk st)
| ExecForStepOk : forall roles elected it iv lo hi step iargs body st st1 o,
    exec_stmt cfg roles elected it body st (ExecOk st1) ->
    exec_stmt cfg roles elected (S it) (AsyncFor iv lo hi step iargs body) st1 o ->
    exec_stmt cfg roles elected it (AsyncFor iv lo hi step iargs body) st o
| ExecForStepBlocked : forall roles elected it iv lo hi step iargs body st,
    exec_stmt cfg roles elected it body st ExecBlocked ->
    exec_stmt cfg roles elected it (AsyncFor iv lo hi step iargs body) st ExecBlocked
| ExecForStepErr : forall roles elected it iv lo hi step iargs body st,
    exec_stmt cfg roles elected it body st ExecErr ->
    exec_stmt cfg roles elected it (AsyncFor iv lo hi step iargs body) st ExecErr
(* #1697, review 031 Q4: a per-thread branch over register work only runs as its body. *)
| ExecLocalIf : forall roles elected it cond body st o,
    exec_stmt cfg roles elected it body st o ->
    exec_stmt cfg roles elected it (AsyncLocalIf cond body) st o
(* #1697, review 031 Q5: a value-yielding branch runs as [brv_desugar]. *)
| ExecBranchIfV : forall roles elected it cond rs tb eb st o,
    exec_stmt cfg roles elected it (brv_desugar cond rs tb eb) st o ->
    exec_stmt cfg roles elected it (AsyncBranchIfV cond rs tb eb) st o.

(** Explicit trip-count-indexed loop execution (supports [n = 0] and all
    three outcomes). *)
Inductive exec_for (cfg : async_check_cfg) (roles : list role_id)
    (elected : bool) : nat -> nat -> async_mlir_stmt -> epoch_state -> exec_outcome -> Prop :=
| ExecForNZero : forall it0 body st,
    exec_for cfg roles elected it0 0 body st (ExecOk st)
| ExecForNSuccOk : forall it0 n body st st1 o,
    exec_stmt cfg roles elected it0 body st (ExecOk st1) ->
    exec_for cfg roles elected (S it0) n body st1 o ->
    exec_for cfg roles elected it0 (S n) body st o
| ExecForNSuccBlocked : forall it0 n body st,
    exec_stmt cfg roles elected it0 body st ExecBlocked ->
    exec_for cfg roles elected it0 (S n) body st ExecBlocked
| ExecForNSuccErr : forall it0 n body st,
    exec_stmt cfg roles elected it0 body st ExecErr ->
    exec_for cfg roles elected it0 (S n) body st ExecErr.

Lemma exec_for_to_stmt : forall cfg roles elected it0 n iv lo hi step iargs body st o,
  exec_for cfg roles elected it0 n body st o ->
  exec_stmt cfg roles elected it0 (AsyncFor iv lo hi step iargs body) st o.
Proof.
  intros cfg roles elected it0 n iv lo hi step iargs body st o Hfor.
  induction Hfor.
  - constructor.
  - eapply ExecForStepOk; eauto.
  - apply ExecForStepBlocked; exact H.
  - apply ExecForStepErr; exact H.
Qed.

Lemma exec_stmt_for_to_exec_for_aux :
  forall cfg roles elected it s st o,
    exec_stmt cfg roles elected it s st o ->
    forall iv lo hi step iargs body,
      s = AsyncFor iv lo hi step iargs body ->
      exists n, exec_for cfg roles elected it n body st o.
Proof.
  intros cfg roles elected it s st o Hexec.
  induction Hexec; intros iv0 lo0 hi0 step0 iargs0 body0 Heq;
    try discriminate; inversion Heq; subst.
  - exists 0. constructor.
  - destruct (IHHexec2 iv0 lo0 hi0 step0 iargs0 body0 eq_refl) as [n Hn].
    exists (S n). eapply ExecForNSuccOk; eauto.
  - exists 1. apply ExecForNSuccBlocked; exact Hexec.
  - exists 1. apply ExecForNSuccErr; exact Hexec.
Qed.

Lemma exec_stmt_for_to_exec_for :
  forall cfg roles elected it iv lo hi step iargs body st o,
    exec_stmt cfg roles elected it (AsyncFor iv lo hi step iargs body) st o ->
    exists n, exec_for cfg roles elected it n body st o.
Proof.
  intros. eapply exec_stmt_for_to_exec_for_aux; eauto.
Qed.

(** ** Path-Sensitive Static Checker

    [async_check] enumerates the final state of every control path of a
    loop-free statement: [Some sts] lists them all, [None] means some path
    errs or blocks (or the statement contains an [AsyncFor], which must be
    verified with [check_loop_inv]).  There is no abstract join: an
    [AsyncBranchIf] contributes the final states of both arms, and the
    statement after it is checked from each of them.  The cost is exponential
    in the number of sequential branches, which is small for the composites.
    [async_check_sound] and [async_check_complete] show the list is exactly
    the set of [ExecOk] outcomes of [exec_stmt] and that no outcome is an
    error or a block. *)

Fixpoint check_all (f : epoch_state -> option (list epoch_state))
    (sts : list epoch_state) : option (list epoch_state) :=
  match sts with
  | [] => Some []
  | st :: rest =>
      match f st, check_all f rest with
      | Some a, Some b => Some (a ++ b)
      | _, _ => None
      end
  end.

Definition check_one (o : option epoch_state) : option (list epoch_state) :=
  match o with
  | Some st => Some [st]
  | None => None
  end.

Fixpoint async_check (cfg : async_check_cfg) (roles : list role_id)
    (elected : bool) (it : nat) (s : async_mlir_stmt) (st : epoch_state)
  : option (list epoch_state) :=
  match s with
  | AsyncSkip => Some [st]
  | AsyncPrim p =>
      check_one (run_actions st (lower_prim_actions roles p))
  | AsyncNvvm op =>
      check_one (run_actions st (lower_nvvm_op cfg roles elected it op))
  | AsyncSmemLoad _ _ slot _ =>
      check_one (run_actions st
        (map (fun r => ActGenericRead r (acc_slot_index cfg slot it)) roles))
  | AsyncSmemStore _ _ slot _ =>
      check_one (run_actions st
        (map (fun r => ActGenericWrite r (acc_slot_index cfg slot it)) roles))
  | AsyncBarrier site =>
      check_one (exec_barrier_opt st roles site)
  | AsyncSeq s1 s2 =>
      match async_check cfg roles elected it s1 st with
      | Some sts1 => check_all (async_check cfg roles elected it s2) sts1
      | None => None
      end
  | AsyncBranchIf _ tb eo =>
      match async_check cfg roles elected it tb st,
            match eo with
            | None => Some [st]
            | Some eb => async_check cfg roles elected it eb st
            end with
      | Some a, Some b => Some (a ++ b)
      | _, _ => None
      end
  | AsyncRoleIf _ active el tb eo =>
      match async_check cfg active el it tb st with
      | None => None
      | Some sts1 =>
          match eo with
          | None => Some sts1
          | Some eb =>
              check_all (async_check cfg (complement_roles roles active) false it eb) sts1
          end
      end
  | AsyncFor _ _ _ _ _ _ =>
      (* Loops require explicit invariant verification via [check_loop_inv]. *)
      None
  | AsyncLocalIf _ body => async_check cfg roles elected it body st
  | AsyncBranchIfV _ rs tb eb =>
      let arm b pick :=
        match async_check cfg roles elected it b st with
        | Some sts => check_all (fun st' => check_one (run_actions st' (lower_prim_actions roles (brv_carry_prim pick rs)))) sts
        | None => None
        end in
      match arm tb br_then, arm eb br_else with
      | Some a, Some b => Some (a ++ b)
      | _, _ => None
      end
  end.

(** ** Universal Soundness & Completeness of [async_check] *)

Lemma check_all_in : forall f sts out st,
  check_all f sts = Some out ->
  In st sts ->
  exists out_st, f st = Some out_st /\ (forall x, In x out_st -> In x out).
Proof.
  intros f sts. induction sts as [|s0 rest IH]; intros out st Hchk Hin.
  - destruct Hin.
  - simpl in Hchk.
    destruct (f s0) as [a|] eqn:Hf; [|discriminate].
    destruct (check_all f rest) as [b|] eqn:Hr; [|discriminate].
    inversion Hchk; subst out. destruct Hin as [<- | Hin].
    + exists a. split; [exact Hf|]. intros x Hx. apply in_or_app. left. exact Hx.
    + destruct (IH b st eq_refl Hin) as [o [Ho Hsub]].
      exists o. split; [exact Ho|]. intros x Hx. apply in_or_app. right. auto.
Qed.

Lemma check_all_out : forall f sts out x,
  check_all f sts = Some out ->
  In x out ->
  exists st out_st, In st sts /\ f st = Some out_st /\ In x out_st.
Proof.
  intros f sts. induction sts as [|s0 rest IH]; intros out x Hchk Hin.
  - simpl in Hchk. inversion Hchk; subst. destruct Hin.
  - simpl in Hchk.
    destruct (f s0) as [a|] eqn:Hf; [|discriminate].
    destruct (check_all f rest) as [b|] eqn:Hr; [|discriminate].
    inversion Hchk; subst out. apply in_app_or in Hin as [Hin | Hin].
    + exists s0, a. split; [left; reflexivity|]. split; assumption.
    + destruct (IH b x eq_refl Hin) as [st [o [Hst [Ho Hx]]]].
      exists st, o. split; [right; exact Hst|]. split; assumption.
Qed.

Lemma check_one_run_actions_sound : forall st acts sts o,
  check_one (run_actions st acts) = Some sts ->
  run_actions_outcome st acts = o ->
  exists st', o = ExecOk st' /\ In st' sts.
Proof.
  intros st acts sts o Hchk Ho.
  destruct (run_actions st acts) as [st1|] eqn:Hrun; [|discriminate].
  inversion Hchk; subst sts.
  apply run_actions_some_outcome in Hrun. rewrite Hrun in Ho. subst o.
  exists st1. split; [reflexivity | left; reflexivity].
Qed.

Lemma check_one_run_actions_complete : forall st acts sts st',
  check_one (run_actions st acts) = Some sts ->
  In st' sts ->
  run_actions_outcome st acts = ExecOk st'.
Proof.
  intros st acts sts st' Hchk Hin.
  destruct (run_actions st acts) as [st1|] eqn:Hrun; [|discriminate].
  inversion Hchk; subst sts. destruct Hin as [<- | []].
  apply run_actions_some_outcome. exact Hrun.
Qed.

(** Soundness: if [async_check] accepts [s], EVERY execution outcome of [s]
    is [ExecOk st'] for a listed [st'] -- never [ExecErr], never
    [ExecBlocked], on every control path. *)
Theorem async_check_sound : forall cfg s roles elected it st sts,
  async_check cfg roles elected it s st = Some sts ->
  forall o,
    exec_stmt cfg roles elected it s st o ->
    exists st', o = ExecOk st' /\ In st' sts.
Proof.
  intros cfg s roles elected it st sts Hchk o Hexec.
  revert sts Hchk.
  induction Hexec; intros sts Hchk; simpl in Hchk;
    try discriminate;
    try (eapply check_one_run_actions_sound; eassumption).
  - (* Skip *)
    inversion Hchk; subst. exists st. split; [reflexivity | left; reflexivity].
  - (* Barrier *)
    destruct (exec_barrier_opt st roles site) as [st1|] eqn:Hb; [|discriminate].
    inversion Hchk; subst sts.
    apply exec_barrier_some_outcome in Hb. rewrite Hb in H. subst o.
    exists st1. split; [reflexivity | left; reflexivity].
  - (* SeqOk *)
    destruct (async_check cfg roles elected it s1 st) as [sts1|] eqn:H1; [|discriminate].
    destruct (IHHexec1 sts1 eq_refl) as [st1' [Heq Hin1]]. inversion Heq; subst st1'.
    destruct (check_all_in _ _ _ _ Hchk Hin1) as [out1 [Hout1 Hsub]].
    destruct (IHHexec2 out1 Hout1) as [st' [Ho Hin']].
    exists st'. split; [exact Ho | apply Hsub; exact Hin'].
  - (* SeqBlocked *)
    destruct (async_check cfg roles elected it s1 st) as [sts1|] eqn:H1; [|discriminate].
    destruct (IHHexec sts1 eq_refl) as [? [Heq _]]. discriminate.
  - (* SeqErr *)
    destruct (async_check cfg roles elected it s1 st) as [sts1|] eqn:H1; [|discriminate].
    destruct (IHHexec sts1 eq_refl) as [? [Heq _]]. discriminate.
  - (* BranchTrue *)
    destruct (async_check cfg roles elected it tb st) as [a|] eqn:Ha; [|discriminate].
    destruct (match eo with None => Some [st] | Some eb => async_check cfg roles elected it eb st end)
      as [b|]; [|discriminate].
    inversion Hchk; subst sts.
    destruct (IHHexec a eq_refl) as [st' [Ho Hin]].
    exists st'. split; [exact Ho | apply in_or_app; left; exact Hin].
  - (* BranchFalseSome *)
    destruct (async_check cfg roles elected it tb st) as [a|]; [|discriminate].
    destruct (async_check cfg roles elected it eb st) as [b|] eqn:Hb; [|discriminate].
    inversion Hchk; subst sts.
    destruct (IHHexec b eq_refl) as [st' [Ho Hin]].
    exists st'. split; [exact Ho | apply in_or_app; right; exact Hin].
  - (* BranchFalseNone *)
    destruct (async_check cfg roles elected it tb st) as [a|]; [|discriminate].
    inversion Hchk; subst sts.
    exists st. split; [reflexivity | apply in_or_app; right; left; reflexivity].
  - (* RoleIfNone *)
    destruct (async_check cfg active el it tb st) as [a|] eqn:Ha; [|discriminate].
    inversion Hchk; subst sts. exact (IHHexec a eq_refl).
  - (* RoleIfSomeOk *)
    destruct (async_check cfg active el it tb st) as [sts1|] eqn:H1; [|discriminate].
    destruct (IHHexec1 sts1 eq_refl) as [st1' [Heq Hin1]]. inversion Heq; subst st1'.
    destruct (check_all_in _ _ _ _ Hchk Hin1) as [out1 [Hout1 Hsub]].
    destruct (IHHexec2 out1 Hout1) as [st' [Ho Hin']].
    exists st'. split; [exact Ho | apply Hsub; exact Hin'].
  - (* RoleIfSomeBlocked *)
    destruct (async_check cfg active el it tb st) as [sts1|] eqn:H1; [|discriminate].
    destruct (IHHexec sts1 eq_refl) as [? [Heq _]]. discriminate.
  - (* RoleIfSomeErr *)
    destruct (async_check cfg active el it tb st) as [sts1|] eqn:H1; [|discriminate].
    destruct (IHHexec sts1 eq_refl) as [? [Heq _]]. discriminate.
  - (* LocalIf *) exact (IHHexec sts Hchk).
  - (* BranchIfV *) exact (IHHexec sts Hchk).
Qed.

(** Completeness: every listed state is the final state of some execution. *)
Theorem async_check_complete : forall cfg s roles elected it st sts,
  async_check cfg roles elected it s st = Some sts ->
  forall st', In st' sts -> exec_stmt cfg roles elected it s st (ExecOk st').
Proof.
  intros cfg. fix IH 1.
  intros s roles elected it st sts Hchk st' Hin.
  destruct s as [p | op | dst ptr slot w | val ptr slot w | site
                | iv lo hi step iargs body | pred active el tb eo | cond tb eo
                | s1 s2 | | lcond lbody | vcond vrs vtb veb];
    simpl in Hchk; try discriminate.
  - apply ExecPrim. eapply check_one_run_actions_complete; eassumption.
  - apply ExecNvvm. eapply check_one_run_actions_complete; eassumption.
  - apply ExecSmemLoad. eapply check_one_run_actions_complete; eassumption.
  - apply ExecSmemStore. eapply check_one_run_actions_complete; eassumption.
  - (* Barrier *)
    apply ExecBarrier.
    destruct (exec_barrier_opt st roles site) as [st1|] eqn:Hb; [|discriminate].
    inversion Hchk; subst sts. destruct Hin as [<- | []].
    apply exec_barrier_some_outcome. exact Hb.
  - (* RoleIf *)
    destruct (async_check cfg active el it tb st) as [sts1|] eqn:H1; [|discriminate].
    destruct eo as [eb|].
    + destruct (check_all_out _ _ _ _ Hchk Hin) as [st1 [out1 [Hin1 [Hout1 Hx]]]].
      eapply ExecRoleIfSomeOk.
      * exact (IH tb active el it st sts1 H1 st1 Hin1).
      * exact (IH eb _ false it st1 out1 Hout1 st' Hx).
    + inversion Hchk; subst sts. apply ExecRoleIfNone.
      exact (IH tb active el it st sts1 H1 st' Hin).
  - (* BranchIf *)
    destruct (async_check cfg roles elected it tb st) as [a|] eqn:Ha; [|discriminate].
    destruct eo as [eb|].
    + destruct (async_check cfg roles elected it eb st) as [b|] eqn:Hb; [|discriminate].
      inversion Hchk; subst sts. apply in_app_or in Hin as [Hin | Hin].
      * apply ExecBranchTrue. exact (IH tb roles elected it st a Ha st' Hin).
      * apply ExecBranchFalseSome. exact (IH eb roles elected it st b Hb st' Hin).
    + inversion Hchk; subst sts. apply in_app_or in Hin as [Hin | [<- | []]].
      * apply ExecBranchTrue. exact (IH tb roles elected it st a Ha st' Hin).
      * apply ExecBranchFalseNone.
  - (* Seq *)
    destruct (async_check cfg roles elected it s1 st) as [sts1|] eqn:H1; [|discriminate].
    destruct (check_all_out _ _ _ _ Hchk Hin) as [st1 [out1 [Hin1 [Hout1 Hx]]]].
    eapply ExecSeqOk.
    + exact (IH s1 roles elected it st sts1 H1 st1 Hin1).
    + exact (IH s2 roles elected it st1 out1 Hout1 st' Hx).
  - (* Skip *)
    inversion Hchk; subst sts. destruct Hin as [<- | []]. constructor.
  - (* LocalIf *) apply ExecLocalIf. exact (IH lbody roles elected it st sts Hchk st' Hin).
  - (* BranchIfV *)
    apply ExecBranchIfV. unfold brv_desugar.
    destruct (async_check cfg roles elected it vtb st) as [a|] eqn:Ha; [|discriminate].
    destruct (async_check cfg roles elected it veb st) as [b|] eqn:Hb;
      [|destruct (check_all _ a); discriminate].
    destruct (check_all _ a) as [ca|] eqn:Ca; [|discriminate].
    destruct (check_all _ b) as [cb|] eqn:Cb; [|discriminate].
    inversion Hchk; subst sts. apply in_app_or in Hin as [Hin|Hin].
    + apply ExecBranchTrue. destruct (check_all_out _ _ _ _ Ca Hin) as [st1 [out1 [Hin1 [Hout1 Hx]]]].
      eapply ExecSeqOk; [exact (IH vtb roles elected it st a Ha st1 Hin1)|].
      apply ExecPrim. eapply check_one_run_actions_complete; eassumption.
    + apply ExecBranchFalseSome. destruct (check_all_out _ _ _ _ Cb Hin) as [st1 [out1 [Hin1 [Hout1 Hx]]]].
      eapply ExecSeqOk; [exact (IH veb roles elected it st b Hb st1 Hin1)|].
      apply ExecPrim. eapply check_one_run_actions_complete; eassumption.
Qed.

Corollary async_check_no_err : forall cfg s roles elected it st sts,
  async_check cfg roles elected it s st = Some sts ->
  forall o, exec_stmt cfg roles elected it s st o -> o <> ExecErr.
Proof.
  intros cfg s roles elected it st sts Hchk o Hexec.
  destruct (async_check_sound cfg s roles elected it st sts Hchk o Hexec)
    as [st' [-> _]].
  discriminate.
Qed.

(** ** Explicit Loop-Invariant Rule & Universal Loop Soundness *)

Definition check_loop_inv
    (cfg : async_check_cfg) (roles : list role_id) (elected : bool)
    (it0 : nat) (body : async_mlir_stmt)
    (Inv : nat -> epoch_state -> Prop) (st0 : epoch_state) : Prop :=
  Inv it0 st0 /\
  (forall iv st o,
     Inv (it0 + iv) st ->
     exec_stmt cfg roles elected (it0 + iv) body st o ->
     o <> ExecErr /\
     (forall st', o = ExecOk st' -> Inv (it0 + S iv) st')).

Lemma check_loop_inv_shift :
  forall cfg roles elected it0 body Inv st0 st1,
    check_loop_inv cfg roles elected it0 body Inv st0 ->
    Inv (S it0) st1 ->
    check_loop_inv cfg roles elected (S it0) body Inv st1.
Proof.
  intros cfg roles elected it0 body Inv st0 st1 [_ Hstep] Hinv1.
  split; [exact Hinv1|].
  intros iv st o Hinv Hexec.
  replace (S it0 + iv) with (it0 + S iv) in * by lia.
  replace (S it0 + S iv) with (it0 + S (S iv)) by lia.
  eapply Hstep; eauto.
Qed.

(** Universal loop soundness: if [check_loop_inv] holds for [Inv] at [st0],
    then for EVERY trip count [n >= 0] (including [n = 0]) and EVERY outcome [o]
    of [exec_for], [o <> ExecErr], and any [ExecOk st'] satisfies
    [Inv (it0 + n) st']. *)
Theorem async_check_loop_no_err :
  forall cfg roles elected it0 body (Inv : nat -> epoch_state -> Prop) st0,
    check_loop_inv cfg roles elected it0 body Inv st0 ->
    forall n o,
      exec_for cfg roles elected it0 n body st0 o ->
      o <> ExecErr /\ (forall st', o = ExecOk st' -> Inv (it0 + n) st').
Proof.
  intros cfg roles elected it0 body Inv st0 Hinv n o Hfor.
  induction Hfor.
  - destruct Hinv as [H0 _]. split; [discriminate|].
    intros st' Heq. inversion Heq; subst. rewrite Nat.add_0_r. exact H0.
  - destruct Hinv as [H0 Hstep].
    assert (H0' : Inv (it0 + 0) st) by (rewrite Nat.add_0_r; exact H0).
    assert (Hexec' : exec_stmt cfg roles elected (it0 + 0) body st (ExecOk st1))
      by (rewrite Nat.add_0_r; exact H).
    destruct (Hstep 0 st (ExecOk st1) H0' Hexec') as [_ Hnext].
    assert (Hinv1 : Inv (S it0) st1).
    { replace (S it0) with (it0 + 1) by lia. apply Hnext. reflexivity. }
    assert (Hshift : check_loop_inv cfg roles elected (S it0) body Inv st1).
    { eapply check_loop_inv_shift; [split; [exact H0 | exact Hstep] | exact Hinv1]. }
    destruct (IHHfor Hshift) as [Hne Hpost].
    split; [exact Hne|].
    intros st' Heq. replace (it0 + S n) with (S it0 + n) by lia.
    apply Hpost. exact Heq.
  - split; [discriminate | intros st' Heq; discriminate].
  - destruct Hinv as [H0 Hstep].
    assert (H0' : Inv (it0 + 0) st) by (rewrite Nat.add_0_r; exact H0).
    assert (Hexec' : exec_stmt cfg roles elected (it0 + 0) body st ExecErr)
      by (rewrite Nat.add_0_r; exact H).
    destruct (Hstep 0 st ExecErr H0' Hexec') as [Hne _].
    contradiction.
Qed.

Corollary async_check_loop_stmt_no_err :
  forall cfg roles elected it0 iv lo hi step iargs body
         (Inv : nat -> epoch_state -> Prop) st0,
    check_loop_inv cfg roles elected it0 body Inv st0 ->
    forall o,
      exec_stmt cfg roles elected it0 (AsyncFor iv lo hi step iargs body) st0 o ->
      o <> ExecErr.
Proof.
  intros cfg roles elected it0 iv lo hi step iargs body Inv st0 Hinv o Hexec.
  destruct (exec_stmt_for_to_exec_for _ _ _ _ _ _ _ _ _ _ _ _ Hexec) as [n Hfor].
  destruct (async_check_loop_no_err _ _ _ _ _ _ _ Hinv n o Hfor) as [Hne _].
  exact Hne.
Qed.

(** ** True Concurrent Interleaving Semantics ([exec_concurrent]) *)

Definition role_pcs := list (role_id * list epoch_action).

Fixpoint lookup_pc (r : role_id) (pcs : role_pcs) : option (list epoch_action) :=
  match pcs with
  | [] => None
  | (r', acts) :: rest =>
      if Nat.eqb r' r then Some acts else lookup_pc r rest
  end.

Fixpoint update_pc (r : role_id) (acts : list epoch_action) (pcs : role_pcs)
  : role_pcs :=
  match pcs with
  | [] => []
  | (r', old) :: rest =>
      if Nat.eqb r' r
      then (r, acts) :: rest
      else (r', old) :: update_pc r acts rest
  end.

Definition all_at_barrier (b : bar_id) (participants : list role_id)
    (threads : nat) (pcs : role_pcs) : Prop :=
  forall r, In r participants ->
    exists rest, lookup_pc r pcs = Some (ActBarSync b participants threads :: rest).

Fixpoint advance_barrier_pcs (participants : list role_id) (pcs : role_pcs)
  : role_pcs :=
  match pcs with
  | [] => []
  | (r, acts) :: rest =>
      let acts' :=
        if nat_in_list r participants then
          match acts with
          | _ :: tl => tl
          | [] => []
          end
        else acts in
      (r, acts') :: advance_barrier_pcs participants rest
  end.

Definition is_local_action (act : epoch_action) : bool :=
  match act with
  (* #1702 Part 2: the cluster barrier is a synchronisation of every role, never one role's step; a one-CTA
     program never contains it, and the cluster semantics fires it as [ActBarSync] is fired here. *)
  | ActBarSync _ _ _ | ActMbarTmaComplete _ | ActClusterSync _ _ => false
  | _ => true
  end.

Inductive conc_outcome : Type :=
| ConcOk (st : epoch_state) (pcs : role_pcs)
| ConcBlocked (st : epoch_state) (pcs : role_pcs)
| ConcErr.

(** The threads of each role (#1703).  [epoch_step] has one clock per role, so
    it accepts races between a role's own threads; [role_pcs_settledb] checks
    every role's list with [PtxEpochBridge.settle_run]. *)
Definition role_pcs_settled (pcs : role_pcs) : Prop :=
  forall r acts, In (r, acts) pcs -> PtxEpochBridge.thread_settled acts.

Definition role_pcs_settledb (pcs : role_pcs) : bool :=
  forallb (fun p => match PtxEpochBridge.settle_run PtxEpochBridge.thread_sync0 (snd p) with
                    | Some _ => true | None => false end) pcs.

Lemma role_pcs_settledb_sound : forall pcs, role_pcs_settledb pcs = true -> role_pcs_settled pcs.
Proof.
  intros pcs H r acts Hin. pose proof (proj1 (forallb_forall _ _) H _ Hin) as Hr. cbn [snd] in Hr.
  intros E. rewrite E in Hr. discriminate Hr.
Qed.

(** Single concurrent step over [(st, pcs)]:
    - Any role [r] executes its next local action ([StepOk], [StepBlocked], [StepErr]),
    - OR a barrier [ActBarSync b participants] fires synchronously when all
      [r in participants] are at [ActBarSync b participants],
    - OR the environment fires [ActMbarTmaComplete m] whenever
      [mb_completed_tmas < mb_issued_tmas]. *)
Inductive conc_step : epoch_state -> role_pcs -> conc_outcome -> Prop :=
| ConcStepLocalOk : forall st pcs r act rest st',
    lookup_pc r pcs = Some (act :: rest) ->
    is_local_action act = true ->
    epoch_step_outcome st act = StepOk st' ->
    conc_step st pcs (ConcOk st' (update_pc r rest pcs))
| ConcStepLocalBlocked : forall st pcs r act rest,
    lookup_pc r pcs = Some (act :: rest) ->
    is_local_action act = true ->
    epoch_step_outcome st act = StepBlocked ->
    conc_step st pcs (ConcBlocked st pcs)
| ConcStepLocalErr : forall st pcs r act rest,
    lookup_pc r pcs = Some (act :: rest) ->
    is_local_action act = true ->
    epoch_step_outcome st act = StepErr ->
    conc_step st pcs ConcErr
| ConcStepBarrierOk : forall st pcs b participants threads st',
    participants <> [] ->
    all_at_barrier b participants threads pcs ->
    epoch_step_outcome st (ActBarSync b participants threads) = StepOk st' ->
    conc_step st pcs (ConcOk st' (advance_barrier_pcs participants pcs))
| ConcStepBarrierErr : forall st pcs b participants threads,
    participants <> [] ->
    all_at_barrier b participants threads pcs ->
    epoch_step_outcome st (ActBarSync b participants threads) = StepErr ->
    conc_step st pcs ConcErr
| ConcStepEnvTmaOk : forall st pcs m mb st',
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    epoch_step_outcome st (ActMbarTmaComplete m) = StepOk st' ->
    conc_step st pcs (ConcOk st' pcs)
| ConcStepEnvTmaErr : forall st pcs m mb,
    es_mbars st m = Some mb ->
    mb_completed_tmas mb < mb_issued_tmas mb ->
    epoch_step_outcome st (ActMbarTmaComplete m) = StepErr ->
    conc_step st pcs ConcErr.

(** Multi-step concurrent interleaving execution. *)
Inductive exec_concurrent : epoch_state -> role_pcs -> exec_outcome -> Prop :=
| ExecConcDone : forall st pcs,
    exec_concurrent st pcs (ExecOk st)
| ExecConcStepOk : forall st pcs st' pcs' o,
    conc_step st pcs (ConcOk st' pcs') ->
    exec_concurrent st' pcs' o ->
    exec_concurrent st pcs o
| ExecConcStepBlocked : forall st pcs,
    conc_step st pcs (ConcBlocked st pcs) ->
    exec_concurrent st pcs ExecBlocked
| ExecConcStepErr : forall st pcs,
    conc_step st pcs ConcErr ->
    exec_concurrent st pcs ExecErr.

(** Universal concurrent interleaving soundness theorem:
    Under any invariant [Inv : epoch_state -> role_pcs -> Prop] preserved by
    every [ConcOk] transition and excluding [ConcErr], EVERY interleaving
    outcome [o] satisfies [o <> ExecErr]! *)
Theorem concurrent_no_err :
  forall (Inv : epoch_state -> role_pcs -> Prop) st0 pcs0,
    Inv st0 pcs0 ->
    (forall st pcs,
       Inv st pcs ->
       (forall st' pcs', conc_step st pcs (ConcOk st' pcs') -> Inv st' pcs') /\
       ~ conc_step st pcs ConcErr) ->
    forall o,
      exec_concurrent st0 pcs0 o ->
      o <> ExecErr /\
      (forall st_end, o = ExecOk st_end -> exists pcs_end, Inv st_end pcs_end).
Proof.
  intros Inv st0 pcs0 Hinit Hstep o Hexec.
  induction Hexec.
  - split; [discriminate|].
    intros st_end Heq. inversion Heq; subst. exists pcs. exact Hinit.
  - destruct (Hstep st pcs Hinit) as [Hpres _].
    apply IHHexec. apply Hpres. exact H.
  - split; [discriminate | intros st_end Heq; discriminate].
  - destruct (Hstep st pcs Hinit) as [_ Hnoerr].
    contradiction.
Qed.

(** Structured helper decomposing the [concurrent_no_err] step obligation into
    its three independent cases (local role action, barrier sync, env TMA). *)
Lemma concurrent_inv_step_cases :
  forall (Inv : epoch_state -> role_pcs -> Prop),
    (forall st pcs r act rest,
       Inv st pcs ->
       lookup_pc r pcs = Some (act :: rest) ->
       is_local_action act = true ->
       epoch_step_outcome st act <> StepErr /\
       (forall st', epoch_step_outcome st act = StepOk st' ->
                    Inv st' (update_pc r rest pcs))) ->
    (forall st pcs b participants threads,
       Inv st pcs ->
       participants <> [] ->
       all_at_barrier b participants threads pcs ->
       epoch_step_outcome st (ActBarSync b participants threads) <> StepErr /\
       (forall st', epoch_step_outcome st (ActBarSync b participants threads) = StepOk st' ->
                    Inv st' (advance_barrier_pcs participants pcs))) ->
    (forall st pcs m mb,
       Inv st pcs ->
       es_mbars st m = Some mb ->
       mb_completed_tmas mb < mb_issued_tmas mb ->
       epoch_step_outcome st (ActMbarTmaComplete m) <> StepErr /\
       (forall st', epoch_step_outcome st (ActMbarTmaComplete m) = StepOk st' ->
                    Inv st' pcs)) ->
    forall st pcs,
      Inv st pcs ->
      (forall st' pcs', conc_step st pcs (ConcOk st' pcs') -> Inv st' pcs') /\
      ~ conc_step st pcs ConcErr.
Proof.
  intros Inv Hloc Hbar Henv st pcs Hinv. split.
  - intros st' pcs' Hstep.
    inversion Hstep as [? ? r act rest ? Hlk Hla Hok
                       | |
                       | ? ? b participants threads ? Hne Hall Hok
                       |
                       | ? ? m mb ? Hmb Hlt Hok |]; subst.
    + destruct (Hloc _ _ _ _ _ Hinv Hlk Hla) as [_ Hp]. apply Hp. exact Hok.
    + destruct (Hbar _ _ _ _ _ Hinv Hne Hall) as [_ Hp]. apply Hp. exact Hok.
    + destruct (Henv _ _ _ _ Hinv Hmb Hlt) as [_ Hp]. apply Hp. exact Hok.
  - intros Herr.
    inversion Herr as [| | ? ? r act rest Hlk Hla He
                       | | ? ? b participants threads Hne Hall He
                       | | ? ? m mb Hmb Hlt He]; subst.
    + destruct (Hloc _ _ _ _ _ Hinv Hlk Hla) as [Hno _]. exact (Hno He).
    + destruct (Hbar _ _ _ _ _ Hinv Hne Hall) as [Hno _]. exact (Hno He).
    + destruct (Henv _ _ _ _ Hinv Hmb Hlt) as [Hne _]. exact (Hne He).
Qed.

(** ** Reachability, Completion & Progress

    [exec_concurrent] is a safety semantics: [ExecConcDone] stops at any
    prefix, so [ExecOk] alone does not distinguish a finished run from a
    prefix or a deadlock.  [conc_reach_n] counts [ConcOk] steps;
    [conc_complete] says every role has run out of actions, every issued
    TMA has completed, and every user role has no committed-but-unwaited or
    uncommitted [cp.async] / [wgmma] / bulk group ([roles_drained]); [conc_can_progress] says some [ConcOk] step is
    enabled.  [concurrent_complete] turns an invariant, a ranking function
    and a local progress obligation into: every reachable state is complete
    or can make progress (no deadlock), every run has at most [mu st0 pcs0]
    steps (termination), and a complete state is reachable.  Together these
    say every maximal interleaving finishes. *)

Inductive conc_reach_n : nat -> epoch_state -> role_pcs -> epoch_state -> role_pcs -> Prop :=
| ConcReachRefl : forall st pcs, conc_reach_n 0 st pcs st pcs
| ConcReachStep : forall n st pcs st1 pcs1 st2 pcs2,
    conc_step st pcs (ConcOk st1 pcs1) ->
    conc_reach_n n st1 pcs1 st2 pcs2 ->
    conc_reach_n (S n) st pcs st2 pcs2.

Definition pcs_done (pcs : role_pcs) : Prop :=
  forall r acts, In (r, acts) pcs -> acts = [].

Definition tmas_drained (st : epoch_state) : Prop :=
  forall m mb, es_mbars st m = Some mb -> mb_completed_tmas mb = mb_issued_tmas mb.

(** A role is drained when none of its async groups is pending or queued. *)
Definition role_drained (rs : role_state) : Prop :=
  rs_cp_queue rs = [] /\ rs_cp_pending rs = [] /\
  rs_wgmma_queue rs = [] /\ rs_wgmma_pending_smem rs = [] /\
  rs_wgmma_pending_regs rs = [] /\
  rs_bulk_queue rs = [] /\ rs_bulk_pending rs = [].

Definition roles_drained (st : epoch_state) : Prop :=
  forall r, r < es_n_roles st -> role_drained (es_roles st r).

Definition nilb {A : Type} (xs : list A) : bool :=
  match xs with [] => true | _ => false end.

Lemma nilb_true_iff : forall A (xs : list A), nilb xs = true <-> xs = [].
Proof. intros A [|x xs]; simpl; split; congruence. Qed.

Definition role_drainedb (rs : role_state) : bool :=
  nilb (rs_cp_queue rs) && nilb (rs_cp_pending rs) &&
  nilb (rs_wgmma_queue rs) && nilb (rs_wgmma_pending_smem rs) &&
  nilb (rs_wgmma_pending_regs rs) &&
  nilb (rs_bulk_queue rs) && nilb (rs_bulk_pending rs).

Definition roles_drainedb (st : epoch_state) : bool :=
  forallb (fun r => role_drainedb (es_roles st r)) (seq 0 (es_n_roles st)).

Lemma role_drainedb_spec : forall rs, role_drainedb rs = true <-> role_drained rs.
Proof.
  intros rs. unfold role_drainedb, role_drained.
  rewrite !andb_true_iff, !nilb_true_iff. tauto.
Qed.

(** Decision procedure for [roles_drained]: concrete states are checked by
    [apply roles_drainedb_spec; vm_compute; reflexivity]. *)
Lemma roles_drainedb_spec : forall st, roles_drainedb st = true <-> roles_drained st.
Proof.
  intros st. unfold roles_drainedb, roles_drained. rewrite forallb_forall. split.
  - intros H r Hr. apply role_drainedb_spec. apply H. apply in_seq. lia.
  - intros H r Hr. apply in_seq in Hr. apply role_drainedb_spec. apply H. lia.
Qed.

Lemma empty_role_state_drained : role_drained empty_role_state.
Proof. repeat split. Qed.

Definition conc_complete (st : epoch_state) (pcs : role_pcs) : Prop :=
  pcs_done pcs /\ tmas_drained st /\ roles_drained st.

Definition conc_can_progress (st : epoch_state) (pcs : role_pcs) : Prop :=
  exists st' pcs', conc_step st pcs (ConcOk st' pcs').

Theorem concurrent_complete :
  forall (Inv : epoch_state -> role_pcs -> Prop)
         (mu : epoch_state -> role_pcs -> nat) st0 pcs0,
    Inv st0 pcs0 ->
    (forall st pcs st' pcs',
       Inv st pcs -> conc_step st pcs (ConcOk st' pcs') ->
       Inv st' pcs' /\ mu st' pcs' < mu st pcs) ->
    (forall st pcs, Inv st pcs -> conc_complete st pcs \/ conc_can_progress st pcs) ->
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= mu st0 pcs0) /\
    (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs).
Proof.
  intros Inv mu st0 pcs0 Hinit Hstep Hprog.
  assert (Hreach : forall n st pcs st' pcs',
            conc_reach_n n st pcs st' pcs' -> Inv st pcs ->
            Inv st' pcs' /\ n + mu st' pcs' <= mu st pcs).
  { intros n st pcs st' pcs' Hr. induction Hr as [st pcs | n st pcs st1 pcs1 st2 pcs2 Hs Hr IHr];
      intros Hi.
    - split; [exact Hi | lia].
    - destruct (Hstep _ _ _ _ Hi Hs) as [Hi1 Hlt].
      destruct (IHr Hi1) as [Hi2 Hle]. split; [exact Hi2 | lia]. }
  split; [|split].
  - intros n st pcs Hr. apply Hprog. exact (proj1 (Hreach _ _ _ _ _ Hr Hinit)).
  - intros n st pcs Hr. pose proof (proj2 (Hreach _ _ _ _ _ Hr Hinit)). lia.
  - assert (Hex : forall k st pcs, Inv st pcs -> mu st pcs < k ->
              exists n st' pcs', conc_reach_n n st pcs st' pcs' /\ conc_complete st' pcs').
    { induction k as [|k IHk]; intros st pcs Hi Hmu; [lia|].
      destruct (Hprog st pcs Hi) as [Hc | [st1 [pcs1 Hs]]].
      - exists 0, st, pcs. split; [constructor | exact Hc].
      - destruct (Hstep _ _ _ _ Hi Hs) as [Hi1 Hlt].
        destruct (IHk st1 pcs1 Hi1 ltac:(lia)) as [n [st' [pcs' [Hr Hc]]]].
        exists (S n), st', pcs'. split; [econstructor; eassumption | exact Hc]. }
    exact (Hex (S (mu st0 pcs0)) st0 pcs0 Hinit ltac:(lia)).
Qed.

(** ** Ring-Buffer Phase & Parity Arithmetic Helpers
    Connects global chunk index [gg] directly to [mb_phase = gg / R] and
    hardware parity [Nat.odd (gg / R)], even across persistent tiles where
    [chunks mod R <> 0]. *)

Definition ring_slot_phase (R gg s : nat) : nat :=
  if (s <? (gg mod R))%nat then S (gg / R) else gg / R.

Lemma ring_slot_phase_current : forall R gg,
  R > 0 ->
  ring_slot_phase R gg (gg mod R) = (gg / R)%nat.
Proof.
  intros R gg HR.
  unfold ring_slot_phase.
  rewrite Nat.ltb_irrefl. reflexivity.
Qed.

Lemma div_mod_succ_lt : forall R gg,
  R > 0 ->
  S (gg mod R) < R ->
  (S gg) mod R = S (gg mod R) /\ (S gg) / R = gg / R.
Proof.
  intros R gg HR Hlt.
  assert (Hdiv : gg = R * (gg / R) + gg mod R) by (apply Nat.div_mod; lia).
  assert (Hsg : S gg = R * (gg / R) + S (gg mod R)) by lia.
  split.
  - rewrite Hsg, Nat.add_comm, Nat.mul_comm, Nat.Div0.mod_add.
    apply Nat.mod_small. exact Hlt.
  - rewrite Hsg, Nat.add_comm, Nat.mul_comm, Nat.div_add; [|lia].
    rewrite Nat.div_small; [lia | exact Hlt].
Qed.

Lemma div_mod_succ_wrap : forall R gg,
  R > 0 ->
  S (gg mod R) = R ->
  (S gg) mod R = 0 /\ (S gg) / R = S (gg / R).
Proof.
  intros R gg HR Heq.
  assert (Hdiv : gg = R * (gg / R) + gg mod R) by (apply Nat.div_mod; lia).
  assert (Hsg : S gg = (S (gg / R)) * R) by lia.
  split.
  - rewrite Hsg, Nat.Div0.mod_mul. reflexivity.
  - rewrite Hsg, Nat.div_mul; lia.
Qed.

Lemma ring_slot_phase_step_same : forall R gg,
  R > 0 ->
  ring_slot_phase R (S gg) (gg mod R) = S (gg / R).
Proof.
  intros R gg HR.
  assert (Hbound : gg mod R < R) by (apply Nat.mod_upper_bound; lia).
  unfold ring_slot_phase.
  destruct (Nat.eq_dec (S (gg mod R)) R) as [Hwrap | Hlt].
  - destruct (div_mod_succ_wrap R gg HR Hwrap) as [Hm Hd].
    rewrite Hm, Hd. simpl. reflexivity.
  - assert (Hlt' : S (gg mod R) < R) by lia.
    destruct (div_mod_succ_lt R gg HR Hlt') as [Hm Hd].
    rewrite Hm, Hd.
    assert (Hltb : (gg mod R <? S (gg mod R)) = true) by (apply Nat.ltb_lt; lia).
    rewrite Hltb. reflexivity.
Qed.

Lemma ring_slot_phase_step_other : forall R gg s,
  R > 0 ->
  s < R ->
  s <> gg mod R ->
  ring_slot_phase R (S gg) s = ring_slot_phase R gg s.
Proof.
  intros R gg s HR Hs Hne.
  assert (Hbound : gg mod R < R) by (apply Nat.mod_upper_bound; lia).
  unfold ring_slot_phase.
  destruct (Nat.eq_dec (S (gg mod R)) R) as [Hwrap | Hlt].
  - destruct (div_mod_succ_wrap R gg HR Hwrap) as [Hm Hd].
    rewrite Hm, Hd. simpl.
    assert (Hltb : (s <? gg mod R) = true) by (apply Nat.ltb_lt; lia).
    rewrite Hltb. reflexivity.
  - assert (Hlt' : S (gg mod R) < R) by lia.
    destruct (div_mod_succ_lt R gg HR Hlt') as [Hm Hd].
    rewrite Hm, Hd.
    destruct (Nat.ltb_spec s (gg mod R)); destruct (Nat.ltb_spec s (S (gg mod R)));
      try reflexivity; lia.
Qed.

Lemma ring_slot_phase_zero : forall R s,
  R > 0 ->
  ring_slot_phase R 0 s = 0.
Proof.
  intros R s HR. unfold ring_slot_phase.
  rewrite Nat.Div0.mod_0_l, Nat.Div0.div_0_l. simpl. reflexivity.
Qed.

Lemma ring_slot_phase_mono : forall R g1 g2 s,
  R > 0 ->
  s < R ->
  g1 <= g2 ->
  ring_slot_phase R g1 s <= ring_slot_phase R g2 s.
Proof.
  intros R g1 g2 s HR Hs Hle.
  induction Hle.
  - lia.
  - destruct (Nat.eq_dec s (m mod R)) as [-> | Hne].
    + rewrite ring_slot_phase_step_same by exact HR.
      rewrite ring_slot_phase_current in IHHle by exact HR. lia.
    + rewrite ring_slot_phase_step_other by assumption. exact IHHle.
Qed.

Lemma ring_slot_phase_add_R : forall R gg s,
  R > 0 ->
  ring_slot_phase R (gg + R) s = S (ring_slot_phase R gg s).
Proof.
  intros R gg s HR. unfold ring_slot_phase.
  replace (gg + R) with (gg + 1 * R) by lia.
  rewrite Nat.Div0.mod_add, Nat.div_add by lia.
  destruct (s <? gg mod R); lia.
Qed.

(** ** Adversarial Checker Regression Suite *)

Section CheckerRegressionSuite.
  Local Open Scope string_scope.

  Let threads_single (_ : role_id) : nat := 128%nat.
  Let init1 := init_epoch_state 1 4 threads_single.
  Let init2 := init_epoch_state 2 4 threads_single.
  Let cfg1 := mk_static_cfg 4 [0%nat] (fun _ => 1%nat) (fun _ => false).
  Let cfg2 := mk_static_cfg 4 [0%nat; 1%nat] (fun _ => 1%nat) (fun _ => false).
  Let cfg_r3 := mk_ring_cfg 3 [0%nat] (fun _ => 1%nat) (fun _ _ => false).
  Let slot0 := mk_smem_slot_ref 0 0.

  (** 1. Adversarial counterexample:
         [cp.async; commit; AsyncBranchIf %c (wait 0) None; ldmatrix]
         is REJECTED ([None]) because the [else = None] path never waited. *)
  Theorem cex_checker_if_no_else_wait :
    async_check cfg1 [0%nat] false 0
      (async_seq
         [ AsyncNvvm (NvvmCpAsyncSharedGlobal slot0 "%gptr" 16 "cg" None);
           AsyncNvvm NvvmCpAsyncCommitGroup;
           AsyncBranchIf "%c"
             (AsyncNvvm (NvvmCpAsyncWaitGroup 0))
             None;
           AsyncNvvm (NvvmLdMatrix "%frag" slot0 4 false) ])
      init1 = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 2. Adversarial counterexample:
         An [R = 3] ring loop with NO wait passes iterations 0, 1, 2 (so a
         2-iteration heuristic would accept it!), but hits [ExecErr] on
         iteration 3 -> NO invariant can satisfy [check_loop_inv]! *)
  Let r3_no_wait_body : async_mlir_stmt :=
    async_seq
      [ AsyncNvvm (NvvmCpAsyncSharedGlobal slot0 "%gptr" 16 "cg" None);
        AsyncNvvm NvvmCpAsyncCommitGroup ].

  Theorem cex_checker_r3_ring_no_wait_rejected :
    forall Inv,
      ~ check_loop_inv cfg_r3 [0%nat] false 0 r3_no_wait_body Inv init1.
  Proof.
    intros Inv Hinv.
    assert (Htrace :
      match async_check cfg_r3 [0%nat] false 0 r3_no_wait_body init1 with
      | Some [x1] =>
          match async_check cfg_r3 [0%nat] false 1 r3_no_wait_body x1 with
          | Some [x2] =>
              match async_check cfg_r3 [0%nat] false 2 r3_no_wait_body x2 with
              | Some [x3] =>
                  run_actions_outcome x3
                    (lower_nvvm_op cfg_r3 [0%nat] false 3
                       (NvvmCpAsyncSharedGlobal slot0 "%gptr" 16 "cg" None))
              | _ => ExecBlocked
              end
          | _ => ExecBlocked
          end
      | _ => ExecBlocked
      end = ExecErr) by (vm_compute; reflexivity).
    destruct (async_check cfg_r3 [0%nat] false 0 r3_no_wait_body init1)
      as [[|s1 [|? ?]]|] eqn:E0; try discriminate.
    destruct (async_check cfg_r3 [0%nat] false 1 r3_no_wait_body s1)
      as [[|s2 [|? ?]]|] eqn:E1; try discriminate.
    destruct (async_check cfg_r3 [0%nat] false 2 r3_no_wait_body s2)
      as [[|s3 [|? ?]]|] eqn:E2; try discriminate.
    assert (Herr : exec_for cfg_r3 [0%nat] false 0 4 r3_no_wait_body init1 ExecErr).
    { eapply ExecForNSuccOk with (st1 := s1);
        [eapply async_check_complete; [exact E0 | left; reflexivity] |].
      eapply ExecForNSuccOk with (st1 := s2);
        [eapply async_check_complete; [exact E1 | left; reflexivity] |].
      eapply ExecForNSuccOk with (st1 := s3);
        [eapply async_check_complete; [exact E2 | left; reflexivity] |].
      apply ExecForNSuccErr.
      unfold r3_no_wait_body. simpl.
      apply ExecSeqErr. apply ExecNvvm. exact Htrace. }
    destruct (async_check_loop_no_err _ _ _ _ _ _ _ Hinv 4 ExecErr Herr) as [Hne _].
    exact (Hne eq_refl).
  Qed.

  (** 3. Adversarial counterexample:
         [AsyncPrim] writing an in-flight [wgmma] accumulator register (reg 7)
         before [wgmma.wait_group] is REJECTED ([None]). *)
  Let prim_clobber_reg7 : normalized_primitive := {|
    primitive_name := "arith.addf";
    primitive_operands := [(7%nat, NormalizedInteger 32 Signless)];
    primitive_results := [(7%nat, NormalizedInteger 32 Signless)];
    primitive_attributes := [];
    primitive_region_count := 0%nat;
    primitive_static_site := 0%N
  |}.

  Theorem cex_checker_prim_wgmma_reg_clobber :
    async_check cfg1 [0%nat] false 0
      (async_seq
         [ AsyncSmemStore "%v" "%p" slot0 16;
           AsyncNvvm (NvvmFenceProxyAsync "cta");
           AsyncNvvm NvvmWgmmaFenceAligned;
           AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref 7 1 0) slot0 slot0 64 64 16 1%Z 1%Z 1%Z);
           AsyncNvvm NvvmWgmmaCommitGroup;
           AsyncPrim prim_clobber_reg7 ])
      init1 = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 4. Adversarial counterexample:
         [AsyncBarrier] ([gpu.barrier]) executed inside a strict [AsyncRoleIf]
         subset ([roles = [0]] of a 2-role CTA) is REJECTED ([None]). *)
  Theorem cex_checker_barrier_in_role_subset :
    async_check cfg2 [0%nat; 1%nat] false 0
      (AsyncRoleIf "%is_r0" [0%nat] false (AsyncBarrier 0%N) None)
      init2 = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 5. Real [Tf32MmaGemm] positive check:
         [AsyncBranchIf %wfull (issue s; commit) (Some (commit))]
         is ACCEPTED with both arms' final states listed, so by
         [async_check_sound] EVERY execution outcome is [ExecOk]. *)
  Theorem ok_checker_tf32_branch :
    exists st',
      async_check cfg1 [0%nat] false 0
        (AsyncBranchIf "%wfull"
           (async_seq
              [ AsyncNvvm (NvvmCpAsyncSharedGlobal slot0 "%gptr" 16 "cg" None);
                AsyncNvvm NvvmCpAsyncCommitGroup ])
           (Some (AsyncNvvm NvvmCpAsyncCommitGroup)))
        init1 = Some st'.
  Proof. eexists. vm_compute. reflexivity. Qed.

  (** 6. Reviewer's unsoundness witness for the old join-based checker:
         [AsyncBranchIf %c (cp.async s0) None; commit; wait 0; ldmatrix s0].
         The then path issues, commits, waits and reads a filled slot; the
         else path reads [s0] which nothing ever wrote.  A join of the two
         arms could hide the else path; the path-sensitive checker checks
         both continuations separately and REJECTS the program, and the else
         path really derives [ExecErr]. *)
  Let prog_branch_join : async_mlir_stmt :=
    async_seq
      [ AsyncBranchIf "%c" (AsyncNvvm (NvvmCpAsyncSharedGlobal slot0 "%g" 16 "cg" None)) None;
        AsyncNvvm NvvmCpAsyncCommitGroup;
        AsyncNvvm (NvvmCpAsyncWaitGroup 0);
        AsyncNvvm (NvvmLdMatrix "%f" slot0 4 false) ].

  Theorem cex_checker_branch_join_cp_async :
    async_check cfg1 [0%nat] false 0 prog_branch_join init1 = None /\
    exec_stmt cfg1 [0%nat] false 0 prog_branch_join init1 ExecErr.
  Proof.
    split; [vm_compute; reflexivity|].
    unfold prog_branch_join, async_seq. simpl fold_right.
    eapply ExecSeqOk; [apply ExecBranchFalseNone|].
    eapply ExecSeqOk; [apply ExecNvvm; vm_compute; reflexivity|].
    eapply ExecSeqOk; [apply ExecNvvm; vm_compute; reflexivity|].
    apply ExecSeqErr. apply ExecNvvm. vm_compute. reflexivity.
  Qed.

  (** 7. Named barriers order only their participants.  A role-0 store
         followed by a named barrier executed by role 0 alone (count 128)
         does not order a later role-1 load: REJECTED. *)
  Theorem cex_checker_named_barrier_subset :
    async_check cfg2 [0%nat; 1%nat] false 0
      (async_seq
         [ AsyncRoleIf "%r0" [0%nat] false
             (async_seq
                [ AsyncSmemStore "%v" "%p" slot0 16;
                  AsyncNvvm (NvvmNamedBarrier "%id" "%n" 1 128) ])
             None;
           AsyncRoleIf "%r1" [1%nat] false (AsyncSmemLoad "%d" "%p" slot0 16) None ])
      init2 = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 8. The same store / load separated by a named barrier executed by both
         roles with the full count (2 x 128 = 256 threads): ACCEPTED. *)
  Theorem ok_checker_named_barrier_full :
    exists sts,
      async_check cfg2 [0%nat; 1%nat] false 0
        (async_seq
           [ AsyncRoleIf "%r0" [0%nat] false (AsyncSmemStore "%v" "%p" slot0 16) None;
             AsyncNvvm (NvvmNamedBarrier "%id" "%n" 1 256);
             AsyncRoleIf "%r1" [1%nat] false (AsyncSmemLoad "%d" "%p" slot0 16) None ])
        init2 = Some sts.
  Proof. eexists. vm_compute. reflexivity. Qed.

  (** 9. Both roles at the barrier but with a printed count (128) that does
         not match their total thread count (256): REJECTED by [act_wf]. *)
  Theorem cex_checker_named_barrier_count :
    async_check cfg2 [0%nat; 1%nat] false 0
      (async_seq
         [ AsyncRoleIf "%r0" [0%nat] false (AsyncSmemStore "%v" "%p" slot0 16) None;
           AsyncNvvm (NvvmNamedBarrier "%id" "%n" 1 128);
           AsyncRoleIf "%r1" [1%nat] false (AsyncSmemLoad "%d" "%p" slot0 16) None ])
      init2 = None.
  Proof. vm_compute. reflexivity. Qed.

  (** 10. [act_wf] guards: the environment role ([role_env init1 = 1]) cannot
          perform user actions, and out-of-range slots are rejected. *)
  Theorem cex_env_role_rejected :
    epoch_step init1 (ActGenericWrite 1 0) = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem cex_slot_out_of_range_rejected :
    es_n_slots init1 = 4 /\ epoch_step init1 (ActGenericWrite 0 4) = None.
  Proof. split; vm_compute; reflexivity. Qed.

  (** 11. Deadlock: role 0 waits on bar 0 and role 1 on bar 1, both naming
          [0; 1] as participants.  [exec_concurrent] still yields [ExecOk]
          (it is a safety semantics that may stop at any prefix), but the
          state is neither complete nor able to progress. *)
  Let pcs_deadlock : role_pcs :=
    [ (0%nat, [ActBarSync 0 [0%nat; 1%nat] 256]);
      (1%nat, [ActBarSync 1 [0%nat; 1%nat] 256]) ].

  Theorem cex_concurrent_deadlock_not_complete :
    exec_concurrent init2 pcs_deadlock (ExecOk init2) /\
    ~ conc_complete init2 pcs_deadlock /\
    ~ conc_can_progress init2 pcs_deadlock.
  Proof.
    split; [apply ExecConcDone|]. split.
    - intros [Hdone _].
      specialize (Hdone 0%nat [ActBarSync 0 [0%nat; 1%nat] 256] (or_introl eq_refl)).
      discriminate.
    - intros [st' [pcs' Hs]].
      inversion Hs as [? ? r act rest ? Hlk Hla _
                      | |
                      | ? ? b participants threads ? Hne Hall _
                      |
                      | ? ? m mb ? Hmb _ _ |]; subst.
      + destruct r as [|[|r]]; simpl in Hlk; inversion Hlk; subst;
          discriminate.
      + destruct participants as [|r ps]; [contradiction|].
        destruct (Hall r (or_introl eq_refl)) as [rest Hr].
        (* Role 0 at bar 0 forces participants = [0; 1]; role 1 then
           must be at bar 0 too, but it is at bar 1.  (Role 1 at bar 1
           would force participants = 1 :: _ = [0; 1], impossible.) *)
        destruct r as [|[|r]]; simpl in Hr; inversion Hr; subst.
        destruct (Hall 1%nat (or_intror (or_introl eq_refl))) as [rest' Hr'].
        simpl in Hr'. discriminate.
      + simpl in Hmb. discriminate.
  Qed.

  (** 12. [concurrent_complete] is not vacuous: a 1-role program doing one
          generic write to its own slot terminates in a complete state. *)
  Let pcs_one : role_pcs := [(0%nat, [ActGenericWrite 0 0])].
  Let st_one : epoch_state :=
    match epoch_step init1 (ActGenericWrite 0 0) with
    | Some st => st
    | None => init1
    end.
  Let inv_one (st : epoch_state) (pcs : role_pcs) : Prop :=
    (st = init1 /\ pcs = pcs_one) \/ (st = st_one /\ pcs = [(0%nat, [])]).
  Let mu_one (_ : epoch_state) (pcs : role_pcs) : nat :=
    fold_right (fun p acc => List.length (snd p) + acc) 0 pcs.

  Theorem ok_concurrent_complete_example :
    (forall n st pcs, conc_reach_n n init1 pcs_one st pcs ->
       conc_complete st pcs \/ conc_can_progress st pcs) /\
    (forall n st pcs, conc_reach_n n init1 pcs_one st pcs -> n <= 1) /\
    (exists n st pcs, conc_reach_n n init1 pcs_one st pcs /\ conc_complete st pcs).
  Proof.
    assert (Hok : epoch_step_outcome init1 (ActGenericWrite 0 0) = StepOk st_one)
      by (vm_compute; reflexivity).
    assert (Hmb1 : forall m, es_mbars init1 m = None) by reflexivity.
    assert (Hmb2 : forall m, es_mbars st_one m = None)
      by (intro m; vm_compute; reflexivity).
    apply (concurrent_complete inv_one mu_one init1 pcs_one).
    - left. split; reflexivity.
    - intros st pcs st' pcs' [[-> ->] | [-> ->]] Hs.
      + inversion Hs as [? ? r act rest ? Hlk Hla Hst
                        | |
                        | ? ? b participants threads ? Hne Hall _
                        |
                        | ? ? m mb ? Hmb _ _ |]; subst.
        * destruct r as [|r]; simpl in Hlk; inversion Hlk; subst.
          rewrite Hok in Hst. inversion Hst; subst.
          split; [right; split; reflexivity | simpl; lia].
        * destruct participants as [|r ps]; [contradiction|].
          destruct (Hall r (or_introl eq_refl)) as [rest Hr].
          destruct r as [|r]; simpl in Hr; discriminate.
        * rewrite Hmb1 in Hmb. discriminate.
      + inversion Hs as [? ? r act rest ? Hlk Hla Hst
                        | |
                        | ? ? b participants threads ? Hne Hall _
                        |
                        | ? ? m mb ? Hmb _ _ |]; subst.
        * destruct r as [|r]; simpl in Hlk; discriminate.
        * destruct participants as [|r ps]; [contradiction|].
          destruct (Hall r (or_introl eq_refl)) as [rest Hr].
          destruct r as [|r]; simpl in Hr; discriminate.
        * rewrite Hmb2 in Hmb. discriminate.
    - intros st pcs [[-> ->] | [-> ->]].
      + right. exists st_one, [(0%nat, [])].
        change [(0%nat, @nil epoch_action)] with (update_pc 0 [] pcs_one).
        eapply ConcStepLocalOk; [reflexivity | reflexivity | exact Hok].
      + left. split; [|split].
        * intros r acts [Hin | []]. inversion Hin; reflexivity.
        * intros m mb Hm. rewrite Hmb2 in Hm. discriminate.
        * apply roles_drainedb_spec. vm_compute. reflexivity.
  Qed.

  (** 13. Completion requires drained async groups: role 0 issues and commits
          a [cp.async] group but never waits.  The run reaches a state where
          every pc is done and no TMA is pending, yet it is NOT complete. *)
  Let pcs_pend : role_pcs := [(0%nat, [ActCpAsyncIssue 0 0; ActCpAsyncCommit 0])].

  Let st_p1 : epoch_state :=
    match epoch_step init1 (ActCpAsyncIssue 0 0) with Some st => st | None => init1 end.
  Let st_p2 : epoch_state :=
    match epoch_step st_p1 (ActCpAsyncCommit 0) with Some st => st | None => init1 end.

  Theorem cex_complete_with_pending_cp_async_group :
    conc_reach_n 2 init1 pcs_pend st_p2 [(0%nat, [])] /\
    pcs_done [(0%nat, [])] /\ tmas_drained st_p2 /\
    rs_cp_queue (es_roles st_p2 0) = [[0%nat]] /\
    ~ conc_complete st_p2 [(0%nat, [])].
  Proof.
    assert (E1 : epoch_step_outcome init1 (ActCpAsyncIssue 0 0) = StepOk st_p1)
      by (vm_compute; reflexivity).
    assert (E2 : epoch_step_outcome st_p1 (ActCpAsyncCommit 0) = StepOk st_p2)
      by (vm_compute; reflexivity).
    split; [|split; [|split; [|split]]].
    - apply ConcReachStep with (st1 := st_p1)
        (pcs1 := update_pc 0 [ActCpAsyncCommit 0] pcs_pend).
      { eapply ConcStepLocalOk with (r := 0%nat); [reflexivity | reflexivity | exact E1]. }
      apply ConcReachStep with (st1 := st_p2)
        (pcs1 := update_pc 0 [] (update_pc 0 [ActCpAsyncCommit 0] pcs_pend)).
      { eapply ConcStepLocalOk with (r := 0%nat); [reflexivity | reflexivity | exact E2]. }
      apply ConcReachRefl.
    - intros r acts [Hin | []]. inversion Hin; reflexivity.
    - intros m mb Hm.
      assert (Hn : es_mbars st_p2 m = None) by (vm_compute; reflexivity).
      congruence.
    - vm_compute. reflexivity.
    - intros [_ [_ Hdr]]. apply roles_drainedb_spec in Hdr.
      vm_compute in Hdr. discriminate.
  Qed.

  (** 14. [gpu.barrier] is hardware barrier 0: after a [gpu.barrier] (any
          site number) barrier 0 is bound to all roles, so a named barrier on
          id 0 by the role subset [[0]] is REJECTED, while the same subset on
          a fresh id 1 is ACCEPTED. *)
  Theorem cex_gpu_barrier_binds_id0 :
    (exists st, exec_barrier_opt init2 [0%nat; 1%nat] 7%N = Some st /\
                es_bars st 0 = Some ([0%nat; 1%nat], 256%nat)) /\
    async_check cfg2 [0%nat; 1%nat] false 0
      (async_seq
         [ AsyncBarrier 7%N;
           AsyncRoleIf "%r0" [0%nat] false
             (AsyncNvvm (NvvmNamedBarrier "%id" "%n" 0 128)) None ])
      init2 = None /\
    (exists sts,
       async_check cfg2 [0%nat; 1%nat] false 0
         (async_seq
            [ AsyncBarrier 7%N;
              AsyncRoleIf "%r0" [0%nat] false
                (AsyncNvvm (NvvmNamedBarrier "%id" "%n" 1 128)) None ])
         init2 = Some sts).
  Proof.
    split; [eexists; split; vm_compute; reflexivity|].
    split; [vm_compute; reflexivity|].
    eexists. vm_compute. reflexivity.
  Qed.

End CheckerRegressionSuite.
