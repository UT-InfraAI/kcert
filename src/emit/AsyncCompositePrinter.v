(** * Emit-Time Gate for the Async Composite Printers (KCert #1649)

    [print_async_kernel] (analyses/staged/AsyncOpConsistency.v) prints any
    [async_mlir_stmt].  This file is the intended emit entry point for the
    async composites (by convention: the generic printers stay callable).

    The gate is [async_composite_proved k]: [k] names one of nine instances
    (cp.async ring, stages 3..5; wgmma two-ring with and without the
    epilogue, R 2..4).  Their concurrent protocol theorems are proved, and
    the printed program is the very term the theorems quantify over.  The
    caller passes an instance name, never a program.

    [print_async_composite] also evaluates [async_cfg_consistent] and
    [composite_settledb] on the instance.  Both are redundant on the nine:
    [print_async_composite_complete] proves they never fail there.

    Threads inside a role (#1703).  The epoch monitor accepts races between
    the threads of one role, so the protocol theorems do not exclude them.
    [composite_settledb] runs the program's role lists through
    [PtxEpochBridge.settle_run] for finitely many cases: every loop running
    the same 0..8 iterations, every branch taken or none.  For other trip
    counts and branch decisions the gate relies on a proof, not on that
    check: [print_async_composite_sound] gives [async_composite_settled], all
    roles for every trip count (and, for cp.async, every branch decision).
    Section 6 has a program that the monitor and the validator accept and
    this check refuses.

    [async_cfg_consistent] alone does NOT imply protocol safety.  Section 5
    deletes the epilogue's [fence.proxy.async]: the validator still accepts
    the program ([wgmma_epi_nofence_consistent]), and the program has an
    execution that ends in a protocol error ([wgmma_epi_nofence_errs]).  So
    [print_async_kernel_checked], which runs only the validator, is NOT a
    certified entry point.  It is [Local], so importing this file does not
    bring it into scope.

    Scope: the printed kernels are protocol skeletons (no arithmetic,
    placeholder box sizes, free output values).  Nothing here is wired into
    the public API or a production emission path; the hardware premises
    that relate the epoch machine to the GPU are not part of this file. *)

From Stdlib Require Import Arith Bool List Lia String.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncProjection AsyncCpAsyncRing
  AsyncWgmmaTwoRingBase AsyncComposites AsyncWgmmaProgram AsyncWgmmaFullProgram
  AsyncOpConsistency AsyncWgmmaEpilogue AsyncEpochBridge.

Import ListNotations.
Local Open Scope nat_scope.

(** ** 1. Validator-only printer
    Not a certified entry point: it prints programs that violate the protocol
    ([wgmma_epi_nofence_checked_accepts], [wgmma_epi_nofence_errs]). *)

Local Definition print_async_kernel_checked (name : string) (rs : ring_spec) (threads : role_id -> nat)
    (uc : list string) (prog : async_mlir_stmt) : option string :=
  if async_cfg_consistent rs threads uc prog
  then Some (print_async_kernel name rs threads prog) else None.

Local Lemma print_async_kernel_checked_refuses : forall name rs threads uc prog,
  async_cfg_consistent rs threads uc prog = false ->
  print_async_kernel_checked name rs threads uc prog = None.
Proof. intros name rs threads uc prog H. unfold print_async_kernel_checked. rewrite H. reflexivity. Qed.

Local Lemma print_async_kernel_checked_sound : forall name rs threads uc prog text,
  print_async_kernel_checked name rs threads uc prog = Some text ->
  text = print_async_kernel name rs threads prog /\ async_cfg_consistent rs threads uc prog = true.
Proof.
  intros name rs threads uc prog text H. unfold print_async_kernel_checked in H.
  destruct (async_cfg_consistent rs threads uc prog); [|discriminate].
  injection H as <-. split; reflexivity.
Qed.

(** ** 2. The composite instances *)

Inductive async_composite : Type :=
| CpAsyncRing (stages : nat)
| WgmmaTwoRing (R : nat)
| WgmmaTwoRingEpilogue (R : nat).

Definition async_composite_name (k : async_composite) : string :=
  match k with
  | CpAsyncRing s => "cp_async_ring_s" ++ nvvm_nat s
  | WgmmaTwoRing R => "wgmma_two_ring_r" ++ nvvm_nat R
  | WgmmaTwoRingEpilogue R => "wgmma_epilogue_r" ++ nvvm_nat R
  end.

Definition ac_spec (k : async_composite) : ring_spec :=
  match k with
  | CpAsyncRing s => cp_async_ring_spec s
  | WgmmaTwoRing R | WgmmaTwoRingEpilogue R => wgmma_ring_spec R
  end.

Definition ac_threads (k : async_composite) : role_id -> nat :=
  match k with
  | CpAsyncRing _ => cp_async_threads
  | WgmmaTwoRing _ | WgmmaTwoRingEpilogue _ => wgmma_threads
  end.

Definition ac_uniform_conds (k : async_composite) : list string :=
  match k with
  | CpAsyncRing _ => cp_async_uniform_conds
  | WgmmaTwoRing _ | WgmmaTwoRingEpilogue _ => wgmma_uniform_conds
  end.

Definition ac_prog (k : async_composite) : async_mlir_stmt :=
  match k with
  | CpAsyncRing s => cp_async_ring_program s
  | WgmmaTwoRing R => wgmma_program_inst R
  | WgmmaTwoRingEpilogue R => wgmma_epi_program_inst R
  end.

(** (ring spec, threads, uniform conds, program), as passed to
    [async_cfg_consistent] by the validator instances
    ([cp_async_ring_consistent_N], [wgmma_two_ring_consistent_N],
    [wgmma_epilogue_consistent_N]). *)
Definition async_composite_instance (k : async_composite)
    : ring_spec * (role_id -> nat) * list string * async_mlir_stmt :=
  (ac_spec k, ac_threads k, ac_uniform_conds k, ac_prog k).

(** The protocol theorems are universal ([stages >= 3], [R >= 2]); the
    validator instances are checked for stages 3..5 and R 2..4.  The gate
    admits the intersection. *)
Definition async_composite_proved (k : async_composite) : bool :=
  match k with
  | CpAsyncRing s => (3 <=? s) && (s <=? 5)
  | WgmmaTwoRing R | WgmmaTwoRingEpilogue R => (2 <=? R) && (R <=? 4)
  end.

(** ** 3. The gated printer *)

(** Every role's list is settled between its threads, at the trip counts and
    branch decisions the header names (a finite check). *)
Definition composite_settledb (rs : ring_spec) (threads : role_id -> nat) (prog : async_mlir_stmt) : bool :=
  forallb (fun n => forallb (fun b =>
    role_pcs_settledb (stmt_role_pcs threads (fun _ => b) (fun _ => n) (ring_spec_cfg rs)
                         (rs_roles rs) (rs_roles rs) false 0 prog)) [true; false]) (seq 0 9).

Definition print_async_settled (name : string) (rs : ring_spec) (threads : role_id -> nat)
    (uc : list string) (prog : async_mlir_stmt) : option string :=
  if composite_settledb rs threads prog then print_async_kernel_checked name rs threads uc prog else None.

Definition print_async_composite (k : async_composite) : option string :=
  if async_composite_proved k
  then print_async_settled (async_composite_name k) (ac_spec k) (ac_threads k)
         (ac_uniform_conds k) (ac_prog k)
  else None.

(** The protocol theorems of an instance, stated for the per-role projection
    of exactly [ac_prog k] (the printed program), from the instance's
    initial epoch state, for every oracle / chunk count. *)
Definition async_composite_theorems (k : async_composite) : Prop :=
  match k with
  | CpAsyncRing s =>
      (forall bo tc o,
         exec_concurrent (cp_async_init_state s)
           (stmt_role_pcs cp_async_threads bo tc (cp_async_ring_cfg s)
              [RoleT0; RoleT1] [RoleT0; RoleT1] false 0 (ac_prog k)) o ->
         o <> ExecErr) /\
      (forall bo tc,
         let st0 := cp_async_init_state s in
         let pcs0 := stmt_role_pcs cp_async_threads bo tc (cp_async_ring_cfg s)
                       [RoleT0; RoleT1] [RoleT0; RoleT1] false 0 (ac_prog k) in
         (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
            conc_complete st pcs \/ conc_can_progress st pcs) /\
         (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= cp_mu st0 pcs0) /\
         (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs))
  | WgmmaTwoRing R =>
      (forall total o,
         exec_concurrent (wgmma_init_state R)
           (stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
              wgmma_roles wgmma_roles false 0 (ac_prog k)) o ->
         o <> ExecErr) /\
      (forall total,
         let st0 := wgmma_init_state R in
         let pcs0 := stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
                       wgmma_roles wgmma_roles false 0 (ac_prog k) in
         (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
            conc_complete st pcs \/ conc_can_progress st pcs) /\
         (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= 60 * total + 2 * R + 10) /\
         (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs))
  | WgmmaTwoRingEpilogue R =>
      (forall total o,
         exec_concurrent (wgmma_epi_init_state R)
           (stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
              wgmma_roles wgmma_roles false 0 (ac_prog k)) o ->
         o <> ExecErr) /\
      (forall total,
         let st0 := wgmma_epi_init_state R in
         let pcs0 := stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
                       wgmma_roles wgmma_roles false 0 (ac_prog k) in
         (forall n st pcs, conc_reach_n n st0 pcs0 st pcs ->
            conc_complete st pcs \/ conc_can_progress st pcs) /\
         (forall n st pcs, conc_reach_n n st0 pcs0 st pcs -> n <= 60 * total + 2 * R + 19) /\
         (exists n st pcs, conc_reach_n n st0 pcs0 st pcs /\ conc_complete st pcs))
  end.

Lemma async_composite_proved_theorems : forall k,
  async_composite_proved k = true -> async_composite_theorems k.
Proof.
  intros [s|R|R] H; cbn [async_composite_proved] in H;
    apply andb_true_iff in H as [H1 _]; apply Nat.leb_le in H1; cbn [async_composite_theorems ac_prog].
  - split.
    + intros bo tc o. exact (cp_async_ring_program_concurrent_no_err s bo tc o H1).
    + intros bo tc. exact (cp_async_ring_program_concurrent_complete s bo tc H1).
  - split.
    + intros total o.
      exact (wgmma_two_ring_full_program_no_err R wgmma_box_a wgmma_box_a wgmma_box_b total o H1).
    + intros total.
      exact (wgmma_two_ring_full_program_complete R wgmma_box_a wgmma_box_a wgmma_box_b total H1).
  - split.
    + intros total o.
      exact (wgmma_two_ring_epilogue_program_no_err R wgmma_box_a wgmma_box_a wgmma_box_b total o H1).
    + intros total.
      exact (wgmma_two_ring_epilogue_program_complete R wgmma_box_a wgmma_box_a wgmma_box_b total H1).
Qed.

(** Every role's list is settled between its threads, for every trip count and
    oracle the protocol theorems cover. *)
Definition async_composite_settled (k : async_composite) : Prop :=
  match k with
  | CpAsyncRing s => forall bo tc,
      role_pcs_settled (stmt_role_pcs cp_async_threads bo tc (cp_async_ring_cfg s)
                          [RoleT0; RoleT1] [RoleT0; RoleT1] false 0 (ac_prog k))
  | WgmmaTwoRing R | WgmmaTwoRingEpilogue R => forall total,
      role_pcs_settled (stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg R)
                          wgmma_roles wgmma_roles false 0 (ac_prog k))
  end.

Lemma async_composite_proved_settled : forall k, async_composite_proved k = true -> async_composite_settled k.
Proof.
  intros [s|R|R] H; cbn [async_composite_proved] in H; apply andb_true_iff in H as [H1 _]; apply Nat.leb_le in H1.
  - intros bo tc. exact (cp_async_ring_settled s bo tc H1).
  - intros total. exact (wgmma_two_ring_settled R wgmma_box_a wgmma_box_a wgmma_box_b total H1).
  - intros total. exact (wgmma_two_ring_epilogue_settled R wgmma_box_a wgmma_box_a wgmma_box_b total H1).
Qed.

Theorem print_async_composite_sound : forall k text,
  print_async_composite k = Some text ->
  text = print_async_kernel (async_composite_name k) (ac_spec k) (ac_threads k) (ac_prog k) /\
  async_cfg_consistent (ac_spec k) (ac_threads k) (ac_uniform_conds k) (ac_prog k) = true /\
  async_composite_proved k = true /\
  async_composite_theorems k /\
  composite_settledb (ac_spec k) (ac_threads k) (ac_prog k) = true /\
  async_composite_settled k.
Proof.
  intros k text H. unfold print_async_composite, print_async_settled in H.
  destruct (async_composite_proved k) eqn:Hp; [|discriminate].
  destruct (composite_settledb (ac_spec k) (ac_threads k) (ac_prog k)); [|discriminate].
  apply print_async_kernel_checked_sound in H as [Ht Hc].
  split; [exact Ht | split; [exact Hc | split; [reflexivity | split; [exact (async_composite_proved_theorems k Hp) |
    split; [reflexivity | exact (async_composite_proved_settled k Hp)]]]]].
Qed.

Theorem print_async_composite_refuses : forall k,
  async_composite_proved k = false \/
  async_cfg_consistent (ac_spec k) (ac_threads k) (ac_uniform_conds k) (ac_prog k) = false \/
  composite_settledb (ac_spec k) (ac_threads k) (ac_prog k) = false ->
  print_async_composite k = None.
Proof.
  intros k [H | [H | H]]; unfold print_async_composite, print_async_settled; [rewrite H; reflexivity | |
    rewrite H; destruct (async_composite_proved k); reflexivity].
  - destruct (async_composite_proved k); [|reflexivity].
    destruct (composite_settledb _ _ _); [|reflexivity].
    apply print_async_kernel_checked_refuses. exact H.
Qed.

(** ** 4. Completeness on the proved instances *)

Definition async_composite_proved_instances : list async_composite :=
  [CpAsyncRing 3; CpAsyncRing 4; CpAsyncRing 5;
   WgmmaTwoRing 2; WgmmaTwoRing 3; WgmmaTwoRing 4;
   WgmmaTwoRingEpilogue 2; WgmmaTwoRingEpilogue 3; WgmmaTwoRingEpilogue 4].

Lemma async_composite_proved_iff : forall k,
  async_composite_proved k = true <-> In k async_composite_proved_instances.
Proof.
  intros k. split.
  - destruct k as [n|n|n]; cbn [async_composite_proved]; intros H;
      apply andb_true_iff in H as [H1 H2]; apply Nat.leb_le in H1, H2.
    + assert (n = 3 \/ n = 4 \/ n = 5) as [ -> | [ -> | -> ]] by lia; cbn; tauto.
    + assert (n = 2 \/ n = 3 \/ n = 4) as [ -> | [ -> | -> ]] by lia; cbn; tauto.
    + assert (n = 2 \/ n = 3 \/ n = 4) as [ -> | [ -> | -> ]] by lia; cbn; tauto.
  - cbn. intros H. repeat destruct H as [<- | H]; try reflexivity. destruct H.
Qed.

Lemma print_async_composite_accepts : forall k,
  async_composite_proved k = true ->
  async_cfg_consistent (ac_spec k) (ac_threads k) (ac_uniform_conds k) (ac_prog k) = true ->
  composite_settledb (ac_spec k) (ac_threads k) (ac_prog k) = true ->
  print_async_composite k =
    Some (print_async_kernel (async_composite_name k) (ac_spec k) (ac_threads k) (ac_prog k)).
Proof.
  intros k Hp Hc Hs. unfold print_async_composite, print_async_settled, print_async_kernel_checked.
  rewrite Hp, Hs, Hc. reflexivity.
Qed.

Lemma composite_settledb_instances :
  forallb (fun k => composite_settledb (ac_spec k) (ac_threads k) (ac_prog k)) async_composite_proved_instances = true.
Proof. vm_compute. reflexivity. Qed.

Theorem print_async_composite_complete : forall k,
  async_composite_proved k = true -> print_async_composite k <> None.
Proof.
  intros k Hp. rewrite (print_async_composite_accepts k Hp); [discriminate| |
    exact (proj1 (forallb_forall _ _) composite_settledb_instances k (proj1 (async_composite_proved_iff k) Hp))].
  apply async_composite_proved_iff in Hp. cbn in Hp.
  repeat destruct Hp as [<- | Hp];
    [ exact cp_async_ring_consistent_3 | exact cp_async_ring_consistent_4
    | exact cp_async_ring_consistent_5 | exact wgmma_two_ring_consistent_2
    | exact wgmma_two_ring_consistent_3 | exact wgmma_two_ring_consistent_4
    | exact wgmma_epilogue_consistent_2 | exact wgmma_epilogue_consistent_3
    | exact wgmma_epilogue_consistent_4 | destruct Hp ].
Qed.

(** ** 5. Regression: the validator alone accepts an epilogue that violates the protocol *)

Section TamperedEpilogue.
  Local Open Scope string_scope.

  (** [wgmma_epilogue_stmt] with its [fence.proxy.async] deleted: the bulk
      stores would then read staging slots whose generic writes were never
      promoted to the async proxy. *)
  Definition wgmma_epilogue_stmt_nofence : async_mlir_stmt :=
    AsyncRoleIf "%is_cons_wg" [RoleCons0; RoleCons1] false
      (async_seq
         [ AsyncRoleIf "%is_c0" [RoleCons0] false
             (AsyncSmemStore "%out_c0" "%ptr_out0" (mk_smem_slot_ref 6 0) 16)
             (Some (AsyncSmemStore "%out_c1" "%ptr_out1" (mk_smem_slot_ref 6 1) 16));
           AsyncNvvm (NvvmNamedBarrier "%bar1" "%c256" 1 256);
           AsyncRoleIf "%is_c0_lead" [RoleCons0] true
             (async_seq
                [ AsyncNvvm (NvvmCpAsyncBulkTensorStore "%tmap_c" (mk_smem_slot_ref 6 0) ["%n"; "%m0"]);
                  AsyncNvvm (NvvmCpAsyncBulkTensorStore "%tmap_c" (mk_smem_slot_ref 6 1) ["%n"; "%m1"]);
                  AsyncNvvm NvvmCpAsyncBulkCommitGroup;
                  AsyncNvvm (NvvmCpAsyncBulkWaitGroup 0 true) ])
             None ])
      None.

  Definition wgmma_epi_nofence_inst (R : nat) : async_mlir_stmt :=
    AsyncSeq (wgmma_program_inst R) wgmma_epilogue_stmt_nofence.

  (** The validator, and hence the validator-only printer, accepts it. *)
  Theorem wgmma_epi_nofence_consistent :
    async_cfg_consistent (wgmma_ring_spec 3) wgmma_threads wgmma_uniform_conds
      (wgmma_epi_nofence_inst 3) = true.
  Proof. vm_compute. reflexivity. Qed.

  Corollary wgmma_epi_nofence_checked_accepts :
    print_async_kernel_checked "wgmma_epilogue_r3" (wgmma_ring_spec 3) wgmma_threads
      wgmma_uniform_conds (wgmma_epi_nofence_inst 3) <> None.
  Proof.
    unfold print_async_kernel_checked. rewrite wgmma_epi_nofence_consistent. discriminate.
  Qed.

  (** The tampered program violates the protocol: a schedule (a list of role
      steps and barrier firings) that ends in [StepErr] is an execution of
      [exec_concurrent] that ends in [ExecErr]. *)
  Inductive sched_choice := SchedRole (r : role_id) | SchedBar (b : bar_id) (ps : list role_id) (n : nat).

  Definition at_barrierb (b : bar_id) (ps : list role_id) (n : nat) (pcs : role_pcs) (r : role_id) : bool :=
    match lookup_pc r pcs with
    | Some (ActBarSync b' ps' n' :: _) =>
        Nat.eqb b' b && (if list_eq_dec Nat.eq_dec ps' ps then true else false) && Nat.eqb n' n
    | _ => false
    end.

  Fixpoint sched_errs (cs : list sched_choice) (st : epoch_state) (pcs : role_pcs) : bool :=
    match cs with
    | [] => false
    | SchedRole r :: cs' =>
        match lookup_pc r pcs with
        | Some (act :: rest) =>
            is_local_action act &&
            match epoch_step_outcome st act with
            | StepOk st' => sched_errs cs' st' (update_pc r rest pcs)
            | StepBlocked => false
            | StepErr => true
            end
        | _ => false
        end
    | SchedBar b ps n :: cs' =>
        negb (Nat.eqb (List.length ps) 0) && forallb (at_barrierb b ps n pcs) ps &&
        match epoch_step_outcome st (ActBarSync b ps n) with
        | StepOk st' => sched_errs cs' st' (advance_barrier_pcs ps pcs)
        | StepBlocked => false
        | StepErr => true
        end
    end.

  Lemma sched_errs_sound : forall cs st pcs, sched_errs cs st pcs = true -> exec_concurrent st pcs ExecErr.
  Proof.
    induction cs as [|[r|b ps n] cs IH]; intros st pcs H; cbn [sched_errs] in H; [discriminate| |].
    - destruct (lookup_pc r pcs) as [[|act rest]|] eqn:Hl; try discriminate.
      apply andb_prop in H as [Hloc H].
      destruct (epoch_step_outcome st act) as [st'| |] eqn:Ho; [|discriminate|].
      + eapply ExecConcStepOk; [eapply ConcStepLocalOk; eassumption | exact (IH _ _ H)].
      + apply ExecConcStepErr. eapply ConcStepLocalErr; eassumption.
    - apply andb_prop in H as [H Hs]. apply andb_prop in H as [Hne Hall].
      assert (Hps : ps <> []) by (destruct ps; [discriminate Hne | discriminate]).
      assert (Hat : all_at_barrier b ps n pcs).
      { intros r Hr. pose proof (proj1 (forallb_forall _ _) Hall r Hr) as Ha. unfold at_barrierb in Ha.
        destruct (lookup_pc r pcs) as [[|[] rest]|]; try discriminate.
        apply andb_prop in Ha as [Ha Hn]. apply andb_prop in Ha as [Hb Hp].
        apply Nat.eqb_eq in Hb, Hn. destruct (list_eq_dec _ _ _) as [->|]; [|discriminate].
        subst. eexists. reflexivity. }
      destruct (epoch_step_outcome st (ActBarSync b ps n)) as [st'| |] eqn:Ho; [|discriminate|].
      + eapply ExecConcStepOk; [eapply ConcStepBarrierOk; eassumption | exact (IH _ _ Hs)].
      + apply ExecConcStepErr. eapply ConcStepBarrierErr; eassumption.
  Qed.

  Definition nofence_pcs (total : nat) : role_pcs :=
    stmt_role_pcs wgmma_threads (fun _ => false) (fun _ => total) (wgmma_ring_cfg 3)
      wgmma_roles wgmma_roles false 0 (wgmma_epi_nofence_inst 3).

  (** With no chunks ([total = 0]) the two consumers write their staging
      slots, meet at barrier 1, and consumer 0's first bulk store errs. *)
  Definition nofence_sched : list sched_choice :=
    (repeat (SchedRole RoleProd) 7 ++
     [ SchedBar 0 wgmma_roles 384; SchedRole RoleCons0; SchedRole RoleCons1;
       SchedBar 1 [RoleCons0; RoleCons1] 256; SchedRole RoleCons0; SchedRole RoleCons1;
       SchedBar 1 [RoleCons0; RoleCons1] 256; SchedRole RoleCons0 ])%list.

  Theorem wgmma_epi_nofence_errs :
    exec_concurrent (wgmma_epi_init_state 3) (nofence_pcs 0) ExecErr.
  Proof. apply (sched_errs_sound nofence_sched). vm_compute. reflexivity. Qed.

  Definition prints_nofence (k : async_composite) : bool :=
    String.eqb (print_async_kernel (async_composite_name k) (ac_spec k) (ac_threads k) (ac_prog k))
      (print_async_kernel (async_composite_name k) (ac_spec k) (ac_threads k) (wgmma_epi_nofence_inst 3)).

  Lemma prints_nofence_none :
    forallb (fun k => negb (prints_nofence k)) async_composite_proved_instances = true.
  Proof. vm_compute. reflexivity. Qed.

  (** No instance's text is the print of the tampered R = 3 program under
      that instance's name, spec and threads.  (The tampered program is not a
      possible input of [print_async_composite], so this compares texts.) *)
  Theorem wgmma_epi_nofence_refused : forall k,
    print_async_composite k <>
      Some (print_async_kernel (async_composite_name k) (ac_spec k) (ac_threads k)
              (wgmma_epi_nofence_inst 3)).
  Proof.
    intros k H. destruct (print_async_composite_sound k _ H) as (Ht & _ & Hp & _).
    apply async_composite_proved_iff in Hp.
    pose proof (proj1 (forallb_forall _ _) prints_nofence_none k Hp) as Hn.
    unfold prints_nofence in Hn. rewrite <- Ht, String.eqb_refl in Hn. discriminate Hn.
  Qed.

End TamperedEpilogue.

(** ** 6. Regression: a race inside one role, which the monitor accepts

    Role 0 (64 threads) stores a slot and loads it back with no [bar.sync]:
    different threads do the two accesses, so on the device this is a race. *)
Section IntraRoleRace.
  Local Open Scope string_scope.

  Definition role_race_prog : async_mlir_stmt :=
    AsyncRoleIf "%is_t0" [RoleT0] false
      (async_seq [ AsyncSmemStore "%x" "%ptr_x" (mk_smem_slot_ref 0 0) 16;
                   AsyncSmemLoad "%y" "%ptr_y" (mk_smem_slot_ref 0 0) 16 ]) None.

  Definition role_race_pcs (bo : list nat -> bool) (tc : list nat -> nat) : role_pcs :=
    stmt_role_pcs cp_async_threads bo tc (cp_async_ring_cfg 3) [RoleT0; RoleT1] [RoleT0; RoleT1] false 0 role_race_prog.

  (** The validator-only printer prints it. *)
  Theorem role_race_checked_accepts :
    print_async_kernel_checked "role_race" (cp_async_ring_spec 3) cp_async_threads cp_async_uniform_conds
      role_race_prog <> None.
  Proof. vm_compute. discriminate. Qed.

  (** The monitor accepts every interleaving. *)
  Theorem role_race_no_err : forall bo tc o,
    exec_concurrent (cp_async_init_state 3) (role_race_pcs bo tc) o -> o <> ExecErr.
  Proof.
    intros bo tc o Hexec.
    change (role_race_pcs bo tc) with [(0, [ActGenericWrite 0 0; ActGenericRead 0 0]); (1, @nil epoch_action)] in Hexec.
    pose (st_at := fun l => match run_actions (cp_async_init_state 3) l with Some s => s | None => cp_async_init_state 3 end).
    refine (proj1 (concurrent_no_err
      (fun st pcs => exists l, In l [[]; [ActGenericWrite 0 0]; [ActGenericWrite 0 0; ActGenericRead 0 0]] /\
         st = st_at l /\ pcs = [(0, skipn (List.length l) [ActGenericWrite 0 0; ActGenericRead 0 0]); (1, [])])
      _ _ _ _ o Hexec)).
    - exists []. split; [left; reflexivity | split; reflexivity].
    - apply concurrent_inv_step_cases.
      + intros st pcs r act rest (l & Hl & -> & ->) Hlk _.
        destruct r as [|[|r]]; [| discriminate Hlk | discriminate Hlk].
        destruct Hl as [<- | [<- | [<- | []]]]; cbn in Hlk; try discriminate Hlk; injection Hlk as <- <-;
          (split; [vm_compute; discriminate | intros st' Ho]).
        * exists [ActGenericWrite 0 0]. split; [right; left; reflexivity | split; [|reflexivity]].
          injection Ho as <-. reflexivity.
        * exists [ActGenericWrite 0 0; ActGenericRead 0 0]. split; [right; right; left; reflexivity | split; [|reflexivity]].
          injection Ho as <-. reflexivity.
      + intros st pcs b ps n (l & Hl & _ & ->) Hne Hall. exfalso.
        destruct ps as [|r ps]; [exact (Hne eq_refl)|]. destruct (Hall r (or_introl eq_refl)) as [rest Hr].
        destruct r as [|[|r]]; [| discriminate Hr | discriminate Hr].
        destruct Hl as [<- | [<- | [<- | []]]]; discriminate Hr.
      + intros st pcs m mb (l & Hl & -> & _) Hm. exfalso.
        destruct Hl as [<- | [<- | [<- | []]]]; discriminate Hm.
  Qed.

  (** The gate's printer refuses it, and it is indeed not settled. *)
  Theorem role_race_refused : forall name uc,
    print_async_settled name (cp_async_ring_spec 3) cp_async_threads uc role_race_prog = None.
  Proof. reflexivity. Qed.

  Theorem role_race_not_settled : forall bo tc, ~ role_pcs_settled (role_race_pcs bo tc).
  Proof. intros bo tc H. apply (H 0 _ (or_introl eq_refl)). reflexivity. Qed.

End IntraRoleRace.

(** ** 7. Regression: one thread's wait or proxy fence in place of its role's

    The two-ring with the consumers' wait for the full mbarrier, or their
    [fence.proxy.async], done by one thread of each role
    ([ConsistencyCex.elect_ops]). The validator accepts both
    ([elected_flagged_ops_consistent]); the gate's printer does not. *)
Definition elected_two_ring (f : nvvm_op -> bool) : async_mlir_stmt :=
  ConsistencyCex.elect_ops (ConsistencyCex.sel_op f) [0; 1; 2] (wgmma_program_inst 2).
Theorem elected_two_ring_refused : forall name uc,
  map (fun f => print_async_settled name (wgmma_ring_spec 2) wgmma_threads uc (elected_two_ring f))
    [(fun o => match o with NvvmMbarTryWaitParity _ _ _ => true | _ => false end);
     (fun o => match o with NvvmFenceProxyAsync _ => true | _ => false end)] = [None; None] /\
  composite_settledb (wgmma_ring_spec 2) wgmma_threads (elected_two_ring (fun _ => false)) = true.
Proof. intros name uc. split; [reflexivity|vm_compute; reflexivity]. Qed.
