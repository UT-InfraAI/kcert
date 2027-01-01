(** * Minimal-TCB Structured Sync Atom Serializer & AST Sync Manifest (Layer 2 — Kcert.Emit)

    Tiny, single-source-of-truth trusted serializer (~90 LOC core) for ALL
    multi-GPU synchronization, intra-GPU settlement, Hopper async-proxy fence,
    and collective exit-bracket MLIR instructions:
    - Structured MLIR statement AST ([mlir_stmt]) cleanly separating
      synchronization atoms ([MsSyncAtom]) and control flow ([MsFor], [MsIf])
      from non-sync local compute / address arithmetic ([MsRawLocal]).
    - Direct structural manifest extraction ([extract_sync_manifest]) over the
      ACTUAL emitted [list mlir_stmt] (non-tautological!) plus JSON serializer
      ([sync_manifest_to_json]) for independent PTX/SASS translation validation.
    - [render_sync_atom] dispatches EXCLUSIVELY through
      [MultiGpuCollectivePrinter], guaranteeing [.sys] release/acquire,
      [bar.sync 0], [GridBarrier], [fence.proxy.async.global], and
      [fence.proxy.async.shared::cta].

    Zero custom axioms. Zero [Admitted]. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Lists.List Strings.String Strings.Ascii Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import CollectiveSyncModel.
From Kcert.Emit Require Import NormalizedPrinter MultiGpuCollectivePrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Structured Sync Atoms & MLIR Statement AST *)

Inductive sync_atom : Type :=
| SaAsyncProxyFence (is_hopper_tma : bool)
| SaAsyncProxyFenceShared
| SaGpuSettle (scope : settle_scope)
| SaSysRelease (sig_ssa ep_ssa : string)
| SaSysAcquire (sig_ssa ep_ssa : string)
| SaExitRelease (sig_ssa ep_ssa : string)
| SaExitAcquire (sig_ssa ep_ssa : string)
| SaIbgdaPutNbi (dst_ptr src_ptr nbytes_val pe_val : string)
| SaIbgdaQuiet
| SaIbgdaSignal (sig_ptr epoch_val sig_op_val pe_val : string)
| SaIbgdaSysAcquire (sig_ptr epoch_val : string).

Inductive mlir_stmt : Type :=
| MsSyncAtom (a : sync_atom)
| MsFor (loop_header : string) (body : list mlir_stmt)
| MsIf (cond_header : string) (then_body else_body : list mlir_stmt)
| MsRawLocal (code : string).

(** ** 2. Tiny Trusted Atomic Serializer (Dispatches Exclusively via [MultiGpuCollectivePrinter]) *)

(** Native 64-bit [.sys] acquire spin-wait PTX for multi-node IBGDA ([P_M4]). *)
Definition ibgda_sys_acquire_u64_asm : string :=
  "{ .reg .pred %kp; .reg .u64 %ksig; KIBGDA_WAIT: ld.acquire.sys.global.u64 %ksig, [$0]; setp.lt.u64 %kp, %ksig, $1; @%kp bra KIBGDA_WAIT; }".

Definition render_sync_atom (a : sync_atom) : string :=
  match a with
  | SaAsyncProxyFence true =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_tma_async_drain_asm ++
      """, ""~{memory}"" : () -> ()"
  | SaAsyncProxyFence false => ""
  | SaAsyncProxyFenceShared =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_tma_smem_proxy_fence_asm ++
      """, ""~{memory}"" : () -> ()"
  | SaGpuSettle SettleCta =>
      "gpu.barrier"
  | SaGpuSettle SettleGrid =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_settle_asm SettleGrid ++
      """, ""l,~{memory}"" %kgrid_p : (!llvm.ptr<1>) -> ()"
  | SaSysRelease sig_ssa ep_ssa
  | SaExitRelease sig_ssa ep_ssa =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_sys_release_asm ++
      """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()"
  | SaSysAcquire sig_ssa ep_ssa
  | SaExitAcquire sig_ssa ep_ssa =>
      "llvm.inline_asm has_side_effects """ ++ mgpu_sys_acquire_asm ++
      """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()"
  | SaIbgdaPutNbi dst_ptr src_ptr nbytes_val pe_val =>
      "llvm.call @kcert_ibgda_putmem_nbi_block(" ++ dst_ptr ++ ", " ++ src_ptr ++ ", " ++
      nbytes_val ++ ", " ++ pe_val ++ ") : (!llvm.ptr, !llvm.ptr, i64, i32) -> ()"
  | SaIbgdaQuiet =>
      "llvm.call @kcert_ibgda_quiet() : () -> ()"
  | SaIbgdaSignal sig_ptr epoch_val sig_op_val pe_val =>
      "llvm.call @kcert_ibgda_signal_op(" ++ sig_ptr ++ ", " ++ epoch_val ++ ", " ++
      sig_op_val ++ ", " ++ pe_val ++ ") : (!llvm.ptr, i64, i32, i32) -> ()"
  | SaIbgdaSysAcquire sig_ptr epoch_val =>
      "llvm.inline_asm has_side_effects """ ++ ibgda_sys_acquire_u64_asm ++
      """, ""l,l,~{memory}"" " ++ sig_ptr ++ ", " ++ epoch_val ++ " : (!llvm.ptr<1>, i64) -> ()"
  end.

Definition render_sync_atom_line (indent : string) (a : sync_atom) : string :=
  let s := render_sync_atom a in
  match s with
  | EmptyString => ""
  | _ => indent ++ s ++ normalized_newline
  end.

Fixpoint render_mlir_stmt_indented (indent : string) (st : mlir_stmt) {struct st} : string :=
  let fix go (ind : string) (xs : list mlir_stmt) {struct xs} : string :=
    match xs with
    | [] => ""
    | s :: rest => render_mlir_stmt_indented ind s ++ go ind rest
    end in
  let ind2 := indent ++ "  " in
  match st with
  | MsSyncAtom a => render_sync_atom_line indent a
  | MsFor hdr body =>
      indent ++ hdr ++ " {" ++ normalized_newline ++
      go ind2 body ++
      indent ++ "}" ++ normalized_newline
  | MsIf hdr tb eb =>
      match eb with
      | [] =>
          indent ++ hdr ++ " {" ++ normalized_newline ++
          go ind2 tb ++
          indent ++ "}" ++ normalized_newline
      | _ =>
          indent ++ hdr ++ " {" ++ normalized_newline ++
          go ind2 tb ++
          indent ++ "} else {" ++ normalized_newline ++
          go ind2 eb ++
          indent ++ "}" ++ normalized_newline
      end
  | MsRawLocal code => code
  end.

Fixpoint render_mlir_stmts_indented (indent : string) (stmts : list mlir_stmt) : string :=
  match stmts with
  | [] => ""
  | s :: rest => render_mlir_stmt_indented indent s ++ render_mlir_stmts_indented indent rest
  end.

Definition render_mlir_stmts (stmts : list mlir_stmt) : string :=
  render_mlir_stmts_indented "      " stmts.

(** ** 3. Non-Tautological Sync Manifest Extraction Over the Emitted AST *)

Inductive sync_manifest_entry : Type :=
| SmAsyncFence
| SmAsyncFenceShared
| SmGpuSettle (scope : settle_scope)
| SmSysRelease
| SmSysAcquire
| SmExitRelease
| SmExitAcquire
| SmeIbgdaPutNbi
| SmeIbgdaQuiet
| SmeIbgdaSignal
| SmeIbgdaSysAcquire
| SmLoop (entries : list sync_manifest_entry)
| SmBranch (then_e else_e : list sync_manifest_entry).

Definition sync_atom_to_manifest (a : sync_atom) : list sync_manifest_entry :=
  match a with
  | SaAsyncProxyFence true => [SmAsyncFence]
  | SaAsyncProxyFence false => []
  | SaAsyncProxyFenceShared => [SmAsyncFenceShared]
  | SaGpuSettle sc => [SmGpuSettle sc]
  | SaSysRelease _ _ => [SmSysRelease]
  | SaSysAcquire _ _ => [SmSysAcquire]
  | SaExitRelease _ _ => [SmExitRelease]
  | SaExitAcquire _ _ => [SmExitAcquire]
  | SaIbgdaPutNbi _ _ _ _ => [SmeIbgdaPutNbi]
  | SaIbgdaQuiet => [SmeIbgdaQuiet]
  | SaIbgdaSignal _ _ _ _ => [SmeIbgdaSignal]
  | SaIbgdaSysAcquire _ _ => [SmeIbgdaSysAcquire]
  end.

Fixpoint extract_sync_manifest_stmt (st : mlir_stmt) {struct st} : list sync_manifest_entry :=
  let fix go (xs : list mlir_stmt) {struct xs} : list sync_manifest_entry :=
    match xs with
    | [] => []
    | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
    end in
  match st with
  | MsSyncAtom a => sync_atom_to_manifest a
  | MsFor _ body =>
      match go body with
      | [] => []
      | es => [SmLoop es]
      end
  | MsIf _ tb eb =>
      let te := go tb in
      let ee := go eb in
      match te, ee with
      | [], [] => []
      | _, _ => [SmBranch te ee]
      end
  | MsRawLocal _ => []
  end.

Fixpoint extract_sync_manifest (stmts : list mlir_stmt) : list sync_manifest_entry :=
  match stmts with
  | [] => []
  | s :: rest => app (extract_sync_manifest_stmt s) (extract_sync_manifest rest)
  end.

Lemma extract_sync_manifest_app : forall s1 s2,
  extract_sync_manifest (app s1 s2) =
  app (extract_sync_manifest s1) (extract_sync_manifest s2).
Proof.
  induction s1 as [|s rest IH]; intros s2; cbn; [reflexivity |].
  rewrite IH, app_assoc. reflexivity.
Qed.

Lemma extract_sync_manifest_concat : forall ss,
  extract_sync_manifest (List.concat ss) =
  List.concat (map extract_sync_manifest ss).
Proof.
  induction ss as [|s rest IH]; cbn; [reflexivity |].
  rewrite extract_sync_manifest_app, IH. reflexivity.
Qed.

Lemma extract_sync_manifest_raw_local : forall code,
  extract_sync_manifest [MsRawLocal code] = [].
Proof. reflexivity. Qed.

Lemma extract_sync_manifest_atom : forall a,
  extract_sync_manifest [MsSyncAtom a] = sync_atom_to_manifest a.
Proof. intro a. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma extract_sync_manifest_stmt_go_eq : forall xs,
  (fix go (l : list mlir_stmt) : list sync_manifest_entry :=
     match l with
     | [] => []
     | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
     end) xs = extract_sync_manifest xs.
Proof.
  induction xs as [|s rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma extract_sync_manifest_for : forall hdr body,
  extract_sync_manifest [MsFor hdr body] =
  match extract_sync_manifest body with
  | [] => []
  | es => [SmLoop es]
  end.
Proof.
  intros hdr body. cbn [extract_sync_manifest extract_sync_manifest_stmt].
  rewrite extract_sync_manifest_stmt_go_eq, app_nil_r. reflexivity.
Qed.

Lemma extract_sync_manifest_if : forall hdr tb eb,
  extract_sync_manifest [MsIf hdr tb eb] =
  match extract_sync_manifest tb, extract_sync_manifest eb with
  | [], [] => []
  | te, ee => [SmBranch te ee]
  end.
Proof.
  intros hdr tb eb. cbn [extract_sync_manifest extract_sync_manifest_stmt].
  rewrite app_nil_r.
  replace ((fix go (xs : list mlir_stmt) : list sync_manifest_entry :=
             match xs with
             | [] => []
             | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
             end) tb) with (extract_sync_manifest tb)
    by (symmetry; apply extract_sync_manifest_stmt_go_eq).
  replace ((fix go (xs : list mlir_stmt) : list sync_manifest_entry :=
             match xs with
             | [] => []
             | s :: rest => app (extract_sync_manifest_stmt s) (go rest)
             end) eb) with (extract_sync_manifest eb)
    by (symmetry; apply extract_sync_manifest_stmt_go_eq).
  destruct (extract_sync_manifest tb); destruct (extract_sync_manifest eb); reflexivity.
Qed.

(** ** 3b. Recursive Decidable Manifest Queries & AST Composition Lemmas

    Checking through [SmLoop] and [SmBranch], these queries let every emitter
    prove universally (for all gate-accepted parameters) that
    [extract_sync_manifest (body_stmts ...)] contains at least one instance of
    each protocol-required synchronization-atom class (GPU settle scope, system
    release/acquire, exit release/acquire, and async fence where applicable), so
    omitting an entire required sync class is a Rocq proof error. Per-site
    multiplicity and ordering across all branches are enforced separately by the
    single-AST manifest extraction and PTX/SASS translation validator. *)

Definition settle_scope_eqb (s1 s2 : settle_scope) : bool :=
  match s1, s2 with
  | SettleCta, SettleCta => true
  | SettleGrid, SettleGrid => true
  | _, _ => false
  end.

Fixpoint sync_manifest_entry_eqb (e1 e2 : sync_manifest_entry) {struct e1} : bool :=
  let fix list_eqb (l1 l2 : list sync_manifest_entry) {struct l1} : bool :=
    match l1, l2 with
    | [], [] => true
    | x1 :: r1, x2 :: r2 => andb (sync_manifest_entry_eqb x1 x2) (list_eqb r1 r2)
    | _, _ => false
    end in
  match e1, e2 with
  | SmAsyncFence, SmAsyncFence => true
  | SmAsyncFenceShared, SmAsyncFenceShared => true
  | SmGpuSettle sc1, SmGpuSettle sc2 => settle_scope_eqb sc1 sc2
  | SmSysRelease, SmSysRelease => true
  | SmSysAcquire, SmSysAcquire => true
  | SmExitRelease, SmExitRelease => true
  | SmExitAcquire, SmExitAcquire => true
  | SmeIbgdaPutNbi, SmeIbgdaPutNbi => true
  | SmeIbgdaQuiet, SmeIbgdaQuiet => true
  | SmeIbgdaSignal, SmeIbgdaSignal => true
  | SmeIbgdaSysAcquire, SmeIbgdaSysAcquire => true
  | SmLoop l1, SmLoop l2 => list_eqb l1 l2
  | SmBranch t1 f1, SmBranch t2 f2 => andb (list_eqb t1 t2) (list_eqb f1 f2)
  | _, _ => false
  end.

Fixpoint manifest_entry_has (p : sync_manifest_entry -> bool)
    (e : sync_manifest_entry) {struct e} : bool :=
  let fix go (xs : list sync_manifest_entry) {struct xs} : bool :=
    match xs with
    | [] => false
    | x :: rest => orb (manifest_entry_has p x) (go rest)
    end in
  match e with
  | SmLoop es => orb (p e) (go es)
  | SmBranch te ee => orb (p e) (orb (go te) (go ee))
  | _ => p e
  end.

Fixpoint manifest_has (p : sync_manifest_entry -> bool)
    (ms : list sync_manifest_entry) : bool :=
  match ms with
  | [] => false
  | e :: rest => orb (manifest_entry_has p e) (manifest_has p rest)
  end.

Definition manifest_has_entry (target : sync_manifest_entry)
    (ms : list sync_manifest_entry) : bool :=
  manifest_has (sync_manifest_entry_eqb target) ms.

Definition manifest_has_async_fence (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmAsyncFence ms.

Definition manifest_has_async_fence_shared (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmAsyncFenceShared ms.

Definition manifest_has_gpu_settle_scope (sc : settle_scope)
    (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry (SmGpuSettle sc) ms.

Definition manifest_has_gpu_settle (ms : list sync_manifest_entry) : bool :=
  manifest_has (fun e => match e with SmGpuSettle _ => true | _ => false end) ms.

Definition manifest_has_sys_release (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmSysRelease ms.

Definition manifest_has_sys_acquire (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmSysAcquire ms.

Definition manifest_has_exit_release (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmExitRelease ms.

Definition manifest_has_exit_acquire (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmExitAcquire ms.

Definition manifest_has_ibgda_put (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmeIbgdaPutNbi ms.

Definition manifest_has_ibgda_quiet (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmeIbgdaQuiet ms.

Definition manifest_has_ibgda_signal (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmeIbgdaSignal ms.

Definition manifest_has_ibgda_acquire (ms : list sync_manifest_entry) : bool :=
  manifest_has_entry SmeIbgdaSysAcquire ms.

Lemma settle_scope_eqb_refl : forall sc, settle_scope_eqb sc sc = true.
Proof. destruct sc; reflexivity. Qed.

Lemma manifest_entry_has_go_eq : forall p xs,
  (fix go (l : list sync_manifest_entry) : bool :=
     match l with
     | [] => false
     | x :: rest => orb (manifest_entry_has p x) (go rest)
     end) xs = manifest_has p xs.
Proof.
  intros p xs. induction xs as [|x rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma manifest_has_app : forall p m1 m2,
  manifest_has p (app m1 m2) = orb (manifest_has p m1) (manifest_has p m2).
Proof.
  intros p m1 m2. induction m1 as [|e rest IH]; cbn; [reflexivity |].
  rewrite IH, orb_assoc. reflexivity.
Qed.

Lemma manifest_has_app_l : forall p m1 m2,
  manifest_has p m1 = true ->
  manifest_has p (app m1 m2) = true.
Proof.
  intros p m1 m2 H. rewrite manifest_has_app, H. reflexivity.
Qed.

Lemma manifest_has_app_r : forall p m1 m2,
  manifest_has p m2 = true ->
  manifest_has p (app m1 m2) = true.
Proof.
  intros p m1 m2 H. rewrite manifest_has_app, H, orb_true_r. reflexivity.
Qed.

Lemma manifest_has_mono : forall p q ms,
  (forall e, p e = true -> q e = true) ->
  manifest_has p ms = true ->
  manifest_has q ms = true.
Proof.
  intros p q ms Himp.
  assert (Hentry : forall e, manifest_entry_has p e = true -> manifest_entry_has q e = true).
  { fix IH 1. intros e He.
    destruct e; cbn in *; try (apply Himp; exact He).
    - rewrite manifest_entry_has_go_eq in *.
      apply orb_true_iff in He. apply orb_true_iff.
      destruct He as [Hp | Hes]; [left; apply Himp; exact Hp | right].
      clear -IH Hes. induction entries as [|x rest IHr]; cbn in *; [discriminate |].
      apply orb_true_iff in Hes. apply orb_true_iff.
      destruct Hes as [Hx | Hrest]; [left; apply IH; exact Hx | right; apply IHr; exact Hrest].
    - rewrite !manifest_entry_has_go_eq in *.
      apply orb_true_iff in He. apply orb_true_iff.
      destruct He as [Hp | Hte]; [left; apply Himp; exact Hp | right].
      apply orb_true_iff in Hte. apply orb_true_iff.
      destruct Hte as [Ht | Hee].
      + left. clear -IH Ht. induction then_e as [|x rest IHr]; cbn in *; [discriminate |].
        apply orb_true_iff in Ht. apply orb_true_iff.
        destruct Ht as [Hx | Hrest]; [left; apply IH; exact Hx | right; apply IHr; exact Hrest].
      + right. clear -IH Hee. induction else_e as [|x rest IHr]; cbn in *; [discriminate |].
        apply orb_true_iff in Hee. apply orb_true_iff.
        destruct Hee as [Hx | Hrest]; [left; apply IH; exact Hx | right; apply IHr; exact Hrest]. }
  induction ms as [|e rest IH]; cbn; [discriminate |].
  intro H. apply orb_true_iff in H. apply orb_true_iff.
  destruct H as [He | Hr]; [left; apply Hentry; exact He | right; apply IH; exact Hr].
Qed.

Lemma manifest_has_gpu_settle_of_scope : forall sc ms,
  manifest_has_gpu_settle_scope sc ms = true ->
  manifest_has_gpu_settle ms = true.
Proof.
  intros sc ms H. eapply manifest_has_mono; [| exact H].
  intros e He. destruct e; cbn in He; try discriminate. reflexivity.
Qed.

Lemma manifest_has_extract_app : forall p s1 s2,
  manifest_has p (extract_sync_manifest (app s1 s2)) =
  orb (manifest_has p (extract_sync_manifest s1))
      (manifest_has p (extract_sync_manifest s2)).
Proof.
  intros p s1 s2. rewrite extract_sync_manifest_app, manifest_has_app. reflexivity.
Qed.

Lemma manifest_has_extract_app_l : forall p s1 s2,
  manifest_has p (extract_sync_manifest s1) = true ->
  manifest_has p (extract_sync_manifest (app s1 s2)) = true.
Proof.
  intros p s1 s2 H. rewrite manifest_has_extract_app, H. reflexivity.
Qed.

Lemma manifest_has_extract_app_r : forall p s1 s2,
  manifest_has p (extract_sync_manifest s2) = true ->
  manifest_has p (extract_sync_manifest (app s1 s2)) = true.
Proof.
  intros p s1 s2 H. rewrite manifest_has_extract_app, H, orb_true_r. reflexivity.
Qed.

Lemma manifest_has_extract_cons_head : forall p s rest,
  manifest_has p (extract_sync_manifest [s]) = true ->
  manifest_has p (extract_sync_manifest (s :: rest)) = true.
Proof.
  intros p s rest H.
  change (s :: rest) with (app [s] rest).
  apply manifest_has_extract_app_l. exact H.
Qed.

Lemma manifest_has_extract_cons_tail : forall p s rest,
  manifest_has p (extract_sync_manifest rest) = true ->
  manifest_has p (extract_sync_manifest (s :: rest)) = true.
Proof.
  intros p s rest H.
  change (s :: rest) with (app [s] rest).
  apply manifest_has_extract_app_r. exact H.
Qed.

Lemma manifest_has_extract_atom : forall p a,
  manifest_has p (sync_atom_to_manifest a) = true ->
  manifest_has p (extract_sync_manifest [MsSyncAtom a]) = true.
Proof.
  intros p a H. rewrite extract_sync_manifest_atom. exact H.
Qed.

Lemma manifest_has_extract_for : forall p hdr body,
  manifest_has p (extract_sync_manifest body) = true ->
  manifest_has p (extract_sync_manifest [MsFor hdr body]) = true.
Proof.
  intros p hdr body H.
  rewrite extract_sync_manifest_for.
  destruct (extract_sync_manifest body) as [|e es] eqn:Eb; [discriminate |].
  cbn [manifest_has manifest_entry_has].
  rewrite manifest_entry_has_go_eq.
  cbn [manifest_has] in H.
  rewrite H, !orb_true_r. reflexivity.
Qed.

Lemma manifest_has_extract_if_then : forall p hdr tb eb,
  manifest_has p (extract_sync_manifest tb) = true ->
  manifest_has p (extract_sync_manifest [MsIf hdr tb eb]) = true.
Proof.
  intros p hdr tb eb H.
  rewrite extract_sync_manifest_if.
  destruct (extract_sync_manifest tb) as [|e es] eqn:Et; [discriminate |].
  cbn [manifest_has manifest_entry_has].
  rewrite !manifest_entry_has_go_eq.
  cbn [manifest_has] in H.
  rewrite H. rewrite orb_true_l, orb_true_r. reflexivity.
Qed.

Lemma manifest_has_extract_if_else : forall p hdr tb eb,
  manifest_has p (extract_sync_manifest eb) = true ->
  manifest_has p (extract_sync_manifest [MsIf hdr tb eb]) = true.
Proof.
  intros p hdr tb eb H.
  rewrite extract_sync_manifest_if.
  destruct (extract_sync_manifest tb) as [|et tes] eqn:Et;
  destruct (extract_sync_manifest eb) as [|ee ees] eqn:Ee; try discriminate;
  cbn [manifest_has manifest_entry_has];
  rewrite !manifest_entry_has_go_eq;
  cbn [manifest_has] in H;
  rewrite H, !orb_true_r; reflexivity.
Qed.

Lemma manifest_has_extract_concat_in : forall (A : Type) p (f : A -> list mlir_stmt) (xs : list A) x,
  In x xs ->
  manifest_has p (extract_sync_manifest (f x)) = true ->
  manifest_has p (extract_sync_manifest (List.concat (map f xs))) = true.
Proof.
  intros A p f xs x Hin Hx.
  induction xs as [|y rest IH]; [contradiction |].
  cbn [map List.concat].
  destruct Hin as [<- | Hin'].
  - apply manifest_has_extract_app_l. exact Hx.
  - apply manifest_has_extract_app_r. apply IH. exact Hin'.
Qed.

Lemma manifest_has_extract_map_in : forall (A : Type) p (f : A -> mlir_stmt) (xs : list A) x,
  In x xs ->
  manifest_has p (extract_sync_manifest [f x]) = true ->
  manifest_has p (extract_sync_manifest (map f xs)) = true.
Proof.
  intros A p f xs x Hin Hx.
  induction xs as [|y rest IH]; [contradiction |].
  cbn [map].
  destruct Hin as [<- | Hin'].
  - apply manifest_has_extract_cons_head. exact Hx.
  - apply manifest_has_extract_cons_tail. apply IH. exact Hin'.
Qed.

(** Negative self-checks: dropping a required atom flips [manifest_has_*] to [false]. *)
Theorem manifest_has_sys_release_false_when_missing :
  manifest_has_sys_release
    (extract_sync_manifest [MsSyncAtom (SaGpuSettle SettleCta);
                            MsSyncAtom (SaSysAcquire "%s" "%e")]) = false.
Proof. reflexivity. Qed.

Theorem manifest_has_async_fence_false_when_missing :
  manifest_has_async_fence
    (extract_sync_manifest [MsSyncAtom (SaGpuSettle SettleCta);
                            MsSyncAtom (SaSysRelease "%s" "%e")]) = false.
Proof. reflexivity. Qed.

(** ** 4. Clean JSON Serialization of [list sync_manifest_entry] *)

Definition qstr (s : string) : string := """" ++ s ++ """".

Fixpoint sync_manifest_entry_to_json (e : sync_manifest_entry) {struct e} : string :=
  let fix go_list (xs : list sync_manifest_entry) {struct xs} : list string :=
    match xs with
    | [] => []
    | x :: rest => sync_manifest_entry_to_json x :: go_list rest
    end in
  let arr (xs : list sync_manifest_entry) : string :=
    "[" ++ normalized_join "," (go_list xs) ++ "]" in
  match e with
  | SmAsyncFence =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "async_fence" ++ "}"
  | SmAsyncFenceShared =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "async_fence_shared" ++ "}"
  | SmGpuSettle SettleCta =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "gpu_settle_cta" ++ "}"
  | SmGpuSettle SettleGrid =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "gpu_settle_grid" ++ "}"
  | SmSysRelease =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "sys_release" ++ "}"
  | SmSysAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "sys_acquire" ++ "}"
  | SmExitRelease =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "exit_release" ++ "}"
  | SmExitAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "exit_acquire" ++ "}"
  | SmeIbgdaPutNbi =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_put_nbi" ++ "}"
  | SmeIbgdaQuiet =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_quiet" ++ "}"
  | SmeIbgdaSignal =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_signal" ++ "}"
  | SmeIbgdaSysAcquire =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "ibgda_sys_acquire" ++ "}"
  | SmLoop entries =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "loop" ++ "," ++ qstr "entries" ++ ":" ++ arr entries ++ "}"
  | SmBranch te ee =>
      "{" ++ qstr "kind" ++ ":" ++ qstr "branch" ++ "," ++
             qstr "then" ++ ":" ++ arr te ++ "," ++
             qstr "else" ++ ":" ++ arr ee ++ "}"
  end.

Definition sync_manifest_to_json (entries : list sync_manifest_entry) : string :=
  "[" ++ normalized_join "," (map sync_manifest_entry_to_json entries) ++ "]".

(** ** 5. Atomic Serializer Correspondence Theorems (Closed Under Global Context) *)

Theorem render_sync_atom_sys_release_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaSysRelease sig_ssa ep_ssa) =
    p1 ++ "st.release.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects """,
         (" [$0], $1;" ++ """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_exit_release_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaExitRelease sig_ssa ep_ssa) =
    p1 ++ "st.release.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects """,
         (" [$0], $1;" ++ """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_sys_acquire_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaSysAcquire sig_ssa ep_ssa) =
    p1 ++ "ld.acquire.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ",
         (" %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_WAIT; }" ++
          """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_exit_acquire_uses_sys : forall sig_ssa ep_ssa,
  exists p1 p2 : string,
    render_sync_atom (SaExitAcquire sig_ssa ep_ssa) =
    p1 ++ "ld.acquire.sys.global.u32" ++ p2.
Proof.
  intros sig_ssa ep_ssa.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u32 %ksig; KMGPU_WAIT: ",
         (" %ksig, [$0]; setp.lt.u32 %kp, %ksig, $1; @%kp bra KMGPU_WAIT; }" ++
          """, ""l,r,~{memory}"" " ++ sig_ssa ++ ", " ++ ep_ssa ++ " : (!llvm.ptr<1>, i32) -> ()").
  reflexivity.
Qed.

Theorem render_sync_atom_tma_fence_uses_global :
  exists p1 p2 : string,
    render_sync_atom (SaAsyncProxyFence true) =
    p1 ++ "fence.proxy.async.global;" ++ p2.
Proof.
  exists "llvm.inline_asm has_side_effects ""cp.async.bulk.commit_group; cp.async.bulk.wait_group 0; ",
         """, ""~{memory}"" : () -> ()".
  reflexivity.
Qed.

Theorem render_sync_atom_smem_fence_uses_shared_cta :
  exists p1 p2 : string,
    render_sync_atom SaAsyncProxyFenceShared =
    p1 ++ "fence.proxy.async.shared::cta;" ++ p2.
Proof.
  exists "llvm.inline_asm has_side_effects """,
         """, ""~{memory}"" : () -> ()".
  reflexivity.
Qed.

Theorem render_sync_atom_settle_cta_uses_bar0 :
  render_sync_atom (SaGpuSettle SettleCta) = "gpu.barrier".
Proof.
  reflexivity.
Qed.

Theorem render_sync_atom_ibgda_quiet_calls_quiet :
  render_sync_atom SaIbgdaQuiet = "llvm.call @kcert_ibgda_quiet() : () -> ()".
Proof. reflexivity. Qed.

Theorem render_sync_atom_ibgda_acquire_uses_sys_u64 : forall sig_ptr epoch_val,
  exists p1 p2 : string,
    render_sync_atom (SaIbgdaSysAcquire sig_ptr epoch_val) =
    p1 ++ "ld.acquire.sys.global.u64" ++ p2.
Proof.
  intros sig_ptr epoch_val.
  exists "llvm.inline_asm has_side_effects ""{ .reg .pred %kp; .reg .u64 %ksig; KIBGDA_WAIT: ",
         (" %ksig, [$0]; setp.lt.u64 %kp, %ksig, $1; @%kp bra KIBGDA_WAIT; }" ++
          """, ""l,l,~{memory}"" " ++ sig_ptr ++ ", " ++ epoch_val ++ " : (!llvm.ptr<1>, i64) -> ()").
  reflexivity.
Qed.

(** ** 6. Raw-Local Sync-Hygiene Checker & Zero-Axiom Soundness Theorems

    Verifies that NO [MsRawLocal] fragment and NO [MsFor]/[MsIf] header anywhere
    in an emitted [list mlir_stmt] AST contains any synchronization, barrier,
    fence, [.sys]/[.gpu]/[.cta] memory-order op, TMA bulk op, or IBGDA/NVSHMEM
    primitive, AND that every [MsRawLocal] fragment is empty or ends with a
    non-token separator character (preventing cross-node boundary splicing) —
    ensuring cross-CTA/GPU synchronization flows exclusively through [MsSyncAtom]. *)

Definition forbidden_raw_sync_tokens : list string :=
  [ "gpu.barrier"
  ; "nvvm.barrier"
  ; "nvvm.mbarrier"
  ; "bar.sync"
  ; "bar.cta.sync"
  ; "bar.warp.sync"
  ; "barrier.sync"
  ; "bar.arrive"
  ; "barrier.arrive"
  ; "barrier.cluster"
  ; "mbarrier."
  ; "st.release.sys"
  ; "st.relaxed.sys"
  ; "st.release.gpu"
  ; "st.release.cta"
  ; "st.relaxed.gpu"
  ; "ld.acquire.sys"
  ; "ld.acquire.gpu"
  ; "ld.acquire.cta"
  ; "ld.relaxed.sys"
  ; "ld.volatile"
  ; "llvm.fence"
  ; "red.release.sys"
  ; "red.release.gpu"
  ; "atom.add.release.gpu"
  ; "atom.add.release.sys"
  ; "atom.sys"
  ; "atom.gpu"
  ; "fence.proxy.async"
  ; "fence.acq_rel"
  ; "fence.sc"
  ; "fence.acq_rel.sys"
  ; "fence.sc.sys"
  ; "fence.acq_rel.gpu"
  ; "fence.acq_rel.cta"
  ; "fence.sc.gpu"
  ; "fence.sc.cta"
  ; "fence.mbarrier_init"
  ; "membar.sys"
  ; "membar.gl"
  ; "membar.cta"
  ; "cp.async.bulk"
  ; "kcert_ibgda_putmem"
  ; "kcert_ibgda_quiet"
  ; "kcert_ibgda_signal"
  ; "nvshmemx_putmem"
  ; "nvshmem_putmem"
  ; "nvshmem_quiet"
  ; "nvshmemx_quiet"
  ; "nvshmemx_signal"
  ].

Fixpoint str_prefixb (needle hay : string) : bool :=
  match needle, hay with
  | EmptyString, _ => true
  | String _ _, EmptyString => false
  | String c1 r1, String c2 r2 =>
      andb (Ascii.eqb c1 c2) (str_prefixb r1 r2)
  end.

Fixpoint str_containsb (needle hay : string) : bool :=
  if str_prefixb needle hay then true
  else match hay with
       | EmptyString => false
       | String _ rest => str_containsb needle rest
       end.

Lemma ascii_eqb_refl : forall c : ascii, Ascii.eqb c c = true.
Proof. intros [[] [] [] [] [] [] [] []]; reflexivity. Qed.

Lemma ascii_eqb_true_eq : forall c1 c2 : ascii, Ascii.eqb c1 c2 = true -> c1 = c2.
Proof.
  intros c1 c2 H. apply Ascii.eqb_eq in H. exact H.
Qed.

Lemma str_prefixb_app : forall needle rest,
  str_prefixb needle (needle ++ rest) = true.
Proof.
  induction needle as [|c r IH]; intro rest; cbn; [reflexivity |].
  rewrite ascii_eqb_refl, IH. reflexivity.
Qed.

Lemma str_prefixb_true_exists : forall needle hay,
  str_prefixb needle hay = true ->
  exists rest, hay = needle ++ rest.
Proof.
  induction needle as [|c1 r1 IH]; intros [|c2 r2] H; cbn in H.
  - exists "". reflexivity.
  - exists (String c2 r2). reflexivity.
  - discriminate.
  - apply andb_true_iff in H. destruct H as [Hc Hr].
    apply ascii_eqb_true_eq in Hc. subst c2.
    destruct (IH r2 Hr) as [rest Hrest]. subst r2.
    exists rest. reflexivity.
Qed.

Lemma str_containsb_prefix : forall needle hay,
  str_prefixb needle hay = true ->
  str_containsb needle hay = true.
Proof.
  intros needle [|c r] H; cbn; rewrite H; reflexivity.
Qed.

Lemma str_containsb_app : forall p1 needle p2,
  str_containsb needle (p1 ++ needle ++ p2) = true.
Proof.
  induction p1 as [|c rest IH]; intros needle p2.
  - cbn [String.append]. apply str_containsb_prefix. apply str_prefixb_app.
  - cbn [String.append str_containsb].
    destruct (str_prefixb needle (String c (rest ++ needle ++ p2)));
      [reflexivity | apply IH].
Qed.

Lemma str_containsb_true_exists : forall needle hay,
  str_containsb needle hay = true ->
  exists p1 p2, hay = p1 ++ needle ++ p2.
Proof.
  intros needle hay. induction hay as [|c rest IH]; intro H; cbn in H.
  - destruct (str_prefixb needle "") eqn:Hp.
    + apply str_prefixb_true_exists in Hp. destruct Hp as [r Hr].
      exists "", r. exact Hr.
    + discriminate.
  - destruct (str_prefixb needle (String c rest)) eqn:Hp.
    + apply str_prefixb_true_exists in Hp. destruct Hp as [r Hr].
      exists "", r. exact Hr.
    + destruct (IH H) as [p1 [p2 Hp12]].
      exists (String c p1), p2. cbn. rewrite Hp12. reflexivity.
Qed.

Theorem str_containsb_false_no_substr : forall needle hay,
  str_containsb needle hay = false ->
  ~ (exists p1 p2 : string, hay = p1 ++ needle ++ p2).
Proof.
  intros needle hay Hfalse [p1 [p2 Heq]]. subst hay.
  rewrite str_containsb_app in Hfalse. discriminate.
Qed.

(** Every character appearing in [forbidden_raw_sync_tokens] lies in
    [[a-z] | '.' | '_']. Any character outside this class (newlines, spaces,
    digits, punctuation, MLIR sigils) acts as an impenetrable token barrier. *)
Definition is_sync_token_char (c : ascii) : bool :=
  let n := Ascii.nat_of_ascii c in
  ((97 <=? n) && (n <=? 122) || (n =? 46) || (n =? 95))%nat.

Fixpoint str_all_token_chars (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c r => andb (is_sync_token_char c) (str_all_token_chars r)
  end.

Definition str_all_token_chars_nonempty (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c r => andb (is_sync_token_char c) (str_all_token_chars r)
  end.

Fixpoint str_no_token_chars (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c r => andb (negb (is_sync_token_char c)) (str_no_token_chars r)
  end.

Definition str_no_token_chars_nonempty (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c r => andb (negb (is_sync_token_char c)) (str_no_token_chars r)
  end.

Fixpoint ends_with_sep_or_empty (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c EmptyString => negb (is_sync_token_char c)
  | String _ r => ends_with_sep_or_empty r
  end.

Lemma string_append_assoc : forall s1 s2 s3 : string,
  (s1 ++ s2) ++ s3 = s1 ++ (s2 ++ s3).
Proof.
  induction s1 as [|c r IH]; intros s2 s3; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma str_split_eq_prefix : forall a b x y : string,
  a ++ b = x ++ y ->
  (exists a', a = x ++ a' /\ a' ++ b = y) \/
  (exists x', x = a ++ x' /\ b = x' ++ y).
Proof.
  induction a as [|ca ra IH]; intros b x y H.
  - right. exists x. split; [reflexivity | exact H].
  - destruct x as [|cx rx].
    + left. exists (String ca ra). split; [reflexivity | exact H].
    + cbn in H. inversion H as [[Hc Hrest]]. subst cx.
      destruct (IH b rx y Hrest) as [[a' [Ha1 Ha2]] | [x' [Hx1 Hx2]]].
      * left. exists a'. split; [cbn; rewrite Ha1; reflexivity | exact Ha2].
      * right. exists x'. split; [cbn; rewrite Hx1; reflexivity | exact Hx2].
Qed.

Lemma str_tok_fits_before_sep : forall tok a' c sep' b p2,
  str_all_token_chars tok = true ->
  is_sync_token_char c = false ->
  a' ++ String c sep' ++ b = tok ++ p2 ->
  exists r, a' = tok ++ r.
Proof.
  induction tok as [|t tr IH]; intros a' c sep' b p2 Htok Hc Heq.
  - exists a'. reflexivity.
  - cbn in Htok. apply andb_true_iff in Htok. destruct Htok as [Ht Htr].
    destruct a' as [|a0 ar].
    + cbn in Heq. inversion Heq. subst c. rewrite Ht in Hc. discriminate.
    + cbn in Heq. inversion Heq as [[H0 Hrest]]. subst a0.
      destruct (IH ar c sep' b p2 Htr Hc Hrest) as [r Hr].
      exists r. cbn. rewrite Hr. reflexivity.
Qed.

Lemma str_sep_fits_before_tok : forall sep p1' t tr b p2,
  str_no_token_chars sep = true ->
  is_sync_token_char t = true ->
  sep ++ b = p1' ++ String t tr ++ p2 ->
  exists r, p1' = sep ++ r.
Proof.
  induction sep as [|c sr IH]; intros p1' t tr b p2 Hsep Ht Heq.
  - exists p1'. reflexivity.
  - cbn in Hsep. apply andb_true_iff in Hsep. destruct Hsep as [Hc Hsr].
    apply negb_true_iff in Hc.
    destruct p1' as [|p0 pr].
    + cbn in Heq. inversion Heq. subst t. rewrite Hc in Ht. discriminate.
    + cbn in Heq. inversion Heq as [[H0 Hrest]]. subst p0.
      destruct (IH pr t tr b p2 Hsr Ht Hrest) as [r Hr].
      exists r. cbn. rewrite Hr. reflexivity.
Qed.

Lemma str_containsb_sep_split : forall tok a sep b,
  str_all_token_chars_nonempty tok = true ->
  str_no_token_chars_nonempty sep = true ->
  str_containsb tok a = false ->
  str_containsb tok b = false ->
  str_containsb tok (a ++ sep ++ b) = false.
Proof.
  intros tok a sep b Htok Hsep Ha Hb.
  destruct (str_containsb tok (a ++ sep ++ b)) eqn:Hhit; [|reflexivity].
  exfalso.
  apply str_containsb_true_exists in Hhit.
  destruct Hhit as [p1 [p2 Heq]].
  destruct tok as [|t tr]; [discriminate |].
  destruct sep as [|c sr]; [discriminate |].
  cbn in Htok, Hsep.
  apply andb_true_iff in Htok. destruct Htok as [Ht Htr].
  apply andb_true_iff in Hsep. destruct Hsep as [Hc Hsr].
  apply negb_true_iff in Hc.
  destruct (str_split_eq_prefix a (String c sr ++ b) p1 (String t tr ++ p2) Heq)
    as [[a' [Ha' Hrem]] | [p1' [Hp1' Hrem]]].
  - assert (Hall : str_all_token_chars (String t tr) = true).
    { cbn. rewrite Ht, Htr. reflexivity. }
    destruct (str_tok_fits_before_sep (String t tr) a' c sr b p2 Hall Hc Hrem) as [r Hr].
    subst a'.
    pose proof (str_containsb_app p1 (String t tr) r) as Hcontra.
    rewrite <- Ha' in Hcontra. rewrite Ha in Hcontra. discriminate.
  - assert (Hno : str_no_token_chars (String c sr) = true).
    { cbn. rewrite Hc, Hsr. reflexivity. }
    destruct (str_sep_fits_before_tok (String c sr) p1' t tr b p2 Hno Ht Hrem) as [r Hr].
    subst p1'.
    rewrite string_append_assoc in Hrem.
    assert (Hb_eq : b = r ++ String t tr ++ p2).
    { clear -Hrem. revert b r Hrem.
      induction (String c sr) as [|x xs IHx]; intros b r H; cbn in H; [exact H |].
      inversion H. apply IHx. exact H1. }
    pose proof (str_containsb_app r (String t tr) p2) as Hcontra.
    rewrite <- Hb_eq in Hcontra. rewrite Hb in Hcontra. discriminate.
Qed.

Lemma forbidden_raw_sync_tokens_all_token_chars :
  forallb str_all_token_chars_nonempty forbidden_raw_sync_tokens = true.
Proof. reflexivity. Qed.

Definition raw_local_code_sync_freeb (code : string) : bool :=
  forallb (fun tok => negb (str_containsb tok code)) forbidden_raw_sync_tokens.

Theorem raw_local_code_sync_freeb_no_token : forall code tok,
  raw_local_code_sync_freeb code = true ->
  In tok forbidden_raw_sync_tokens ->
  ~ (exists p1 p2 : string, code = p1 ++ tok ++ p2).
Proof.
  intros code tok Hfree Hin.
  unfold raw_local_code_sync_freeb in Hfree.
  rewrite forallb_forall in Hfree.
  specialize (Hfree tok Hin).
  apply negb_true_iff in Hfree.
  apply str_containsb_false_no_substr. exact Hfree.
Qed.

Lemma raw_local_code_sync_freeb_sep_split : forall a sep b,
  str_no_token_chars_nonempty sep = true ->
  raw_local_code_sync_freeb a = true ->
  raw_local_code_sync_freeb b = true ->
  raw_local_code_sync_freeb (a ++ sep ++ b) = true.
Proof.
  intros a sep b Hsep Ha Hb.
  unfold raw_local_code_sync_freeb in *.
  rewrite forallb_forall in *.
  intros tok Hin.
  specialize (Ha tok Hin). specialize (Hb tok Hin).
  apply negb_true_iff in Ha. apply negb_true_iff in Hb.
  apply negb_true_iff.
  pose proof forbidden_raw_sync_tokens_all_token_chars as Hall.
  rewrite forallb_forall in Hall.
  apply str_containsb_sep_split; [apply Hall; exact Hin | exact Hsep | exact Ha | exact Hb].
Qed.

Lemma str_containsb_tail : forall tok c r,
  str_containsb tok (String c r) = false ->
  str_containsb tok r = false.
Proof.
  intros tok c r H. cbn in H.
  destruct (str_prefixb tok (String c r)); [discriminate | exact H].
Qed.

Lemma raw_local_code_sync_freeb_tail : forall c r,
  raw_local_code_sync_freeb (String c r) = true ->
  raw_local_code_sync_freeb r = true.
Proof.
  intros c r H. unfold raw_local_code_sync_freeb in *.
  rewrite forallb_forall in *. intros tok Hin.
  specialize (H tok Hin). apply negb_true_iff in H. apply negb_true_iff.
  eapply str_containsb_tail. exact H.
Qed.

Lemma ends_with_sep_or_empty_decomp : forall s,
  ends_with_sep_or_empty s = true ->
  s = "" \/ exists a c, is_sync_token_char c = false /\ s = a ++ String c EmptyString.
Proof.
  induction s as [|c1 r IH]; intro H.
  - left. reflexivity.
  - destruct r as [|c2 r2].
    + right. cbn in H. apply negb_true_iff in H.
      exists "", c1. split; [exact H | reflexivity].
    + cbn in H. destruct (IH H) as [Hempty | [a [c [Hc Ha]]]].
      * discriminate.
      * right. exists (String c1 a), c. split; [exact Hc | cbn; rewrite Ha; reflexivity].
Qed.

Lemma raw_local_code_sync_freeb_init : forall a b,
  raw_local_code_sync_freeb (a ++ b) = true ->
  raw_local_code_sync_freeb a = true.
Proof.
  intros a b H. unfold raw_local_code_sync_freeb in *.
  rewrite forallb_forall in *. intros tok Hin.
  specialize (H tok Hin). apply negb_true_iff in H. apply negb_true_iff.
  destruct (str_containsb tok a) eqn:Ha; [|reflexivity].
  exfalso. apply str_containsb_true_exists in Ha.
  destruct Ha as [p1 [p2 Heq]]. subst a.
  rewrite string_append_assoc in H. rewrite string_append_assoc in H.
  rewrite str_containsb_app in H. discriminate.
Qed.

(** Cross-node boundary-splicing soundness: whenever [s1] ends with a non-token
    separator (or is empty), concatenating [s1] with any sync-free [s2] cannot
    create a forbidden token spanning the boundary. *)
Theorem raw_local_code_sync_freeb_no_boundary_splice : forall s1 s2,
  ends_with_sep_or_empty s1 = true ->
  raw_local_code_sync_freeb s1 = true ->
  raw_local_code_sync_freeb s2 = true ->
  raw_local_code_sync_freeb (s1 ++ s2) = true.
Proof.
  intros s1 s2 Hsep Hs1 Hs2.
  destruct (ends_with_sep_or_empty_decomp s1 Hsep) as [Hempty | [a [c [Hc Ha]]]].
  - subst s1. exact Hs2.
  - subst s1. rewrite string_append_assoc.
    apply raw_local_code_sync_freeb_sep_split.
    + cbn. rewrite Hc. reflexivity.
    + eapply raw_local_code_sync_freeb_init. exact Hs1.
    + exact Hs2.
Qed.

(** Single-pass O(n) first-character-dispatched checker equivalent to
    [raw_local_code_sync_freeb], for fast [vm_compute] verification over full
    emitted kernel ASTs. *)
Definition forbidden_tokens_for_char (c : ascii) : list string :=
  match c with
  | "g"%char => ["gpu.barrier"]
  | "n"%char =>
      ["nvvm.barrier"; "nvvm.mbarrier"; "nvshmemx_putmem"; "nvshmem_putmem";
       "nvshmem_quiet"; "nvshmemx_quiet"; "nvshmemx_signal"]
  | "b"%char =>
      ["bar.sync"; "bar.cta.sync"; "bar.warp.sync";
       "barrier.sync"; "bar.arrive"; "barrier.arrive"; "barrier.cluster"]
  | "c"%char => ["cp.async.bulk"]
  | "s"%char =>
      ["st.release.sys"; "st.relaxed.sys"; "st.release.gpu";
       "st.release.cta"; "st.relaxed.gpu"]
  | "l"%char =>
      ["ld.acquire.sys"; "ld.acquire.gpu"; "ld.acquire.cta";
       "ld.relaxed.sys"; "ld.volatile"; "llvm.fence"]
  | "r"%char => ["red.release.sys"; "red.release.gpu"]
  | "a"%char =>
      ["atom.add.release.gpu"; "atom.add.release.sys"; "atom.sys"; "atom.gpu"]
  | "f"%char =>
      ["fence.proxy.async"; "fence.acq_rel"; "fence.sc";
       "fence.acq_rel.sys"; "fence.sc.sys";
       "fence.acq_rel.gpu"; "fence.acq_rel.cta"; "fence.sc.gpu";
       "fence.sc.cta"; "fence.mbarrier_init"]
  | "m"%char => ["membar.sys"; "membar.gl"; "membar.cta"; "mbarrier."]
  | "k"%char => ["kcert_ibgda_putmem"; "kcert_ibgda_quiet"; "kcert_ibgda_signal"]
  | _ => []
  end.

Fixpoint raw_local_code_sync_freeb_fast (code : string) : bool :=
  match code with
  | EmptyString => true
  | String c rest =>
      match forbidden_tokens_for_char c with
      | [] => raw_local_code_sync_freeb_fast rest
      | toks =>
          if existsb (fun tok => str_prefixb tok code) toks then false
          else raw_local_code_sync_freeb_fast rest
      end
  end.

Lemma in_list_eqb_true : forall x xs,
  existsb (String.eqb x) xs = true -> In x xs.
Proof.
  intros x xs H. apply existsb_exists in H. destruct H as [y [Hin Heq]].
  apply String.eqb_eq in Heq. subst y. exact Hin.
Qed.

Lemma forbidden_tokens_for_char_sound : forall tok c r,
  In tok forbidden_raw_sync_tokens ->
  str_prefixb tok (String c r) = true ->
  In tok (forbidden_tokens_for_char c).
Proof.
  intros tok c r Hin Hpre.
  unfold forbidden_raw_sync_tokens in Hin.
  repeat (destruct Hin as [<- | Hin];
    [cbn [str_prefixb] in Hpre; apply andb_true_iff in Hpre;
     destruct Hpre as [Hc _]; apply ascii_eqb_true_eq in Hc; subst c;
     apply in_list_eqb_true; reflexivity |]).
  destruct Hin.
Qed.

Lemma forbidden_tokens_for_char_subset : forall c tok,
  In tok (forbidden_tokens_for_char c) ->
  In tok forbidden_raw_sync_tokens.
Proof.
  intros [[] [] [] [] [] [] [] []] tok Hin;
    cbn [forbidden_tokens_for_char In] in Hin;
    repeat (destruct Hin as [<- | Hin]; [apply in_list_eqb_true; reflexivity |]);
    destruct Hin.
Qed.

Theorem raw_local_code_sync_freeb_fast_eq : forall code,
  raw_local_code_sync_freeb_fast code = raw_local_code_sync_freeb code.
Proof.
  induction code as [|c rest IH].
  - reflexivity.
  - destruct (raw_local_code_sync_freeb_fast (String c rest)) eqn:Hf.
    + symmetry. unfold raw_local_code_sync_freeb. rewrite forallb_forall.
      intros tok Hin. apply negb_true_iff.
      cbn [raw_local_code_sync_freeb_fast] in Hf.
      cbn [str_containsb].
      destruct (str_prefixb tok (String c rest)) eqn:Hpre.
      * pose proof (forbidden_tokens_for_char_sound tok c rest Hin Hpre) as Hin_c.
        destruct (forbidden_tokens_for_char c) as [|t0 ts] eqn:Htoks; [destruct Hin_c |].
        destruct (existsb (fun t => str_prefixb t (String c rest)) (t0 :: ts)) eqn:Hex;
          [discriminate |].
        exfalso.
        assert (Htrue : existsb (fun t => str_prefixb t (String c rest)) (t0 :: ts) = true).
        { apply existsb_exists. exists tok. split; [exact Hin_c | exact Hpre]. }
        rewrite Htrue in Hex. discriminate.
      * assert (Hf_rest : raw_local_code_sync_freeb_fast rest = true).
        { destruct (forbidden_tokens_for_char c); [exact Hf |].
          destruct (existsb _ _); [discriminate | exact Hf]. }
        rewrite IH in Hf_rest. unfold raw_local_code_sync_freeb in Hf_rest.
        rewrite forallb_forall in Hf_rest. specialize (Hf_rest tok Hin).
        apply negb_true_iff in Hf_rest. exact Hf_rest.
    + symmetry.
      destruct (raw_local_code_sync_freeb (String c rest)) eqn:Hs; [|reflexivity].
      exfalso.
      cbn [raw_local_code_sync_freeb_fast] in Hf.
      destruct (forbidden_tokens_for_char c) as [|t0 ts] eqn:Htoks.
      * pose proof (raw_local_code_sync_freeb_tail c rest Hs) as Hs_rest.
        rewrite <- IH in Hs_rest. rewrite Hf in Hs_rest. discriminate.
      * destruct (existsb (fun t => str_prefixb t (String c rest)) (t0 :: ts)) eqn:Hex.
        -- apply existsb_exists in Hex. destruct Hex as [tok [Hin_c Hpre]].
           assert (Hin : In tok forbidden_raw_sync_tokens).
           { eapply forbidden_tokens_for_char_subset. rewrite Htoks. exact Hin_c. }
           unfold raw_local_code_sync_freeb in Hs. rewrite forallb_forall in Hs.
           specialize (Hs tok Hin). apply negb_true_iff in Hs.
           cbn [str_containsb] in Hs. rewrite Hpre in Hs. discriminate.
        -- pose proof (raw_local_code_sync_freeb_tail c rest Hs) as Hs_rest.
           rewrite <- IH in Hs_rest. rewrite Hf in Hs_rest. discriminate.
Qed.

Fixpoint mlir_stmt_raw_sync_freeb (st : mlir_stmt) {struct st} : bool :=
  let fix go (xs : list mlir_stmt) {struct xs} : bool :=
    match xs with
    | [] => true
    | s :: rest => andb (mlir_stmt_raw_sync_freeb s) (go rest)
    end in
  match st with
  | MsSyncAtom _ => true
  | MsFor hdr body =>
      andb (raw_local_code_sync_freeb_fast hdr) (go body)
  | MsIf hdr tb eb =>
      andb (raw_local_code_sync_freeb_fast hdr) (andb (go tb) (go eb))
  | MsRawLocal code =>
      andb (ends_with_sep_or_empty code) (raw_local_code_sync_freeb_fast code)
  end.

Fixpoint mlir_stmts_raw_sync_freeb (stmts : list mlir_stmt) : bool :=
  match stmts with
  | [] => true
  | s :: rest => andb (mlir_stmt_raw_sync_freeb s) (mlir_stmts_raw_sync_freeb rest)
  end.

Theorem raw_local_code_sync_freeb_fast_sound : forall code tok,
  raw_local_code_sync_freeb_fast code = true ->
  In tok forbidden_raw_sync_tokens ->
  ~ (exists p1 p2 : string, code = p1 ++ tok ++ p2).
Proof.
  intros code tok Hfast Hin.
  rewrite raw_local_code_sync_freeb_fast_eq in Hfast.
  eapply raw_local_code_sync_freeb_no_token; eassumption.
Qed.

(** Negative self-checks proving boundary splicing, header smuggling, and newly
    added sync/fence tokens are rejected. *)
Theorem mlir_stmts_raw_sync_freeb_rejects_boundary_splice :
  mlir_stmts_raw_sync_freeb [MsRawLocal "gpu."; MsRawLocal "barrier "] = false.
Proof. reflexivity. Qed.

Theorem mlir_stmts_raw_sync_freeb_rejects_for_header_smuggling :
  mlir_stmts_raw_sync_freeb [MsFor "scf.for %i = %c0 to %c1 // bar.sync" []] = false.
Proof. reflexivity. Qed.

Theorem mlir_stmts_raw_sync_freeb_rejects_if_header_smuggling :
  mlir_stmts_raw_sync_freeb [MsIf "scf.if %c // st.release.sys" [] []] = false.
Proof. reflexivity. Qed.

Theorem raw_local_code_sync_freeb_rejects_bar_cta_sync :
  raw_local_code_sync_freeb "bar.cta.sync 0;" = false.
Proof. reflexivity. Qed.

Theorem mlir_stmts_raw_sync_freeb_rejects_bar_cta_sync :
  mlir_stmts_raw_sync_freeb [MsRawLocal "llvm.inline_asm ""bar.cta.sync 0;"", ""~{memory}"" "] = false.
Proof. reflexivity. Qed.

Theorem raw_local_code_sync_freeb_rejects_llvm_fence :
  raw_local_code_sync_freeb "llvm.fence acq_rel" = false.
Proof. reflexivity. Qed.

Theorem mlir_stmts_raw_sync_freeb_rejects_llvm_fence :
  mlir_stmts_raw_sync_freeb [MsRawLocal "llvm.fence acq_rel "] = false.
Proof. reflexivity. Qed.

Theorem raw_local_code_sync_freeb_rejects_bar_warp_sync :
  raw_local_code_sync_freeb "bar.warp.sync 0xffffffff;" = false.
Proof. reflexivity. Qed.

Theorem raw_local_code_sync_freeb_rejects_fence_sc :
  raw_local_code_sync_freeb "fence.sc.cluster;" = false.
Proof. reflexivity. Qed.

Theorem raw_local_code_sync_freeb_rejects_fence_acq_rel :
  raw_local_code_sync_freeb "fence.acq_rel.cluster;" = false.
Proof. reflexivity. Qed.

Theorem raw_local_code_sync_freeb_rejects_nvvm_mbarrier :
  raw_local_code_sync_freeb "nvvm.mbarrier.arrive %p" = false.
Proof. reflexivity. Qed.
