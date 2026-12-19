(** * Structured Multi-GPU Collective Kernel IR & Certified Soundness (Layer 1 — 0 TCB)

    Defines a single, structured, dtype- and op-aware Multi-GPU Collective Kernel IR
    ([ckir_op], [ckir_kernel_spec], [ckir_program]) in Layer 1 ([Kcert.Analyses]) with:
    - Both atomic cross-GPU sync/payload operations ([CkLocalCompute],
      [CkAsyncProxyFence], [CkGpuSettle], [CkSysRelease], [CkSysAcquire],
      [CkRemoteCopy], [CkRemoteAdd], [CkRemoteWrite], [CkExit]) AND structured
      control-flow constructors ([CkTileLoop], [CkRoundLoop], [CkPeerDispatch])
      so persistent tile-pipelined fused kernels and multi-round collectives
      compile compactly without unrolling blowup.
    - Dtype-agnostic byte-copy collectives ([CkRawBytes]) and typed reductions
      ([CkF32], [CkBF16], [CkF16], [CkI32], [CkI64] x [CkSum], [CkMax], [CkMin])
      including the exact integer FP16 rounding-overflow guard
      [(2048 * max_abs < (2048 - (W - 1)) * 65504 - 1)%Z].
    - Clean structural lowering [ckir_to_emitted_program] into
      [CollectiveEmitterRefinement.emitted_mgpu_program], executable validator
      [ckir_ok], and master soundness theorem [ckir_ok_implies_certified_drf_ra]
      discharging [protocol_semantic_ok], concrete trace DRF-RA, causal
      visibility, deadlock-freedom, and termination.
    - Proved [ckir_program] constructors for all 10 collective families + 4 fused
      tile-pipelined skeletons, plus 4 executable negative controls.

    Strictly Layer 1 ([Kcert.Analyses]). Zero custom axioms. Zero [Admitted].
    No [Reals], no [Flocq], no [Kcert.Emit], and no hardware hypothesis references. *)

From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteMemory ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Analyses.staged Require Import ScopedAcquireReleaseTheory.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker
  CollectiveScopedBridge
  CollectiveEmitterRefinement.
Import ListNotations.
Open Scope nat_scope.

(** ** 1. Core IR Types: Dtypes, Reduction Ops, Collective Kinds & Structured Ops *)

Definition gpu_id : Type := nat.
Definition buf_id : Type := nat.
Definition slot_id : Type := nat.

Inductive ckir_dtype : Type :=
| CkRawBytes
| CkF32
| CkBF16
| CkF16
| CkI32
| CkI64.

Inductive ckir_reduce_op : Type :=
| CkSum
| CkMax
| CkMin.

Inductive ckir_collective_kind : Type :=
| CkKindAllGatherBytes
| CkKindAllToAllBytes
| CkKindAllToAllVarlenBytes
| CkKindBroadcastBytes
| CkKindScatterBytes
| CkKindGatherBytes
| CkKindP2PExchangeBytes
| CkKindAllReduce
| CkKindReduceScatter
| CkKindReduce
| CkKindTreeAllReduce
| CkKindHopperTmaAllReduce
| CkKindFusedGemmRS
| CkKindFusedAllGatherGemm
| CkKindFusedGemmARRmsNorm
| CkKindFusedHopperWgmmaBF16
| CkKindIbgdaAllGatherBytes
| CkKindIbgdaAllReduce
| CkKindIbgdaAllToAllBytes.

Definition ckir_kind_is_reduction (k : ckir_collective_kind) : bool :=
  match k with
  | CkKindAllReduce
  | CkKindReduceScatter
  | CkKindReduce
  | CkKindTreeAllReduce
  | CkKindHopperTmaAllReduce
  | CkKindIbgdaAllReduce => true
  | _ => false
  end.

Inductive ckir_op : Type :=
| CkLocalCompute (buf : buf_id) (slot : slot_id) (is_async : bool)
| CkAsyncProxyFence (is_hopper_tma : bool)
| CkGpuSettle (scope : settle_scope)
| CkSysRelease (peer : gpu_id) (ch : nat) (ep_off : nat)
| CkSysAcquire (peer : gpu_id) (ch : nat) (ep_off : nat)
| CkScopedRelease (sc : sync_scope) (peer : gpu_id) (ch : nat) (ep_off : nat)
| CkScopedAcquire (sc : sync_scope) (peer : gpu_id) (ch : nat) (ep_off : nat)
| CkRemoteCopy (peer : gpu_id) (buf : buf_id) (slot : slot_id) (dt : ckir_dtype)
| CkRemoteAdd (peer : gpu_id) (buf : buf_id) (slot : slot_id) (dt : ckir_dtype) (rop : ckir_reduce_op)
| CkRemoteWrite (peer : gpu_id) (buf : buf_id) (slot : slot_id) (dt : ckir_dtype)
| CkIbgdaPutNbi (peer : gpu_id) (buf : buf_id) (slot : slot_id) (dt : ckir_dtype)
| CkIbgdaQuiet
| CkIbgdaSignal (peer : gpu_id) (ch : nat) (ep_off : nat)
| CkIbgdaSysAcquire (peer : gpu_id) (ch : nat) (ep_off : nat)
| CkExit (ep_off : nat)
| CkTileLoop (tiles : nat) (owner_ops non_owner_ops : list ckir_op)
| CkRoundLoop (rounds : nat) (round_ops : nat -> list ckir_op)
| CkPeerDispatch (peer_ops : gpu_id -> list ckir_op).

Record ckir_kernel_spec : Type := mk_ckir_kernel_spec {
  ck_world_size : nat;
  ck_num_elems_or_bytes : nat;
  ck_blocks : nat;
  ck_threads : nat;
  ck_dtype : ckir_dtype;
  ck_reduce_op : ckir_reduce_op;
  ck_fp16_max_abs : Z;
  ck_is_hopper : bool;
  ck_kind : ckir_collective_kind;
  ck_buf_slots : nat;
  ck_buf_stride : nat;
  ck_num_channels : nat
}.

Record ckir_program : Type := mk_ckir_program {
  ck_spec : ckir_kernel_spec;
  ck_rank_ops : gpu_id -> list ckir_op
}.

(** ** 2. Lowering Structured [ckir_program] to [emitted_mgpu_program] *)

(** Peek the next release's [(ch, ep)] in a structured op list so [CkGpuSettle]
    settles the exact channel of the upcoming release. *)
Fixpoint ckir_peek_next_rel (ch_off : nat) (ops : list ckir_op) : nat * nat :=
  match ops with
  | [] => (ch_off, 1)
  | CkSysRelease _ ch ep :: _ => (ch_off + ch, Nat.max 1 ep)
  | CkScopedRelease _ _ ch ep :: _ => (ch_off + ch, Nat.max 1 ep)
  | CkIbgdaSignal _ ch ep :: _ => (ch_off + ch, Nat.max 1 ep)
  | CkAsyncProxyFence _ :: rest => ckir_peek_next_rel ch_off rest
  | _ :: rest => ckir_peek_next_rel ch_off rest
  end.

Definition ckir_flat_slot (stride tile_off : nat) (buf : buf_id) (slot : slot_id) : nat :=
  buf * stride + slot + tile_off.

(** Lower a single structured [ckir_op] by strict structural recursion into
    [list emitted_sync_op]. *)
Fixpoint lower_ckir_op (W stride tile_off ch_off : nat) (g : gpu_id)
    (next_rel : nat * nat) (op : ckir_op) {struct op} : list emitted_sync_op :=
  let lower_list :=
    fix lower_list (t_off c_off : nat) (ops : list ckir_op) {struct ops} : list emitted_sync_op :=
      match ops with
      | [] => []
      | o :: rest =>
          lower_ckir_op W stride t_off c_off g (ckir_peek_next_rel c_off rest) o ++
          lower_list t_off c_off rest
      end in
  match op with
  | CkLocalCompute buf slot is_async =>
      let dst := ckir_flat_slot stride tile_off buf slot in
      [pure_vec4_fma 0; EmitLocalCompute [] [dst] (fun _ _ => g) is_async]
  | CkAsyncProxyFence _ =>
      [EmitAsyncProxyFence]
  | CkGpuSettle scope =>
      let '(ch, ep) := next_rel in
      [pure_epoch_inc 1 ep; EmitGpuSettle scope ch ep]
  | CkSysRelease _ ch ep =>
      let ch' := ch_off + ch in
      [pure_addr_calc 2 ch' 4; EmitSysRelease ScopeSys ch' ep]
  | CkSysAcquire peer ch ep =>
      let ch' := ch_off + ch in
      [pure_addr_calc 3 peer 4; EmitSysAcquire ScopeSys peer ch' ep]
  | CkScopedRelease sc _ ch ep =>
      let ch' := ch_off + ch in
      [pure_addr_calc 2 ch' 4; EmitSysRelease sc ch' ep]
  | CkScopedAcquire sc peer ch ep =>
      let ch' := ch_off + ch in
      [pure_addr_calc 3 peer 4; EmitSysAcquire sc peer ch' ep]
  | CkRemoteCopy peer buf slot _ =>
      let peer_off := ckir_flat_slot stride tile_off buf slot in
      let dst_off := ckir_flat_slot stride tile_off (buf + 1) slot in
      [pure_addr_calc 4 peer_off 16; EmitRemoteLoad peer peer_off dst_off]
  | CkRemoteAdd peer buf slot _ _ =>
      let peer_off := ckir_flat_slot stride tile_off buf slot in
      let local_off :=
        match buf with
        | 0 => peer_off
        | _ => ckir_flat_slot stride tile_off (buf + 1) slot
        end in
      let dst_off :=
        match buf with
        | 0 => peer_off + 1
        | _ => ckir_flat_slot stride tile_off (buf + 1) slot
        end in
      [pure_addr_calc 4 peer_off 16; pure_vec4_fma 5;
       EmitRemoteAtomicAdd peer peer_off local_off dst_off]
  | CkRemoteWrite peer buf slot _ =>
      let local_off := slot in
      let dst_off := ckir_flat_slot stride tile_off buf slot in
      [pure_addr_calc 4 dst_off 16; EmitRemoteStore peer local_off dst_off]
  | CkIbgdaPutNbi peer buf slot _ =>
      let local_off := slot in
      let dst_off := ckir_flat_slot stride tile_off buf slot in
      [pure_addr_calc 4 dst_off 16; EmitRemoteStore peer local_off dst_off]
  | CkIbgdaQuiet =>
      let '(_, ep) := next_rel in
      (fix go (cs : list nat) : list emitted_sync_op :=
         match cs with
         | [] => []
         | c :: cs' => pure_epoch_inc 1 ep :: EmitGpuSettle SettleCta c ep :: go cs'
         end) (seq 0 W)
  | CkIbgdaSignal _ ch ep =>
      let ch' := ch_off + ch in
      [pure_addr_calc 2 ch' 4; EmitSysRelease ScopeSys ch' ep]
  | CkIbgdaSysAcquire peer ch ep =>
      let ch' := ch_off + ch in
      [pure_addr_calc 3 peer 4; EmitSysAcquire ScopeSys peer ch' ep]
  | CkExit _ =>
      [EmitExit]
  | CkTileLoop tiles owner_ops non_owner_ops =>
      (fix go (ts : list nat) : list emitted_sync_op :=
         match ts with
         | [] => []
         | t :: ts' =>
             (if (t mod W) =? g
              then lower_list t t owner_ops
              else lower_list t t non_owner_ops)
             ++ go ts'
         end) (seq 0 tiles)
  | CkRoundLoop rounds round_ops =>
      (fix go (rs : list nat) : list emitted_sync_op :=
         match rs with
         | [] => []
         | r :: rs' =>
             lower_list tile_off ch_off (round_ops r) ++ go rs'
         end) (seq 0 rounds)
  | CkPeerDispatch peer_ops =>
      (fix go (ps : list nat) : list emitted_sync_op :=
         match ps with
         | [] => []
         | p :: ps' =>
             lower_list tile_off ch_off (peer_ops p) ++ go ps'
         end) (seq 0 W)
  end.

Fixpoint lower_ckir_ops_aux (W stride tile_off ch_off : nat) (g : gpu_id)
    (ops : list ckir_op) : list emitted_sync_op :=
  match ops with
  | [] => []
  | op :: rest =>
      lower_ckir_op W stride tile_off ch_off g (ckir_peek_next_rel ch_off rest) op ++
      lower_ckir_ops_aux W stride tile_off ch_off g rest
  end.

Definition ckir_to_emitted_program (K : ckir_program) : emitted_mgpu_program :=
  let sp := ck_spec K in
  let W := ck_world_size sp in
  let S := ck_buf_slots sp in
  let C := ck_num_channels sp in
  let stride := ck_buf_stride sp in
  mk_emitted_mgpu_program W S C
    (map (fun g => pure_addr_calc 0 0 1 :: lower_ckir_ops_aux W stride 0 0 g (ck_rank_ops K g))
         (seq 0 W)).

(** ** 2b. Structured Sync Manifest Extraction (NVLink + Multi-Node IBGDA) *)

Inductive ckir_sync_manifest_item : Type :=
| CsmAsyncFence
| CsmGpuSettle (scope : settle_scope)
| CsmSysRelease
| CsmSysAcquire
| SmIbgdaPutNbi
| SmIbgdaQuiet
| SmIbgdaSignal
| SmIbgdaSysAcquire
| CsmLoop (entries : list ckir_sync_manifest_item)
| CsmBranch (then_e else_e : list ckir_sync_manifest_item).

Fixpoint ckir_extract_op_sync_manifest (W : nat) (op : ckir_op) {struct op}
    : list ckir_sync_manifest_item :=
  let go_list :=
    fix go_list (ops : list ckir_op) {struct ops} : list ckir_sync_manifest_item :=
      match ops with
      | [] => []
      | o :: rest => ckir_extract_op_sync_manifest W o ++ go_list rest
      end in
  match op with
  | CkLocalCompute _ _ _ => []
  | CkAsyncProxyFence true => [CsmAsyncFence]
  | CkAsyncProxyFence false => []
  | CkGpuSettle sc => [CsmGpuSettle sc]
  | CkSysRelease _ _ _ => [CsmSysRelease]
  | CkSysAcquire _ _ _ => [CsmSysAcquire]
  | CkScopedRelease _ _ _ _ => []
  | CkScopedAcquire _ _ _ _ => []
  | CkRemoteCopy _ _ _ _ => []
  | CkRemoteAdd _ _ _ _ _ => []
  | CkRemoteWrite _ _ _ _ => []
  | CkIbgdaPutNbi _ _ _ _ => [SmIbgdaPutNbi]
  | CkIbgdaQuiet => [SmIbgdaQuiet]
  | CkIbgdaSignal _ _ _ => [SmIbgdaSignal]
  | CkIbgdaSysAcquire _ _ _ => [SmIbgdaSysAcquire]
  | CkExit _ => [CsmGpuSettle SettleCta]
  | CkTileLoop _ owner_ops non_owner_ops =>
      let oe := go_list owner_ops in
      let ne := go_list non_owner_ops in
      match oe, ne with
      | [], [] => []
      | _, _ => [CsmLoop [CsmBranch oe ne]]
      end
  | CkRoundLoop rounds round_ops =>
      (fix go (rs : list nat) : list ckir_sync_manifest_item :=
         match rs with
         | [] => []
         | r :: rs' => go_list (round_ops r) ++ go rs'
         end) (seq 0 rounds)
  | CkPeerDispatch peer_ops =>
      (fix go (ps : list nat) : list ckir_sync_manifest_item :=
         match ps with
         | [] => []
         | p :: ps' => go_list (peer_ops p) ++ go ps'
         end) (seq 0 W)
  end.

Fixpoint ckir_extract_ops_sync_manifest (W : nat) (ops : list ckir_op)
    : list ckir_sync_manifest_item :=
  match ops with
  | [] => []
  | op :: rest => ckir_extract_op_sync_manifest W op ++ ckir_extract_ops_sync_manifest W rest
  end.

Definition ckir_extract_sync_manifest (K : ckir_program) : list ckir_sync_manifest_item :=
  ckir_extract_ops_sync_manifest (ck_world_size (ck_spec K)) (ck_rank_ops K 0).

(** ** 2c. Executable [P_M4] Multi-Node RDMA-Proxy Ordering Checker *)

(** State-threading [P_M4] checker for a single [ckir_op]:
    tracks whether [ProxyRdma] has unquieted non-blocking puts ([dirty = true]).
    - [CkIbgdaPutNbi]: requires [peer < W], sets [dirty := true].
    - [CkIbgdaQuiet]: drains [ProxyRdma], sets [dirty := false].
    - [CkIbgdaSignal]: FAILS ([None]) if [dirty = true] (missing quiet!),
      requires [peer < W] and [1 <= ep], sets [dirty := false].
    - [CkGpuSettle _] and [CkAsyncProxyFence _]: MUST NOT clear [dirty]
      (directly enforcing [ProxyRdma <> ProxyGeneric /\ ProxyRdma <> ProxyTmaAsync]).
    - [CkIbgdaSysAcquire]: requires [peer < W] and [1 <= ep], preserves [dirty].
    - [CkExit]: requires [dirty = false]. *)
Fixpoint ckir_op_ibgda_p_m4_step (W : nat) (dirty : bool) (op : ckir_op) {struct op}
    : option bool :=
  let step_list :=
    fix step_list (d : bool) (ops : list ckir_op) {struct ops} : option bool :=
      match ops with
      | [] => Some d
      | o :: rest =>
          match ckir_op_ibgda_p_m4_step W d o with
          | Some d' => step_list d' rest
          | None => None
          end
      end in
  match op with
  | CkIbgdaPutNbi peer _ _ _ =>
      if peer <? W then Some true else None
  | CkIbgdaQuiet =>
      Some false
  | CkIbgdaSignal peer _ ep =>
      if negb dirty && (peer <? W) && (1 <=? ep) then Some false else None
  | CkIbgdaSysAcquire peer _ ep =>
      if (peer <? W) && (1 <=? ep) then Some dirty else None
  | CkGpuSettle _ =>
      Some dirty
  | CkAsyncProxyFence _ =>
      Some dirty
  | CkExit _ =>
      if negb dirty then Some false else None
  | CkPeerDispatch peer_ops =>
      (fix go (d : bool) (ps : list nat) : option bool :=
         match ps with
         | [] => Some d
         | p :: ps' =>
             match step_list d (peer_ops p) with
             | Some d' => go d' ps'
             | None => None
             end
         end) dirty (seq 0 W)
  | CkRoundLoop rounds round_ops =>
      (fix go (d : bool) (rs : list nat) : option bool :=
         match rs with
         | [] => Some d
         | r :: rs' =>
             match step_list d (round_ops r) with
             | Some d' => go d' rs'
             | None => None
             end
         end) dirty (seq 0 rounds)
  | CkTileLoop tiles owner_ops non_owner_ops =>
      (fix go (d : bool) (ts : list nat) : option bool :=
         match ts with
         | [] => Some d
         | _ :: ts' =>
             match step_list d owner_ops, step_list d non_owner_ops with
             | Some d1, Some d2 => go (orb d1 d2) ts'
             | _, _ => None
             end
         end) dirty (seq 0 tiles)
  | CkLocalCompute _ _ _
  | CkSysRelease _ _ _
  | CkSysAcquire _ _ _
  | CkScopedRelease _ _ _ _
  | CkScopedAcquire _ _ _ _
  | CkRemoteCopy _ _ _ _
  | CkRemoteAdd _ _ _ _ _
  | CkRemoteWrite _ _ _ _ =>
      Some dirty
  end.

Fixpoint ckir_ops_ibgda_p_m4_step (W : nat) (dirty : bool) (ops : list ckir_op)
    : option bool :=
  match ops with
  | [] => Some dirty
  | op :: rest =>
      match ckir_op_ibgda_p_m4_step W dirty op with
      | Some d' => ckir_ops_ibgda_p_m4_step W d' rest
      | None => None
      end
  end.

Definition ckir_ops_ibgda_p_m4_ok (W : nat) (dirty : bool) (ops : list ckir_op) : bool :=
  match ckir_ops_ibgda_p_m4_step W dirty ops with
  | Some false => true
  | _ => false
  end.

Definition ckir_ibgda_p_m4_ok (K : ckir_program) : bool :=
  let W := ck_world_size (ck_spec K) in
  forallb (fun g => ckir_ops_ibgda_p_m4_ok W false (ck_rank_ops K g)) (seq 0 W).

Lemma ckir_ops_ibgda_p_m4_step_app : forall W d l1 l2,
  ckir_ops_ibgda_p_m4_step W d (l1 ++ l2) =
  match ckir_ops_ibgda_p_m4_step W d l1 with
  | Some d' => ckir_ops_ibgda_p_m4_step W d' l2
  | None => None
  end.
Proof.
  intros W d l1. revert d.
  induction l1 as [|o rest IH]; intros d l2; cbn; [reflexivity |].
  destruct (ckir_op_ibgda_p_m4_step W d o) as [d' |]; [apply IH | reflexivity].
Qed.

(** Predicate characterizing non-IBGDA structured IR operations. *)
Fixpoint ckir_op_non_ibgda (W : nat) (op : ckir_op) {struct op} : Prop :=
  let list_ok :=
    fix list_ok (ops : list ckir_op) {struct ops} : Prop :=
      match ops with
      | [] => True
      | o :: rest => ckir_op_non_ibgda W o /\ list_ok rest
      end in
  match op with
  | CkIbgdaPutNbi _ _ _ _
  | CkIbgdaQuiet
  | CkIbgdaSignal _ _ _
  | CkIbgdaSysAcquire _ _ _ => False
  | CkPeerDispatch peer_ops => forall p, p < W -> list_ok (peer_ops p)
  | CkRoundLoop rounds round_ops => forall r, r < rounds -> list_ok (round_ops r)
  | CkTileLoop _ owner_ops non_owner_ops => list_ok owner_ops /\ list_ok non_owner_ops
  | _ => True
  end.

Fixpoint ckir_ops_non_ibgda (W : nat) (ops : list ckir_op) : Prop :=
  match ops with
  | [] => True
  | o :: rest => ckir_op_non_ibgda W o /\ ckir_ops_non_ibgda W rest
  end.

Lemma ckir_op_ibgda_p_m4_step_non_ibgda : forall W op,
  ckir_op_non_ibgda W op ->
  ckir_op_ibgda_p_m4_step W false op = Some false.
Proof.
  intros W. fix IH 1. intros op Hnon.
  assert (Hlist : forall ops,
    (fix list_ok (l : list ckir_op) : Prop :=
       match l with [] => True | o :: r => ckir_op_non_ibgda W o /\ list_ok r end) ops ->
    (fix step_list (d : bool) (l : list ckir_op) : option bool :=
       match l with
       | [] => Some d
       | o :: r => match ckir_op_ibgda_p_m4_step W d o with Some d' => step_list d' r | None => None end
       end) false ops = Some false).
  { induction ops as [|o r IHr]; intros Hlo; [reflexivity |].
    destruct Hlo as [Ho Hr]. rewrite IH by exact Ho. apply IHr. exact Hr. }
  destruct op; cbn in Hnon |- *; try reflexivity; try contradiction.
  - destruct Hnon as [Ho Hno].
    generalize (seq 0 tiles). intro ts.
    induction ts as [|t ts' IHt]; [reflexivity |].
    rewrite (Hlist owner_ops Ho), (Hlist non_owner_ops Hno). exact IHt.
  - assert (Hgo : forall start len,
      (forall r, start <= r < start + len ->
         (fix list_ok (l : list ckir_op) : Prop :=
            match l with [] => True | o :: rest => ckir_op_non_ibgda W o /\ list_ok rest end) (round_ops r)) ->
      (fix go (d : bool) (rs : list nat) : option bool :=
         match rs with
         | [] => Some d
         | r :: rs' =>
             match (fix step_list (d0 : bool) (ops : list ckir_op) : option bool :=
                      match ops with
                      | [] => Some d0
                      | o :: rest =>
                          match ckir_op_ibgda_p_m4_step W d0 o with
                          | Some d' => step_list d' rest
                          | None => None
                          end
                      end) d (round_ops r) with
             | Some d' => go d' rs'
             | None => None
             end
         end) false (seq start len) = Some false).
    { intros start len. revert start.
      induction len as [|len IHl]; intros start Hrng; [reflexivity |].
      cbn [seq]. rewrite Hlist by (apply Hrng; lia).
      apply IHl. intros r Hr. apply Hrng; lia. }
    apply Hgo. intros r Hr. apply Hnon; lia.
  - assert (Hgo : forall start len,
      (forall p, start <= p < start + len ->
         (fix list_ok (l : list ckir_op) : Prop :=
            match l with [] => True | o :: rest => ckir_op_non_ibgda W o /\ list_ok rest end) (peer_ops p)) ->
      (fix go (d : bool) (ps : list nat) : option bool :=
         match ps with
         | [] => Some d
         | p :: ps' =>
             match (fix step_list (d0 : bool) (ops : list ckir_op) : option bool :=
                      match ops with
                      | [] => Some d0
                      | o :: rest =>
                          match ckir_op_ibgda_p_m4_step W d0 o with
                          | Some d' => step_list d' rest
                          | None => None
                          end
                      end) d (peer_ops p) with
             | Some d' => go d' ps'
             | None => None
             end
         end) false (seq start len) = Some false).
    { intros start len. revert start.
      induction len as [|len IHl]; intros start Hrng; [reflexivity |].
      cbn [seq]. rewrite Hlist by (apply Hrng; lia).
      apply IHl. intros p Hp. apply Hrng; lia. }
    apply Hgo. intros p Hp. apply Hnon; lia.
Qed.

Lemma ckir_ops_ibgda_p_m4_ok_non_ibgda : forall W ops,
  ckir_ops_non_ibgda W ops ->
  ckir_ops_ibgda_p_m4_ok W false ops = true.
Proof.
  intros W ops Hnon.
  unfold ckir_ops_ibgda_p_m4_ok.
  assert (Hst : ckir_ops_ibgda_p_m4_step W false ops = Some false).
  { induction ops as [|o r IH]; [reflexivity |].
    destruct Hnon as [Ho Hr]. cbn [ckir_ops_ibgda_p_m4_step].
    rewrite ckir_op_ibgda_p_m4_step_non_ibgda by exact Ho. apply IH; exact Hr. }
  rewrite Hst. reflexivity.
Qed.

Lemma ckir_ibgda_p_m4_ok_non_ibgda : forall K,
  (forall g, g < ck_world_size (ck_spec K) -> ckir_ops_non_ibgda (ck_world_size (ck_spec K)) (ck_rank_ops K g)) ->
  ckir_ibgda_p_m4_ok K = true.
Proof.
  intros K Hnon. unfold ckir_ibgda_p_m4_ok.
  apply forallb_forall. intros g Hin. apply in_seq in Hin.
  apply ckir_ops_ibgda_p_m4_ok_non_ibgda. apply Hnon. lia.
Qed.

(** ** 3. Unified Rank Function, Executable Validator [ckir_ok] & Master Soundness *)

(** Unified acyclic sync-DAG rank covering both multi-epoch single-channel
    collectives ([ch = 0, ep = 1, 2, ...]) and multi-channel tile-pipelined
    collectives ([ch = 0..T, ep = 1]). *)
Definition ckir_default_rank (_ ch ep : nat) : nat := ch + ep.

(** Largest finite IEEE 754 binary16 value ([65504]). *)
Definition ckir_fp16_max_finite_Z : Z := 65504%Z.

Definition ckir_fp16_bound_ok (sp : ckir_kernel_spec) : bool :=
  match ck_dtype sp, ck_reduce_op sp with
  | CkF16, CkSum =>
      if ckir_kind_is_reduction (ck_kind sp) then
        ((0 <=? ck_fp16_max_abs sp) &&
         (2048 * ck_fp16_max_abs sp <?
          (2048 - Z.of_nat (ck_world_size sp - 1)) * ckir_fp16_max_finite_Z - 1))%Z
      else true
  | _, _ => true
  end.

Definition ckir_spec_shape_ok (sp : ckir_kernel_spec) : bool :=
  (2 <=? ck_world_size sp) &&
  (1 <=? ck_blocks sp) &&
  (32 <=? ck_threads sp) &&
  (ck_threads sp <=? 1024) &&
  (1 <=? ck_buf_slots sp) &&
  (1 <=? ck_buf_stride sp) &&
  (1 <=? ck_num_channels sp) &&
  ckir_fp16_bound_ok sp.

Definition ckir_ok (K : ckir_program) : bool :=
  ckir_spec_shape_ok (ck_spec K) &&
  ckir_ibgda_p_m4_ok K &&
  mgpu_protocol_ok ckir_default_rank (project_emitted_to_cprog (ckir_to_emitted_program K)).

Lemma ckir_ok_implies_protocol_ok : forall K,
  ckir_ok K = true ->
  mgpu_protocol_ok ckir_default_rank (project_emitted_to_cprog (ckir_to_emitted_program K)) = true.
Proof.
  intros K Hok. unfold ckir_ok in Hok.
  apply Bool.andb_true_iff in Hok as [_ Hproto]. exact Hproto.
Qed.

Lemma ckir_ok_implies_shape_ok : forall K,
  ckir_ok K = true ->
  ckir_spec_shape_ok (ck_spec K) = true.
Proof.
  intros K Hok. unfold ckir_ok in Hok.
  apply Bool.andb_true_iff in Hok as [H1 _].
  apply Bool.andb_true_iff in H1 as [Hsh _]. exact Hsh.
Qed.

Lemma ckir_ok_implies_ibgda_p_m4_ok : forall K,
  ckir_ok K = true ->
  ckir_ibgda_p_m4_ok K = true.
Proof.
  intros K Hok. unfold ckir_ok in Hok.
  apply Bool.andb_true_iff in Hok as [H1 _].
  apply Bool.andb_true_iff in H1 as [_ Hpm4]. exact Hpm4.
Qed.

Local Lemma ckir_ok_intro : forall K,
  ckir_spec_shape_ok (ck_spec K) = true ->
  ckir_ibgda_p_m4_ok K = true ->
  mgpu_protocol_ok ckir_default_rank (project_emitted_to_cprog (ckir_to_emitted_program K)) = true ->
  ckir_ok K = true.
Proof.
  intros K Hsh Hpm4 Hproto. unfold ckir_ok.
  rewrite Hsh, Hpm4, Hproto. reflexivity.
Qed.

(** Master Soundness Theorem:
    Any [ckir_program] accepted by [ckir_ok K = true] satisfies:
    1. Layer 0 [protocol_semantic_ok (project_emitted_to_cprog (ckir_to_emitted_program K))]
    2. For EVERY concrete interleaved execution trace of [ckir_to_emitted_program K]:
       fault-freedom, [trace_all_signals_sys], cross-GPU payload handoff discipline,
       [scoped_causal_visibility], [drf_ra_race_free], and deadlock-freedom
    3. Constructive termination of the concrete multi-GPU execution machine. *)
Theorem ckir_ok_implies_certified_drf_ra : forall K,
  ckir_ok K = true ->
  let E := ckir_to_emitted_program K in
  let P := project_emitted_to_cprog E in
  let W := emp_world_size E in
  let S := emp_buf_slots E in
  let C := emp_num_channels E in
  protocol_semantic_ok P /\
  (forall m0 r0 tr est erem,
     emitted_prog_steps W S (emitted_init m0 r0, emitted_rem_init E) tr (est, erem) ->
     let ctr := project_emitted_trace tr in
     let trace := lower_coarse_trace W S C (coarse_init m0) ctr in
     let rf := canonical_rf trace in
     let initial := initial_byte_mem W S m0 in
     let sources := scoped_sequential_sources trace in
     cs_fault (es_coarse est) = false /\
     trace_all_signals_sys trace /\
     cross_gpu_payload_handoff_discipline W S trace rf /\
     scoped_causal_visibility initial trace rf sources /\
     drf_ra_race_free trace rf /\
     (emitted_done W erem \/
      exists g op est' erem',
        emitted_prog_step W S (est, erem) (g, op) (est', erem'))) /\
  (forall m0 r0,
     exists tr est_fin erem_fin,
       emitted_prog_steps W S (emitted_init m0 r0, emitted_rem_init E) tr (est_fin, erem_fin) /\
       emitted_done W erem_fin /\
       cs_fault (es_coarse est_fin) = false).
Proof.
  intros K Hok E P W S C.
  pose proof (ckir_ok_implies_protocol_ok K Hok) as Hproto.
  split.
  - exact (certified_emitted_stream_semantic_ok ckir_default_rank E Hproto).
  - split.
    + intros m0 r0 tr est erem Hsteps.
      destruct (certified_emitted_stream_drf_ra ckir_default_rank E m0 r0 tr est erem Hproto Hsteps)
        as (_ & Hflt & Hsys & Hhand & Hvis & Hdrf & _).
      pose proof (certified_emitted_stream_deadlock_free ckir_default_rank E m0 r0 tr est erem Hproto Hsteps) as Hdf.
      repeat split; assumption.
    + intros m0 r0.
      exact (certified_emitted_stream_terminates ckir_default_rank E m0 r0 Hproto).
Qed.

(** ** 4. Reusable Symbolic Checker Lemmas for Generic 1-Sync & 2-Sync Push Collectives *)

Local Lemma erase_lower_app : forall W stride tile_off ch_off g l1 l2,
  (forall op, In op l1 -> match op with CkGpuSettle _ | CkIbgdaQuiet => False | _ => True end) ->
  erase_pure_ops (lower_ckir_ops_aux W stride tile_off ch_off g (l1 ++ l2)) =
  erase_pure_ops (lower_ckir_ops_aux W stride tile_off ch_off g l1) ++
  erase_pure_ops (lower_ckir_ops_aux W stride tile_off ch_off g l2).
Proof.
  intros W stride tile_off ch_off g l1.
  induction l1 as [|op rest IH]; intros l2 Hno; cbn; [reflexivity |].
  rewrite !erase_pure_ops_app, <- app_assoc. f_equal.
  - destruct op; try reflexivity.
    + exfalso. apply (Hno (CkGpuSettle scope)). left. reflexivity.
    + exfalso. apply (Hno CkIbgdaQuiet). left. reflexivity.
  - apply IH. intros x Hin. apply Hno. right. exact Hin.
Qed.

Definition ckir_settle_scope_for_blocks (blocks : nat) : settle_scope :=
  if blocks =? 1 then SettleCta else SettleGrid.

(** Generic helper: step [check_gpu_ops] over a list of [CSysAcquire ScopeSys p ch ep]
    for [p in seq start len]. *)
Local Lemma check_gpu_ops_seq_acquire_live : forall P rank g ch ep start len st rest,
  gcs_exited st = false ->
  ch < mp_num_channels P ->
  0 < ep ->
  start + len <= mp_world_size P ->
  (forall p, start <= p < start + len ->
     has_release_ge_le_rank rank p ch ep (rank p ch ep) (mp_prog P p) = true) ->
  exists st',
    check_gpu_ops P rank g st
      (map (fun p => CSysAcquire ScopeSys p ch ep) (seq start len) ++ rest) =
    check_gpu_ops P rank g st' rest /\
    gcs_dirty_async st' = gcs_dirty_async st /\
    gcs_settled_ch st' = gcs_settled_ch st /\
    gcs_ep st' = gcs_ep st /\
    gcs_exited st' = false /\
    (forall p, start <= p < start + len -> ep <= gcs_acq st' p ch) /\
    (forall p c, gcs_acq st p c <= gcs_acq st' p c) /\
    (forall r_max, gcs_rank st <= r_max ->
       (forall p, start <= p < start + len -> S (rank p ch ep) <= r_max) ->
       gcs_rank st' <= r_max).
Proof.
  intros P rank g ch ep start len. revert start.
  induction len as [|len IH]; intros start st rest Hex Hch Hep Hrng Hrel.
  - exists st. repeat split; try reflexivity; try assumption; lia.
  - cbn [seq map app check_gpu_ops]. rewrite Hex.
    assert (Hs : start < mp_world_size P) by lia.
    assert (Hhs : has_release_ge_le_rank rank start ch ep (rank start ch ep) (mp_prog P start) = true)
      by (apply Hrel; lia).
    cbn [scope_cross_gpu_validb].
    replace (start <? mp_world_size P) with true by (symmetry; apply Nat.ltb_lt; exact Hs).
    replace (ch <? mp_num_channels P) with true by (symmetry; apply Nat.ltb_lt; exact Hch).
    replace (0 <? ep) with true by (symmetry; apply Nat.ltb_lt; exact Hep).
    rewrite Hhs. cbn [andb].
    set (st1 := mk_gpu_check_state (gcs_dirty_async st) (gcs_settled_ch st) (gcs_ep st)
                  (Nat.max (gcs_rank st) (S (rank start ch ep)))
                  (nat_upd2 (gcs_acq st) start ch (Nat.max (gcs_acq st start ch) ep))
                  false).
    destruct (IH (S start) st1 rest eq_refl Hch Hep ltac:(lia)
                (fun p Hp => Hrel p ltac:(lia)))
      as [st' [Heq [Hda [Hsc [Hep_eq [Hex' [Hacq_in [Hacq_mono Hrk]]]]]]]].
    exists st'. repeat split; try assumption.
    + intros p Hp.
      destruct (Nat.eq_dec p start) as [-> | Hne].
      * specialize (Hacq_mono start ch). unfold st1 in Hacq_mono; cbn in Hacq_mono.
        unfold nat_upd2 in Hacq_mono. rewrite !Nat.eqb_refl in Hacq_mono; cbn in Hacq_mono. lia.
      * apply Hacq_in; lia.
    + intros p c. specialize (Hacq_mono p c). unfold st1 in Hacq_mono; cbn in Hacq_mono.
      unfold nat_upd2 in Hacq_mono.
      destruct (Nat.eqb_spec p start); destruct (Nat.eqb_spec c ch); subst; cbn in Hacq_mono; lia.
    + intros r_max Hr1 Hr2. apply Hrk.
      * unfold st1; cbn. specialize (Hr2 start ltac:(lia)). lia.
      * intros p Hp. apply Hr2; lia.
Qed.

(** Step [check_gpu_ops] over a list of pure [CRemoteWrite] operations. *)
Local Lemma check_gpu_ops_remote_writes : forall P rank g st writes rest,
  gcs_exited st = false ->
  gcs_dirty_async st = false ->
  Forall (fun op =>
    exists peer lo dst,
      op = CRemoteWrite peer lo dst /\
      peer < mp_world_size P /\ lo < mp_buf_slots P /\ dst < mp_buf_slots P /\
      (peer <> g ->
         peer_no_touch_before_g_rel g dst (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) = true /\
         forallb (fun q =>
           if q =? g then true
           else forallb (fun op0 => negb (op_remote_writes_target peer dst op0)) (mp_prog P q))
           (seq 0 (mp_world_size P)) = true) /\
      forallb (fun q =>
        if q =? g then true
        else peer_no_remote_read_before_g_rel g peer dst (gcs_acq st q) (gcs_ep st) (mp_prog P q))
        (seq 0 (mp_world_size P)) = true /\
      existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer))
        (suffix_releases rest) = true) writes ->
  exists st',
    check_gpu_ops P rank g st (writes ++ rest) = check_gpu_ops P rank g st' rest /\
    gcs_dirty_async st' = false /\
    gcs_ep st' = gcs_ep st /\
    gcs_rank st' = gcs_rank st /\
    gcs_acq st' = gcs_acq st /\
    gcs_exited st' = false.
Proof.
  intros P rank g st writes rest. revert st.
  induction writes as [|op ws IH]; intros st Hex Hda Hwf.
  - exists st. repeat split; try reflexivity; assumption.
  - inversion Hwf as [|? ? [peer [lo [dst [-> [Hp [Hlo [Hdst [Hpush [Hmix Hbr]]]]]]]]] Hws]; subst.
    cbn [app check_gpu_ops]. rewrite Hex, Hda. cbn [negb].
    replace (peer <? mp_world_size P) with true by (symmetry; apply Nat.ltb_lt; exact Hp).
    replace (lo <? mp_buf_slots P) with true by (symmetry; apply Nat.ltb_lt; exact Hlo).
    replace (dst <? mp_buf_slots P) with true by (symmetry; apply Nat.ltb_lt; exact Hdst).
    assert (Hp_cond :
      (if peer =? g then true
       else peer_no_touch_before_g_rel g dst (gcs_acq st peer) (gcs_ep st) (mp_prog P peer) &&
            forallb (fun q =>
              if q =? g then true
              else forallb (fun op0 => negb (op_remote_writes_target peer dst op0)) (mp_prog P q))
              (seq 0 (mp_world_size P))) = true).
    { destruct (Nat.eqb_spec peer g); [reflexivity |].
      destruct (Hpush n) as [H1 H2]. rewrite H1, H2. reflexivity. }
    rewrite Hp_cond, Hmix.
    assert (Hsuf : existsb (fun '(ch, ep) => has_acquire_before_exit g ch ep (mp_prog P peer))
                     (suffix_releases (ws ++ rest)) = true).
    { apply existsb_exists in Hbr as [[ch ep] [Hin Ha]].
      apply existsb_exists. exists (ch, ep). split; [| exact Ha].
      rewrite suffix_releases_app. apply in_or_app. right. exact Hin. }
    rewrite Hsuf. cbn [andb].
    apply (IH (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
              eq_refl eq_refl).
    exact Hws.
Qed.

(** Helper: [peer_no_remote_read_before_g_rel] holds trivially when a program has
    zero remote reads ([CRemoteCopy]/[CRemoteAdd]). *)
Local Lemma no_remote_reads_implies_peer_no_remote_read : forall g peer off acq sig ops,
  Forall (fun op => op_remote_reads_target peer off op = false) ops ->
  peer_no_remote_read_before_g_rel g peer off acq sig ops = true.
Proof.
  intros g peer off acq sig ops Hall.
  induction ops as [|op rest IH]; [reflexivity |].
  inversion Hall as [|? ? Hop Hrest]; subst.
  destruct op; cbn [peer_no_remote_read_before_g_rel];
    try (rewrite Hop; cbn [andb]; apply IH; exact Hrest).
  destruct (scope_cross_gpu_validb sc && (peer0 =? g) && (sig ch <? ep)); [reflexivity | apply IH; exact Hrest].
Qed.

(** Helper: [peer_no_touch_before_g_rel] holds whenever no op in [ops] touches [off]. *)
Local Lemma no_touch_implies_peer_no_touch : forall g off acq sig ops,
  Forall (fun op => op_touches_local_off off op = false) ops ->
  peer_no_touch_before_g_rel g off acq sig ops = true.
Proof.
  intros g off acq sig ops Hall.
  induction ops as [|op rest IH]; [reflexivity |].
  inversion Hall as [|? ? Hop Hrest]; subst.
  destruct op; cbn [peer_no_touch_before_g_rel];
    try (rewrite Hop; cbn [andb]; apply IH; exact Hrest).
  destruct (scope_cross_gpu_validb sc && (peer =? g) && (sig ch <? ep)); [reflexivity | apply IH; exact Hrest].
Qed.

(** Helper: [peer_no_touch_before_g_rel] holds when [ops = pre ++ CSysAcquire ScopeSys g ch ep :: post]
    with [sig ch < ep] and no op in [pre] touches [off]. *)
Local Lemma no_touch_before_acquire_split : forall g off acq sig ch ep pre post,
  sig ch < ep ->
  Forall (fun op => op_touches_local_off off op = false) pre ->
  peer_no_touch_before_g_rel g off acq sig (pre ++ CSysAcquire ScopeSys g ch ep :: post) = true.
Proof.
  intros g off acq sig ch ep pre post Hlt Hall.
  induction pre as [|op rest IH]; cbn [app peer_no_touch_before_g_rel].
  - cbn [scope_cross_gpu_validb]. rewrite Nat.eqb_refl.
    replace (sig ch <? ep) with true by (symmetry; apply Nat.ltb_lt; exact Hlt).
    reflexivity.
  - inversion Hall as [|? ? Hop Hrest]; subst.
    destruct op; cbn [peer_no_touch_before_g_rel];
      try (rewrite Hop; cbn [andb]; apply IH; exact Hrest).
    destruct (scope_cross_gpu_validb sc && (peer =? g) && (sig ch0 <? ep0));
      [reflexivity | apply IH; exact Hrest].
Qed.

(** Helper: [has_acquire_before_exit] finds [CSysAcquire ScopeSys g ch ep] inside [map ... (seq 0 W)]. *)
Local Lemma has_acquire_before_exit_tail : forall W g ch ep pre post,
  g < W ->
  Forall (fun op => op <> CExit) pre ->
  has_acquire_before_exit g ch ep
    (pre ++ map (fun p => CSysAcquire ScopeSys p ch ep) (seq 0 W) ++ post) = true.
Proof.
  intros W g ch ep pre post Hg Hno_ex.
  rewrite has_acquire_before_exit_app by exact Hno_ex.
  rewrite has_acquire_before_exit_app.
  - rewrite has_acquire_in_seq by lia. rewrite !Bool.orb_true_r. reflexivity.
  - apply Forall_map, Forall_forall. intros; discriminate.
Qed.

(** Helper: [has_release_ge_le_rank] finds [CSysRelease ScopeSys ch ep] anywhere in a program. *)
Local Lemma has_release_in_prog : forall rank p ch ep pre post,
  has_release_ge_le_rank rank p ch ep (rank p ch ep)
    (pre ++ CSysRelease ScopeSys ch ep :: post) = true.
Proof.
  intros rank p ch ep pre post.
  rewrite has_release_ge_le_rank_app. cbn [has_release_ge_le_rank scope_cross_gpu_validb].
  rewrite Nat.eqb_refl, !Nat.leb_refl. rewrite Bool.orb_true_r. reflexivity.
Qed.

(** ** 5. Proved [ckir_program] Constructors for All 10 Collective Families + 4 Fused Skeletons *)

(** Reusable 1-sync completion + exit bracket: settle -> .sys release -> acquire all peers -> exit. *)
Definition ckir_sync_block (scope : settle_scope) (ch ep : nat) (g : gpu_id) : list ckir_op :=
  [CkGpuSettle scope;
   CkSysRelease g ch ep;
   CkPeerDispatch (fun p => [CkSysAcquire p ch ep])].

Definition ckir_sync_exit_block (scope : settle_scope) (ch ep : nat) (g : gpu_id) : list ckir_op :=
  ckir_sync_block scope ch ep g ++ [CkExit ep].

Definition ckir_hopper_sync_block (scope : settle_scope) (ch ep : nat) (g : gpu_id) : list ckir_op :=
  [CkAsyncProxyFence true;
   CkGpuSettle scope;
   CkSysRelease g ch ep;
   CkPeerDispatch (fun p => [CkSysAcquire p ch ep])].

(** *** 5.1 Byte-Copy Collectives (Arbitrary [byte_len >= 0], [N = 0] Certified No-Op) *)

(** 1. AllGather (byte-copy, 1-sync P2P push, arbitrary [total_bytes >= 0]). *)
Definition ckir_allgather_bytes (W total_bytes blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W total_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindAllGatherBytes (2 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkLocalCompute 1 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkRawBytes])]
       ++ ckir_sync_exit_block sc 0 1 g).

(** 2. AllToAll (byte-copy, fixed + varlen prefix-sum, 1-sync P2P push). *)
Definition ckir_alltoall_bytes (W max_bytes blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W max_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindAllToAllBytes (2 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkLocalCompute 1 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkRawBytes])]
       ++ ckir_sync_exit_block sc 0 1 g).

(** 2b. Variable-Length In-Kernel AllToAll (2-sync P2P push:
        Phase 0 pushes local [send_counts] row to every peer's [peer_metas[p][rank*W..]];
        Sync 1 settles + .sys releases/acquires ep1;
        Phase 1 computes prefix-sum offsets in registers and pushes payload to [peer_recvs[p]];
        Sync 2 exit bracket settles + .sys releases/acquires ep2 + exits). *)
Definition ckir_alltoall_varlen_bytes (W max_bytes blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W max_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindAllToAllVarlenBytes (3 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkLocalCompute 1 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkRawBytes])]
       ++ ckir_sync_block sc 0 1 g
       ++ [CkLocalCompute 2 g false;
           CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 2 g CkRawBytes])]
       ++ ckir_sync_exit_block sc 0 2 g).

(** 3. Broadcast (byte-copy, root pushes to all peers, 1-sync). *)
Definition ckir_broadcast_bytes (W total_bytes root blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W total_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindBroadcastBytes (2 * W) W 1)
    (fun g =>
       (if g =? root then
          [CkLocalCompute 0 0 false;
           CkLocalCompute 1 0 false;
           CkPeerDispatch (fun p => if p =? root then [] else [CkRemoteWrite p 1 0 CkRawBytes])]
        else [])
       ++ ckir_sync_exit_block sc 0 1 g).

(** 4. Scatter (byte-copy, root pushes disjoint shard to each peer, 1-sync). *)
Definition ckir_scatter_bytes (W shard_bytes root blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W shard_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindScatterBytes (2 * W) W 1)
    (fun g =>
       (if g =? root then
          [CkLocalCompute 0 0 false;
           CkLocalCompute 1 0 false;
           CkPeerDispatch (fun p => if p =? root then [] else [CkRemoteWrite p 1 0 CkRawBytes])]
        else [])
       ++ ckir_sync_exit_block sc 0 1 g).

(** 5. Gather (byte-copy, every rank pushes disjoint shard to root, 1-sync). *)
Definition ckir_gather_bytes (W shard_bytes root blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W shard_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindGatherBytes (2 * W) W 1)
    (fun g =>
       (if g =? root then
          [CkLocalCompute 0 g false; CkLocalCompute 1 g false]
        else
          [CkLocalCompute 0 g false; CkRemoteWrite root 1 g CkRawBytes])
       ++ ckir_sync_exit_block sc 0 1 g).

(** 6. P2P Exchange (byte-copy, pairwise/ring send to [send_peer g], 1-sync). *)
Definition ckir_p2p_exchange_bytes (W max_bytes blocks threads : nat)
    (send_peer : gpu_id -> gpu_id) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W max_bytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindP2PExchangeBytes (2 * W) W 1)
    (fun g =>
       let dst := send_peer g in
       [CkLocalCompute 0 g false]
       ++ (if dst =? g then [CkLocalCompute 1 g false]
           else [CkRemoteWrite dst 1 g CkRawBytes])
       ++ ckir_sync_exit_block sc 0 1 g).

(** *** 5.2 Typed Reductions ([f32|bf16|f16|i32|i64] x [sum|max|min]) *)

(** 7. Two-Shot Push AllReduce (2-sync P2P push, arbitrary [N >= 0]). *)
Definition ckir_allreduce (W N blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W N blocks threads dt rop fp16_max_abs false
       CkKindAllReduce (3 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g dt])]
       ++ ckir_sync_block sc 0 1 g
       ++ [CkLocalCompute 2 g false;
           CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 2 g dt])]
       ++ ckir_sync_exit_block sc 0 2 g).

(** 8. ReduceScatter (2-sync P2P push into owner staging + local reduce + exit bracket). *)
Definition ckir_reducescatter (W N blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W N blocks threads dt rop fp16_max_abs false
       CkKindReduceScatter (3 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g dt])]
       ++ ckir_sync_block sc 0 1 g
       ++ [CkLocalCompute 2 g false]
       ++ ckir_sync_exit_block sc 0 2 g).

(** 9. Reduce (2-sync P2P push to root staging + root local reduce + exit bracket). *)
Definition ckir_reduce (W N root blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W N blocks threads dt rop fp16_max_abs false
       CkKindReduce (3 * W) W 1)
    (fun g =>
       (if g =? root then [CkLocalCompute 0 g false]
        else [CkLocalCompute 0 g false; CkRemoteWrite root 1 g dt])
       ++ ckir_sync_block sc 0 1 g
       ++ (if g =? root then [CkLocalCompute 2 g false] else [])
       ++ ckir_sync_exit_block sc 0 2 g).

(** 10. Recursive-Doubling Hypercube Tree AllReduce ([W = 2^k, k >= 1], [CkRoundLoop]). *)
Definition ckir_tree_allreduce (k N blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z) : ckir_program :=
  let W := 2 ^ k in
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W N blocks threads dt rop fp16_max_abs false
       CkKindTreeAllReduce (k + 1) (k + 1) 1)
    (fun g =>
       [CkLocalCompute 0 0 false;
        CkGpuSettle sc;
        CkSysRelease g 0 1;
        CkRoundLoop k (fun s =>
          let peer := Nat.lxor g (2 ^ s) in
          [CkSysAcquire peer 0 (s + 1);
           CkRemoteAdd peer 0 s dt rop;
           CkGpuSettle sc;
           CkSysRelease g 0 (s + 2)]);
        CkRoundLoop k (fun s =>
          let peer := Nat.lxor g (2 ^ s) in
          [CkSysAcquire peer 0 (k + 1)]);
        CkExit (k + 1)]).

(** 11. Hopper TMA Async-Proxy Two-Shot AllReduce ([ck_is_hopper = true]). *)
Definition ckir_hopper_tma_allreduce (W N blocks threads : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max_abs : Z) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W N blocks threads dt rop fp16_max_abs true
       CkKindHopperTmaAllReduce (3 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g true;
        CkAsyncProxyFence true;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g dt])]
       ++ ckir_hopper_sync_block sc 0 1 g
       ++ [CkLocalCompute 2 g true;
           CkAsyncProxyFence true;
           CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 2 g dt])]
       ++ ckir_hopper_sync_block sc 0 2 g
       ++ [CkExit 2]).

(** *** 5.3 Fused Tile-Pipelined Skeletons ([CkTileLoop]) *)

(** 12. Fused Tile-Pipelined GEMM + ReduceScatter ([SettleCta], zero grid barrier). *)
Definition ckir_fused_gemm_rs (W tiles blocks threads : nat) (dt : ckir_dtype) : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec W tiles blocks threads dt CkSum 0%Z false
       CkKindFusedGemmRS (3 * tiles) tiles (tiles + 1))
    (fun g =>
       [CkTileLoop tiles
          (* owner_ops *)
          ([CkLocalCompute 1 0 false;
            CkGpuSettle SettleCta;
            CkSysRelease g 0 1;
            CkPeerDispatch (fun p => [CkSysAcquire p 0 1]);
            CkLocalCompute 2 0 false;
            CkPeerDispatch (fun p => [CkRemoteAdd p 1 0 dt CkSum])])
          (* non_owner_ops *)
          ([CkLocalCompute 1 0 false;
            CkGpuSettle SettleCta;
            CkSysRelease g 0 1])]
       ++ ckir_sync_exit_block SettleCta tiles 1 g).

(** 13. Fused Consumer-Pipelined AllGather + GEMM ([SettleCta], zero grid barrier). *)
Definition ckir_fused_allgather_gemm (W tiles blocks threads : nat) (dt : ckir_dtype) : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec W tiles blocks threads dt CkSum 0%Z false
       CkKindFusedAllGatherGemm (3 * tiles) tiles (tiles + 1))
    (fun g =>
       [CkTileLoop tiles
          (* owner_ops: produces row-tile [T + t] *)
          ([CkLocalCompute 1 0 false;
            CkGpuSettle SettleCta;
            CkSysRelease g 0 1])
          (* non_owner_ops: acquires tile [t], copies & runs local GEMM *)
          ([CkGpuSettle SettleCta;
            CkSysRelease g 0 1;
            CkPeerDispatch (fun p => [CkSysAcquire p 0 1]);
            CkPeerDispatch (fun p => [CkRemoteCopy p 1 0 dt]);
            CkLocalCompute 2 0 false])]
       ++ ckir_sync_exit_block SettleCta tiles 1 g).

(** 14. Fused GEMM + AllReduce + RMSNorm (2-sync P2P push). *)
Definition ckir_fused_gemm_ar_rmsnorm (W N blocks threads : nat) : ckir_program :=
  let sc := ckir_settle_scope_for_blocks blocks in
  mk_ckir_program
    (mk_ckir_kernel_spec W N blocks threads CkF32 CkSum 0%Z false
       CkKindFusedGemmARRmsNorm (3 * W) W 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkF32])]
       ++ ckir_sync_block sc 0 1 g
       ++ [CkLocalCompute 2 g false;
           CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 2 g CkF32])]
       ++ ckir_sync_exit_block sc 0 2 g).

(** 15. Fused Hopper WGMMA BF16 Tile-Pipelined GEMM + ReduceScatter ([SettleCta] + TMA drain). *)
Definition ckir_fused_hopper_wgmma_bf16 (W tiles blocks threads : nat) : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec W tiles blocks threads CkBF16 CkSum 0%Z true
       CkKindFusedHopperWgmmaBF16 (3 * tiles) tiles (tiles + 1))
    (fun g =>
       [CkTileLoop tiles
          (* owner_ops *)
          ([CkLocalCompute 1 0 true;
            CkAsyncProxyFence true;
            CkGpuSettle SettleCta;
            CkSysRelease g 0 1;
            CkPeerDispatch (fun p => [CkSysAcquire p 0 1]);
            CkLocalCompute 2 0 false;
            CkPeerDispatch (fun p => [CkRemoteAdd p 1 0 CkBF16 CkSum])])
          (* non_owner_ops *)
          ([CkLocalCompute 1 0 true;
            CkAsyncProxyFence true;
            CkGpuSettle SettleCta;
            CkSysRelease g 0 1])]
       ++ ckir_hopper_sync_block SettleCta tiles 1 g
       ++ [CkExit 1]).

(** ** 6. Symbolic [W >= 2] Verification Proofs for Collective Families *)

(** Helper: exact coarse-op stream of a peer-dispatch conditional push list. *)
Local Lemma erase_peer_push_writes : forall W stride buf slot dt g nr,
  erase_pure_ops
    (lower_ckir_op W stride 0 0 g nr
       (CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p buf slot dt]))) =
  concat
    (map (fun p => if p =? g then [] else [CRemoteWrite p slot (buf * stride + slot)])
         (seq 0 W)).
Proof.
  intros W stride buf slot dt g nr.
  cbn [lower_ckir_op].
  generalize (seq 0 W). intro ps.
  induction ps as [|p ps IH]; [reflexivity |].
  cbn [map concat]. rewrite erase_pure_ops_app, IH. f_equal.
  destruct (p =? g); [reflexivity |].
  cbn. unfold ckir_flat_slot. rewrite Nat.add_0_r. reflexivity.
Qed.

Local Lemma erase_peer_acquires : forall W stride ch ep g nr,
  erase_pure_ops
    (lower_ckir_op W stride 0 0 g nr
       (CkPeerDispatch (fun p => [CkSysAcquire p ch ep]))) =
  map (fun p => CSysAcquire ScopeSys p ch ep) (seq 0 W).
Proof.
  intros W stride ch ep g nr.
  cbn [lower_ckir_op].
  generalize (seq 0 W). intro ps.
  induction ps as [|p ps IH]; [reflexivity |].
  cbn [map]. rewrite erase_pure_ops_app, IH.
  cbn. reflexivity.
Qed.

Local Lemma erase_sync_exit_block : forall W stride sc ep g,
  erase_pure_ops (lower_ckir_ops_aux W stride 0 0 g (ckir_sync_exit_block sc 0 ep g)) =
  [CGpuSettle sc 0 (Nat.max 1 ep); CSysRelease ScopeSys 0 ep]
  ++ map (fun p => CSysAcquire ScopeSys p 0 ep) (seq 0 W)
  ++ [CExit].
Proof.
  intros W stride sc ep g.
  unfold ckir_sync_exit_block, ckir_sync_block.
  cbn [app lower_ckir_ops_aux].
  rewrite !erase_pure_ops_app.
  rewrite erase_peer_acquires.
  cbn [lower_ckir_op ckir_peek_next_rel pure_epoch_inc pure_addr_calc
       erase_pure_ops project_sync_op app].
  try rewrite <- app_assoc. reflexivity.
Qed.

Local Lemma erase_sync_block_app : forall W stride sc ep g rest,
  erase_pure_ops (lower_ckir_ops_aux W stride 0 0 g (ckir_sync_block sc 0 ep g ++ rest)) =
  [CGpuSettle sc 0 (Nat.max 1 ep); CSysRelease ScopeSys 0 ep]
  ++ map (fun p => CSysAcquire ScopeSys p 0 ep) (seq 0 W)
  ++ erase_pure_ops (lower_ckir_ops_aux W stride 0 0 g rest).
Proof.
  intros W stride sc ep g rest.
  unfold ckir_sync_block.
  cbn [app lower_ckir_ops_aux].
  rewrite !erase_pure_ops_app.
  rewrite erase_peer_acquires.
  cbn [lower_ckir_op ckir_peek_next_rel pure_epoch_inc pure_addr_calc
       erase_pure_ops project_sync_op app].
  try rewrite <- app_assoc. reflexivity.
Qed.

Local Lemma erase_hopper_sync_block_app : forall W stride sc ep g rest,
  erase_pure_ops (lower_ckir_ops_aux W stride 0 0 g (ckir_hopper_sync_block sc 0 ep g ++ rest)) =
  [CAsyncDrain; CGpuSettle sc 0 (Nat.max 1 ep); CSysRelease ScopeSys 0 ep]
  ++ map (fun p => CSysAcquire ScopeSys p 0 ep) (seq 0 W)
  ++ erase_pure_ops (lower_ckir_ops_aux W stride 0 0 g rest).
Proof.
  intros W stride sc ep g rest.
  unfold ckir_hopper_sync_block.
  cbn [app lower_ckir_ops_aux].
  rewrite !erase_pure_ops_app.
  rewrite erase_peer_acquires.
  cbn [lower_ckir_op ckir_peek_next_rel pure_epoch_inc pure_addr_calc
       erase_pure_ops project_sync_op app].
  try rewrite <- app_assoc. reflexivity.
Qed.

Local Lemma forall_in_concat_push : forall (P_op : coarse_op -> Prop) g slot dst start len,
  (forall p, start <= p < start + len -> p <> g -> P_op (CRemoteWrite p slot dst)) ->
  Forall P_op
    (concat (map (fun p => if p =? g then [] else [CRemoteWrite p slot dst]) (seq start len))).
Proof.
  intros P_op g slot dst start len Hp.
  apply Forall_forall. intros op Hin.
  apply in_concat in Hin as [l [Hl Hop]].
  apply in_map_iff in Hl as [p [<- Hp_in]].
  apply in_seq in Hp_in.
  destruct (Nat.eqb_spec p g) as [-> | Hne]; [contradiction |].
  cbn [In] in Hop. destruct Hop as [<- | []].
  apply Hp; assumption.
Qed.

(** Generic verification lemma for ALL 1-sync direct-push collectives
    (AllGather, AllToAll, Broadcast, Scatter, Gather, P2PExchange) across ALL [W >= 2]. *)
Local Lemma one_sync_push_protocol_ok : forall W S (sc : settle_scope)
    (local_ops remote_ops : nat -> list coarse_op),
  2 <= W -> 1 <= S ->
  (forall g, g < W ->
     Forall (fun op =>
       exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) false /\ dst < S) (local_ops g)) ->
  (forall g, g < W ->
     Forall (fun op =>
       exists peer lo dst,
         op = CRemoteWrite peer lo dst /\
         peer < W /\ peer <> g /\ lo < S /\ dst < S /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (local_ops peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (remote_ops peer) /\
         (forall q, q < W -> q <> g ->
            Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (remote_ops q)))
       (remote_ops g)) ->
  let progs :=
    map (fun g =>
           local_ops g ++ remote_ops g ++
           [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
           map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit])
        (seq 0 W) in
  mgpu_protocol_ok ckir_default_rank (mk_mgpu_protocol W S 1 progs) = true.
Proof.
  intros W S sc local_ops remote_ops HW HS Hloc Hrem progs.
  set (P := mk_mgpu_protocol W S 1 progs).
  assert (Hprog : forall g, g < W ->
    mp_prog P g =
    local_ops g ++ remote_ops g ++
    [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
  { intros g Hg. unfold mp_prog, P, progs; cbn.
    set (f := fun g0 =>
      local_ops g0 ++ remote_ops g0 ++
      [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
      map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
    change (nth g (map f (seq 0 W)) [] = f g).
    rewrite nth_indep with (d' := f 0) by (rewrite length_map, length_seq; exact Hg).
    rewrite map_nth, seq_nth by exact Hg. reflexivity. }
  assert (Hno_rread : forall g peer off, g < W ->
    Forall (fun op => op_remote_reads_target peer off op = false) (mp_prog P g)).
  { intros g peer off Hg. rewrite Hprog by exact Hg.
    repeat (apply Forall_app; split).
    - eapply Forall_impl; [| apply Hloc; exact Hg].
      intros op [dst [-> _]]. reflexivity.
    - eapply Forall_impl; [| apply Hrem; exact Hg].
      intros op [p [lo [dst [-> _]]]]. reflexivity.
    - repeat constructor.
    - apply Forall_map, Forall_forall. intros; reflexivity.
    - repeat constructor. }
  assert (Hrel1 : forall p, p < W ->
    has_release_ge_le_rank ckir_default_rank p 0 1 (ckir_default_rank p 0 1) (mp_prog P p) = true).
  { intros p Hp. rewrite Hprog by exact Hp.
    replace (local_ops p ++ remote_ops p ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++ [CExit])
      with ((local_ops p ++ remote_ops p ++ [CGpuSettle sc 0 1]) ++
            CSysRelease ScopeSys 0 1 ::
            (map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++ [CExit]))
      by (rewrite <- !app_assoc; reflexivity).
    apply has_release_in_prog. }
  assert (Hacq_ex : forall g p, g < W -> p < W ->
    has_acquire_before_exit g 0 1 (mp_prog P p) = true).
  { intros g p Hg Hp. rewrite Hprog by exact Hp.
    replace (local_ops p ++ remote_ops p ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++ [CExit])
      with ((local_ops p ++ remote_ops p ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1]) ++
            map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++ [CExit])
      by (rewrite <- !app_assoc; reflexivity).
    apply has_acquire_before_exit_tail; [exact Hg |].
    repeat (apply Forall_app; split).
    - eapply Forall_impl; [| apply Hloc; exact Hp]. intros op [dst [-> _]]. discriminate.
    - eapply Forall_impl; [| apply Hrem; exact Hp]. intros op [q [lo [dst [-> _]]]]. discriminate.
    - repeat constructor; discriminate. }
  change (mgpu_protocol_ok ckir_default_rank P = true).
  unfold mgpu_protocol_ok.
  replace (mp_world_size P) with W by reflexivity.
  replace (mp_buf_slots P) with S by reflexivity.
  replace (mp_num_channels P) with 1 by reflexivity.
  replace (length (mp_progs P)) with W by (unfold P, progs; cbn; rewrite length_map, length_seq; reflexivity).
  rewrite Nat.eqb_refl.
  replace (1 <=? W) with true by (symmetry; apply Nat.leb_le; lia).
  replace (1 <=? S) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [Nat.leb andb].
  apply forallb_forall. intros g Hin_g. apply in_seq in Hin_g.
  assert (Hg : g < W) by lia.
  rewrite Hprog by exact Hg.
  (* Step 1: local_ops *)
  assert (Hstep_loc : forall ops st rest,
    gcs_exited st = false -> gcs_dirty_async st = false ->
    Forall (fun op => exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) false /\ dst < S) ops ->
    exists st',
      check_gpu_ops P ckir_default_rank g st (ops ++ rest) = check_gpu_ops P ckir_default_rank g st' rest /\
      gcs_dirty_async st' = false /\ gcs_ep st' = gcs_ep st /\
      gcs_rank st' = gcs_rank st /\ gcs_acq st' = gcs_acq st /\ gcs_exited st' = false).
  { induction ops as [|op os IH]; intros st rest Hex Hda Hall.
    - exists st. repeat split; try reflexivity; assumption.
    - inversion Hall as [|? ? [dst [-> Hdst]] Hos]; subst.
      cbn [app check_gpu_ops forallb mp_buf_slots P]. rewrite Hex, Hda.
      replace (dst <? S) with true by (symmetry; apply Nat.ltb_lt; exact Hdst).
      cbn [andb orb negb].
      apply (IH (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
                rest eq_refl eq_refl Hos). }
  destruct (Hstep_loc (local_ops g) gcs_init
              (remote_ops g ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
               map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit])
              eq_refl eq_refl (Hloc g Hg))
    as [st1 [H1 [Hda1 [Hep1 [Hrk1 [Hacq1 Hex1]]]]]].
  rewrite H1.
  (* Step 2: remote_ops *)
  destruct (check_gpu_ops_remote_writes P ckir_default_rank g st1 (remote_ops g)
              ([CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
               map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit])
              Hex1 Hda1)
    as [st2 [H2 [Hda2 [Hep2 [Hrk2 [Hacq2 Hex2]]]]]].
  { eapply Forall_impl; [| apply Hrem; exact Hg].
    intros op [peer [lo [dst [-> [Hp [Hpg [Hlo [Hdst [Hnt1 [Hnt2 Hwaw]]]]]]]]]].
    exists peer, lo, dst. change (mp_world_size P) with W. change (mp_buf_slots P) with S.
    repeat split; try reflexivity; try assumption.
    - apply no_touch_implies_peer_no_touch. rewrite Hprog by exact Hp.
      repeat (apply Forall_app; split); try assumption;
        try (apply Forall_map, Forall_forall; intros; reflexivity);
        repeat constructor.
    - apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      apply forallb_forall. intros op0 Hop0.
      rewrite Hprog in Hop0 by lia.
      repeat match goal with
      | H0 : In op0 (_ ++ _) |- _ => apply in_app_or in H0; destruct H0 as [H0 | H0]
      end.
      + pose proof (proj1 (Forall_forall _ _) (Hloc q ltac:(lia)) op0 Hop0) as [d [-> _]]. reflexivity.
      + pose proof (proj1 (Forall_forall _ _) (Hwaw q ltac:(lia) n) op0 Hop0) as Hnw.
        rewrite Hnw. reflexivity.
      + cbn [In] in Hop0. intuition (subst; reflexivity).
      + apply in_map_iff in Hop0 as [p0 [<- _]]. reflexivity.
      + cbn [In] in Hop0. intuition (subst; reflexivity).
    - apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      apply no_remote_reads_implies_peer_no_remote_read.
      apply Hno_rread; lia.
    - cbn [app suffix_releases scope_cross_gpu_validb existsb].
      rewrite Hacq_ex by assumption. reflexivity. }
  rewrite H2.
  (* Step 3: CGpuSettle + CSysRelease + CSysAcquire all peers + CExit *)
  cbn [app check_gpu_ops]. rewrite Hex2, Hda2.
  change (mp_num_channels P) with 1.
  cbn [negb andb Nat.ltb check_gpu_ops scope_cross_gpu_validb Nat.eqb ckir_default_rank].
  rewrite Hep2, Hrk2, Hep1, Hrk1.
  cbn [gcs_exited gcs_settled_ch gcs_dirty_async gcs_acq gcs_ep gcs_rank gcs_init Nat.eqb Nat.ltb Nat.leb negb andb ckir_default_rank].
  replace (bool_upd1 (gcs_settled_ch st2) 0 true 0) with true by reflexivity. cbn [andb].
  match goal with
  | |- context [check_gpu_ops P ckir_default_rank g ?ST _] =>
      destruct (check_gpu_ops_seq_acquire_live P ckir_default_rank g 0 1 0 W ST [CExit]
                  eq_refl ltac:(cbn; lia) ltac:(lia) ltac:(cbn; lia)
                  (fun p Hp => Hrel1 p ltac:(lia)))
        as [st4 [H4 [Hda4 [_ [_ [Hex4 _]]]]]]
  end.
  rewrite H4. cbn [check_gpu_ops]. rewrite Hex4, Hda4. reflexivity.
Qed.

(** Generic verification lemma for ALL 2-sync direct-push collectives
    (AllReduce, ReduceScatter, Reduce, HopperTmaAllReduce, FusedGemmARRmsNorm)
    across ALL [W >= 2]. *)
Local Lemma two_sync_push_protocol_ok : forall W S (sc : settle_scope) (is_hopper : bool)
    (p0_loc p0_rem p1_loc p1_rem : nat -> list coarse_op),
  2 <= W -> 1 <= S ->
  (forall g, g < W ->
     Forall (fun op =>
       exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) is_hopper /\ dst < S) (p0_loc g)) ->
  (forall g, g < W ->
     Forall (fun op =>
       exists peer lo dst,
         op = CRemoteWrite peer lo dst /\
         peer < W /\ peer <> g /\ lo < S /\ dst < S /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (p0_loc peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (p0_rem peer) /\
         (forall q, q < W -> q <> g ->
            Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (p0_rem q) /\
            Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (p1_rem q)))
       (p0_rem g)) ->
  (forall g, g < W ->
     Forall (fun op =>
       exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) is_hopper /\ dst < S) (p1_loc g)) ->
  (forall g, g < W ->
     Forall (fun op =>
       exists peer lo dst,
         op = CRemoteWrite peer lo dst /\
         peer < W /\ peer <> g /\ lo < S /\ dst < S /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (p0_loc peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (p0_rem peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (p1_loc peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (p1_rem peer) /\
         (forall q, q < W -> q <> g ->
            Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (p0_rem q) /\
            Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (p1_rem q)))
       (p1_rem g)) ->
  let drain := if is_hopper then [CAsyncDrain] else [] in
  let progs :=
    map (fun g =>
           p0_loc g ++ drain ++ p0_rem g ++
           drain ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
           map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
           p1_loc g ++ drain ++ p1_rem g ++
           drain ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
           map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit])
        (seq 0 W) in
  mgpu_protocol_ok ckir_default_rank (mk_mgpu_protocol W S 1 progs) = true.
Proof.
  intros W S sc is_hopper p0_loc p0_rem p1_loc p1_rem HW HS Hloc0 Hrem0 Hloc1 Hrem1 drain progs.
  set (P := mk_mgpu_protocol W S 1 progs).
  assert (Hprog : forall g, g < W ->
    mp_prog P g =
    p0_loc g ++ drain ++ p0_rem g ++
    drain ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
    p1_loc g ++ drain ++ p1_rem g ++
    drain ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
    map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  { intros g Hg. unfold mp_prog, P, progs; cbn.
    set (f := fun g0 =>
      p0_loc g0 ++ drain ++ p0_rem g0 ++
      drain ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
      map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
      p1_loc g0 ++ drain ++ p1_rem g0 ++
      drain ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
      map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
    change (nth g (map f (seq 0 W)) [] = f g).
    rewrite nth_indep with (d' := f 0) by (rewrite length_map, length_seq; exact Hg).
    rewrite map_nth, seq_nth by exact Hg. reflexivity. }
  assert (Hdrain_no_rread : forall peer off,
    Forall (fun op => op_remote_reads_target peer off op = false) drain).
  { intros; unfold drain; destruct is_hopper; repeat constructor. }
  assert (Hdrain_no_touch : forall off,
    Forall (fun op => op_touches_local_off off op = false) drain).
  { intros; unfold drain; destruct is_hopper; repeat constructor. }
  assert (Hdrain_no_exit : Forall (fun op => op <> CExit) drain).
  { unfold drain; destruct is_hopper; repeat constructor; discriminate. }
  assert (Hno_rread : forall g peer off, g < W ->
    Forall (fun op => op_remote_reads_target peer off op = false) (mp_prog P g)).
  { intros g peer off Hg. rewrite Hprog by exact Hg.
    repeat (apply Forall_app; split); try apply Hdrain_no_rread;
      try (apply Forall_map, Forall_forall; intros; reflexivity);
      try repeat constructor.
    - eapply Forall_impl; [| apply Hloc0; exact Hg]. intros op [d [-> _]]. reflexivity.
    - eapply Forall_impl; [| apply Hrem0; exact Hg]. intros op [p [l [d [-> _]]]]. reflexivity.
    - eapply Forall_impl; [| apply Hloc1; exact Hg]. intros op [d [-> _]]. reflexivity.
    - eapply Forall_impl; [| apply Hrem1; exact Hg]. intros op [p [l [d [-> _]]]]. reflexivity. }
  assert (Hrel1 : forall p, p < W ->
    has_release_ge_le_rank ckir_default_rank p 0 1 (ckir_default_rank p 0 1) (mp_prog P p) = true).
  { intros p Hp. rewrite Hprog by exact Hp.
    replace (p0_loc p ++ drain ++ p0_rem p ++ drain ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             p1_loc p ++ drain ++ p1_rem p ++ drain ++
             [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
             map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit])
      with ((p0_loc p ++ drain ++ p0_rem p ++ drain ++ [CGpuSettle sc 0 1]) ++
            CSysRelease ScopeSys 0 1 ::
            (map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             p1_loc p ++ drain ++ p1_rem p ++ drain ++
             [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
             map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit]))
      by (rewrite <- !app_assoc; reflexivity).
    apply has_release_in_prog. }
  assert (Hrel2 : forall p, p < W ->
    has_release_ge_le_rank ckir_default_rank p 0 2 (ckir_default_rank p 0 2) (mp_prog P p) = true).
  { intros p Hp. rewrite Hprog by exact Hp.
    replace (p0_loc p ++ drain ++ p0_rem p ++ drain ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             p1_loc p ++ drain ++ p1_rem p ++ drain ++
             [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
             map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit])
      with ((p0_loc p ++ drain ++ p0_rem p ++ drain ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             p1_loc p ++ drain ++ p1_rem p ++ drain ++ [CGpuSettle sc 0 2]) ++
            CSysRelease ScopeSys 0 2 ::
            (map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit]))
      by (rewrite <- !app_assoc; reflexivity).
    apply has_release_in_prog. }
  assert (Hacq2_ex : forall g p, g < W -> p < W ->
    has_acquire_before_exit g 0 2 (mp_prog P p) = true).
  { intros g p Hg Hp. rewrite Hprog by exact Hp.
    replace (p0_loc p ++ drain ++ p0_rem p ++ drain ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             p1_loc p ++ drain ++ p1_rem p ++ drain ++
             [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
             map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit])
      with ((p0_loc p ++ drain ++ p0_rem p ++ drain ++
             [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
             map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 W) ++
             p1_loc p ++ drain ++ p1_rem p ++ drain ++
             [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2]) ++
            map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit])
      by (rewrite <- !app_assoc; reflexivity).
    apply has_acquire_before_exit_tail; [exact Hg |].
    repeat (apply Forall_app; split); try exact Hdrain_no_exit;
      try (apply Forall_map, Forall_forall; intros; discriminate);
      try (repeat constructor; discriminate).
    - eapply Forall_impl; [| apply Hloc0; exact Hp]. intros op [d [-> _]]. discriminate.
    - eapply Forall_impl; [| apply Hrem0; exact Hp]. intros op [q [l [d [-> _]]]]. discriminate.
    - eapply Forall_impl; [| apply Hloc1; exact Hp]. intros op [d [-> _]]. discriminate.
    - eapply Forall_impl; [| apply Hrem1; exact Hp]. intros op [q [l [d [-> _]]]]. discriminate. }
  assert (Hstep_loc_drain : forall g ops st rest,
    gcs_exited st = false -> gcs_dirty_async st = false ->
    Forall (fun op => exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) is_hopper /\ dst < S) ops ->
    exists st',
      check_gpu_ops P ckir_default_rank g st (ops ++ drain ++ rest) =
      check_gpu_ops P ckir_default_rank g st' rest /\
      gcs_dirty_async st' = false /\ gcs_ep st' = gcs_ep st /\
      gcs_rank st' = gcs_rank st /\ gcs_acq st' = gcs_acq st /\ gcs_exited st' = false).
  { intros g ops.
    assert (Hwalk : forall ops0 st rest,
      gcs_exited st = false ->
      (is_hopper = false -> gcs_dirty_async st = false) ->
      Forall (fun op => exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) is_hopper /\ dst < S) ops0 ->
      exists st',
        check_gpu_ops P ckir_default_rank g st (ops0 ++ rest) =
        check_gpu_ops P ckir_default_rank g st' rest /\
        (is_hopper = false -> gcs_dirty_async st' = false) /\
        gcs_ep st' = gcs_ep st /\ gcs_rank st' = gcs_rank st /\
        gcs_acq st' = gcs_acq st /\ gcs_exited st' = false).
    { induction ops0 as [|op os IH]; intros st rest Hex Hda Hall.
      - exists st. repeat split; try reflexivity; assumption.
      - inversion Hall as [|? ? [dst [-> Hdst]] Hos]; subst.
        cbn [app check_gpu_ops forallb mp_buf_slots P]. rewrite Hex.
        replace (dst <? S) with true by (symmetry; apply Nat.ltb_lt; exact Hdst).
        destruct is_hopper.
        + cbn [andb orb]. rewrite Bool.orb_true_r.
          apply (IH (mk_gpu_check_state true (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
                    rest eq_refl ltac:(discriminate) Hos).
        + rewrite Hda by reflexivity. cbn [andb orb negb].
          apply (IH (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
                    rest eq_refl ltac:(intros _; reflexivity) Hos). }
    intros st rest Hex Hda Hall.
    destruct (Hwalk ops st (drain ++ rest) Hex (fun _ => Hda) Hall)
      as [st1 [H1 [Hda1 [Hep1 [Hrk1 [Hacq1 Hex1]]]]]].
    rewrite H1. unfold drain. destruct is_hopper.
    - cbn [app check_gpu_ops]. rewrite Hex1.
      eexists; repeat split; try reflexivity; try assumption.
    - cbn [app]. exists st1. repeat split; try reflexivity; try assumption.
      apply Hda1; reflexivity. }
  assert (Hstep_drain_only : forall g st rest,
    gcs_exited st = false -> gcs_dirty_async st = false ->
    exists st',
      check_gpu_ops P ckir_default_rank g st (drain ++ rest) =
      check_gpu_ops P ckir_default_rank g st' rest /\
      gcs_dirty_async st' = false /\ gcs_ep st' = gcs_ep st /\
      gcs_rank st' = gcs_rank st /\ gcs_acq st' = gcs_acq st /\ gcs_exited st' = false).
  { intros g st rest Hex Hda. unfold drain. destruct is_hopper.
    - cbn [app check_gpu_ops]. rewrite Hex. eexists; repeat split; try reflexivity; assumption.
    - cbn [app]. exists st. repeat split; try reflexivity; assumption. }
  assert (Hsplit_acq1 : forall g p, g < W -> p < W ->
    exists pre_a post_a,
      mp_prog P p = pre_a ++ CSysAcquire ScopeSys g 0 1 :: post_a /\
      (forall off,
         Forall (fun op => op_touches_local_off off op = false) (p0_loc p) ->
         Forall (fun op => op_touches_local_off off op = false) (p0_rem p) ->
         Forall (fun op => op_touches_local_off off op = false) pre_a)).
  { intros g p Hg Hp.
    assert (Hseq_split : seq 0 W = seq 0 g ++ g :: seq (Datatypes.S g) (W - Datatypes.S g)).
    { replace W with (g + Datatypes.S (W - Datatypes.S g)) at 1 by lia.
      rewrite seq_app. cbn [seq]. reflexivity. }
    exists (p0_loc p ++ drain ++ p0_rem p ++ drain ++
            [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
            map (fun q => CSysAcquire ScopeSys q 0 1) (seq 0 g)),
           (map (fun q => CSysAcquire ScopeSys q 0 1) (seq (Datatypes.S g) (W - Datatypes.S g)) ++
            p1_loc p ++ drain ++ p1_rem p ++ drain ++
            [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
            map (fun q => CSysAcquire ScopeSys q 0 2) (seq 0 W) ++ [CExit]).
    split.
    - rewrite Hprog by exact Hp. rewrite Hseq_split.
      rewrite map_app. cbn [map]. rewrite <- !app_assoc. reflexivity.
    - intros off Ht0 Ht1.
      repeat (apply Forall_app; split); try assumption; try apply Hdrain_no_touch;
        try (apply Forall_map, Forall_forall; intros; reflexivity);
        repeat constructor. }
  assert (Hno_waw_all : forall g peer dst,
    g < W -> peer < W ->
    (forall q, q < W -> q <> g ->
       Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (p0_rem q) /\
       Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (p1_rem q)) ->
    forallb (fun q =>
      if q =? g then true
      else forallb (fun op0 => negb (op_remote_writes_target peer dst op0)) (mp_prog P q))
      (seq 0 W) = true).
  { intros g peer dst Hg Hp Hwaw.
    apply forallb_forall. intros q Hq. apply in_seq in Hq.
    destruct (Nat.eqb_spec q g); [reflexivity |].
    apply forallb_forall. intros op0 Hop0.
    rewrite Hprog in Hop0 by lia.
    destruct (Hwaw q ltac:(lia) n) as [Hw0 Hw1].
    repeat match goal with
    | H0 : In op0 (_ ++ _) |- _ => apply in_app_or in H0; destruct H0 as [H0 | H0]
    end;
      try (unfold drain in *; destruct is_hopper; cbn [In] in *; intuition (subst; reflexivity));
      try (apply in_map_iff in Hop0 as [x [<- _]]; reflexivity);
      try (cbn [In] in Hop0; intuition (subst; reflexivity)).
    - pose proof (proj1 (Forall_forall _ _) (Hloc0 q ltac:(lia)) op0 Hop0) as [d [-> _]]. reflexivity.
    - pose proof (proj1 (Forall_forall _ _) Hw0 op0 Hop0) as Hnw. rewrite Hnw. reflexivity.
    - pose proof (proj1 (Forall_forall _ _) (Hloc1 q ltac:(lia)) op0 Hop0) as [d [-> _]]. reflexivity.
    - pose proof (proj1 (Forall_forall _ _) Hw1 op0 Hop0) as Hnw. rewrite Hnw. reflexivity. }
  change (mgpu_protocol_ok ckir_default_rank P = true).
  unfold mgpu_protocol_ok.
  replace (mp_world_size P) with W by reflexivity.
  replace (mp_buf_slots P) with S by reflexivity.
  replace (mp_num_channels P) with 1 by reflexivity.
  replace (length (mp_progs P)) with W by (unfold P, progs; cbn; rewrite length_map, length_seq; reflexivity).
  rewrite Nat.eqb_refl.
  replace (1 <=? W) with true by (symmetry; apply Nat.leb_le; lia).
  replace (1 <=? S) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [Nat.leb andb].
  apply forallb_forall. intros g Hin_g. apply in_seq in Hin_g.
  assert (Hg : g < W) by lia.
  rewrite Hprog by exact Hg.
  set (s2_tail := [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
                  map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  set (p1r_tail := p1_rem g ++ drain ++ s2_tail).
  set (p1_tail := p1_loc g ++ drain ++ p1r_tail).
  set (s1_tail := [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
                  map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ p1_tail).
  set (p0r_tail := p0_rem g ++ drain ++ s1_tail).
  fold s2_tail p1r_tail p1_tail s1_tail p0r_tail.
  (* Phase 0 local + drain *)
  destruct (Hstep_loc_drain g (p0_loc g) gcs_init p0r_tail eq_refl eq_refl (Hloc0 g Hg))
    as [st1 [H1 [Hda1 [Hep1 [Hrk1 [Hacq1 Hex1]]]]]].
  rewrite H1.
  (* Phase 0 remote writes *)
  unfold p0r_tail.
  destruct (check_gpu_ops_remote_writes P ckir_default_rank g st1 (p0_rem g) (drain ++ s1_tail) Hex1 Hda1)
    as [st2 [H2 [Hda2 [Hep2 [Hrk2 [Hacq2 Hex2]]]]]].
  { eapply Forall_impl; [| apply Hrem0; exact Hg].
    intros op [peer [lo [dst [-> [Hp [Hpg [Hlo [Hdst [Hnt0 [Hnt1 Hwaw]]]]]]]]]].
    exists peer, lo, dst. change (mp_world_size P) with W. change (mp_buf_slots P) with S.
    repeat split; try reflexivity; try assumption.
    - destruct (Hsplit_acq1 g peer Hg Hp) as [pre_a [post_a [Hsp Hpre]]].
      rewrite Hsp. apply no_touch_before_acquire_split.
      + rewrite Hep1. cbn. lia.
      + apply Hpre; assumption.
    - apply Hno_waw_all; assumption.
    - apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      apply no_remote_reads_implies_peer_no_remote_read. apply Hno_rread; lia.
    - apply existsb_exists. exists (0, 2). split; [| apply Hacq2_ex; assumption].
      unfold s1_tail, p1_tail, p1r_tail, s2_tail.
      rewrite !suffix_releases_app.
      repeat match goal with
      | |- In (0, 2) (suffix_releases ([CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2]) ++ _) =>
          apply in_or_app; left
      | |- In (0, 2) (_ ++ _) =>
          apply in_or_app; right
      end.
      cbn [suffix_releases scope_cross_gpu_validb In].
      left. reflexivity. }
  rewrite H2.
  (* Sync 1: drain + settle + release 1 + acquire 1 *)
  destruct (Hstep_drain_only g st2 s1_tail Hex2 Hda2)
    as [st3 [H3 [Hda3 [Hep3 [Hrk3 [Hacq3 Hex3]]]]]].
  rewrite H3.
  unfold s1_tail.
  cbn [app check_gpu_ops]. rewrite Hex3, Hda3.
  change (mp_num_channels P) with 1.
  cbn [negb andb Nat.ltb check_gpu_ops scope_cross_gpu_validb Nat.eqb ckir_default_rank].
  rewrite Hep3, Hrk3, Hep2, Hrk2, Hep1, Hrk1.
  cbn [gcs_exited gcs_settled_ch gcs_dirty_async gcs_acq gcs_ep gcs_rank gcs_init Nat.eqb Nat.ltb Nat.leb negb andb ckir_default_rank].
  replace (bool_upd1 (gcs_settled_ch st3) 0 true 0) with true by reflexivity. cbn [andb].
  match goal with
  | |- context [check_gpu_ops P ckir_default_rank g ?ST _] =>
      destruct (check_gpu_ops_seq_acquire_live P ckir_default_rank g 0 1 0 W ST p1_tail
                  eq_refl ltac:(cbn; lia) ltac:(lia) ltac:(cbn; lia)
                  (fun p Hp => Hrel1 p ltac:(lia)))
        as [st5 [H5 [Hda5 [_ [Hep5 [Hex5 [_ [_ Hrk5]]]]]]]]
  end.
  rewrite H5.
  (* Phase 1 local + drain *)
  unfold p1_tail.
  destruct (Hstep_loc_drain g (p1_loc g) st5 p1r_tail Hex5 Hda5 (Hloc1 g Hg))
    as [st6 [H6 [Hda6 [Hep6 [Hrk6 [Hacq6 Hex6]]]]]].
  rewrite H6.
  (* Phase 1 remote writes *)
  unfold p1r_tail.
  destruct (check_gpu_ops_remote_writes P ckir_default_rank g st6 (p1_rem g) (drain ++ s2_tail) Hex6 Hda6)
    as [st7 [H7 [Hda7 [Hep7 [Hrk7 [Hacq7 Hex7]]]]]].
  { eapply Forall_impl; [| apply Hrem1; exact Hg].
    intros op [peer [lo [dst [-> [Hp [Hpg [Hlo [Hdst [Hnt0 [Hnt1 [Hnt2 [Hnt3 Hwaw]]]]]]]]]]]].
    exists peer, lo, dst. change (mp_world_size P) with W. change (mp_buf_slots P) with S.
    repeat split; try reflexivity; try assumption.
    - apply no_touch_implies_peer_no_touch. rewrite Hprog by exact Hp.
      repeat (apply Forall_app; split); try assumption; try apply Hdrain_no_touch;
        try (apply Forall_map, Forall_forall; intros; reflexivity);
        repeat constructor.
    - apply Hno_waw_all; assumption.
    - apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      apply no_remote_reads_implies_peer_no_remote_read. apply Hno_rread; lia.
    - apply existsb_exists. exists (0, 2). split; [| apply Hacq2_ex; assumption].
      unfold s2_tail.
      rewrite !suffix_releases_app.
      apply in_or_app; right.
      apply in_or_app; left.
      cbn [suffix_releases scope_cross_gpu_validb In]. left. reflexivity. }
  rewrite H7.
  (* Sync 2: drain + settle + release 2 + acquire 2 + CExit *)
  destruct (Hstep_drain_only g st7 s2_tail Hex7 Hda7)
    as [st8 [H8 [Hda8 [Hep8 [Hrk8 [Hacq8 Hex8]]]]]].
  rewrite H8.
  unfold s2_tail.
  cbn [app check_gpu_ops]. rewrite Hex8, Hda8.
  change (mp_num_channels P) with 1.
  cbn [negb andb Nat.ltb check_gpu_ops scope_cross_gpu_validb Nat.eqb ckir_default_rank].
  rewrite Hep8, Hrk8, Hep7, Hrk7, Hep6, Hrk6, Hep5.
  assert (Hrk5_le2 : gcs_rank st5 <= 2).
  { apply Hrk5; [cbn; lia | intros p _; unfold ckir_default_rank; lia]. }
  cbn [gcs_exited gcs_settled_ch gcs_dirty_async gcs_acq gcs_ep gcs_rank Nat.eqb Nat.ltb negb andb ckir_default_rank].
  replace (bool_upd1 (gcs_settled_ch st8) 0 true 0) with true by reflexivity.
  replace (nat_upd1 (fun _ : nat => 0) 0 1 0) with 1 by reflexivity.
  unfold ckir_default_rank at 1. cbn [Nat.add].
  replace (gcs_rank st5 <=? 2) with true by (symmetry; apply Nat.leb_le; exact Hrk5_le2).
  cbn [Nat.ltb andb].
  match goal with
  | |- context [check_gpu_ops P ckir_default_rank g ?ST _] =>
      destruct (check_gpu_ops_seq_acquire_live P ckir_default_rank g 0 2 0 W ST [CExit]
                  eq_refl ltac:(cbn; lia) ltac:(lia) ltac:(cbn; lia)
                  (fun p Hp => Hrel2 p ltac:(lia)))
        as [st10 [H10 [Hda10 [_ [_ [Hex10 _]]]]]]
  end.
  rewrite H10. cbn [check_gpu_ops]. rewrite Hex10, Hda10. cbn. reflexivity.
Qed.

(** *** Symbolic [ckir_ok = true] Theorems for ALL [W >= 2] *)

Local Ltac prove_shape_ok :=
  unfold ckir_spec_shape_ok, ckir_fp16_bound_ok;
  cbv beta zeta iota delta [ck_spec ck_world_size ck_blocks ck_threads ck_buf_slots
                       ck_buf_stride ck_num_channels ck_dtype ck_reduce_op
                       ck_kind ck_fp16_max_abs ckir_kind_is_reduction
                       ckir_allgather_bytes ckir_alltoall_bytes ckir_broadcast_bytes
                       ckir_scatter_bytes ckir_gather_bytes ckir_p2p_exchange_bytes];
  repeat match goal with
  | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
  | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
  | |- (_ <? _)%nat = true => apply Nat.ltb_lt; lia
  end; reflexivity.

Local Ltac prove_non_ibgda_p_m4 :=
  apply ckir_ibgda_p_m4_ok_non_ibgda;
  intros ? ?;
  cbn [ck_spec ck_rank_ops ck_world_size
       ckir_allgather_bytes ckir_alltoall_bytes ckir_alltoall_varlen_bytes
       ckir_broadcast_bytes ckir_scatter_bytes ckir_gather_bytes
       ckir_p2p_exchange_bytes ckir_allreduce ckir_reducescatter
       ckir_reduce ckir_hopper_tma_allreduce ckir_fused_gemm_ar_rmsnorm
       ckir_sync_exit_block ckir_sync_block ckir_hopper_sync_block app];
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b; cbn [app ckir_ops_non_ibgda ckir_op_non_ibgda]
  | |- _ /\ _ => split
  | |- forall _, _ < _ -> _ => intros ? ?
  | |- ckir_ops_non_ibgda _ _ => cbn [app ckir_ops_non_ibgda ckir_op_non_ibgda]
  | |- True => exact I
  end.

Local Lemma project_ckir_eq : forall K progs,
  (forall g, g < ck_world_size (ck_spec K) ->
     erase_pure_ops
       (lower_ckir_ops_aux (ck_world_size (ck_spec K)) (ck_buf_stride (ck_spec K)) 0 0 g (ck_rank_ops K g)) =
     progs g) ->
  project_emitted_to_cprog (ckir_to_emitted_program K) =
  mk_mgpu_protocol (ck_world_size (ck_spec K)) (ck_buf_slots (ck_spec K)) (ck_num_channels (ck_spec K))
    (map progs (seq 0 (ck_world_size (ck_spec K)))).
Proof.
  intros K progs Heq.
  unfold project_emitted_to_cprog, ckir_to_emitted_program; cbn.
  f_equal. rewrite map_map. apply map_ext_in. intros g Hin.
  apply in_seq in Hin.
  cbn [erase_pure_ops project_sync_op pure_addr_calc].
  apply Heq. lia.
Qed.

Theorem ckir_allgather_bytes_ok_all_W : forall W total_bytes blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_allgather_bytes W total_bytes blocks threads) = true.
Proof.
  intros W total_bytes blocks threads HW HB HT.
  apply ckir_ok_intro; [prove_shape_ok | prove_non_ibgda_p_m4 |].
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (loc := fun g => [CLocalPhase [] [g] (fun _ _ => g) false;
                        CLocalPhase [] [W + g] (fun _ _ => g) false]).
  set (rem := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
  erewrite project_ckir_eq with (progs := fun g =>
    loc g ++ rem g ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_allgather_bytes ck_world_size ck_buf_slots ck_num_channels].
    apply one_sync_push_protocol_ok; [exact HW | lia | |].
    + intros g Hg. unfold loc. repeat constructor; [exists g; split; [reflexivity | lia] | exists (W + g); split; [reflexivity | lia]].
    + intros g Hg. unfold rem. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (W + g). repeat split; try lia.
      * unfold loc. (repeat (apply Forall_nil || apply Forall_cons)); cbn [op_touches_local_off existsb orb];
          repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold rem. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
      * intros q Hq Hqg. unfold rem. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        destruct (Nat.eqb_spec r p); [destruct (Nat.eqb_spec (W + q) (W + g)); [lia | reflexivity] | reflexivity].
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_allgather_bytes ck_world_size ck_buf_stride app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_exit_block.
    cbn [lower_ckir_op pure_vec4_fma erase_pure_ops project_sync_op app].
    unfold loc, rem, sc, ckir_flat_slot.
    replace (0 * W + g + 0) with g by lia.
    replace (1 * W + g + 0) with (W + g) by lia.
    replace (1 * W + g) with (W + g) by lia.
    reflexivity.
Qed.

Theorem ckir_alltoall_bytes_ok_all_W : forall W max_bytes blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_alltoall_bytes W max_bytes blocks threads) = true.
Proof.
  intros W max_bytes blocks threads HW HB HT.
  exact (ckir_allgather_bytes_ok_all_W W max_bytes blocks threads HW HB HT).
Qed.

Theorem ckir_alltoall_varlen_bytes_ok : forall W max_bytes blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_alltoall_varlen_bytes W max_bytes blocks threads) = true.
Proof.
  intros W max_bytes blocks threads HW HB HT.
  apply ckir_ok_intro; [| prove_non_ibgda_p_m4 |].
  { unfold ckir_spec_shape_ok, ckir_fp16_bound_ok.
    cbn [ck_spec ckir_alltoall_varlen_bytes ck_world_size ck_blocks ck_threads
         ck_buf_slots ck_buf_stride ck_num_channels ck_dtype ck_reduce_op ck_kind
         ckir_kind_is_reduction].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity. }
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (p0l := fun g => [CLocalPhase [] [g] (fun _ _ => g) false;
                        CLocalPhase [] [W + g] (fun _ _ => g) false]).
  set (p0r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
  set (p1l := fun g => [CLocalPhase [] [2 * W + g] (fun _ _ => g) false]).
  set (p1r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (2 * W + g)]) (seq 0 W))).
  erewrite project_ckir_eq with (progs := fun g =>
    p0l g ++ [] ++ p0r g ++
    [] ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
    p1l g ++ [] ++ p1r g ++
    [] ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
    map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_alltoall_varlen_bytes ck_world_size ck_buf_slots ck_num_channels].
    apply (two_sync_push_protocol_ok W (3 * W) sc false p0l p0r p1l p1r); [exact HW | lia | | | |].
    + intros g Hg. unfold p0l. repeat constructor;
        [exists g; split; [reflexivity | lia] | exists (W + g); split; [reflexivity | lia]].
    + intros g Hg. unfold p0r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (W + g). repeat split; try lia.
      * unfold p0l. repeat (apply Forall_nil || apply Forall_cons); cbn [op_touches_local_off existsb orb];
          repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p1r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
    + intros g Hg. unfold p1l. repeat constructor. exists (2 * W + g). split; [reflexivity | lia].
    + intros g Hg. unfold p1r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (2 * W + g). repeat split; try lia.
      * unfold p0l. repeat (apply Forall_nil || apply Forall_cons); cbn [op_touches_local_off existsb orb];
          repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (2 * W + g)); [lia | reflexivity].
      * unfold p1l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (2 * W + g) (2 * W + p)); [lia | reflexivity].
      * unfold p1r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (2 * W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p1r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_alltoall_varlen_bytes ck_world_size ck_buf_stride app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_block_app.
    cbn [app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_exit_block.
    cbn [lower_ckir_op pure_vec4_fma erase_pure_ops project_sync_op app].
    unfold p0l, p0r, p1l, p1r, sc, ckir_flat_slot.
    replace (0 * W + g + 0) with g by lia.
    replace (1 * W + g + 0) with (W + g) by lia.
    replace (1 * W + g) with (W + g) by lia.
    replace (2 * W + g + 0) with (2 * W + g) by lia.
    replace (2 * W + g) with (2 * W + g) by lia.
    cbn [app]. reflexivity.
Qed.

Theorem ckir_broadcast_bytes_ok_all_W : forall W total_bytes root blocks threads,
  2 <= W -> root < W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_broadcast_bytes W total_bytes root blocks threads) = true.
Proof.
  intros W total_bytes root blocks threads HW Hroot HB HT.
  apply ckir_ok_intro; [prove_shape_ok | prove_non_ibgda_p_m4 |].
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (loc := fun g => if g =? root then
                         [CLocalPhase [] [0] (fun _ _ => g) false;
                          CLocalPhase [] [W] (fun _ _ => g) false]
                       else []).
  set (rem := fun g => if g =? root then
                         concat (map (fun p => if p =? root then [] else [CRemoteWrite p 0 W]) (seq 0 W))
                       else []).
  erewrite project_ckir_eq with (progs := fun g =>
    loc g ++ rem g ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_broadcast_bytes ck_world_size ck_buf_slots ck_num_channels].
    apply one_sync_push_protocol_ok; [exact HW | lia | |].
    + intros g Hg. unfold loc. destruct (g =? root); [| constructor].
      repeat constructor; [exists 0; split; [reflexivity | lia] | exists W; split; [reflexivity | lia]].
    + intros g Hg. unfold rem. destruct (Nat.eqb_spec g root) as [-> | _]; [| constructor].
      apply forall_in_concat_push. intros p Hp Hpr.
      exists p, 0, W. repeat split; try lia.
      * unfold loc. destruct (Nat.eqb_spec p root); [lia | constructor].
      * unfold rem. destruct (Nat.eqb_spec p root); [lia | constructor].
      * intros q Hq Hqr. unfold rem. destruct (Nat.eqb_spec q root); [lia | constructor].
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_broadcast_bytes ck_world_size ck_buf_stride].
    destruct (Nat.eqb_spec g root) as [-> | Hne].
    + cbn [app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_exit_block.
      cbn [lower_ckir_op pure_vec4_fma erase_pure_ops project_sync_op app].
      unfold loc, rem, sc, ckir_flat_slot. rewrite Nat.eqb_refl.
      replace (0 * W + 0 + 0) with 0 by lia.
      replace (1 * W + 0 + 0) with W by lia.
      replace (1 * W + 0) with W by lia.
      reflexivity.
    + unfold loc, rem, sc. rewrite (proj2 (Nat.eqb_neq _ _) Hne).
      cbn [app]. rewrite erase_sync_exit_block. reflexivity.
Qed.

Theorem ckir_scatter_bytes_ok_all_W : forall W shard_bytes root blocks threads,
  2 <= W -> root < W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_scatter_bytes W shard_bytes root blocks threads) = true.
Proof.
  intros W shard_bytes root blocks threads HW Hroot HB HT.
  exact (ckir_broadcast_bytes_ok_all_W W shard_bytes root blocks threads HW Hroot HB HT).
Qed.

Theorem ckir_gather_bytes_ok_all_W : forall W shard_bytes root blocks threads,
  2 <= W -> root < W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_gather_bytes W shard_bytes root blocks threads) = true.
Proof.
  intros W shard_bytes root blocks threads HW Hroot HB HT.
  apply ckir_ok_intro; [prove_shape_ok | prove_non_ibgda_p_m4 |].
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (loc := fun g => if g =? root then
                         [CLocalPhase [] [g] (fun _ _ => g) false;
                          CLocalPhase [] [W + g] (fun _ _ => g) false]
                       else [CLocalPhase [] [g] (fun _ _ => g) false]).
  set (rem := fun g => if g =? root then [] else [CRemoteWrite root g (W + g)]).
  erewrite project_ckir_eq with (progs := fun g =>
    loc g ++ rem g ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_gather_bytes ck_world_size ck_buf_slots ck_num_channels].
    apply one_sync_push_protocol_ok; [exact HW | lia | |].
    + intros g Hg. unfold loc. destruct (g =? root);
        repeat constructor; try (exists g; split; [reflexivity | lia]);
        exists (W + g); split; [reflexivity | lia].
    + intros g Hg. unfold rem. destruct (Nat.eqb_spec g root) as [-> | Hgr]; [constructor |].
      constructor; [| constructor].
      exists root, g, (W + g). repeat split; try lia.
      * unfold loc. rewrite Nat.eqb_refl.
        (repeat (apply Forall_nil || apply Forall_cons)); cbn [op_touches_local_off existsb orb];
          repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold rem. rewrite Nat.eqb_refl. constructor.
      * intros q Hq Hqg. unfold rem. destruct (q =? root); [constructor |].
        constructor; [| constructor]. cbn [op_remote_writes_target].
        destruct (Nat.eqb_spec root root); [destruct (Nat.eqb_spec (W + q) (W + g)); [lia | reflexivity] | reflexivity].
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_gather_bytes ck_world_size ck_buf_stride].
    destruct (Nat.eqb_spec g root) as [-> | Hne]; unfold loc, rem, sc.
    + rewrite Nat.eqb_refl. cbn [app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_sync_exit_block.
      cbn [lower_ckir_op pure_vec4_fma pure_addr_calc erase_pure_ops project_sync_op app].
      unfold ckir_flat_slot.
      replace (0 * W + root + 0) with root by lia.
      replace (1 * W + root + 0) with (W + root) by lia.
      reflexivity.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn [app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_sync_exit_block.
      cbn [lower_ckir_op pure_vec4_fma pure_addr_calc erase_pure_ops project_sync_op app].
      unfold ckir_flat_slot.
      replace (0 * W + g + 0) with g by lia.
      replace (1 * W + g + 0) with (W + g) by lia.
      reflexivity.
Qed.

Theorem ckir_p2p_exchange_bytes_ok_all_W : forall W max_bytes blocks threads send_peer,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  (forall g, g < W -> send_peer g < W) ->
  ckir_ok (ckir_p2p_exchange_bytes W max_bytes blocks threads send_peer) = true.
Proof.
  intros W max_bytes blocks threads send_peer HW HB HT Hsp.
  apply ckir_ok_intro; [prove_shape_ok | prove_non_ibgda_p_m4 |].
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (loc := fun g => if send_peer g =? g then
                         [CLocalPhase [] [g] (fun _ _ => g) false;
                          CLocalPhase [] [W + g] (fun _ _ => g) false]
                       else [CLocalPhase [] [g] (fun _ _ => g) false]).
  set (rem := fun g => if send_peer g =? g then [] else [CRemoteWrite (send_peer g) g (W + g)]).
  erewrite project_ckir_eq with (progs := fun g =>
    loc g ++ rem g ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_p2p_exchange_bytes ck_world_size ck_buf_slots ck_num_channels].
    apply one_sync_push_protocol_ok; [exact HW | lia | |].
    + intros g Hg. unfold loc. destruct (send_peer g =? g);
        repeat constructor; try (exists g; split; [reflexivity | lia]);
        exists (W + g); split; [reflexivity | lia].
    + intros g Hg. unfold rem. destruct (Nat.eqb_spec (send_peer g) g) as [Heq | Hne]; [constructor |].
      constructor; [| constructor].
      exists (send_peer g), g, (W + g). repeat split; try (apply Hsp; exact Hg); try lia.
      * pose proof (Hsp g Hg). unfold loc. destruct (send_peer (send_peer g) =? send_peer g);
          (repeat (apply Forall_nil || apply Forall_cons)); cbn [op_touches_local_off existsb orb];
          repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold rem. destruct (send_peer (send_peer g) =? send_peer g); [constructor |].
        constructor; [| constructor]. cbn [op_touches_local_off].
        destruct (Nat.eqb_spec (send_peer g) (W + g)); [pose proof (Hsp g Hg); lia | reflexivity].
      * intros q Hq Hqg. unfold rem. destruct (send_peer q =? q); [constructor |].
        constructor; [| constructor]. cbn [op_remote_writes_target].
        destruct (Nat.eqb_spec (send_peer q) (send_peer g));
          [destruct (Nat.eqb_spec (W + q) (W + g)); [lia | reflexivity] | reflexivity].
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_p2p_exchange_bytes ck_world_size ck_buf_stride].
    destruct (Nat.eqb_spec (send_peer g) g) as [Heq | Hne];
      unfold loc, rem, sc;
      [rewrite (proj2 (Nat.eqb_eq _ _) Heq) | rewrite (proj2 (Nat.eqb_neq _ _) Hne)];
      cbn [app lower_ckir_ops_aux];
      rewrite !erase_pure_ops_app, erase_sync_exit_block;
      cbn [lower_ckir_op pure_vec4_fma pure_addr_calc erase_pure_ops project_sync_op app];
      unfold ckir_flat_slot;
      replace (0 * W + g + 0) with g by lia;
      replace (1 * W + g + 0) with (W + g) by lia;
      reflexivity.
Qed.

Theorem ckir_allreduce_ok_all_W : forall W N blocks threads dt rop max_abs,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_fp16_bound_ok (ck_spec (ckir_allreduce W N blocks threads dt rop max_abs)) = true ->
  ckir_ok (ckir_allreduce W N blocks threads dt rop max_abs) = true.
Proof.
  intros W N blocks threads dt rop max_abs HW HB HT Hfp16.
  apply ckir_ok_intro; [| prove_non_ibgda_p_m4 |].
  { unfold ckir_spec_shape_ok. rewrite Hfp16. cbn [ck_spec ckir_allreduce ck_world_size ck_blocks ck_threads ck_buf_slots ck_buf_stride ck_num_channels].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity. }
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (p0l := fun g => [CLocalPhase [] [g] (fun _ _ => g) false]).
  set (p0r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
  set (p1l := fun g => [CLocalPhase [] [2 * W + g] (fun _ _ => g) false]).
  set (p1r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (2 * W + g)]) (seq 0 W))).
  erewrite project_ckir_eq with (progs := fun g =>
    p0l g ++ [] ++ p0r g ++
    [] ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
    p1l g ++ [] ++ p1r g ++
    [] ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
    map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_allreduce ck_world_size ck_buf_slots ck_num_channels].
    apply (two_sync_push_protocol_ok W (3 * W) sc false p0l p0r p1l p1r); [exact HW | lia | | | |].
    + intros g Hg. unfold p0l. repeat constructor. exists g. split; [reflexivity | lia].
    + intros g Hg. unfold p0r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (W + g). repeat split; try lia.
      * unfold p0l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (W + g) p); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p1r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
    + intros g Hg. unfold p1l. repeat constructor. exists (2 * W + g). split; [reflexivity | lia].
    + intros g Hg. unfold p1r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (2 * W + g). repeat split; try lia.
      * unfold p0l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (2 * W + g) p); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (2 * W + g)); [lia | reflexivity].
      * unfold p1l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (2 * W + g) (2 * W + p)); [lia | reflexivity].
      * unfold p1r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (2 * W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p1r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_allreduce ck_world_size ck_buf_stride app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_block_app.
    cbn [app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_exit_block.
    cbn [lower_ckir_op pure_vec4_fma erase_pure_ops project_sync_op app].
    unfold p0l, p0r, p1l, p1r, sc, ckir_flat_slot.
    replace (0 * W + g + 0) with g by lia.
    replace (1 * W + g) with (W + g) by lia.
    replace (2 * W + g + 0) with (2 * W + g) by lia.
    cbn [app]. reflexivity.
Qed.

Theorem ckir_reducescatter_ok_all_W : forall W N blocks threads dt rop max_abs,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_fp16_bound_ok (ck_spec (ckir_reducescatter W N blocks threads dt rop max_abs)) = true ->
  ckir_ok (ckir_reducescatter W N blocks threads dt rop max_abs) = true.
Proof.
  intros W N blocks threads dt rop max_abs HW HB HT Hfp16.
  apply ckir_ok_intro; [| prove_non_ibgda_p_m4 |].
  { unfold ckir_spec_shape_ok. rewrite Hfp16.
    cbn [ck_spec ckir_reducescatter ckir_reduce ckir_hopper_tma_allreduce
         ck_world_size ck_blocks ck_threads ck_buf_slots ck_buf_stride ck_num_channels].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity. }
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (p0l := fun g => [CLocalPhase [] [g] (fun _ _ => g) false]).
  set (p0r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
  set (p1l := fun g => [CLocalPhase [] [2 * W + g] (fun _ _ => g) false]).
  set (p1r := fun _ : nat => ([] : list coarse_op)).
  erewrite project_ckir_eq with (progs := fun g =>
    p0l g ++ [] ++ p0r g ++
    [] ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
    p1l g ++ [] ++ p1r g ++
    [] ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
    map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_reducescatter ck_world_size ck_buf_slots ck_num_channels].
    apply (two_sync_push_protocol_ok W (3 * W) sc false p0l p0r p1l p1r); [exact HW | lia | | | |].
    + intros g Hg. unfold p0l. repeat constructor. exists g. split; [reflexivity | lia].
    + intros g Hg. unfold p0r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (W + g). repeat split; try lia.
      * unfold p0l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (W + g) p); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * constructor.
    + intros g Hg. unfold p1l. repeat constructor. exists (2 * W + g). split; [reflexivity | lia].
    + intros g Hg. constructor.
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_reducescatter ck_world_size ck_buf_stride app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_sync_block_app.
    cbn [app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_sync_exit_block.
    cbn [lower_ckir_op pure_vec4_fma erase_pure_ops project_sync_op app].
    unfold p0l, p0r, p1l, p1r, sc, ckir_flat_slot.
    replace (0 * W + g + 0) with g by lia.
    replace (1 * W + g) with (W + g) by lia.
    replace (2 * W + g + 0) with (2 * W + g) by lia.
    cbn [app]. reflexivity.
Qed.

Theorem ckir_reduce_ok_all_W : forall W N root blocks threads dt rop max_abs,
  2 <= W -> root < W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_fp16_bound_ok (ck_spec (ckir_reduce W N root blocks threads dt rop max_abs)) = true ->
  ckir_ok (ckir_reduce W N root blocks threads dt rop max_abs) = true.
Proof.
  intros W N root blocks threads dt rop max_abs HW Hroot HB HT Hfp16.
  apply ckir_ok_intro; [| prove_non_ibgda_p_m4 |].
  { unfold ckir_spec_shape_ok. rewrite Hfp16.
    cbn [ck_spec ckir_reducescatter ckir_reduce ckir_hopper_tma_allreduce
         ck_world_size ck_blocks ck_threads ck_buf_slots ck_buf_stride ck_num_channels].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity. }
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (p0l := fun g => [CLocalPhase [] [g] (fun _ _ => g) false]).
  set (p0r := fun g => if g =? root then [] else [CRemoteWrite root g (W + g)]).
  set (p1l := fun g => if g =? root then [CLocalPhase [] [2 * W + g] (fun _ _ => g) false] else []).
  set (p1r := fun _ : nat => ([] : list coarse_op)).
  erewrite project_ckir_eq with (progs := fun g =>
    p0l g ++ [] ++ p0r g ++
    [] ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
    p1l g ++ [] ++ p1r g ++
    [] ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
    map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_reduce ck_world_size ck_buf_slots ck_num_channels].
    apply (two_sync_push_protocol_ok W (3 * W) sc false p0l p0r p1l p1r); [exact HW | lia | | | |].
    + intros g Hg. unfold p0l. repeat constructor. exists g. split; [reflexivity | lia].
    + intros g Hg. unfold p0r. destruct (Nat.eqb_spec g root) as [-> | Hgr]; [constructor |].
      constructor; [| constructor].
      exists root, g, (W + g). repeat split; try lia.
      * unfold p0l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (W + g) root); [lia | reflexivity].
      * unfold p0r. rewrite Nat.eqb_refl. constructor.
      * unfold p0r. destruct (q =? root); [constructor |].
        constructor; [| constructor]. cbn [op_remote_writes_target].
        destruct (Nat.eqb_spec root root); [destruct (Nat.eqb_spec (W + q) (W + g)); [lia | reflexivity] | reflexivity].
      * constructor.
    + intros g Hg. unfold p1l. destruct (g =? root); [| constructor].
      repeat constructor. exists (2 * W + g). split; [reflexivity | lia].
    + intros g Hg. constructor.
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_reduce ck_world_size ck_buf_stride].
    destruct (Nat.eqb_spec g root) as [-> | Hne]; unfold p0l, p0r, p1l, p1r, sc.
    + rewrite Nat.eqb_refl. cbn [app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_sync_block_app.
      cbn [app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_sync_exit_block.
      cbn [lower_ckir_op pure_vec4_fma pure_addr_calc erase_pure_ops project_sync_op app].
      unfold ckir_flat_slot.
      replace (0 * W + root + 0) with root by lia.
      replace (2 * W + root + 0) with (2 * W + root) by lia.
      reflexivity.
    + rewrite (proj2 (Nat.eqb_neq _ _) Hne). cbn [app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_sync_block_app.
      cbn [app lower_ckir_ops_aux].
      rewrite erase_sync_exit_block.
      cbn [lower_ckir_op pure_vec4_fma pure_addr_calc erase_pure_ops project_sync_op app].
      unfold ckir_flat_slot.
      replace (0 * W + g + 0) with g by lia.
      replace (1 * W + g + 0) with (W + g) by lia.
      reflexivity.
Qed.

Theorem ckir_hopper_tma_allreduce_ok_all_W : forall W N blocks threads dt rop max_abs,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_fp16_bound_ok (ck_spec (ckir_hopper_tma_allreduce W N blocks threads dt rop max_abs)) = true ->
  ckir_ok (ckir_hopper_tma_allreduce W N blocks threads dt rop max_abs) = true.
Proof.
  intros W N blocks threads dt rop max_abs HW HB HT Hfp16.
  apply ckir_ok_intro; [| prove_non_ibgda_p_m4 |].
  { unfold ckir_spec_shape_ok. rewrite Hfp16.
    cbn [ck_spec ckir_reducescatter ckir_reduce ckir_hopper_tma_allreduce
         ck_world_size ck_blocks ck_threads ck_buf_slots ck_buf_stride ck_num_channels].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity. }
  set (sc := ckir_settle_scope_for_blocks blocks).
  set (p0l := fun g => [CLocalPhase [] [g] (fun _ _ => g) true]).
  set (p0r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
  set (p1l := fun g => [CLocalPhase [] [2 * W + g] (fun _ _ => g) true]).
  set (p1r := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (2 * W + g)]) (seq 0 W))).
  erewrite project_ckir_eq with (progs := fun g =>
    p0l g ++ [CAsyncDrain] ++ p0r g ++
    [CAsyncDrain] ++ [CGpuSettle sc 0 1; CSysRelease ScopeSys 0 1] ++
    map (fun p => CSysAcquire ScopeSys p 0 1) (seq 0 W) ++
    p1l g ++ [CAsyncDrain] ++ p1r g ++
    [CAsyncDrain] ++ [CGpuSettle sc 0 2; CSysRelease ScopeSys 0 2] ++
    map (fun p => CSysAcquire ScopeSys p 0 2) (seq 0 W) ++ [CExit]).
  - cbn [ck_spec ckir_hopper_tma_allreduce ck_world_size ck_buf_slots ck_num_channels].
    apply (two_sync_push_protocol_ok W (3 * W) sc true p0l p0r p1l p1r); [exact HW | lia | | | |].
    + intros g Hg. unfold p0l. repeat constructor. exists g. split; [reflexivity | lia].
    + intros g Hg. unfold p0r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (W + g). repeat split; try lia.
      * unfold p0l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (W + g) p); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p1r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
    + intros g Hg. unfold p1l. repeat constructor. exists (2 * W + g). split; [reflexivity | lia].
    + intros g Hg. unfold p1r. apply forall_in_concat_push. intros p Hp Hpg.
      exists p, g, (2 * W + g). repeat split; try lia.
      * unfold p0l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (2 * W + g) p); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (2 * W + g)); [lia | reflexivity].
      * unfold p1l. repeat constructor. cbn [op_touches_local_off existsb orb].
        destruct (Nat.eqb_spec (2 * W + g) (2 * W + p)); [lia | reflexivity].
      * unfold p1r. apply forall_in_concat_push. intros q Hq Hqp.
        cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (2 * W + g)); [lia | reflexivity].
      * unfold p0r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
      * unfold p1r. apply forall_in_concat_push. intros r Hr Hrq.
        cbn [op_remote_writes_target].
        repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
  - intros g Hg.
    cbn [ck_spec ck_rank_ops ckir_hopper_tma_allreduce ck_world_size ck_buf_stride app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_hopper_sync_block_app.
    cbn [app lower_ckir_ops_aux].
    rewrite !erase_pure_ops_app, erase_peer_push_writes, erase_hopper_sync_block_app.
    cbn [lower_ckir_ops_aux lower_ckir_op pure_vec4_fma erase_pure_ops project_sync_op app].
    unfold p0l, p0r, p1l, p1r, sc, ckir_flat_slot.
    replace (0 * W + g + 0) with g by lia.
    replace (1 * W + g) with (W + g) by lia.
    replace (2 * W + g + 0) with (2 * W + g) by lia.
    cbn [app]. reflexivity.
Qed.

Theorem ckir_fused_gemm_ar_rmsnorm_ok_all_W : forall W N blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_fused_gemm_ar_rmsnorm W N blocks threads) = true.
Proof.
  intros W N blocks threads HW HB HT.
  exact (ckir_allreduce_ok_all_W W N blocks threads CkF32 CkSum 0%Z HW HB HT eq_refl).
Qed.

(** *** Concrete Verification Theorems ([W = 2, 4, 8], Zero-Length [N = 0], Tree & Fused Tile Loops) *)

Theorem ckir_allgather_bytes_zero_len_ok :
  ckir_ok (ckir_allgather_bytes 2 0 1 128) = true /\
  ckir_ok (ckir_allgather_bytes 4 0 4 256) = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ckir_tree_allreduce_ok_w2_w4_w8 :
  ckir_ok (ckir_tree_allreduce 1 1024 4 256 CkF32 CkSum 0%Z) = true /\
  ckir_ok (ckir_tree_allreduce 2 1024 4 256 CkBF16 CkMax 0%Z) = true /\
  ckir_ok (ckir_tree_allreduce 3 1024 4 256 CkI64 CkMin 0%Z) = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem ckir_fused_gemm_rs_ok_w2_w4 :
  ckir_ok (ckir_fused_gemm_rs 2 4 8 128 CkF32) = true /\
  ckir_ok (ckir_fused_gemm_rs 4 4 16 128 CkBF16) = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ckir_fused_allgather_gemm_ok_w2_w4 :
  ckir_ok (ckir_fused_allgather_gemm 2 4 8 128 CkF32) = true /\
  ckir_ok (ckir_fused_allgather_gemm 4 4 16 128 CkBF16) = true.
Proof. split; vm_compute; reflexivity. Qed.

Theorem ckir_fused_hopper_wgmma_bf16_ok_w2_w4 :
  ckir_ok (ckir_fused_hopper_wgmma_bf16 2 4 8 128) = true /\
  ckir_ok (ckir_fused_hopper_wgmma_bf16 4 4 16 128) = true.
Proof. split; vm_compute; reflexivity. Qed.

(** ** 7. Executable Negative Controls *)

(** Negative Control 1: Dropped [CkGpuSettle] before [.sys] release -> rejected! *)
Definition ckir_bad_dropped_settle : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec 2 1024 4 256 CkRawBytes CkSum 0%Z false
       CkKindAllGatherBytes 4 2 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkRawBytes]);
        (* MISSING CkGpuSettle! *)
        CkSysRelease g 0 1;
        CkPeerDispatch (fun p => [CkSysAcquire p 0 1]);
        CkExit 1]).

Theorem ckir_neg_dropped_settle_rejected :
  ckir_ok ckir_bad_dropped_settle = false.
Proof. vm_compute; reflexivity. Qed.

(** Negative Control 2: [.gpu] scope release instead of [.sys] -> rejected! *)
Definition ckir_bad_gpu_scope : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec 2 1024 4 256 CkRawBytes CkSum 0%Z false
       CkKindAllGatherBytes 4 2 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkRawBytes]);
        CkGpuSettle SettleGrid;
        CkScopedRelease ScopeGpu g 0 1;
        CkPeerDispatch (fun p => [CkSysAcquire p 0 1]);
        CkExit 1]).

Theorem ckir_neg_gpu_scope_rejected :
  ckir_ok ckir_bad_gpu_scope = false.
Proof. vm_compute; reflexivity. Qed.

(** Negative Control 3: Dropped exit bracket (no release/acquire after remote write) -> rejected! *)
Definition ckir_bad_dropped_exit_bracket : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec 2 1024 4 256 CkRawBytes CkSum 0%Z false
       CkKindAllGatherBytes 4 2 1)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkRemoteWrite p 1 g CkRawBytes]);
        (* MISSING sync/exit bracket! *)
        CkExit 1]).

Theorem ckir_neg_dropped_exit_bracket_rejected :
  ckir_ok ckir_bad_dropped_exit_bracket = false.
Proof. vm_compute; reflexivity. Qed.

(** Negative Control 4: FP16 [W = 4, S = 65489] rounding-overflow -> rejected! *)
Theorem ckir_neg_fp16_w4_overflow_rejected :
  ckir_ok (ckir_allreduce 4 1024 4 256 CkF16 CkSum 65489%Z) = false.
Proof. vm_compute; reflexivity. Qed.

(** Positive control companion: FP16 [W = 4, S = 65400] within rounding headroom -> accepted! *)
Theorem ckir_pos_fp16_w4_safe_accepted :
  ckir_ok (ckir_allreduce 4 1024 4 256 CkF16 CkSum 65400%Z) = true.
Proof. vm_compute; reflexivity. Qed.

(** ** 8. Multi-Node InfiniBand IBGDA ([ProxyRdma] / [P_M4]) Collectives & Proofs *)

(** 16. Multi-Node IBGDA AllGather Bytes (RDMA push + quiet + signal + .sys acquire). *)
Definition ckir_ibgda_allgather_bytes (W nbytes blocks threads : nat) : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec W nbytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindIbgdaAllGatherBytes (2 * W) W W)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkLocalCompute 1 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaPutNbi p 1 g CkRawBytes]);
        CkIbgdaQuiet;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSignal p p 1]);
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSysAcquire p g 1]);
        CkExit 1]).

(** 17. Multi-Node IBGDA Typed AllReduce (RDMA push + quiet + signal + .sys acquire + local reduce). *)
Definition ckir_ibgda_allreduce_typed (W nelems : nat)
    (dt : ckir_dtype) (rop : ckir_reduce_op) (fp16_max : Z)
    (blocks threads : nat) : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec W nelems blocks threads dt rop fp16_max false
       CkKindIbgdaAllReduce (3 * W) W W)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaPutNbi p 1 g dt]);
        CkIbgdaQuiet;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSignal p p 1]);
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSysAcquire p g 1]);
        CkLocalCompute 2 g false;
        CkExit 1]).

(** 18. Multi-Node IBGDA AllToAll Bytes (RDMA push + quiet + signal + .sys acquire). *)
Definition ckir_ibgda_alltoall_bytes (W nbytes blocks threads : nat) : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec W nbytes blocks threads CkRawBytes CkSum 0%Z false
       CkKindIbgdaAllToAllBytes (2 * W) W W)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkLocalCompute 1 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaPutNbi p 1 g CkRawBytes]);
        CkIbgdaQuiet;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSignal p p 1]);
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSysAcquire p g 1]);
        CkExit 1]).

(** Lowering helpers for IBGDA peer-dispatch sequences. *)
Local Lemma erase_peer_ibgda_puts : forall W stride buf slot dt g nr,
  erase_pure_ops
    (lower_ckir_op W stride 0 0 g nr
       (CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaPutNbi p buf slot dt]))) =
  concat
    (map (fun p => if p =? g then [] else [CRemoteWrite p slot (buf * stride + slot)])
         (seq 0 W)).
Proof.
  intros W stride buf slot dt g nr.
  cbn [lower_ckir_op].
  generalize (seq 0 W). intro ps.
  induction ps as [|p ps IH]; [reflexivity |].
  cbn [map concat]. rewrite erase_pure_ops_app, IH. f_equal.
  destruct (p =? g); [reflexivity |].
  cbn. unfold ckir_flat_slot. rewrite Nat.add_0_r. reflexivity.
Qed.

Local Lemma erase_ibgda_quiet : forall W stride g nr,
  erase_pure_ops (lower_ckir_op W stride 0 0 g nr CkIbgdaQuiet) =
  map (fun c => CGpuSettle SettleCta c (snd nr)) (seq 0 W).
Proof.
  intros W stride g [ch ep]. cbn [lower_ckir_op snd].
  generalize (seq 0 W). intro cs.
  induction cs as [|c cs IH]; [reflexivity |].
  cbn [map erase_pure_ops project_sync_op pure_epoch_inc].
  f_equal. exact IH.
Qed.

Local Lemma erase_peer_ibgda_signals : forall W stride g nr,
  erase_pure_ops
    (lower_ckir_op W stride 0 0 g nr
       (CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSignal p p 1]))) =
  concat
    (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)).
Proof.
  intros W stride g nr.
  cbn [lower_ckir_op].
  generalize (seq 0 W). intro ps.
  induction ps as [|p ps IH]; [reflexivity |].
  cbn [map concat]. rewrite erase_pure_ops_app, IH. f_equal.
  destruct (p =? g); [reflexivity |].
  cbn. reflexivity.
Qed.

Local Lemma erase_peer_ibgda_acquires : forall W stride g nr,
  erase_pure_ops
    (lower_ckir_op W stride 0 0 g nr
       (CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSysAcquire p g 1]))) =
  concat
    (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)).
Proof.
  intros W stride g nr.
  cbn [lower_ckir_op].
  generalize (seq 0 W). intro ps.
  induction ps as [|p ps IH]; [reflexivity |].
  cbn [map concat]. rewrite erase_pure_ops_app, IH. f_equal.
  destruct (p =? g); [reflexivity |].
  cbn. reflexivity.
Qed.

Local Lemma check_gpu_ops_seq_settle : forall P rank g start len st rest,
  gcs_exited st = false ->
  gcs_dirty_async st = false ->
  start + len <= mp_num_channels P ->
  exists st',
    check_gpu_ops P rank g st (map (fun c => CGpuSettle SettleCta c 1) (seq start len) ++ rest) =
    check_gpu_ops P rank g st' rest /\
    gcs_dirty_async st' = false /\
    gcs_ep st' = gcs_ep st /\
    gcs_rank st' = gcs_rank st /\
    gcs_acq st' = gcs_acq st /\
    gcs_exited st' = false /\
    (forall c, start <= c < start + len -> gcs_settled_ch st' c = true) /\
    (forall c, gcs_settled_ch st c = true -> gcs_settled_ch st' c = true).
Proof.
  intros P rank g start len. revert start.
  induction len as [|len IH]; intros start st rest Hex Hda Hrng.
  - exists st. repeat split; try reflexivity; try assumption; [intros c Hc; lia | intros c Hc; exact Hc].
  - cbn [seq map app check_gpu_ops]. rewrite Hex, Hda.
    replace (start <? mp_num_channels P) with true by (symmetry; apply Nat.ltb_lt; lia).
    cbn [Nat.ltb negb andb].
    set (st1 := mk_gpu_check_state false (bool_upd1 (gcs_settled_ch st) start true)
                  (gcs_ep st) (gcs_rank st) (gcs_acq st) false).
    destruct (IH (Datatypes.S start) st1 rest eq_refl eq_refl ltac:(lia))
      as [st' [Heq [Hda' [Hep' [Hrk' [Hacq' [Hex' [Hset_in Hset_mono]]]]]]]].
    exists st'. repeat split; try assumption.
    + intros c Hc. destruct (Nat.eq_dec c start) as [-> | Hne].
      * apply Hset_mono. unfold st1, bool_upd1; cbn. rewrite Nat.eqb_refl. reflexivity.
      * apply Hset_in; lia.
    + intros c Hc. apply Hset_mono. unfold st1, bool_upd1; cbn.
      destruct (c =? start); [reflexivity | exact Hc].
Qed.

Local Lemma check_gpu_ops_ibgda_signals : forall P g start len st rest,
  gcs_exited st = false ->
  gcs_dirty_async st = false ->
  start + len <= mp_num_channels P ->
  gcs_rank st <= start + 1 ->
  (forall c, start <= c < start + len -> gcs_settled_ch st c = true) ->
  (forall c, start <= c < start + len -> gcs_ep st c = 0) ->
  exists st',
    check_gpu_ops P ckir_default_rank g st
      (concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq start len)) ++ rest) =
    check_gpu_ops P ckir_default_rank g st' rest /\
    gcs_dirty_async st' = false /\
    gcs_exited st' = false.
Proof.
  intros P g start len. revert start.
  induction len as [|len IH]; intros start st rest Hex Hda Hrng Hrk Hset Hep.
  - exists st. repeat split; try reflexivity; assumption.
  - cbn [seq map concat].
    destruct (Nat.eqb_spec start g) as [-> | Hne].
    + cbn [app]. apply (IH (Datatypes.S g) st rest Hex Hda ltac:(lia) ltac:(lia)
                          (fun c Hc => Hset c ltac:(lia))
                          (fun c Hc => Hep c ltac:(lia))).
    + cbn [app check_gpu_ops scope_cross_gpu_validb].
      rewrite Hex, Hda.
      replace (start <? mp_num_channels P) with true by (symmetry; apply Nat.ltb_lt; lia).
      rewrite (Hset start ltac:(lia)), (Hep start ltac:(lia)).
      unfold ckir_default_rank at 1.
      replace (gcs_rank st <=? start + 1) with true by (symmetry; apply Nat.leb_le; exact Hrk).
      cbn [Nat.ltb negb andb].
      set (st1 := mk_gpu_check_state false (gcs_settled_ch st) (nat_upd1 (gcs_ep st) start 1)
                    (ckir_default_rank g start 1) (gcs_acq st) false).
      apply (IH (Datatypes.S start) st1 rest eq_refl eq_refl ltac:(lia)).
      * unfold st1, ckir_default_rank; cbn. lia.
      * intros c Hc. unfold st1; cbn. apply Hset; lia.
      * intros c Hc. unfold st1, nat_upd1; cbn.
        destruct (Nat.eqb_spec c start); [lia | apply Hep; lia].
Qed.

Local Lemma check_gpu_ops_ibgda_acquires : forall P g start len st rest,
  gcs_exited st = false ->
  gcs_dirty_async st = false ->
  start + len <= mp_world_size P ->
  g < mp_num_channels P ->
  (forall p, start <= p < start + len -> p <> g ->
     has_release_ge_le_rank ckir_default_rank p g 1 (ckir_default_rank p g 1) (mp_prog P p) = true) ->
  exists st',
    check_gpu_ops P ckir_default_rank g st
      (concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq start len)) ++ rest) =
    check_gpu_ops P ckir_default_rank g st' rest /\
    gcs_dirty_async st' = false /\
    gcs_exited st' = false.
Proof.
  intros P g start len. revert start.
  induction len as [|len IH]; intros start st rest Hex Hda Hrng Hg Hrel.
  - exists st. repeat split; try reflexivity; assumption.
  - cbn [seq map concat].
    destruct (Nat.eqb_spec start g) as [-> | Hne].
    + cbn [app]. apply (IH (Datatypes.S g) st rest Hex Hda ltac:(lia) Hg
                          (fun p Hp Hpg => Hrel p ltac:(lia) Hpg)).
    + cbn [app check_gpu_ops scope_cross_gpu_validb].
      rewrite Hex.
      replace (start <? mp_world_size P) with true by (symmetry; apply Nat.ltb_lt; lia).
      replace (g <? mp_num_channels P) with true by (symmetry; apply Nat.ltb_lt; exact Hg).
      rewrite (Hrel start ltac:(lia) Hne).
      cbn [Nat.ltb andb].
      set (st1 := mk_gpu_check_state (gcs_dirty_async st) (gcs_settled_ch st) (gcs_ep st)
                    (Nat.max (gcs_rank st) (Datatypes.S (ckir_default_rank start g 1)))
                    (nat_upd2 (gcs_acq st) start g (Nat.max (gcs_acq st start g) 1)) false).
      apply (IH (Datatypes.S start) st1 rest eq_refl Hda ltac:(lia) Hg
               (fun p Hp Hpg => Hrel p ltac:(lia) Hpg)).
Qed.

Local Lemma in_suffix_releases_ibgda_signals : forall W g peer,
  peer < W -> peer <> g ->
  In (peer, 1)
    (suffix_releases
       (concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)))).
Proof.
  intros W g peer Hp Hpg.
  assert (Hseq : seq 0 W = seq 0 peer ++ peer :: seq (Datatypes.S peer) (W - Datatypes.S peer)).
  { replace W with (peer + Datatypes.S (W - Datatypes.S peer)) at 1 by lia.
    rewrite seq_app. cbn [seq]. reflexivity. }
  rewrite Hseq, map_app, concat_app, suffix_releases_app.
  apply in_or_app. right.
  cbn [map concat]. rewrite (proj2 (Nat.eqb_neq _ _) Hpg).
  cbn [app suffix_releases scope_cross_gpu_validb]. left. reflexivity.
Qed.

Local Lemma has_release_in_ibgda_signals : forall W p g,
  g < W -> g <> p ->
  has_release_ge_le_rank ckir_default_rank p g 1 (ckir_default_rank p g 1)
    (concat (map (fun q => if q =? p then [] else [CSysRelease ScopeSys q 1]) (seq 0 W))) = true.
Proof.
  intros W p g Hg Hgp.
  assert (Hseq : seq 0 W = seq 0 g ++ g :: seq (Datatypes.S g) (W - Datatypes.S g)).
  { replace W with (g + Datatypes.S (W - Datatypes.S g)) at 1 by lia.
    rewrite seq_app. cbn [seq]. reflexivity. }
  rewrite Hseq, map_app, concat_app, has_release_ge_le_rank_app.
  cbn [map concat]. rewrite (proj2 (Nat.eqb_neq _ _) Hgp).
  cbn [app has_release_ge_le_rank scope_cross_gpu_validb].
  rewrite Nat.eqb_refl, !Nat.leb_refl, Bool.orb_true_r. reflexivity.
Qed.

Local Lemma has_acquire_in_ibgda_acquires : forall W g peer,
  g < W -> g <> peer ->
  has_acquire_before_exit g peer 1
    (concat (map (fun q => if q =? peer then [] else [CSysAcquire ScopeSys q peer 1]) (seq 0 W))) = true.
Proof.
  intros W g peer Hg Hgp.
  assert (Hseq : seq 0 W = seq 0 g ++ g :: seq (Datatypes.S g) (W - Datatypes.S g)).
  { replace W with (g + Datatypes.S (W - Datatypes.S g)) at 1 by lia.
    rewrite seq_app. cbn [seq]. reflexivity. }
  rewrite Hseq, map_app, concat_app, has_acquire_before_exit_app.
  - cbn [map concat]. rewrite (proj2 (Nat.eqb_neq _ _) Hgp).
    cbn [app has_acquire_before_exit scope_cross_gpu_validb].
    rewrite !Nat.eqb_refl, Nat.leb_refl, Bool.orb_true_r. reflexivity.
  - apply Forall_forall. intros op Hin.
    apply in_concat in Hin as [l [Hl Hop]].
    apply in_map_iff in Hl as [q [<- _]].
    destruct (q =? peer); [contradiction |].
    cbn [In] in Hop. destruct Hop as [<- | []]. discriminate.
Qed.

(** Generic symbolic verification lemma for multi-node IBGDA 1-sync push
    collectives across ALL [W >= 2]. *)
Local Lemma ibgda_one_sync_push_protocol_ok : forall W S
    (loc_pre rem_puts loc_post : nat -> list coarse_op),
  2 <= W -> 1 <= S ->
  (forall g, g < W ->
     Forall (fun op => exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) false /\ dst < S) (loc_pre g)) ->
  (forall g, g < W ->
     Forall (fun op => exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) false /\ dst < S) (loc_post g)) ->
  (forall g, g < W ->
     Forall (fun op =>
       exists peer lo dst,
         op = CRemoteWrite peer lo dst /\
         peer < W /\ peer <> g /\ lo < S /\ dst < S /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (loc_pre peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (rem_puts peer) /\
         Forall (fun op_p => op_touches_local_off dst op_p = false) (loc_post peer) /\
         (forall q, q < W -> q <> g ->
            Forall (fun op_q => op_remote_writes_target peer dst op_q = false) (rem_puts q)))
       (rem_puts g)) ->
  let progs :=
    map (fun g =>
           loc_pre g ++ rem_puts g ++
           map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
           concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
           concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
           loc_post g ++ [CExit])
        (seq 0 W) in
  mgpu_protocol_ok ckir_default_rank (mk_mgpu_protocol W S W progs) = true.
Proof.
  intros W S loc_pre rem_puts loc_post HW HS Hpre Hpost Hrem progs.
  set (P := mk_mgpu_protocol W S W progs).
  assert (Hprog : forall g, g < W ->
    mp_prog P g =
    loc_pre g ++ rem_puts g ++
    map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
    concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
    concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
    loc_post g ++ [CExit]).
  { intros g Hg. unfold mp_prog, P, progs; cbn.
    set (f := fun g0 =>
      loc_pre g0 ++ rem_puts g0 ++
      map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
      concat (map (fun p => if p =? g0 then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
      concat (map (fun p => if p =? g0 then [] else [CSysAcquire ScopeSys p g0 1]) (seq 0 W)) ++
      loc_post g0 ++ [CExit]).
    change (nth g (map f (seq 0 W)) [] = f g).
    rewrite nth_indep with (d' := f 0) by (rewrite length_map, length_seq; exact Hg).
    rewrite map_nth, seq_nth by exact Hg. reflexivity. }
  assert (Hno_rread : forall g peer off, g < W ->
    Forall (fun op => op_remote_reads_target peer off op = false) (mp_prog P g)).
  { intros g peer off Hg. rewrite Hprog by exact Hg.
    repeat (apply Forall_app; split).
    - eapply Forall_impl; [| apply Hpre; exact Hg]. intros op [d [-> _]]. reflexivity.
    - eapply Forall_impl; [| apply Hrem; exact Hg]. intros op [p [l [d [-> _]]]]. reflexivity.
    - apply Forall_map, Forall_forall. intros; reflexivity.
    - apply Forall_forall. intros op Hin. apply in_concat in Hin as [l [Hl Hop]].
      apply in_map_iff in Hl as [p [<- _]]. destruct (p =? g); [contradiction |].
      cbn [In] in Hop. destruct Hop as [<- | []]. reflexivity.
    - apply Forall_forall. intros op Hin. apply in_concat in Hin as [l [Hl Hop]].
      apply in_map_iff in Hl as [p [<- _]]. destruct (p =? g); [contradiction |].
      cbn [In] in Hop. destruct Hop as [<- | []]. reflexivity.
    - eapply Forall_impl; [| apply Hpost; exact Hg]. intros op [d [-> _]]. reflexivity.
    - repeat constructor. }
  assert (Hrel : forall p g, p < W -> g < W -> p <> g ->
    has_release_ge_le_rank ckir_default_rank p g 1 (ckir_default_rank p g 1) (mp_prog P p) = true).
  { intros p g Hp Hg Hpg. rewrite Hprog by exact Hp.
    rewrite !has_release_ge_le_rank_app.
    rewrite has_release_in_ibgda_signals by lia.
    repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l). reflexivity. }
  assert (Hacq_ex : forall g p, g < W -> p < W -> g <> p ->
    has_acquire_before_exit g p 1 (mp_prog P p) = true).
  { intros g p Hg Hp Hgp. rewrite Hprog by exact Hp.
    repeat rewrite has_acquire_before_exit_app.
    - rewrite has_acquire_in_ibgda_acquires by assumption.
      repeat (rewrite Bool.orb_true_r || rewrite Bool.orb_true_l). reflexivity.
    - eapply Forall_impl; [| apply Hpost; exact Hp]. intros op [d [-> _]]. discriminate.
    - apply Forall_forall. intros op Hin. apply in_concat in Hin as [l [Hl Hop]].
      apply in_map_iff in Hl as [q [<- _]]. destruct (q =? p); [contradiction |].
      cbn [In] in Hop. destruct Hop as [<- | []]. discriminate.
    - apply Forall_forall. intros op Hin. apply in_concat in Hin as [l [Hl Hop]].
      apply in_map_iff in Hl as [q [<- _]]. destruct (q =? p); [contradiction |].
      cbn [In] in Hop. destruct Hop as [<- | []]. discriminate.
    - apply Forall_map, Forall_forall. intros; discriminate.
    - eapply Forall_impl; [| apply Hrem; exact Hp]. intros op [q [l [d [-> _]]]]. discriminate.
    - eapply Forall_impl; [| apply Hpre; exact Hp]. intros op [d [-> _]]. discriminate. }
  assert (Hstep_loc : forall g ops st rest,
    gcs_exited st = false -> gcs_dirty_async st = false ->
    Forall (fun op => exists dst, op = CLocalPhase [] [dst] (fun _ _ => g) false /\ dst < S) ops ->
    exists st',
      check_gpu_ops P ckir_default_rank g st (ops ++ rest) = check_gpu_ops P ckir_default_rank g st' rest /\
      gcs_dirty_async st' = false /\ gcs_ep st' = gcs_ep st /\
      gcs_rank st' = gcs_rank st /\ gcs_acq st' = gcs_acq st /\ gcs_exited st' = false).
  { intros g ops. induction ops as [|op os IH]; intros st rest Hex Hda Hall.
    - exists st. repeat split; try reflexivity; assumption.
    - inversion Hall as [|? ? [dst [-> Hdst]] Hos]; subst.
      cbn [app check_gpu_ops forallb mp_buf_slots P]. rewrite Hex, Hda.
      replace (dst <? S) with true by (symmetry; apply Nat.ltb_lt; exact Hdst).
      cbn [andb orb negb].
      apply (IH (mk_gpu_check_state false (fun _ => false) (gcs_ep st) (gcs_rank st) (gcs_acq st) false)
                rest eq_refl eq_refl Hos). }
  change (mgpu_protocol_ok ckir_default_rank P = true).
  unfold mgpu_protocol_ok.
  replace (mp_world_size P) with W by reflexivity.
  replace (mp_buf_slots P) with S by reflexivity.
  replace (mp_num_channels P) with W by reflexivity.
  replace (length (mp_progs P)) with W by (unfold P, progs; cbn; rewrite length_map, length_seq; reflexivity).
  rewrite Nat.eqb_refl.
  replace (1 <=? W) with true by (symmetry; apply Nat.leb_le; lia).
  replace (1 <=? S) with true by (symmetry; apply Nat.leb_le; lia).
  cbn [andb].
  apply forallb_forall. intros g Hin_g. apply in_seq in Hin_g.
  assert (Hg : g < W) by lia.
  rewrite Hprog by exact Hg.
  (* Step 1: loc_pre *)
  set (tail_after_pre :=
    rem_puts g ++
    map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
    concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
    concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
    loc_post g ++ [CExit]).
  destruct (Hstep_loc g (loc_pre g) gcs_init tail_after_pre eq_refl eq_refl (Hpre g Hg))
    as [st1 [H1 [Hda1 [Hep1 [Hrk1 [Hacq1 Hex1]]]]]].
  rewrite H1. unfold tail_after_pre.
  (* Step 2: rem_puts *)
  set (tail_after_rem :=
    map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
    concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
    concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
    loc_post g ++ [CExit]).
  destruct (check_gpu_ops_remote_writes P ckir_default_rank g st1 (rem_puts g) tail_after_rem Hex1 Hda1)
    as [st2 [H2 [Hda2 [Hep2 [Hrk2 [Hacq2 Hex2]]]]]].
  { eapply Forall_impl; [| apply Hrem; exact Hg].
    intros op [peer [lo [dst [-> [Hp [Hpg [Hlo [Hdst [Hnt1 [Hnt2 [Hnt3 Hwaw]]]]]]]]]]].
    exists peer, lo, dst. change (mp_world_size P) with W. change (mp_buf_slots P) with S.
    repeat split; try reflexivity; try assumption.
    - apply no_touch_implies_peer_no_touch. rewrite Hprog by exact Hp.
      repeat (apply Forall_app; split); try assumption.
      + apply Forall_map, Forall_forall. intros; reflexivity.
      + apply Forall_forall. intros op0 Hin0. apply in_concat in Hin0 as [l [Hl Hop0]].
        apply in_map_iff in Hl as [q [<- _]]. destruct (q =? peer); [contradiction |].
        cbn [In] in Hop0. destruct Hop0 as [<- | []]. reflexivity.
      + apply Forall_forall. intros op0 Hin0. apply in_concat in Hin0 as [l [Hl Hop0]].
        apply in_map_iff in Hl as [q [<- _]]. destruct (q =? peer); [contradiction |].
        cbn [In] in Hop0. destruct Hop0 as [<- | []]. reflexivity.
      + repeat constructor.
    - apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      apply forallb_forall. intros op0 Hop0.
      rewrite Hprog in Hop0 by lia.
      repeat match goal with
      | H0 : In op0 (_ ++ _) |- _ => apply in_app_or in H0; destruct H0 as [H0 | H0]
      end.
      + pose proof (proj1 (Forall_forall _ _) (Hpre q ltac:(lia)) op0 Hop0) as [d [-> _]]. reflexivity.
      + pose proof (proj1 (Forall_forall _ _) (Hwaw q ltac:(lia) n) op0 Hop0) as Hnw.
        rewrite Hnw. reflexivity.
      + apply in_map_iff in Hop0 as [c [<- _]]. reflexivity.
      + apply in_concat in Hop0 as [l [Hl Hop0]]. apply in_map_iff in Hl as [p0 [<- _]].
        destruct (p0 =? q); [contradiction |]. cbn [In] in Hop0. destruct Hop0 as [<- | []]. reflexivity.
      + apply in_concat in Hop0 as [l [Hl Hop0]]. apply in_map_iff in Hl as [p0 [<- _]].
        destruct (p0 =? q); [contradiction |]. cbn [In] in Hop0. destruct Hop0 as [<- | []]. reflexivity.
      + pose proof (proj1 (Forall_forall _ _) (Hpost q ltac:(lia)) op0 Hop0) as [d [-> _]]. reflexivity.
      + cbn [In] in Hop0. intuition (subst; reflexivity).
    - apply forallb_forall. intros q Hq. apply in_seq in Hq.
      destruct (Nat.eqb_spec q g); [reflexivity |].
      apply no_remote_reads_implies_peer_no_remote_read. apply Hno_rread; lia.
    - apply existsb_exists. exists (peer, 1). split.
      + unfold tail_after_rem. rewrite !suffix_releases_app.
        apply in_or_app. right. apply in_or_app. left.
        apply in_suffix_releases_ibgda_signals; assumption.
      + apply Hacq_ex; [exact Hg | exact Hp | auto]. }
  rewrite H2. unfold tail_after_rem.
  (* Step 3: CkIbgdaQuiet -> CGpuSettle 0..W-1 *)
  set (tail_after_quiet :=
    concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
    concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
    loc_post g ++ [CExit]).
  destruct (check_gpu_ops_seq_settle P ckir_default_rank g 0 W st2 tail_after_quiet Hex2 Hda2 ltac:(cbn; lia))
    as [st3 [H3 [Hda3 [Hep3 [Hrk3 [_ [Hex3 [Hset3 _]]]]]]]].
  rewrite H3. unfold tail_after_quiet.
  (* Step 4: CkIbgdaSignal for all p != g *)
  set (tail_after_sig :=
    concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
    loc_post g ++ [CExit]).
  destruct (check_gpu_ops_ibgda_signals P g 0 W st3 tail_after_sig Hex3 Hda3 ltac:(cbn; lia))
    as [st4 [H4 [Hda4 Hex4]]].
  { rewrite Hrk3, Hrk2, Hrk1. cbn; lia. }
  { intros c Hc. apply Hset3; lia. }
  { intros c Hc. rewrite Hep3, Hep2, Hep1. reflexivity. }
  rewrite H4. unfold tail_after_sig.
  (* Step 5: CkIbgdaSysAcquire for all p != g *)
  destruct (check_gpu_ops_ibgda_acquires P g 0 W st4 (loc_post g ++ [CExit]) Hex4 Hda4 ltac:(cbn; lia) ltac:(cbn; exact Hg))
    as [st5 [H5 [Hda5 Hex5]]].
  { intros p Hp Hpg. apply Hrel; [lia | exact Hg | exact Hpg]. }
  rewrite H5.
  (* Step 6: loc_post *)
  destruct (Hstep_loc g (loc_post g) st5 [CExit] Hex5 Hda5 (Hpost g Hg))
    as [st6 [H6 [Hda6 [_ [_ [_ Hex6]]]]]].
  rewrite H6.
  (* Step 7: CExit *)
  cbn [check_gpu_ops]. rewrite Hex6, Hda6. reflexivity.
Qed.

(** Helper lemmas proving [ckir_ibgda_p_m4_ok = true] for all 3 IBGDA protocols. *)
Local Lemma p_m4_step_ibgda_puts : forall W g buf slot dt d start len,
  start + len <= W ->
  exists d',
    (fix go (d0 : bool) (ps : list nat) : option bool :=
       match ps with
       | [] => Some d0
       | p :: ps' =>
           match (fix step_list (d1 : bool) (ops : list ckir_op) : option bool :=
                    match ops with
                    | [] => Some d1
                    | o :: rest =>
                        match ckir_op_ibgda_p_m4_step W d1 o with
                        | Some d2 => step_list d2 rest
                        | None => None
                        end
                    end) d0 (if p =? g then [] else [CkIbgdaPutNbi p buf slot dt]) with
           | Some d2 => go d2 ps'
           | None => None
           end
       end) d (seq start len) = Some d'.
Proof.
  intros W g buf slot dt d start len. revert d start.
  induction len as [|len IH]; intros d start Hrng.
  - exists d. reflexivity.
  - cbn [seq]. destruct (start =? g).
    + apply IH; lia.
    + cbn [ckir_op_ibgda_p_m4_step].
      replace (start <? W) with true by (symmetry; apply Nat.ltb_lt; lia).
      apply IH; lia.
Qed.

Local Lemma p_m4_step_ibgda_signals : forall W g start len,
  start + len <= W ->
  (fix go (d0 : bool) (ps : list nat) : option bool :=
     match ps with
     | [] => Some d0
     | p :: ps' =>
         match (fix step_list (d1 : bool) (ops : list ckir_op) : option bool :=
                  match ops with
                  | [] => Some d1
                  | o :: rest =>
                      match ckir_op_ibgda_p_m4_step W d1 o with
                      | Some d2 => step_list d2 rest
                      | None => None
                      end
                  end) d0 (if p =? g then [] else [CkIbgdaSignal p p 1]) with
         | Some d2 => go d2 ps'
         | None => None
         end
     end) false (seq start len) = Some false.
Proof.
  intros W g start len. revert start.
  induction len as [|len IH]; intros start Hrng; [reflexivity |].
  cbn [seq]. destruct (start =? g).
  - apply IH; lia.
  - cbn [ckir_op_ibgda_p_m4_step].
    replace (start <? W) with true by (symmetry; apply Nat.ltb_lt; lia).
    cbn [negb Nat.leb andb]. apply IH; lia.
Qed.

Local Lemma p_m4_step_ibgda_acquires : forall W g start len,
  start + len <= W ->
  (fix go (d0 : bool) (ps : list nat) : option bool :=
     match ps with
     | [] => Some d0
     | p :: ps' =>
         match (fix step_list (d1 : bool) (ops : list ckir_op) : option bool :=
                  match ops with
                  | [] => Some d1
                  | o :: rest =>
                      match ckir_op_ibgda_p_m4_step W d1 o with
                      | Some d2 => step_list d2 rest
                      | None => None
                      end
                  end) d0 (if p =? g then [] else [CkIbgdaSysAcquire p g 1]) with
         | Some d2 => go d2 ps'
         | None => None
         end
     end) false (seq start len) = Some false.
Proof.
  intros W g start len. revert start.
  induction len as [|len IH]; intros start Hrng; [reflexivity |].
  cbn [seq]. destruct (start =? g).
  - apply IH; lia.
  - cbn [ckir_op_ibgda_p_m4_step].
    replace (start <? W) with true by (symmetry; apply Nat.ltb_lt; lia).
    cbn [Nat.leb andb]. apply IH; lia.
Qed.

Theorem ckir_ibgda_allgather_bytes_ok : forall W nbytes blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_ibgda_allgather_bytes W nbytes blocks threads) = true.
Proof.
  intros W nbytes blocks threads HW HB HT.
  apply ckir_ok_intro.
  - unfold ckir_spec_shape_ok, ckir_fp16_bound_ok.
    cbn [ck_spec ckir_ibgda_allgather_bytes ck_world_size ck_blocks ck_threads
         ck_buf_slots ck_buf_stride ck_num_channels ck_dtype ck_reduce_op ck_kind
         ckir_kind_is_reduction].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity.
  - unfold ckir_ibgda_p_m4_ok. apply forallb_forall. intros g Hg.
    apply in_seq in Hg. unfold ckir_ops_ibgda_p_m4_ok.
    cbn [ck_spec ck_rank_ops ckir_ibgda_allgather_bytes ck_world_size
         ckir_ops_ibgda_p_m4_step ckir_op_ibgda_p_m4_step].
    destruct (p_m4_step_ibgda_puts W g 1 g CkRawBytes false 0 W ltac:(lia)) as [d' Hd'].
    rewrite Hd'.
    cbn [ckir_op_ibgda_p_m4_step].
    rewrite p_m4_step_ibgda_signals by lia.
    rewrite p_m4_step_ibgda_acquires by lia.
    reflexivity.
  - set (loc := fun g => [CLocalPhase [] [g] (fun _ _ => g) false;
                          CLocalPhase [] [W + g] (fun _ _ => g) false]).
    set (rem := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
    erewrite project_ckir_eq with (progs := fun g =>
      loc g ++ rem g ++
      map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
      concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
      concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
      [] ++ [CExit]).
    + cbn [ck_spec ckir_ibgda_allgather_bytes ck_world_size ck_buf_slots ck_num_channels].
      apply (ibgda_one_sync_push_protocol_ok W (2 * W) loc rem (fun _ => [])); [exact HW | lia | | |].
      * intros g Hg. unfold loc. repeat constructor;
          [exists g; split; [reflexivity | lia] | exists (W + g); split; [reflexivity | lia]].
      * intros g Hg. constructor.
      * intros g Hg. unfold rem. apply forall_in_concat_push. intros p Hp Hpg.
        exists p, g, (W + g). repeat split; try lia.
        -- unfold loc. repeat (apply Forall_nil || apply Forall_cons); cbn [op_touches_local_off existsb orb];
             repeat match goal with |- context [?a =? ?b] => destruct (Nat.eqb_spec a b); try lia end; reflexivity.
        -- unfold rem. apply forall_in_concat_push. intros q Hq Hqp.
           cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
        -- constructor.
        -- intros q Hq Hqg. unfold rem. apply forall_in_concat_push. intros r Hr Hrq.
           cbn [op_remote_writes_target].
           destruct (Nat.eqb_spec r p); [destruct (Nat.eqb_spec (W + q) (W + g)); [lia | reflexivity] | reflexivity].
    + intros g Hg.
      cbn [ck_spec ck_rank_ops ckir_ibgda_allgather_bytes ck_world_size ck_buf_stride app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_peer_ibgda_puts, erase_ibgda_quiet,
              erase_peer_ibgda_signals, erase_peer_ibgda_acquires.
      cbn [lower_ckir_op ckir_peek_next_rel pure_vec4_fma erase_pure_ops project_sync_op app snd].
      unfold loc, rem, ckir_flat_slot.
      replace (0 * W + g + 0) with g by lia.
      replace (1 * W + g + 0) with (W + g) by lia.
      replace (1 * W + g) with (W + g) by lia.
      reflexivity.
Qed.

Theorem ckir_ibgda_alltoall_bytes_ok : forall W nbytes blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_ok (ckir_ibgda_alltoall_bytes W nbytes blocks threads) = true.
Proof.
  intros W nbytes blocks threads HW HB HT.
  exact (ckir_ibgda_allgather_bytes_ok W nbytes blocks threads HW HB HT).
Qed.

Theorem ckir_ibgda_allreduce_typed_ok : forall W nelems dt rop fp16_max blocks threads,
  2 <= W -> 1 <= blocks -> 32 <= threads <= 1024 ->
  ckir_fp16_bound_ok (ck_spec (ckir_ibgda_allreduce_typed W nelems dt rop fp16_max blocks threads)) = true ->
  ckir_ok (ckir_ibgda_allreduce_typed W nelems dt rop fp16_max blocks threads) = true.
Proof.
  intros W nelems dt rop fp16_max blocks threads HW HB HT Hfp16.
  apply ckir_ok_intro.
  - unfold ckir_spec_shape_ok. rewrite Hfp16.
    cbn [ck_spec ckir_ibgda_allreduce_typed ck_world_size ck_blocks ck_threads
         ck_buf_slots ck_buf_stride ck_num_channels].
    repeat match goal with
    | |- (_ && _)%bool = true => apply Bool.andb_true_iff; split
    | |- (_ <=? _)%nat = true => apply Nat.leb_le; lia
    end; reflexivity.
  - unfold ckir_ibgda_p_m4_ok. apply forallb_forall. intros g Hg.
    apply in_seq in Hg. unfold ckir_ops_ibgda_p_m4_ok.
    cbn [ck_spec ck_rank_ops ckir_ibgda_allreduce_typed ck_world_size
         ckir_ops_ibgda_p_m4_step ckir_op_ibgda_p_m4_step].
    destruct (p_m4_step_ibgda_puts W g 1 g dt false 0 W ltac:(lia)) as [d' Hd'].
    rewrite Hd'.
    cbn [ckir_op_ibgda_p_m4_step].
    rewrite p_m4_step_ibgda_signals by lia.
    rewrite p_m4_step_ibgda_acquires by lia.
    reflexivity.
  - set (lpre := fun g => [CLocalPhase [] [g] (fun _ _ => g) false]).
    set (rem := fun g => concat (map (fun p => if p =? g then [] else [CRemoteWrite p g (W + g)]) (seq 0 W))).
    set (lpost := fun g => [CLocalPhase [] [2 * W + g] (fun _ _ => g) false]).
    erewrite project_ckir_eq with (progs := fun g =>
      lpre g ++ rem g ++
      map (fun c => CGpuSettle SettleCta c 1) (seq 0 W) ++
      concat (map (fun p => if p =? g then [] else [CSysRelease ScopeSys p 1]) (seq 0 W)) ++
      concat (map (fun p => if p =? g then [] else [CSysAcquire ScopeSys p g 1]) (seq 0 W)) ++
      lpost g ++ [CExit]).
    + cbn [ck_spec ckir_ibgda_allreduce_typed ck_world_size ck_buf_slots ck_num_channels].
      apply (ibgda_one_sync_push_protocol_ok W (3 * W) lpre rem lpost); [exact HW | lia | | |].
      * intros g Hg. unfold lpre. repeat constructor. exists g; split; [reflexivity | lia].
      * intros g Hg. unfold lpost. repeat constructor. exists (2 * W + g); split; [reflexivity | lia].
      * intros g Hg. unfold rem. apply forall_in_concat_push. intros p Hp Hpg.
        exists p, g, (W + g). repeat split; try lia.
        -- unfold lpre. repeat constructor; cbn [op_touches_local_off existsb orb];
             destruct (Nat.eqb_spec (W + g) p); [lia | reflexivity].
        -- unfold rem. apply forall_in_concat_push. intros q Hq Hqp.
           cbn [op_touches_local_off]. destruct (Nat.eqb_spec p (W + g)); [lia | reflexivity].
        -- unfold lpost. repeat constructor; cbn [op_touches_local_off existsb orb];
             destruct (Nat.eqb_spec (W + g) (2 * W + p)); [lia | reflexivity].
        -- intros q Hq Hqg. unfold rem. apply forall_in_concat_push. intros r Hr Hrq.
           cbn [op_remote_writes_target].
           destruct (Nat.eqb_spec r p); [destruct (Nat.eqb_spec (W + q) (W + g)); [lia | reflexivity] | reflexivity].
    + intros g Hg.
      cbn [ck_spec ck_rank_ops ckir_ibgda_allreduce_typed ck_world_size ck_buf_stride app lower_ckir_ops_aux].
      rewrite !erase_pure_ops_app, erase_peer_ibgda_puts, erase_ibgda_quiet,
              erase_peer_ibgda_signals, erase_peer_ibgda_acquires.
      cbn [lower_ckir_op ckir_peek_next_rel pure_vec4_fma erase_pure_ops project_sync_op app snd].
      unfold lpre, rem, lpost, ckir_flat_slot.
      replace (0 * W + g + 0) with g by lia.
      replace (1 * W + g) with (W + g) by lia.
      replace (2 * W + g + 0) with (2 * W + g) by lia.
      reflexivity.
Qed.

(** ** 9. Executable IBGDA [P_M4] Negative Controls *)

(** Negative Control 5: [CkIbgdaPutNbi] followed directly by [CkIbgdaSignal]
    with NO [CkIbgdaQuiet] -> rejected by [ckir_ibgda_p_m4_ok] and [ckir_ok]! *)
Definition ckir_neg_ibgda_missing_quiet : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec 2 1024 1 256 CkRawBytes CkSum 0%Z false
       CkKindIbgdaAllGatherBytes 4 2 2)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaPutNbi p 1 g CkRawBytes]);
        (* MISSING CkIbgdaQuiet! *)
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSignal p p 1]);
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSysAcquire p g 1]);
        CkExit 1]).

Theorem ckir_neg_ibgda_missing_quiet_p_m4_rejected :
  ckir_ibgda_p_m4_ok ckir_neg_ibgda_missing_quiet = false.
Proof. vm_compute; reflexivity. Qed.

Theorem ckir_neg_ibgda_missing_quiet_rejected :
  ckir_ok ckir_neg_ibgda_missing_quiet = false.
Proof. vm_compute; reflexivity. Qed.

(** Negative Control 6: [CkIbgdaPutNbi] followed by generic [CkGpuSettle SettleGrid]
    (no [CkIbgdaQuiet]) then [CkIbgdaSignal] -> rejected because generic/GPU fences
    do NOT drain [ProxyRdma]! *)
Definition ckir_neg_ibgda_generic_fence_not_quiet : ckir_program :=
  mk_ckir_program
    (mk_ckir_kernel_spec 2 1024 4 256 CkRawBytes CkSum 0%Z false
       CkKindIbgdaAllGatherBytes 4 2 2)
    (fun g =>
       [CkLocalCompute 0 g false;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaPutNbi p 1 g CkRawBytes]);
        CkGpuSettle SettleGrid;
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSignal p p 1]);
        CkPeerDispatch (fun p => if p =? g then [] else [CkIbgdaSysAcquire p g 1]);
        CkExit 1]).

Theorem ckir_neg_ibgda_generic_fence_not_quiet_p_m4_rejected :
  ckir_ibgda_p_m4_ok ckir_neg_ibgda_generic_fence_not_quiet = false.
Proof. vm_compute; reflexivity. Qed.

Theorem ckir_neg_ibgda_generic_fence_not_quiet_rejected :
  ckir_ok ckir_neg_ibgda_generic_fence_not_quiet = false.
Proof. vm_compute; reflexivity. Qed.
