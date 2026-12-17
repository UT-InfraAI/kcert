(** * PTX [cp.async.{ca,cg}.shared.global] Tile Staging Spec (PTX ISA 7.0+, sm_80 & sm_90a)

    Minimal TCB ISA specification and conditional hardware conformance premises
    for general non-contraction asynchronous global-to-shared tile staging:
    - [cp.async.{ca,cg}.shared.global [dst], [src], size, src-size]
      with [size in {4, 8, 16}], [size]-byte alignment, [0 <= src_size <= size],
      and hardware zero-fill on tail bytes [[src_size, size)];
    - [cp.async.commit_group], [cp.async.wait_group N], [cp.async.wait_all].

    All derived S-stage ring-pipeline race-freedom, zero-fill padding, exact
    tile-value equivalence, and negative-control proofs live in
    [Kcert.Analyses.staged.CpAsyncTileProtocol]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Cache operators, transfer size, alignment, and zero-fill semantics *)

Inductive cp_async_cache_op : Type := CpAsyncCA | CpAsyncCG.

Definition cp_async_size_valid (cop : cp_async_cache_op) (size : Z) : Prop :=
  match cop with
  | CpAsyncCA => size = 4 \/ size = 8 \/ size = 16
  | CpAsyncCG => size = 16
  end.

Record cp_async_desc : Type := mk_cp_async_desc {
  cad_cop : cp_async_cache_op; cad_stage : nat;
  cad_dst_off : Z; cad_src_off : Z; cad_size : Z; cad_src_size : Z
}.

Definition cp_async_desc_wf (d : cp_async_desc) : Prop :=
  cp_async_size_valid (cad_cop d) (cad_size d) /\
  0 <= cad_dst_off d /\ 0 <= cad_src_off d /\
  cad_dst_off d mod cad_size d = 0 /\ cad_src_off d mod cad_size d = 0 /\
  0 <= cad_src_size d <= cad_size d.

Definition cp_async_copy_byte (gmem : Z -> Z) (d : cp_async_desc) (i : Z) : Z :=
  if i <? cad_src_size d then gmem (cad_src_off d + i) else 0.

(** Shared memory modeled per ring stage [(stage, byte_offset) -> byte]. *)
Definition smem_state : Type := nat -> Z -> Z.

Definition apply_cp_async_desc (gmem : Z -> Z) (d : cp_async_desc)
    (smem : smem_state) : smem_state :=
  fun s off =>
    if Nat.eqb s (cad_stage d) &&
       (cad_dst_off d <=? off) && (off <? cad_dst_off d + cad_size d)
    then cp_async_copy_byte gmem d (off - cad_dst_off d)
    else smem s off.

Definition apply_cp_async_group (gmem : Z -> Z) (grp : list cp_async_desc)
    (smem : smem_state) : smem_state :=
  fold_left (fun st d => apply_cp_async_desc gmem d st) grp smem.

(** ** 2. Asynchronous group queue instructions *)

Inductive cp_async_instr : Type :=
| CpAsyncIssue (d : cp_async_desc)
| CpAsyncCommitGroup
| CpAsyncWaitGroup (n : nat)
| CpAsyncWaitAll.

(** Pending FIFO queue of committed groups (head = oldest) plus open batch. *)
Record cp_async_queue : Type := mk_cp_async_queue {
  caq_open : list cp_async_desc;
  caq_committed : list (list cp_async_desc)
}.

Definition cp_async_drain_count (n total : nat) : nat :=
  if Nat.leb total n then 0%nat else (total - n)%nat.

Definition cp_async_step_queue (gmem : Z -> Z) (ins : cp_async_instr)
    (q : cp_async_queue) (smem : smem_state) : cp_async_queue * smem_state :=
  match ins with
  | CpAsyncIssue d =>
      (mk_cp_async_queue (caq_open q ++ [d]) (caq_committed q), smem)
  | CpAsyncCommitGroup =>
      (mk_cp_async_queue [] (caq_committed q ++ [caq_open q]), smem)
  | CpAsyncWaitGroup n =>
      let k := cp_async_drain_count n (length (caq_committed q)) in
      let drained := firstn k (caq_committed q) in
      let rem := skipn k (caq_committed q) in
      (mk_cp_async_queue (caq_open q) rem,
       fold_left (fun st g => apply_cp_async_group gmem g st) drained smem)
  | CpAsyncWaitAll =>
      let sm1 := fold_left (fun st g => apply_cp_async_group gmem g st) (caq_committed q) smem in
      (mk_cp_async_queue [] [], apply_cp_async_group gmem (caq_open q) sm1)
  end.

(** ** 3. In-flight write-write disjointness and conditional hardware conformance *)

Definition cp_async_desc_disjoint (d1 d2 : cp_async_desc) : Prop :=
  cad_stage d1 <> cad_stage d2 \/
  cad_dst_off d1 + cad_size d1 <= cad_dst_off d2 \/
  cad_dst_off d2 + cad_size d2 <= cad_dst_off d1.

Fixpoint cp_async_descs_disjoint (ds : list cp_async_desc) : Prop :=
  match ds with
  | [] => True
  | d :: rest =>
      (forall d', In d' rest -> cp_async_desc_disjoint d d') /\
      cp_async_descs_disjoint rest
  end.

Definition cp_async_queue_inflight (q : cp_async_queue) : list cp_async_desc :=
  concat (caq_committed q) ++ caq_open q.

Definition cp_async_queue_step (ins : cp_async_instr) (q : cp_async_queue)
    : cp_async_queue :=
  match ins with
  | CpAsyncIssue d => mk_cp_async_queue (caq_open q ++ [d]) (caq_committed q)
  | CpAsyncCommitGroup => mk_cp_async_queue [] (caq_committed q ++ [caq_open q])
  | CpAsyncWaitGroup n =>
      mk_cp_async_queue (caq_open q)
        (skipn (cp_async_drain_count n (length (caq_committed q))) (caq_committed q))
  | CpAsyncWaitAll => mk_cp_async_queue [] []
  end.

Fixpoint cp_async_no_ww_race_from (prog : list cp_async_instr) (q : cp_async_queue) : Prop :=
  cp_async_descs_disjoint (cp_async_queue_inflight q) /\
  match prog with
  | [] => True
  | ins :: rest => cp_async_no_ww_race_from rest (cp_async_queue_step ins q)
  end.

Definition cp_async_no_ww_race (prog : list cp_async_instr) : Prop :=
  cp_async_no_ww_race_from prog (mk_cp_async_queue [] []).

Definition cp_async_device : Type :=
  (Z -> Z) -> list cp_async_instr -> smem_state -> option smem_state.

Definition cp_async_exec_seq (gmem : Z -> Z) (prog : list cp_async_instr)
    (smem0 : smem_state) : cp_async_queue * smem_state :=
  fold_left (fun '(q, sm) ins => cp_async_step_queue gmem ins q sm)
            prog (mk_cp_async_queue [] [], smem0).

Definition cp_async_tile_conformance (device : cp_async_device) : Prop :=
  forall gmem prog smem0,
    (forall d, In (CpAsyncIssue d) prog -> cp_async_desc_wf d) ->
    cp_async_no_ww_race prog ->
    fst (cp_async_exec_seq gmem prog smem0) = mk_cp_async_queue [] [] ->
    device gmem prog smem0 = Some (snd (cp_async_exec_seq gmem prog smem0)).

(** The a100@v0 (sm_80) conditional device premise for [cp.async.{ca,cg}] tile staging. *)
Definition a100_cp_async_tile_conformance (device : cp_async_device) : Prop :=
  cp_async_tile_conformance device.

(** The h100@v0 (sm_90a) conditional device premise for [cp.async.{ca,cg}] tile staging. *)
Definition h100_cp_async_tile_conformance (device : cp_async_device) : Prop :=
  cp_async_tile_conformance device.
