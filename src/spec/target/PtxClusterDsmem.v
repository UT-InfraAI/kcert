(** * General Hopper Thread-Block Clusters (1..16 CTAs) and Cross-CTA DSMEM (Phase 4A)
    Minimal target-level ISA specification for general Hopper ([sm_90a]) clusters
    and cross-CTA DSMEM. Derived theorems live in [ClusterDsmemTheory]. *)

From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.

(** * 1. Cluster Geometry and Hopper Limits *)

Record cluster_dims : Type := mk_cluster_dims { cd_x : nat; cd_y : nat; cd_z : nat }.

Definition cluster_size (d : cluster_dims) : nat := cd_x d * cd_y d * cd_z d.
Definition is_pow2_cluster_size (n : nat) : Prop := n = 1 \/ n = 2 \/ n = 4 \/ n = 8 \/ n = 16.
Definition is_pow2_cluster_sizeb (n : nat) : bool :=
  (n =? 1) || (n =? 2) || (n =? 4) || (n =? 8) || (n =? 16).

Definition valid_hopper_cluster_dims (d : cluster_dims) : Prop :=
  1 <= cd_x d /\ 1 <= cd_y d /\ 1 <= cd_z d /\ cluster_size d <= 16.
Definition valid_hopper_cluster_dimsb (d : cluster_dims) : bool :=
  (1 <=? cd_x d) && (1 <=? cd_y d) && (1 <=? cd_z d) && (cluster_size d <=? 16).

Definition valid_hopper_pow2_cluster_dims (d : cluster_dims) : Prop :=
  valid_hopper_cluster_dims d /\ is_pow2_cluster_size (cluster_size d).
Definition valid_hopper_pow2_cluster_dimsb (d : cluster_dims) : bool :=
  valid_hopper_cluster_dimsb d && is_pow2_cluster_sizeb (cluster_size d).

Definition valid_portable_cluster_dims (d : cluster_dims) : Prop :=
  valid_hopper_cluster_dims d /\ cluster_size d <= 8.
Definition valid_portable_cluster_dimsb (d : cluster_dims) : bool :=
  valid_hopper_cluster_dimsb d && (cluster_size d <=? 8).

Definition cta_coords_valid (d : cluster_dims) (x y z : nat) : Prop :=
  x < cd_x d /\ y < cd_y d /\ z < cd_z d.
Definition linear_cta_rank (d : cluster_dims) (x y z : nat) : nat :=
  x + cd_x d * (y + cd_y d * z).
Definition valid_cta_rank (d : cluster_dims) (r : nat) : Prop := r < cluster_size d.

Record grid_dims : Type := mk_grid_dims { gd_x : nat; gd_y : nat; gd_z : nat }.
Definition grid_total_ctas (g : grid_dims) : nat := gd_x g * gd_y g * gd_z g.

Definition valid_cluster_grid (g : grid_dims) (d : cluster_dims) : Prop :=
  valid_hopper_cluster_dims d /\
  1 <= gd_x g /\ 1 <= gd_y g /\ 1 <= gd_z g /\
  gd_x g mod cd_x d = 0 /\ gd_y g mod cd_y d = 0 /\ gd_z g mod cd_z d = 0.
Definition valid_cluster_gridb (g : grid_dims) (d : cluster_dims) : bool :=
  valid_hopper_cluster_dimsb d &&
  (1 <=? gd_x g) && (1 <=? gd_y g) && (1 <=? gd_z g) &&
  (gd_x g mod cd_x d =? 0) && (gd_y g mod cd_y d =? 0) && (gd_z g mod cd_z d =? 0).

(** * 2. Cross-CTA DSMEM Address Mapping ([mapa.shared::cluster]) *)

Definition dsmem_addr (smem_bytes peer_rank smem_offset : nat) : nat :=
  peer_rank * smem_bytes + smem_offset.
Definition local_dsmem_addr (smem_bytes my_rank smem_offset : nat) : nat :=
  dsmem_addr smem_bytes my_rank smem_offset.
Definition dsmem_owner (smem_bytes addr : nat) : nat := addr / smem_bytes.
Definition dsmem_offset (smem_bytes addr : nat) : nat := addr mod smem_bytes.

(** * 3. Cluster DSMEM Operations and Asynchronous Phase-State Machine *)

Inductive dsmem_op : Type :=
| DsmemLocalStore (off val : nat)
| DsmemLocalLoad (off : nat)
| DsmemRemoteLoad (peer_rank off : nat)
| DsmemRemoteStore (peer_rank off val : nat)
| DsmemLocalAddRemote (peer_rank peer_off local_off dst_off : nat)
| DsmemRemoteMbarArrive (peer_rank mbar_id : nat)
| ClusterBarrierArrive
| ClusterBarrierWait.

Inductive dsmem_access_kind : Type := AkRead | AkWrite.

Definition op_accesses (smem_bytes cta : nat) (op : dsmem_op) : list (nat * dsmem_access_kind) :=
  match op with
  | DsmemLocalStore off _ => [(dsmem_addr smem_bytes cta off, AkWrite)]
  | DsmemLocalLoad off => [(dsmem_addr smem_bytes cta off, AkRead)]
  | DsmemRemoteLoad peer off => [(dsmem_addr smem_bytes peer off, AkRead)]
  | DsmemRemoteStore peer off _ => [(dsmem_addr smem_bytes peer off, AkWrite)]
  | DsmemLocalAddRemote peer peer_off local_off dst_off =>
      [(dsmem_addr smem_bytes cta local_off, AkRead);
       (dsmem_addr smem_bytes peer peer_off, AkRead);
       (dsmem_addr smem_bytes cta dst_off, AkWrite)]
  | DsmemRemoteMbarArrive _ _ | ClusterBarrierArrive | ClusterBarrierWait => []
  end.

Definition op_is_remote (op : dsmem_op) : bool :=
  match op with
  | DsmemRemoteLoad _ _ | DsmemRemoteStore _ _ _
  | DsmemLocalAddRemote _ _ _ _ | DsmemRemoteMbarArrive _ _ => true
  | DsmemLocalStore _ _ | DsmemLocalLoad _ | ClusterBarrierArrive | ClusterBarrierWait => false
  end.

Record dsmem_event : Type := mk_dsmem_event {
  ev_cta : nat; ev_op : dsmem_op; ev_wait_phase : nat; ev_arr_phase : nat; ev_obs_val : option nat
}.

Record dsmem_state : Type := mk_dsmem_state {
  ds_mem : nat -> nat; ds_arr_phase : nat -> nat;
  ds_wait_phase : nat -> nat; ds_mbar_arrivals : nat -> nat -> nat
}.

Definition dsmem_init_state (m0 : nat -> nat) : dsmem_state :=
  mk_dsmem_state m0 (fun _ => 0) (fun _ => 0) (fun _ _ => 0).
Definition mem_upd (m : nat -> nat) (a v : nat) : nat -> nat :=
  fun x => if x =? a then v else m x.
Definition nat_upd (f : nat -> nat) (k v : nat) : nat -> nat :=
  fun x => if x =? k then v else f x.
Definition mbar_upd (f : nat -> nat -> nat) (r m : nat) : nat -> nat -> nat :=
  fun r' m' => if (r' =? r) && (m' =? m) then S (f r' m') else f r' m'.

Inductive dsmem_step (N SB : nat) : dsmem_state -> dsmem_event -> dsmem_state -> Prop :=
| StepLocalStore : forall st r off v,
    r < N -> off < SB ->
    dsmem_step N SB st
      (mk_dsmem_event r (DsmemLocalStore off v) (ds_wait_phase st r) (ds_arr_phase st r) None)
      (mk_dsmem_state (mem_upd (ds_mem st) (dsmem_addr SB r off) v)
                      (ds_arr_phase st) (ds_wait_phase st) (ds_mbar_arrivals st))
| StepLocalLoad : forall st r off,
    r < N -> off < SB ->
    dsmem_step N SB st
      (mk_dsmem_event r (DsmemLocalLoad off) (ds_wait_phase st r) (ds_arr_phase st r)
                      (Some (ds_mem st (dsmem_addr SB r off)))) st
| StepRemoteLoad : forall st r peer off,
    r < N -> peer < N -> off < SB ->
    dsmem_step N SB st
      (mk_dsmem_event r (DsmemRemoteLoad peer off) (ds_wait_phase st r) (ds_arr_phase st r)
                      (Some (ds_mem st (dsmem_addr SB peer off)))) st
| StepRemoteStore : forall st r peer off v,
    r < N -> peer < N -> off < SB ->
    dsmem_step N SB st
      (mk_dsmem_event r (DsmemRemoteStore peer off v) (ds_wait_phase st r) (ds_arr_phase st r) None)
      (mk_dsmem_state (mem_upd (ds_mem st) (dsmem_addr SB peer off) v)
                      (ds_arr_phase st) (ds_wait_phase st) (ds_mbar_arrivals st))
| StepLocalAddRemote : forall st r peer peer_off local_off dst_off,
    r < N -> peer < N -> peer_off < SB -> local_off < SB -> dst_off < SB ->
    dsmem_step N SB st
      (mk_dsmem_event r (DsmemLocalAddRemote peer peer_off local_off dst_off)
                      (ds_wait_phase st r) (ds_arr_phase st r)
                      (Some (ds_mem st (dsmem_addr SB r local_off) +
                             ds_mem st (dsmem_addr SB peer peer_off))))
      (mk_dsmem_state
         (mem_upd (ds_mem st) (dsmem_addr SB r dst_off)
                  (ds_mem st (dsmem_addr SB r local_off) +
                   ds_mem st (dsmem_addr SB peer peer_off)))
         (ds_arr_phase st) (ds_wait_phase st) (ds_mbar_arrivals st))
| StepRemoteMbarArrive : forall st r peer m,
    r < N -> peer < N ->
    dsmem_step N SB st
      (mk_dsmem_event r (DsmemRemoteMbarArrive peer m) (ds_wait_phase st r) (ds_arr_phase st r) None)
      (mk_dsmem_state (ds_mem st) (ds_arr_phase st) (ds_wait_phase st)
                      (mbar_upd (ds_mbar_arrivals st) peer m))
| StepClusterArrive : forall st r,
    r < N -> ds_arr_phase st r = ds_wait_phase st r ->
    dsmem_step N SB st
      (mk_dsmem_event r ClusterBarrierArrive (ds_wait_phase st r) (ds_arr_phase st r) None)
      (mk_dsmem_state (ds_mem st) (nat_upd (ds_arr_phase st) r (S (ds_arr_phase st r)))
                      (ds_wait_phase st) (ds_mbar_arrivals st))
| StepClusterWait : forall st r,
    r < N -> ds_arr_phase st r = S (ds_wait_phase st r) ->
    (forall k, k < N -> ds_wait_phase st r < ds_arr_phase st k) ->
    dsmem_step N SB st
      (mk_dsmem_event r ClusterBarrierWait (ds_wait_phase st r) (ds_arr_phase st r) None)
      (mk_dsmem_state (ds_mem st) (ds_arr_phase st)
                      (nat_upd (ds_wait_phase st) r (S (ds_wait_phase st r)))
                      (ds_mbar_arrivals st)).

Inductive dsmem_steps (N SB : nat) : dsmem_state -> list dsmem_event -> dsmem_state -> Prop :=
| StepsNil : forall st, dsmem_steps N SB st [] st
| StepsCons : forall st ev st1 tr st2,
    dsmem_step N SB st ev st1 -> dsmem_steps N SB st1 tr st2 ->
    dsmem_steps N SB st (ev :: tr) st2.

(** * 4. Cluster-Barrier Happens-Before and Race-Freedom *)

Definition cb_hb (e1 e2 : dsmem_event) : Prop :=
  ev_cta e1 = ev_cta e2 \/ ev_arr_phase e1 < ev_wait_phase e2.

Definition events_conflict (smem_bytes : nat) (e1 e2 : dsmem_event) : Prop :=
  exists addr k1 k2,
    In (addr, k1) (op_accesses smem_bytes (ev_cta e1) (ev_op e1)) /\
    In (addr, k2) (op_accesses smem_bytes (ev_cta e2) (ev_op e2)) /\
    (k1 = AkWrite \/ k2 = AkWrite).

Definition trace_race_free (smem_bytes : nat) (tr : list dsmem_event) : Prop :=
  forall i j e1 e2,
    i < j -> nth_error tr i = Some e1 -> nth_error tr j = Some e2 ->
    events_conflict smem_bytes e1 e2 -> cb_hb e1 e2.
