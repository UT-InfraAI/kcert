(** * Scoped Acquire/Release Synchronization and DRF-RA Byte-Memory Semantics
    Minimal machine-level specification for the four-level GPU synchronization
    scope lattice, PTX MCM morally-strong [scoped_sw]/[scoped_hb], DRF-RA
    race-freedom, and causal byte visibility. Derived theorems live in
    [Kcert.Analyses.staged.ScopedAcquireReleaseTheory]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ReadFrom.
Import ListNotations.
Open Scope Z_scope.

(** ** Scope lattice *)

Inductive sync_scope := ScopeCta | ScopeCluster | ScopeGpu | ScopeSys.

Definition sync_scope_eqb (a b : sync_scope) : bool :=
  match a, b with
  | ScopeCta, ScopeCta | ScopeCluster, ScopeCluster
  | ScopeGpu, ScopeGpu | ScopeSys, ScopeSys => true
  | _, _ => false
  end.

Definition scope_rank (sc : sync_scope) : nat :=
  match sc with
  | ScopeCta => 0%nat | ScopeCluster => 1%nat | ScopeGpu => 2%nat | ScopeSys => 3%nat
  end.

Definition scope_le (a b : sync_scope) : Prop := (scope_rank a <= scope_rank b)%nat.
Definition scope_leb (a b : sync_scope) : bool := Nat.leb (scope_rank a) (scope_rank b).

(** ** Thread hierarchy and scope membership *)

Record scoped_thread := { st_gpu : N; st_cluster : N; st_cta : N; st_tid : N; }.

Definition scoped_thread_context (t : scoped_thread) : access_context :=
  {| context_block := st_cta t; context_thread := st_tid t |}.

Definition scoped_thread_eqb (a b : scoped_thread) : bool :=
  N.eqb (st_gpu a) (st_gpu b) && N.eqb (st_cluster a) (st_cluster b) &&
  N.eqb (st_cta a) (st_cta b) && N.eqb (st_tid a) (st_tid b).

Definition threads_in_scope (sc : sync_scope) (t1 t2 : scoped_thread) : Prop :=
  match sc with
  | ScopeCta => st_gpu t1 = st_gpu t2 /\ st_cluster t1 = st_cluster t2 /\ st_cta t1 = st_cta t2
  | ScopeCluster => st_gpu t1 = st_gpu t2 /\ st_cluster t1 = st_cluster t2
  | ScopeGpu => st_gpu t1 = st_gpu t2
  | ScopeSys => True
  end.

Definition threads_in_scopeb (sc : sync_scope) (t1 t2 : scoped_thread) : bool :=
  match sc with
  | ScopeCta => N.eqb (st_gpu t1) (st_gpu t2) && N.eqb (st_cluster t1) (st_cluster t2) && N.eqb (st_cta t1) (st_cta t2)
  | ScopeCluster => N.eqb (st_gpu t1) (st_gpu t2) && N.eqb (st_cluster t1) (st_cluster t2)
  | ScopeGpu => N.eqb (st_gpu t1) (st_gpu t2)
  | ScopeSys => true
  end.

(** ** Memory and synchronization operations *)

Inductive scoped_op :=
  | OpPlainLoad | OpPlainStore
  | OpRelaxedStore (sc : sync_scope) | OpRelaxedLoad (sc : sync_scope)
  | OpReleaseStore (sc : sync_scope) | OpAcquireLoad (sc : sync_scope)
  | OpFenceAcqRel (sc : sync_scope).

Definition op_is_write (op : scoped_op) : bool :=
  match op with OpPlainStore | OpRelaxedStore _ | OpReleaseStore _ => true | _ => false end.
Definition op_is_read (op : scoped_op) : bool :=
  match op with OpPlainLoad | OpRelaxedLoad _ | OpAcquireLoad _ => true | _ => false end.
Definition op_is_mem (op : scoped_op) : bool := op_is_write op || op_is_read op.
Definition op_is_plain (op : scoped_op) : bool :=
  match op with OpPlainLoad | OpPlainStore => true | _ => false end.

Definition op_scope (op : scoped_op) : option sync_scope :=
  match op with
  | OpRelaxedStore sc | OpRelaxedLoad sc | OpReleaseStore sc
  | OpAcquireLoad sc | OpFenceAcqRel sc => Some sc
  | OpPlainLoad | OpPlainStore => None
  end.

Definition op_is_strong_write (op : scoped_op) (sc : sync_scope) : Prop :=
  op = OpRelaxedStore sc \/ op = OpReleaseStore sc.
Definition op_is_strong_read (op : scoped_op) (sc : sync_scope) : Prop :=
  op = OpRelaxedLoad sc \/ op = OpAcquireLoad sc.

Definition op_scope_le (op1 op2 : scoped_op) : Prop :=
  match op1, op2 with
  | OpPlainLoad, OpPlainLoad | OpPlainStore, OpPlainStore => True
  | OpRelaxedStore sc1, OpRelaxedStore sc2
  | OpRelaxedLoad sc1, OpRelaxedLoad sc2
  | OpReleaseStore sc1, OpReleaseStore sc2
  | OpAcquireLoad sc1, OpAcquireLoad sc2
  | OpFenceAcqRel sc1, OpFenceAcqRel sc2 => scope_le sc1 sc2
  | _, _ => False
  end.

Record scoped_event := {
  se_thread : scoped_thread; se_op : scoped_op; se_domain : memory_domain;
  se_allocation : nat; se_base : Z; se_offset : Z;
  se_width : storage_width; se_bytes : list Z;
}.

Definition se_address (e : scoped_event) : Z := se_base e + se_offset e.
Definition se_end (e : scoped_event) : Z := se_address e + Z.of_nat (storage_bytes (se_width e)).
Definition scoped_same_location (a b : scoped_event) : Prop :=
  se_domain a = se_domain b /\ se_address a = se_address b /\ se_width a = se_width b.
Definition scoped_intervals_overlap (a b : scoped_event) : Prop :=
  se_address a < se_end b /\ se_address b < se_end a.
Definition scoped_intervals_disjoint (a b : scoped_event) : Prop :=
  se_end a <= se_address b \/ se_end b <= se_address a.
Definition scoped_byte_conflict (a b : scoped_event) : Prop :=
  op_is_mem (se_op a) = true /\ op_is_mem (se_op b) = true /\
  se_domain a = se_domain b /\ scoped_intervals_overlap a b /\
  (op_is_write (se_op a) = true \/ op_is_write (se_op b) = true).

(** ** Execution graph relations: [po], morally-strong [sw], and [hb] *)

Definition scoped_po (trace : list scoped_event) (i j : nat) : Prop :=
  (i < j)%nat /\ exists ei ej,
    nth_error trace i = Some ei /\ nth_error trace j = Some ej /\ se_thread ei = se_thread ej.

Definition morally_strong (sc_r sc_a : sync_scope) (t_r t_a : scoped_thread) : Prop :=
  threads_in_scope sc_r t_r t_a /\ threads_in_scope sc_a t_r t_a.

Definition rf_observes (trace : list scoped_event) (rf : nat -> nat -> Prop) (iw ir : nat) : Prop :=
  (iw < ir)%nat /\ rf iw ir /\ exists ew er,
    nth_error trace iw = Some ew /\ nth_error trace ir = Some er /\
    op_is_write (se_op ew) = true /\ op_is_read (se_op er) = true /\
    scoped_same_location ew er /\ se_bytes er = se_bytes ew.

Inductive scoped_sw (trace : list scoped_event) (rf : nat -> nat -> Prop) : nat -> nat -> Prop :=
  | SwRelAcq : forall i j er ea sc_r sc_a,
      nth_error trace i = Some er -> nth_error trace j = Some ea ->
      se_op er = OpReleaseStore sc_r -> se_op ea = OpAcquireLoad sc_a ->
      rf_observes trace rf i j -> morally_strong sc_r sc_a (se_thread er) (se_thread ea) ->
      scoped_sw trace rf i j
  | SwFenceFence : forall i_f i_w j_l j_f e_fr e_w e_l e_fa sc_r sc_w sc_l sc_a,
      nth_error trace i_f = Some e_fr -> se_op e_fr = OpFenceAcqRel sc_r ->
      scoped_po trace i_f i_w -> nth_error trace i_w = Some e_w ->
      op_is_strong_write (se_op e_w) sc_w -> rf_observes trace rf i_w j_l ->
      nth_error trace j_l = Some e_l -> op_is_strong_read (se_op e_l) sc_l ->
      morally_strong sc_w sc_l (se_thread e_w) (se_thread e_l) ->
      scoped_po trace j_l j_f -> nth_error trace j_f = Some e_fa ->
      se_op e_fa = OpFenceAcqRel sc_a -> morally_strong sc_r sc_a (se_thread e_fr) (se_thread e_fa) ->
      scoped_sw trace rf i_f j_f
  | SwFenceAcq : forall i_f i_w j_a e_fr e_w ea sc_r sc_w sc_a,
      nth_error trace i_f = Some e_fr -> se_op e_fr = OpFenceAcqRel sc_r ->
      scoped_po trace i_f i_w -> nth_error trace i_w = Some e_w ->
      op_is_strong_write (se_op e_w) sc_w -> rf_observes trace rf i_w j_a ->
      nth_error trace j_a = Some ea -> se_op ea = OpAcquireLoad sc_a ->
      morally_strong sc_w sc_a (se_thread e_w) (se_thread ea) ->
      morally_strong sc_r sc_a (se_thread e_fr) (se_thread ea) ->
      scoped_sw trace rf i_f j_a
  | SwRelFence : forall i_r j_l j_f er e_l e_fa sc_r sc_l sc_a,
      nth_error trace i_r = Some er -> se_op er = OpReleaseStore sc_r ->
      rf_observes trace rf i_r j_l -> nth_error trace j_l = Some e_l ->
      op_is_strong_read (se_op e_l) sc_l -> morally_strong sc_r sc_l (se_thread er) (se_thread e_l) ->
      scoped_po trace j_l j_f -> nth_error trace j_f = Some e_fa ->
      se_op e_fa = OpFenceAcqRel sc_a -> morally_strong sc_r sc_a (se_thread er) (se_thread e_fa) ->
      scoped_sw trace rf i_r j_f.

Inductive scoped_hb (trace : list scoped_event) (rf : nat -> nat -> Prop) : nat -> nat -> Prop :=
  | HbPo : forall i j, scoped_po trace i j -> scoped_hb trace rf i j
  | HbSw : forall i j, scoped_sw trace rf i j -> scoped_hb trace rf i j
  | HbTrans : forall i k j, scoped_hb trace rf i k -> scoped_hb trace rf k j -> scoped_hb trace rf i j.

(** ** DRF-RA Data-Race Freedom and Causal Byte Visibility *)

Definition data_race (trace : list scoped_event) (rf : nat -> nat -> Prop) (i j : nat) : Prop :=
  i <> j /\ exists a b,
    nth_error trace i = Some a /\ nth_error trace j = Some b /\
    scoped_byte_conflict a b /\ (op_is_plain (se_op a) = true \/ op_is_plain (se_op b) = true) /\
    ~ scoped_hb trace rf i j /\ ~ scoped_hb trace rf j i.

Definition drf_ra_race_free (trace : list scoped_event) (rf : nat -> nat -> Prop) : Prop :=
  forall i j, ~ data_race trace rf i j.

Definition scoped_writes_byte (trace : list scoped_event) (pos : nat)
    (r : scoped_event) (byte : nat) (value : Z) : Prop :=
  exists w,
    nth_error trace pos = Some w /\ op_is_write (se_op w) = true /\
    se_domain w = se_domain r /\ se_address w <= se_address r + Z.of_nat byte < se_end w /\
    nth_error (se_bytes w) (Z.to_nat (se_address r + Z.of_nat byte - se_address w)) = Some value.

Definition scoped_initial_byte (initial : byte_memory) (r : scoped_event) (byte : nat) : option Z :=
  match initial (se_allocation r) with
  | None => None | Some a => allocation_cells a (se_offset r + Z.of_nat byte)
  end.

Definition scoped_source_constraints (initial : byte_memory) (trace : list scoped_event)
    (rf : nat -> nat -> Prop) (i : nat) (r : scoped_event) (byte : nat) (value : Z)
    (source : byte_source) : Prop :=
  match source with
  | InitialSource =>
      scoped_initial_byte initial r byte = Some value /\
      forall j other, scoped_writes_byte trace j r byte other -> ~ scoped_hb trace rf j i
  | WriteSource j =>
      scoped_writes_byte trace j r byte value /\ ~ scoped_hb trace rf i j /\
      forall k other, scoped_writes_byte trace k r byte other ->
        scoped_hb trace rf k i -> ~ scoped_hb trace rf j k
  end.

Definition scoped_causal_visibility (initial : byte_memory) (trace : list scoped_event)
    (rf : nat -> nat -> Prop) (sources : read_sources) : Prop :=
  forall i r byte value,
    nth_error trace i = Some r -> op_is_read (se_op r) = true ->
    (byte < storage_bytes (se_width r))%nat -> nth_error (se_bytes r) byte = Some value ->
    exists source, sources i byte = Some source /\
      scoped_source_constraints initial trace rf i r byte value source.
