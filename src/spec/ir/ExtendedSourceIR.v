(** * Extended source IR definitions (minimal TCB spec, zero proofs/axioms).
    Irreducible AST & operational semantics for:
    1. IEEE 754 binary64 ([ExtFloat64]) scalar/memref types & 8-byte layout.
    2. Bounded-variant [scf.while] loops ([ext_while_loop]).
    3. Source [memref.atomic_rmw] bridged to [AtomicReduction.atomic_op].
    4. Indirect indexed load/store & [cu_seqlens] varlen [scf.for] forms.
    5. Multi-dimensional strided memref descriptors & rank-1 flattening.

    All derived theorems live in [Kcert.Analyses.staged.ExtendedSourceIntakeTheory]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import FloatingBits IndirectAccess.
From Kcert.Spec.machine Require Import AtomicReduction.
From Kcert.Spec.target Require Import MmaFp64AndAts.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. IEEE 754 binary64 ([f64]) scalar and memref layout *)

Inductive ext_source_type :=
  | ExtFloat64
  | ExtFloat64Memref (extent : Z) (base_byte : Z).

Definition ext_f64_desc : floating_format_descriptor := f64_format_desc.
Definition ext_f64_bytes : Z := 8.
Definition ext_f64_elem_addr (base_byte idx : Z) : Z := base_byte + ext_f64_bytes * idx.
Definition ext_f64_memref_wf (extent base_byte : Z) : Prop :=
  0 <= extent /\ base_byte mod ext_f64_bytes = 0.

(** ** 2. Bounded-variant [scf.while] loop and bounded [scf.for] *)

Record ext_while_loop (S : Type) := {
  ew_cond : S -> bool;
  ew_step : S -> S;
  ew_variant : S -> nat;
}.
Arguments ew_cond {S} _.
Arguments ew_step {S} _.
Arguments ew_variant {S} _.

Definition ext_while_variant_decreases {S : Type} (w : ext_while_loop S) : Prop :=
  forall s, ew_cond w s = true -> (ew_variant w (ew_step w s) < ew_variant w s)%nat.

Fixpoint eval_ext_while {S : Type} (fuel : nat) (w : ext_while_loop S) (st : S) : option S :=
  match fuel with
  | O => None
  | S rest => if ew_cond w st then eval_ext_while rest w (ew_step w st) else Some st
  end.

Fixpoint eval_bounded_for {S : Type} (iters : nat) (cond : S -> bool) (step : S -> S) (st : S) : S :=
  match iters with
  | O => st
  | S rest => if cond st then eval_bounded_for rest cond step (step st) else st
  end.

(** ** 3. Source [memref.atomic_rmw] bridged to [AtomicReduction] *)

Record ext_atomic_rmw_op := {
  earmw_alloc : nat;
  earmw_index : Z;
  earmw_op : atomic_op;
  earmw_value : Z;
}.

Definition eval_ext_atomic_rmw (op : ext_atomic_rmw_op) (m : word_memory) : word_memory :=
  word_mem_atomic m (earmw_alloc op) (4 * earmw_index op) (earmw_op op) (earmw_value op).

Definition run_ext_atomic_rmw (ops : list ext_atomic_rmw_op) (m0 : word_memory) : word_memory :=
  fold_left (fun m op => eval_ext_atomic_rmw op m) ops m0.

Definition ext_atomic_rmw_in_region (op : ext_atomic_rmw_op) (r : reduction_region) : Prop :=
  earmw_op op = rr_op r /\ word_in_region (earmw_alloc op) (4 * earmw_index op) r.

(** ** 4. Indirect indexed load/store and [cu_seqlens] varlen [scf.for] *)

Inductive ext_indirect_source :=
  | ExtIndirectGather (g : indirect_gather_spec)
  | ExtIndirectScatter (s : indirect_scatter_spec)
  | ExtIndirectScatterAdd (sa : indirect_scatter_add_spec).

Definition eval_ext_indirect (src : ext_indirect_source) (order : list nat) (m0 : word_memory) : word_memory :=
  match src with
  | ExtIndirectGather g => run_gather g order m0
  | ExtIndirectScatter s => run_scatter s order m0
  | ExtIndirectScatterAdd sa => run_scatter_add sa order m0
  end.

Record ext_varlen_for := {
  evf_cu_seqlens : list Z;
  evf_total_tokens : Z;
  evf_batch_count : nat;
}.

Definition ext_varlen_for_wf (v : ext_varlen_for) : Prop :=
  cu_seqlens_wf (evf_cu_seqlens v) (evf_total_tokens v) /\
  length (evf_cu_seqlens v) = S (evf_batch_count v).

Definition ext_varlen_for_segment (v : ext_varlen_for) (b : nat) : option varlen_segment :=
  cu_seqlens_segment (evf_cu_seqlens v) b.

(** ** 5. Multi-dimensional strided memref descriptor and rank-1 flattening *)

Record ext_strided_memref := {
  esm_alloc : nat; esm_offset : Z; esm_extents : list Z; esm_strides : list Z;
}.
Definition esm_rank (d : ext_strided_memref) : nat := length (esm_extents d).

Fixpoint esm_linear_offset (indices strides : list Z) : Z :=
  match indices, strides with
  | i :: irest, s :: srest => i * s + esm_linear_offset irest srest
  | _, _ => 0
  end.

Definition esm_flatten_index (d : ext_strided_memref) (indices : list Z) : Z :=
  esm_offset d + esm_linear_offset indices (esm_strides d).

Fixpoint esm_span (extents strides : list Z) : Z :=
  match extents, strides with
  | [], [] => 1
  | e :: erest, s :: srest => (e - 1) * s + esm_span erest srest
  | _, _ => 0
  end.

Definition esm_flat_extent (d : ext_strided_memref) : Z :=
  esm_offset d + esm_span (esm_extents d) (esm_strides d).

Fixpoint esm_nonoverlapping_strides (extents strides : list Z) : Prop :=
  match extents, strides with
  | [], [] => True
  | e :: erest, s :: srest =>
      0 < e /\ 0 < s /\ esm_span erest srest <= s /\
      esm_nonoverlapping_strides erest srest
  | _, _ => False
  end.

Definition esm_in_bounds (extents indices : list Z) : Prop :=
  Forall2 (fun e i => 0 <= i < e) extents indices.

Definition esm_load (d : ext_strided_memref) (elem_bytes : Z) (m : word_memory) (indices : list Z) : Z :=
  m (esm_alloc d) (elem_bytes * esm_flatten_index d indices).

Definition esm_store (d : ext_strided_memref) (elem_bytes : Z) (m : word_memory) (indices : list Z) (v : Z) : word_memory :=
  word_mem_write m (esm_alloc d) (elem_bytes * esm_flatten_index d indices) v.

Definition esm_flat_descriptor (d : ext_strided_memref) : ext_strided_memref :=
  {| esm_alloc := esm_alloc d; esm_offset := 0; esm_extents := [esm_flat_extent d]; esm_strides := [1] |}.
