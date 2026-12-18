(** * Bounds-checked indirect memory accesses and symbolic/varlen loop bounds
    Minimal IR specification for:
    1. Bounds-checked indirect [gather] ([out[i] = src[idx[i]]]), injective
       plain [scatter] ([dst[idx[i]] = val[i]]), and arbitrary-index atomic
       [scatter_add] ([dst[idx[i]] op= val[i]] via [AtomicReduction]).
    2. Symbolic variable-length loop segments ([varlen_segment := (seg_start, seg_end)])
       and monotone [cu_seqlens] partitions (FlashAttention varlen / MoE buckets).

    All derived race-freedom, permutation-determinism, and disjoint-partition
    proofs live in [Kcert.Analyses.staged.IndirectAccessTheory]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import AtomicReduction.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Index bounds, injectivity, and indirect access descriptors *)

Definition indices_in_bounds (count : nat) (extent : Z) (idx : nat -> Z) : Prop :=
  forall i, (i < count)%nat -> 0 <= idx i < extent.

Definition indices_injective (count : nat) (idx : nat -> Z) : Prop :=
  forall i j, (i < count)%nat -> (j < count)%nat -> idx i = idx j -> i = j.

Record indirect_gather_spec := {
  ig_src_alloc : nat;
  ig_out_alloc : nat;
  ig_extent : Z;
  ig_count : nat;
  ig_indices : nat -> Z;
}.

Record indirect_scatter_spec := {
  is_dst_alloc : nat;
  is_extent : Z;
  is_count : nat;
  is_indices : nat -> Z;
  is_values : nat -> Z;
}.

Record indirect_scatter_add_spec := {
  isa_dst_alloc : nat;
  isa_extent : Z;
  isa_count : nat;
  isa_op : atomic_op;
  isa_indices : nat -> Z;
  isa_values : nat -> Z;
}.

(** ** 2. Word-level indirect access events and execution semantics *)

Inductive indirect_access_kind := IaRead | IaWrite.

Record indirect_access := {
  ia_task : nat;
  ia_kind : indirect_access_kind;
  ia_alloc : nat;
  ia_index : Z;
}.

Definition indirect_access_conflicts (a b : indirect_access) : Prop :=
  ia_task a <> ia_task b /\
  ia_alloc a = ia_alloc b /\
  ia_index a = ia_index b /\
  (ia_kind a = IaWrite \/ ia_kind b = IaWrite).

Definition gather_task_accesses (g : indirect_gather_spec) (i : nat) : list indirect_access :=
  [ {| ia_task := i; ia_kind := IaRead;  ia_alloc := ig_src_alloc g; ia_index := ig_indices g i |};
    {| ia_task := i; ia_kind := IaWrite; ia_alloc := ig_out_alloc g; ia_index := Z.of_nat i |} ].

Definition scatter_task_accesses (s : indirect_scatter_spec) (i : nat) : list indirect_access :=
  [ {| ia_task := i; ia_kind := IaWrite; ia_alloc := is_dst_alloc s; ia_index := is_indices s i |} ].

Definition step_gather (g : indirect_gather_spec) (m : word_memory) (i : nat) : word_memory :=
  word_mem_write m (ig_out_alloc g) (4 * Z.of_nat i) (m (ig_src_alloc g) (4 * ig_indices g i)).

Definition run_gather (g : indirect_gather_spec) (order : list nat) (m0 : word_memory) : word_memory :=
  fold_left (step_gather g) order m0.

Definition step_scatter (s : indirect_scatter_spec) (m : word_memory) (i : nat) : word_memory :=
  word_mem_write m (is_dst_alloc s) (4 * is_indices s i) (is_values s i).

Definition run_scatter (s : indirect_scatter_spec) (order : list nat) (m0 : word_memory) : word_memory :=
  fold_left (step_scatter s) order m0.

Definition step_scatter_add (sa : indirect_scatter_add_spec) (m : word_memory) (i : nat) : word_memory :=
  word_mem_atomic m (isa_dst_alloc sa) (4 * isa_indices sa i) (isa_op sa) (isa_values sa i).

Definition run_scatter_add (sa : indirect_scatter_add_spec) (order : list nat) (m0 : word_memory) : word_memory :=
  fold_left (step_scatter_add sa) order m0.

(** ** 3. Symbolic / variable-length loop bounds ([cu_seqlens] / MoE buckets) *)

Record varlen_segment := {
  seg_start : Z;
  seg_end : Z;
}.

Definition varlen_segment_wf (total_tokens : Z) (s : varlen_segment) : Prop :=
  0 <= seg_start s <= seg_end s /\ seg_end s <= total_tokens.

Definition token_in_segment (tok : Z) (s : varlen_segment) : Prop :=
  seg_start s <= tok < seg_end s.

Definition cu_seqlens_wf (cu : list Z) (total_tokens : Z) : Prop :=
  match cu with
  | [] => False
  | c0 :: _ =>
      c0 = 0 /\
      last cu 0 = total_tokens /\
      forall i a b, nth_error cu i = Some a -> nth_error cu (S i) = Some b -> a <= b
  end.

Definition cu_seqlens_segment (cu : list Z) (b : nat) : option varlen_segment :=
  match nth_error cu b, nth_error cu (S b) with
  | Some s, Some e => Some {| seg_start := s; seg_end := e |}
  | _, _ => None
  end.
