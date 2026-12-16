(** * PTX atomic and Hopper TMA Reduce instruction contracts (minimal TCB spec)
    Defines the irreducible PTX ISA contracts and hardware conformance premises for:
    1. PTX [atom.global] / [atom.shared] ([add], [min], [max], [cas]) on
       [sm_80] (A100) and [sm_90a] (H100/GH200).
    2. Hopper TMA Reduce
       ([cp.reduce.async.bulk.tensor.{1d,2d,3d,4d,5d}.global.shared::cta.{add,min,max}.tile.bulk_group])
       on [sm_90a] only, gated by [capability_tma_bulk_tensor], 16-byte global
       base/stride and [CU_TENSOR_MAP_SWIZZLE_NONE] shared-memory alignment,
       valid 1..256 box extents with 16-byte row-width alignment, and
       [.bulk_group] completion (element dtype encoded in [CUtensorMap]).

    Device behaviour is an explicit predicate parameter, never an axiom. All
    derived reflection lemmas, conformance bridges, rejections, and
    satisfiability witnesses live in [Kcert.Analyses.staged.PtxAtomicsTheory]. *)

From Stdlib Require Import Strings.String Lists.List Sorting.Permutation
  ZArith.ZArith NArith.NArith Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AtomicReduction.
From Kcert.Spec.target Require Import Capabilities TmaBulkStore.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. PTX atomic address spaces, scopes, and capability guards *)

Inductive ptx_atomic_space := PtxGlobal | PtxShared.
Inductive ptx_atomic_scope := ScopeCta | ScopeGpu | ScopeSys.
Inductive ptx_atomic_sem := SemRelaxed | SemRelease | SemAcquire | SemAcqRel.

Definition ptx_atomic_space_eqb (a b : ptx_atomic_space) : bool :=
  match a, b with
  | PtxGlobal, PtxGlobal | PtxShared, PtxShared => true
  | _, _ => false
  end.

Definition ptx_space_matches_domain (sp : ptx_atomic_space) (d : memory_domain) : bool :=
  match sp, d with
  | PtxGlobal, GlobalDomain => true
  | PtxShared, WorkgroupDomain _ => true
  | _, _ => false
  end.

Definition ptx_atom_arch_supportedb (arch : string) : bool :=
  String.eqb arch "sm_80"%string || String.eqb arch "sm_90a"%string.

Definition ptx_atom_op_supportedb (sp : ptx_atomic_space) (op : atomic_op) : bool :=
  match sp, op with
  | PtxGlobal, _ | PtxShared, _ => true
  end.

Definition ptx_tma_reduce_cap_okb (caps : target_capabilities) (arch : string) : bool :=
  String.eqb arch "sm_90a"%string &&
  capability_selectedb capability_tma_bulk_tensor caps "sm_90a"%string.

Definition ptx_tma_reduce_op_supportedb (op : atomic_op) : bool :=
  match op with
  | AtomAddI32 | AtomMinI32 | AtomMaxI32
  | AtomAddU32 | AtomMinU32 | AtomMaxU32
  | AtomAddF32 => true
  | AtomCasI32 => false
  end.

(** ** 2. PTX [atom.global] / [atom.shared] contract and conformance premise *)

Record ptx_atom_inst := {
  pai_space : ptx_atomic_space;
  pai_scope : ptx_atomic_scope;
  pai_sem : ptx_atomic_sem;
  pai_op : atomic_op;
  pai_alloc : nat;
  pai_base : Z;
  pai_offset : Z;
  pai_alloc_size : Z;
  pai_domain : memory_domain;
}.

Definition ptx_atom_scope_validb (sp : ptx_atomic_space) (sc : ptx_atomic_scope) : bool :=
  match sp, sc with
  | PtxShared, ScopeCta => true
  | PtxShared, _ => false
  | PtxGlobal, _ => true
  end.

Definition ptx_atom_inst_validb (arch : string) (inst : ptx_atom_inst) : bool :=
  ptx_atom_arch_supportedb arch &&
  ptx_atom_op_supportedb (pai_space inst) (pai_op inst) &&
  ptx_space_matches_domain (pai_space inst) (pai_domain inst) &&
  ptx_atom_scope_validb (pai_space inst) (pai_scope inst) &&
  (0 <=? pai_base inst) && (0 <=? pai_offset inst) &&
  (pai_offset inst + 4 <=? pai_alloc_size inst) &&
  ((pai_base inst + pai_offset inst) mod 4 =? 0) &&
  (pai_offset inst mod 4 =? 0).

Record ptx_atom_submission := {
  pas_ctx : access_context;
  pas_inst : ptx_atom_inst;
  pas_val : Z;
}.

Definition ptx_atom_targets_regionb (inst : ptx_atom_inst) (r : reduction_region) : bool :=
  word_in_regionb (pai_alloc inst) (pai_offset inst) r &&
  atomic_op_eqb (pai_op inst) (rr_op r) &&
  ptx_space_matches_domain (pai_space inst) (rr_scope r).

Definition ptx_atom_to_event (sub : ptx_atom_submission) : epoch_event :=
  EvAtomicUpdate (pas_ctx sub) (pai_alloc (pas_inst sub))
    (pai_offset (pas_inst sub)) (pai_op (pas_inst sub)) (pas_val sub).

Definition ptx_atom_device_conformance (arch : string) (sp : ptx_atomic_space)
    (device : word_memory -> list reduction_region -> list ptx_atom_submission -> word_memory -> Prop)
    : Prop :=
  forall m0 active subs final,
    Forall (fun s =>
      pai_space (pas_inst s) = sp /\
      ptx_atom_inst_validb arch (pas_inst s) = true /\
      exists r, In r active /\
        ptx_atom_targets_regionb (pas_inst s) r = true /\
        domain_visible (pas_ctx s) (rr_scope r)) subs ->
    device m0 active subs final ->
    exists perm_subs,
      Permutation subs perm_subs /\
      let st0 := {| res_mem := m0; res_active := active; res_closed := false |} in
      let ref := run_epoch_events (map ptx_atom_to_event perm_subs ++ [EvFenceRelease]) st0 in
      forall a o, final a o = res_mem ref a o.

(** ** 3. Hopper TMA Reduce contract and conformance premise *)

Inductive tma_reduce_completion := TmaBulkGroup | TmaMbarrierTxComplete.

Definition tma_reduce_completion_global_validb (c : tma_reduce_completion) : bool :=
  match c with TmaBulkGroup => true | TmaMbarrierTxComplete => false end.

Definition tma_box_dim_validb (d : nat) : bool := Nat.leb 1 d && Nat.leb d 256.

Record ptx_tma_reduce_inst := {
  tri_op : atomic_op;
  tri_alloc : nat;
  tri_global_base : Z;
  tri_global_stride : Z;
  tri_smem_addr : Z;
  tri_box : bulk_box;
  tri_proxy_fenced : bool;
  tri_completion : tma_reduce_completion;
  tri_drained : bool;
}.

Definition ptx_tma_reduce_inst_validb (caps : target_capabilities) (arch : string)
    (inst : ptx_tma_reduce_inst) : bool :=
  ptx_tma_reduce_cap_okb caps arch &&
  ptx_tma_reduce_op_supportedb (tri_op inst) &&
  tma_reduce_completion_global_validb (tri_completion inst) &&
  (0 <=? tri_global_base inst) && (tri_global_base inst mod 16 =? 0) &&
  (0 <? tri_global_stride inst) && (tri_global_stride inst mod 16 =? 0) &&
  (0 <=? tri_smem_addr inst) && (tri_smem_addr inst mod 16 =? 0) &&
  tma_box_dim_validb (bb_d0 (tri_box inst)) &&
  tma_box_dim_validb (bb_d1 (tri_box inst)) &&
  tma_box_dim_validb (bb_d2 (tri_box inst)) &&
  ((Z.of_nat (bb_d0 (tri_box inst)) * 4) mod 16 =? 0) &&
  tri_proxy_fenced inst && tri_drained inst.

Record ptx_tma_reduce_epoch := {
  tre_inst : ptx_tma_reduce_inst;
  tre_buffer : nat -> Z;
}.

Definition tma_reduce_epoch_value (ep : ptx_tma_reduce_epoch) (gw : nat) : option Z :=
  bulk_epoch_value {| be_box := tri_box (tre_inst ep); be_buffer := tre_buffer ep |} gw.

Fixpoint tma_reduce_updates_at (gw : nat) (prog : list ptx_tma_reduce_epoch) : list Z :=
  match prog with
  | [] => []
  | ep :: rest =>
      match tma_reduce_epoch_value ep gw with
      | Some v => v :: tma_reduce_updates_at gw rest
      | None => tma_reduce_updates_at gw rest
      end
  end.

Definition ptx_tma_reduce_device_conformance (caps : target_capabilities) (arch : string)
    (device : atomic_op -> list ptx_tma_reduce_epoch -> (nat -> Z) -> (nat -> Z) -> Prop)
    : Prop :=
  forall op prog init final,
    Forall (fun ep =>
      ptx_tma_reduce_inst_validb caps arch (tre_inst ep) = true /\
      tri_op (tre_inst ep) = op) prog ->
    device op prog init final ->
    (forall gw, tma_reduce_updates_at gw prog = [] -> final gw = init gw) /\
    (forall gw,
      tma_reduce_updates_at gw prog <> [] ->
      exists perm_prog,
        Permutation prog perm_prog /\
        final gw = fold_atomic_int op (init gw) (tma_reduce_updates_at gw perm_prog)).
