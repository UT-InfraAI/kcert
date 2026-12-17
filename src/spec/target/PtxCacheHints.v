(** * PTX L2 cache prefetch and eviction policy hints specification (sm_80 & sm_90a)
    Minimal ISA specification and conditional hardware erasure premise for
    non-semantic PTX cache hints ([L2::{64B,128B,256B}], [L2::evict_*],
    [cp.async.{ca,cg}], and [prefetch.global.{L1,L2}]). Derived erasure and
    equivalence theorems live in [Kcert.Analyses.staged.CacheHintsTheory]. *)
From Stdlib Require Import ZArith.ZArith Strings.String Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.
Open Scope Z_scope.

Inductive cache_prefetch_size : Type := L2_64B | L2_128B | L2_256B.
Inductive cache_eviction_policy : Type := EvictNormal | EvictFirst | EvictLast | EvictUnchanged.
Inductive cp_async_cache_op : Type := CpAsyncCa | CpAsyncCg.
Inductive prefetch_hint : Type := PrefetchL1 | PrefetchL2.

Record l2_load_hint : Type := mk_l2_load_hint {
  l2h_prefetch : option cache_prefetch_size;
  l2h_eviction : option cache_eviction_policy
}.
Definition l2_hint_none : l2_load_hint := mk_l2_load_hint None None.

Definition ptx_prefetch_size_str (sz : cache_prefetch_size) : string :=
  match sz with L2_64B => "L2::64B"%string | L2_128B => "L2::128B"%string | L2_256B => "L2::256B"%string end.
Definition ptx_eviction_policy_str (pol : cache_eviction_policy) : string :=
  match pol with
  | EvictNormal => "L2::evict_normal"%string | EvictFirst => "L2::evict_first"%string
  | EvictLast => "L2::evict_last"%string | EvictUnchanged => "L2::evict_unchanged"%string
  end.
Definition ptx_cp_async_op_str (op : cp_async_cache_op) : string :=
  match op with CpAsyncCa => "ca"%string | CpAsyncCg => "cg"%string end.
Definition ptx_prefetch_hint_str (h : prefetch_hint) : string :=
  match h with PrefetchL1 => "prefetch.global.L1"%string | PrefetchL2 => "prefetch.global.L2"%string end.

(** ** Target support and width guards ([sm_80] & [sm_90a]) *)
Definition ptx_cache_hint_arch_okb (arch : string) : bool :=
  String.eqb arch "sm_80"%string || String.eqb arch "sm_90a"%string.
Definition ptx_cp_async_bytes_okb (op : cp_async_cache_op) (bytes : nat) : bool :=
  match op with
  | CpAsyncCa => Nat.eqb bytes 4 || Nat.eqb bytes 8 || Nat.eqb bytes 16
  | CpAsyncCg => Nat.eqb bytes 16
  end.

(** ** Hinted trace steps and syntactic hint erasure *)
Inductive cache_hint_step (plain_step : Type) : Type :=
| ChPlain (s : plain_step)
| ChHintedLoad (addr : Z) (width : nat) (hint : l2_load_hint)
| ChHintedCpAsync (dst_smem src_gmem : Z) (bytes : nat) (op : cp_async_cache_op) (hint : l2_load_hint)
| ChPrefetch (level : prefetch_hint) (addr : Z).
Arguments ChPlain {plain_step} s.
Arguments ChHintedLoad {plain_step} addr width hint.
Arguments ChHintedCpAsync {plain_step} dst_smem src_gmem bytes op hint.
Arguments ChPrefetch {plain_step} level addr.

Definition cache_hint_step_admittedb {plain_step : Type} (arch : string)
    (st : cache_hint_step plain_step) : bool :=
  match st with
  | ChPlain _ => true
  | ChHintedLoad _ _ _ | ChPrefetch _ _ => ptx_cache_hint_arch_okb arch
  | ChHintedCpAsync _ _ bytes op _ => ptx_cache_hint_arch_okb arch && ptx_cp_async_bytes_okb op bytes
  end.

Definition cache_hint_trace_admittedb {plain_step : Type} (arch : string)
    (tr : list (cache_hint_step plain_step)) : bool :=
  forallb (cache_hint_step_admittedb arch) tr.

Definition erase_cache_hints_trace {plain_step : Type}
    (tr : list (cache_hint_step plain_step)) : list (cache_hint_step plain_step) :=
  flat_map (fun st =>
    match st with
    | ChPlain s => [ChPlain s]
    | ChHintedLoad addr width _ => [ChHintedLoad addr width l2_hint_none]
    | ChHintedCpAsync dst src bytes op _ => [ChHintedCpAsync dst src bytes op l2_hint_none]
    | ChPrefetch _ _ => []
    end) tr.

(** ** Conditional hardware premise: semantic erasure (zero axioms) *)
Definition cache_hint_device (plain_step state : Type) : Type :=
  list (cache_hint_step plain_step) -> state -> list Z -> state -> Prop.

Definition ptx_cache_hint_semantic_erasure {plain_step state : Type} (arch : string)
    (device : cache_hint_device plain_step state) : Prop :=
  forall tr init obs final,
    cache_hint_trace_admittedb arch tr = true ->
    device tr init obs final ->
    device (erase_cache_hints_trace tr) init obs final.

Definition a100_cache_hint_semantic_erasure {plain_step state : Type}
    (device : cache_hint_device plain_step state) : Prop :=
  ptx_cache_hint_semantic_erasure "sm_80"%string device.

Definition h100_cache_hint_semantic_erasure {plain_step state : Type}
    (device : cache_hint_device plain_step state) : Prop :=
  ptx_cache_hint_semantic_erasure "sm_90a"%string device.
