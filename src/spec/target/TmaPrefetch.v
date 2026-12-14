(** * The TMA L2 prefetch premise of h100@v0 (D2 on #990; approved by the user 2026-11-20, for #68)

    A tensor prefetch ([cp.async.bulk.prefetch.tensor.2d.L2.global.tile [map, {c0, c1}]]; MLIR
    [nvvm.cp.async.bulk.tensor.prefetch]) asks the TMA unit to bring the box of a tensor map at the given
    coordinates into L2. It has no destination, no mbarrier and no bulk group: it signals nothing, and
    nothing waits for it.

    The premise states that it is a cache hint only: a run with the prefetches can end only as the same run
    with every prefetch removed can end. So a prefetch writes no shared or global word, changes no mbarrier
    phase or transaction count, and changes no word that a later load, including a TMA load of the same box,
    returns. It is stated only for the prefetches of the in-kernel pre-split GEMM: rank 2, the 128-byte
    swizzle, box [32, 160] (inner, outer), over the B map (the scope of D1).

    [device prog init final] is the device's behaviour: a run of the steps [prog] from the state [init] may end
    in the state [final] (shared and global memory and the mbarriers). It is a parameter of the theorems that
    use the premise, never an axiom. The model has no notion of time or of caches: the premise states the
    result. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
Import ListNotations.

(** The map of a prefetch: its rank, box extents, swizzle span in bytes, and whether it is the B map. *)
Record prefetch_map := {pm_rank:nat; pm_box:list nat; pm_swizzle:nat; pm_operand_b:bool}.
Definition prefetch_admittedb (m:prefetch_map) : bool :=
  Nat.eqb (pm_rank m) 2 && pm_operand_b m && Nat.eqb (pm_swizzle m) 128 &&
  match pm_box m with [inner;outer]=>Nat.eqb inner 32 && Nat.eqb outer 160 | _=>false end.

(** A step of a kernel: an instruction the premise says nothing about, or a prefetch of a map at coordinates. *)
Inductive tma_step (instr:Type) : Type :=
  | TmaOther (i:instr)
  | TmaPrefetch (m:prefetch_map) (coords:list Z).
Arguments TmaOther {instr} i.
Arguments TmaPrefetch {instr} m coords.

Definition prefetch_erase {instr} (prog:list (tma_step instr)) : list (tma_step instr) :=
  filter (fun s=>match s with TmaOther _=>true | TmaPrefetch _ _=>false end) prog.
Definition prefetches_admitted {instr} (prog:list (tma_step instr)) : bool :=
  forallb (fun s=>match s with TmaOther _=>true | TmaPrefetch m _=>prefetch_admittedb m end) prog.

(** ** The premise
    A run with admitted prefetches is a run of the program without them. *)
Definition tma_prefetch_conformance {instr state:Type} (device:list (tma_step instr)->state->state->Prop) : Prop :=
  forall prog init final,prefetches_admitted prog=true ->
    device prog init final -> device (prefetch_erase prog) init final.
(** The h100@v0 instance: approved by the user on 2026-11-20 (#990, D2), used only for #68's shape. *)
Definition h100_tma_prefetch_conformance {instr state:Type} (device:list (tma_step instr)->state->state->Prop) : Prop :=
  tma_prefetch_conformance device.

(** ** Facts of the model
    Under the premise, every property of all runs of the prefetch-free program holds of every run with the
    prefetches. *)
Theorem tma_prefetch_transfer : forall instr state (device:list (tma_step instr)->state->state->Prop),
  tma_prefetch_conformance device ->
  forall (P:state->state->Prop) prog,prefetches_admitted prog=true ->
  (forall init final,device (prefetch_erase prog) init final -> P init final) ->
  forall init final,device prog init final -> P init final.
Proof.
  intros instr state device Inert P prog Adm Erased init final Run.
  exact (Erased init final (Inert prog init final Adm Run)).
Qed.
