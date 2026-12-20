(** * Google TPU VMEM Allocation and Async DMA Semaphore Lifecycle Spec.

    Pure executable checker for 1D tile-aligned VMEM allocation disjointness,
    zero-initialization tracking, async DMA semaphore lifecycle ([0..7]),
    in-flight VMEM hazard prevention, end-of-trace DMA drain completeness, and
    2-stage double-buffering stage alternation.
    Pure definitions only; proofs live in [Kcert.Analyses.tpu.TpuDmaLifecycleTheory]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import TpuScratchpad.
Import ListNotations.
Open Scope Z_scope.

Definition tpu_vmem_disjointb (b1 b2 : tpu_vmem_buf) : bool :=
  (tvb_byte_start b1 + tvb_byte_len b1 <=? tvb_byte_start b2) ||
  (tvb_byte_start b2 + tvb_byte_len b2 <=? tvb_byte_start b1).

Inductive tpu_dma_sem_state : Type :=
| DmaIdle
| DmaInFlight (buf_id : nat) (bytes : Z).

Inductive tpu_dma_op : Type :=
| OpVmemAlloc (id : nat) (b : tpu_vmem_buf) (zeroed : bool)
| OpVmemZero (id : nat)
| OpVmemUse (id : nat) (require_zeroed : bool)
| OpVmemFree (id : nat)
| OpDmaStart (sem : Z) (buf_id : nat) (bytes : Z)
| OpDmaWait (sem : Z).

Record tpu_dma_state : Type := {
  tds_vmem_live : list (nat * tpu_vmem_buf * bool);
  tds_sems : Z -> tpu_dma_sem_state
}.

Definition tpu_dma_init : tpu_dma_state :=
  {| tds_vmem_live := [];
     tds_sems := fun _ => DmaIdle |}.

Definition tpu_dma_sem_ids : list Z := [0; 1; 2; 3; 4; 5; 6; 7].

Fixpoint vmem_find (id : nat) (live : list (nat * tpu_vmem_buf * bool))
    : option (tpu_vmem_buf * bool) :=
  match live with
  | [] => None
  | (i, b, z) :: rest =>
      if Nat.eqb i id then Some (b, z) else vmem_find id rest
  end.

Definition vmem_id_liveb (id : nat) (live : list (nat * tpu_vmem_buf * bool)) : bool :=
  existsb (fun entry => match entry with (i, _, _) => Nat.eqb i id end) live.

Definition vmem_disjoint_allb (b : tpu_vmem_buf) (live : list (nat * tpu_vmem_buf * bool)) : bool :=
  forallb (fun entry => match entry with (_, b', _) => tpu_vmem_disjointb b b' end) live.

Definition vmem_mark_zeroed (id : nat) (live : list (nat * tpu_vmem_buf * bool)) :=
  map (fun entry => match entry with (i, b, z) => (i, b, if Nat.eqb i id then true else z) end) live.

Definition vmem_remove_id (id : nat) (live : list (nat * tpu_vmem_buf * bool)) :=
  filter (fun entry => match entry with (i, _, _) => negb (Nat.eqb i id) end) live.

Definition dma_sem_update (sems : Z -> tpu_dma_sem_state) (sem : Z) (v : tpu_dma_sem_state) :=
  fun s' => if Z.eqb s' sem then v else sems s'.

Definition dma_buf_in_flightb (buf_id : nat) (sems : Z -> tpu_dma_sem_state) : bool :=
  existsb (fun s =>
    match sems s with
    | DmaInFlight bid _ => Nat.eqb bid buf_id
    | DmaIdle => false
    end) tpu_dma_sem_ids.

Definition tpu_dma_all_idleb (sems : Z -> tpu_dma_sem_state) : bool :=
  forallb (fun s =>
    match sems s with
    | DmaIdle => true
    | DmaInFlight _ _ => false
    end) tpu_dma_sem_ids.

Definition tpu_dma_stepb (vmem_bytes : Z) (st : tpu_dma_state) (op : tpu_dma_op)
    : option tpu_dma_state :=
  match op with
  | OpVmemAlloc id b zeroed =>
      if tpu_vmem_buf_validb vmem_bytes b &&
         negb (vmem_id_liveb id (tds_vmem_live st)) &&
         vmem_disjoint_allb b (tds_vmem_live st) then
        Some {| tds_vmem_live := (id, b, zeroed) :: tds_vmem_live st;
                tds_sems := tds_sems st |}
      else None
  | OpVmemZero id =>
      if vmem_id_liveb id (tds_vmem_live st) &&
         negb (dma_buf_in_flightb id (tds_sems st)) then
        Some {| tds_vmem_live := vmem_mark_zeroed id (tds_vmem_live st);
                tds_sems := tds_sems st |}
      else None
  | OpVmemUse id require_zeroed =>
      match vmem_find id (tds_vmem_live st) with
      | Some (_, zeroed) =>
          if negb (dma_buf_in_flightb id (tds_sems st)) &&
             (negb require_zeroed || zeroed) then
            Some st
          else None
      | None => None
      end
  | OpVmemFree id =>
      if vmem_id_liveb id (tds_vmem_live st) &&
         negb (dma_buf_in_flightb id (tds_sems st)) then
        Some {| tds_vmem_live := vmem_remove_id id (tds_vmem_live st);
                tds_sems := tds_sems st |}
      else None
  | OpDmaStart sem buf_id bytes =>
      if tpu_dma_sem_validb sem then
        match tds_sems st sem, vmem_find buf_id (tds_vmem_live st) with
        | DmaIdle, Some (b, _) =>
            if (0 <? bytes) && (bytes <=? tvb_byte_len b) &&
               negb (dma_buf_in_flightb buf_id (tds_sems st)) then
              Some {| tds_vmem_live := tds_vmem_live st;
                      tds_sems := dma_sem_update (tds_sems st) sem (DmaInFlight buf_id bytes) |}
            else None
        | _, _ => None
        end
      else None
  | OpDmaWait sem =>
      if tpu_dma_sem_validb sem then
        match tds_sems st sem with
        | DmaInFlight _ _ =>
            Some {| tds_vmem_live := tds_vmem_live st;
                    tds_sems := dma_sem_update (tds_sems st) sem DmaIdle |}
        | DmaIdle => None
        end
      else None
  end.

Fixpoint tpu_dma_run (vmem_bytes : Z) (st : tpu_dma_state) (ops : list tpu_dma_op)
    : option tpu_dma_state :=
  match ops with
  | [] => Some st
  | op :: rest =>
      match tpu_dma_stepb vmem_bytes st op with
      | Some st' => tpu_dma_run vmem_bytes st' rest
      | None => None
      end
  end.

Definition tpu_dma_checkb (vmem_bytes : Z) (st : tpu_dma_state) (ops : list tpu_dma_op) : bool :=
  match tpu_dma_run vmem_bytes st ops with
  | Some st' => tpu_dma_all_idleb (tds_sems st')
  | None => false
  end.

Fixpoint tpu_stage_alternatesb (stages : list Z) : bool :=
  match stages with
  | [] | [_] => true
  | s1 :: ((s2 :: _) as rest) => negb (Z.eqb s1 s2) && tpu_stage_alternatesb rest
  end.
