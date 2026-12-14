(** * Start controls and frozen-memory specification of the [loop.map_group_pipeline] kernel (#1639 step 3b,
    item (2)). Plan.v is instantiated with [gp_start := gp_kstart] and [gp_ready := gp_kready].
    - [gp_kstart thread ph control]: phase 0 starts at the thread's initial state; phase 1 at phase A's region with
      the prefix environment (RunSpec [gp_prefix_env]); phase 2 at phase B's region with phase A's environment
      ([gp_envA], lo1 = KA*d and hi1 = KA*d + KA bound by the prefix).
    - [gp_kready b ph fz]: headers as the initial memory; every byte cell the block owns in no phase before [ph]
      keeps its initial value; from phase 1 on, an active block's staged copy holds z's slice (initial bytes); from
      phase 2 on, an active block's phase-A cells (global kept intermediates and their workgroup duplicates)
      hold the bytes of the serial memory after the source group's phase A ([serial_mid b]); after phase 2
      (ph = 3, the block's final memory), its output cells hold the bytes after the whole group ([serial_end b]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory AddressBinding LaunchContext ThreadStep Interleaving Barrier PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhaseViews.
From Kcert.Analyses.coalesce Require Import CoalescedPoolInitialization.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate RunSpec PlanKernel DenseTop.
Import ListNotations.
Open Scope Z_scope.

Section Ready.
Variables (plan:group_pipeline_plan) (T:Z) (params:list (nat*runtime_type)) (rows:Z).
Variable memory:byte_memory.                          (* the kernel's initial memory *)
Variables (galloc:nat -> nat) (goff:nat -> Z) (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z).
Variable grid:Z.
Variables (zalloc:nat) (zoff:Z).                      (* z's allocation and element offset *)
Variable serial_mid:Z -> byte_memory.                 (* serial memory after group b's phase A loop *)
Variable serial_end:Z -> byte_memory.                 (* serial memory after group b (its phase B loop) *)
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation ez := (gp_ez plan).
Local Notation idx v := (Some (ScalarBinding (Bits Index v))).

Definition gp_kstart (thread:barrier_thread) (ph:nat) (control:thread_control) : Prop :=
  let b := thread_block thread in let l := thread_lane thread in
  let env0 := coalesced_entry_environment thread in
  (ph = 0%nat /\ control = thread_state (collective_thread thread)) \/
  (ph = 1%nat /\ exists envP, gp_prefix_env plan T params b l rows env0 envP /\
     control = ThreadRunning ReturnExit [] (gp_phaseA_region plan) envP FinishThread /\
     phase_control_views gp_dense_view control) \/
  (ph = 2%nat /\ exists envP, gp_prefix_env plan T params b l rows env0 envP /\
     envP (gkf_lo1 F) = idx (KA * gp_col_of plan b) /\ envP (gkf_hi1 F) = idx (KA * gp_col_of plan b + KA) /\
     control = ThreadRunning ReturnExit [] (gp_phaseB_region plan)
       (gp_envA plan envP l (KA * gp_col_of plan b) (KA * gp_col_of plan b + KA) (gp_active_of plan b rows)) FinishThread /\
     phase_control_views gp_dense_view control).

Local Notation owns := (gp_kowns plan T galloc goff wgalloc wgoff grid).

Definition gp_kready (block:N) (ph:nat) (fz:byte_memory) : Prop :=
  let b := Z.of_N block in let r := gp_row_of plan b in let d := gp_col_of plan b in
  memory_headers_equal memory fz /\
  (* cells the block owns in no earlier phase keep their initial bytes *)
  (forall A off, (forall l p c, (p < ph)%nat -> 4 * c <= off < 4 * c + 4 -> ~ owns b l p A c) ->
     phase_cell fz A off = phase_cell memory A off) /\
  (* inactive blocks write nothing *)
  (gp_active_of plan b rows = false -> forall A off, phase_cell fz A off = phase_cell memory A off) /\
  (* staged copy of z *)
  ((1 <= ph)%nat -> gp_active_of plan b rows = true -> forall q i, 0 <= q < ge_sz ez -> 0 <= i < 4 ->
     phase_cell fz (wgalloc b (ge_wview ez)) (4 * (wgoff (ge_wview ez) + q) + i) =
     phase_cell memory zalloc (4 * (zoff + gp_base_of plan b ez + q) + i)) /\
  (* phase A: kept intermediates, global *)
  ((2 <= ph)%nat -> gp_active_of plan b rows = true -> forall l A c i, owns b l 1 A c -> 0 <= i < 4 ->
     (forall w, In w (gp_wviews plan) -> A <> wgalloc b w) ->
     phase_cell fz A (4 * c + i) = phase_cell (serial_mid b) A (4 * c + i)) /\
  (* phase A: workgroup duplicates of the kept intermediates *)
  ((2 <= ph)%nat -> gp_active_of plan b rows = true -> forall e o i, In e (gpp_dupsA plan) -> 0 <= o < ge_sz e -> 0 <= i < 4 ->
     phase_cell fz (wgalloc b (ge_wview e)) (4 * (wgoff (ge_wview e) + o) + i) =
     phase_cell (serial_mid b) (galloc (ge_view e)) (4 * (goff (ge_view e) + gp_base_of plan b e + o) + i)) /\
  (* phase B: outputs *)
  ((3 <= ph)%nat -> gp_active_of plan b rows = true -> forall l A c i, owns b l 2 A c -> 0 <= i < 4 ->
     phase_cell fz A (4 * c + i) = phase_cell (serial_end b) A (4 * c + i)).
End Ready.
