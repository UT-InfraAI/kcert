(** * PTX Scoped Acquire/Release Lowering Contracts (a100@v0 & h100@v0)
    Minimal target-level ISA specification and hardware conformance premises for
    PTX scoped synchronization instructions. Derived capability proofs,
    conformance bridges, and witnesses live in [PtxScopedSyncTheory]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ScopedAcquireRelease.
From Kcert.Spec.target Require Import Capabilities.
From Kcert.Spec.profiles.a100_v0 Require Import Capabilities.
From Kcert.Spec.profiles.h100_v0 Require Import Capabilities.
Open Scope string_scope.
Open Scope Z_scope.

(** ** PTX scoped synchronization instructions and mnemonics *)

Inductive ptx_sync_width := SyncW32 | SyncW64.

Definition ptx_sync_storage_width (w : ptx_sync_width) : storage_width := match w with SyncW32 => Store32 | SyncW64 => Store64 end.
Definition ptx_sync_alignment (w : ptx_sync_width) : Z := match w with SyncW32 => 4 | SyncW64 => 8 end.

Inductive ptx_scoped_instr :=
  | PtxStRelaxed (sc : sync_scope) (w : ptx_sync_width) (addr : Z)
  | PtxLdRelaxed (sc : sync_scope) (w : ptx_sync_width) (addr : Z)
  | PtxStRelease (sc : sync_scope) (w : ptx_sync_width) (addr : Z)
  | PtxLdAcquire (sc : sync_scope) (w : ptx_sync_width) (addr : Z)
  | PtxFenceAcqRel (sc : sync_scope).

Definition ptx_scope_suffix (sc : sync_scope) : string :=
  match sc with ScopeCta => "cta" | ScopeCluster => "cluster" | ScopeGpu => "gpu" | ScopeSys => "sys" end.
Definition ptx_width_suffix (w : ptx_sync_width) : string := match w with SyncW32 => "u32" | SyncW64 => "u64" end.

Definition ptx_scoped_mnemonic (instr : ptx_scoped_instr) : string :=
  match instr with
  | PtxStRelaxed sc w _ => "st.relaxed." ++ ptx_scope_suffix sc ++ ".global." ++ ptx_width_suffix w
  | PtxLdRelaxed sc w _ => "ld.relaxed." ++ ptx_scope_suffix sc ++ ".global." ++ ptx_width_suffix w
  | PtxStRelease sc w _ => "st.release." ++ ptx_scope_suffix sc ++ ".global." ++ ptx_width_suffix w
  | PtxLdAcquire sc w _ => "ld.acquire." ++ ptx_scope_suffix sc ++ ".global." ++ ptx_width_suffix w
  | PtxFenceAcqRel sc => "fence.acq_rel." ++ ptx_scope_suffix sc
  end.

Definition ptx_instr_scope (instr : ptx_scoped_instr) : sync_scope :=
  match instr with
  | PtxStRelaxed sc _ _ | PtxLdRelaxed sc _ _
  | PtxStRelease sc _ _ | PtxLdAcquire sc _ _ | PtxFenceAcqRel sc => sc
  end.

Definition lower_ptx_scoped_instr (instr : ptx_scoped_instr) : scoped_op :=
  match instr with
  | PtxStRelaxed sc _ _ => OpRelaxedStore sc
  | PtxLdRelaxed sc _ _ => OpRelaxedLoad sc
  | PtxStRelease sc _ _ => OpReleaseStore sc
  | PtxLdAcquire sc _ _ => OpAcquireLoad sc
  | PtxFenceAcqRel sc => OpFenceAcqRel sc
  end.

(** ** Target-profile capability guard *)

Definition ptx_arch_admittedb (arch : string) : bool := String.eqb arch "sm_80" || String.eqb arch "sm_90a".
Definition ptx_arch_admitted (arch : string) : Prop := arch = "sm_80" \/ arch = "sm_90a".

Definition ptx_scope_supportedb (caps : target_capabilities) (arch : string) (sc : sync_scope) : bool :=
  ptx_arch_admittedb arch && String.eqb arch (capability_architecture caps) &&
  match sc with
  | ScopeCluster => capability_clusters caps && String.eqb arch "sm_90a"
  | ScopeCta | ScopeGpu | ScopeSys => true
  end.
Definition ptx_scope_supported (caps : target_capabilities) (arch : string) (sc : sync_scope) : Prop :=
  ptx_arch_admitted arch /\ arch = capability_architecture caps /\
  match sc with
  | ScopeCluster => capability_clusters caps = true /\ arch = "sm_90a"
  | ScopeCta | ScopeGpu | ScopeSys => True
  end.

(** ** Alignment, disjointness, and admission preconditions *)

Definition ptx_flag_aligned (w : ptx_sync_width) (addr : Z) : Prop :=
  0 <= addr /\ addr mod ptx_sync_alignment w = 0.
Definition ptx_flag_alignedb (w : ptx_sync_width) (addr : Z) : bool :=
  (0 <=? addr) && (addr mod ptx_sync_alignment w =? 0).
Definition ptx_flag_disjoint_from_payload (flag_addr : Z) (fw : ptx_sync_width)
    (payload_addr payload_bytes : Z) : Prop :=
  flag_addr + ptx_sync_alignment fw <= payload_addr \/ payload_addr + payload_bytes <= flag_addr.

Definition ptx_scoped_instr_admitted (caps : target_capabilities) (arch : string)
    (instr : ptx_scoped_instr) : Prop :=
  ptx_scope_supported caps arch (ptx_instr_scope instr) /\
  match instr with
  | PtxStRelaxed _ w addr | PtxLdRelaxed _ w addr
  | PtxStRelease _ w addr | PtxLdAcquire _ w addr => ptx_flag_aligned w addr
  | PtxFenceAcqRel _ => True
  end.

Definition event_implements_ptx_instr (instr : ptx_scoped_instr) (e : scoped_event) : Prop :=
  se_op e = lower_ptx_scoped_instr instr /\
  match instr with
  | PtxStRelaxed _ w addr | PtxLdRelaxed _ w addr
  | PtxStRelease _ w addr | PtxLdAcquire _ w addr =>
      se_domain e = GlobalDomain /\ se_address e = addr /\ se_width e = ptx_sync_storage_width w
  | PtxFenceAcqRel _ => True
  end.

(** ** Target conformance premise (parameter, never an axiom) *)

Definition trace_ptx_admitted (caps : target_capabilities) (arch : string)
    (trace : list scoped_event) : Prop :=
  Forall (fun e =>
    match se_op e with
    | OpRelaxedStore sc | OpRelaxedLoad sc | OpReleaseStore sc | OpAcquireLoad sc =>
        ptx_scope_supported caps arch sc /\ se_domain e = GlobalDomain /\
        exists w, se_width e = ptx_sync_storage_width w /\ ptx_flag_aligned w (se_address e)
    | OpFenceAcqRel sc => ptx_scope_supported caps arch sc
    | OpPlainLoad | OpPlainStore => True
    end) trace.

Definition ptx_scoped_sync_conformance (caps : target_capabilities) (arch : string)
    (device : byte_memory -> list scoped_event -> (nat -> nat -> Prop) -> Prop) : Prop :=
  forall initial trace rf, device initial trace rf ->
    trace_ptx_admitted caps arch trace /\
    exists sources, scoped_causal_visibility initial trace rf sources.

Definition a100_ptx_scoped_sync_conformance
    (device : byte_memory -> list scoped_event -> (nat -> nat -> Prop) -> Prop) : Prop :=
  ptx_scoped_sync_conformance a100_target_capabilities "sm_80" device.
Definition h100_ptx_scoped_sync_conformance
    (device : byte_memory -> list scoped_event -> (nat -> nat -> Prop) -> Prop) : Prop :=
  ptx_scoped_sync_conformance h100_target_capabilities "sm_90a" device.
