(** * Target instruction capabilities (#561)
    A profile declares the instruction families its printers may select and
    the source profiles under which the MMA numerical policies may bind. The
    declaration names the architecture it describes: a selection whose
    architecture differs from the declared one has no capability.

    A capability is a selection gate. It is not a proof that a device
    implements the instruction: the printed text stays inside the external
    correspondence boundary, and numerical device behaviour stays a named
    premise of the theorems that use it. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith.
Import ListNotations.
Open Scope string_scope.

Record target_capabilities := {
  (** The architecture the declaration describes, for example ["sm_80"]. *)
  capability_architecture : string;
  (** [dp4a.s32.s32] with [lop3.b32]: the packed and ternary integer dots. *)
  capability_dp4a : bool;
  (** Readonly input copies staged in static workgroup memory. *)
  capability_readonly_cache : bool;
  (** The 32-lane leader join through workgroup memory (ordered shared tree). *)
  capability_ordered_shared_tree : bool;
  (** [mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32]. *)
  capability_tf32_mma_m16n8k8 : bool;
  (** [mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32]. *)
  capability_f16_mma_m16n8k16 : bool;
  (** BF16 inputs with FP32 accumulation in the profile's MMA instruction. *)
  capability_bf16_mma_m16n8k16 : bool;
  capability_bf16_wgmma : bool;
  (** [wgmma.mma_async.sync.aligned.m64n8k32.f32.e4m3.e4m3]: FP8 inputs with FP32
      accumulation in the warpgroup MMA (#1549). *)
  capability_fp8_wgmma : bool;
  (** [stmatrix.sync.aligned.m8n8.x{2,4}{.trans}.shared.b16] Hopper shared matrix store. *)
  capability_stmatrix : bool;
  (** [redux.sync.{add,min,max}.{s32,u32}] warp-level integer reduction (sm_80+). *)
  capability_redux_sync : bool;
  (** [wgmma.mma_async.sync.aligned.m64nNk16.f32.f16.f16] Hopper FP16 warpgroup MMA. *)
  capability_fp16_wgmma : bool;
  (** The source profiles under which the MMA numerical policies may bind. *)
  capability_mma_policy_profiles : list string;
  (** Hopper (sm_90a) asynchronous families (#577). No printer selects them
      yet; the declarations record what the architecture provides. *)
  (** [wgmma.mma_async] warpgroup matrix multiply-accumulate. *)
  capability_wgmma : bool;
  (** [cp.async.bulk.tensor] tensor-memory-accelerator (TMA) copies. *)
  capability_tma_bulk_tensor : bool;
  (** [mbarrier] shared-memory transaction barriers. *)
  capability_mbarrier : bool;
  (** Thread block clusters and distributed shared memory. *)
  capability_clusters : bool;
  (** The native per-block shared memory budget with explicit opt-in, or zero. *)
  capability_native_optin_workgroup_bytes : Z
}.

(** No capability: the conservative declaration. *)
Definition no_target_capabilities architecture : target_capabilities :=
  {|capability_architecture:=architecture;capability_dp4a:=false;capability_readonly_cache:=false;
    capability_ordered_shared_tree:=false;capability_tf32_mma_m16n8k8:=false;capability_f16_mma_m16n8k16:=false;
    capability_bf16_mma_m16n8k16:=false;capability_bf16_wgmma:=false;capability_fp8_wgmma:=false;
    capability_stmatrix:=false;capability_redux_sync:=false;capability_fp16_wgmma:=false;
    capability_mma_policy_profiles:=[];capability_wgmma:=false;capability_tma_bulk_tensor:=false;
    capability_mbarrier:=false;capability_clusters:=false;capability_native_optin_workgroup_bytes:=0%Z|}.

(** A capability holds for a selection when the declaration has it and
    describes the selected architecture. *)
Definition capability_selectedb (capability:target_capabilities->bool) capabilities architecture :=
  capability capabilities && String.eqb architecture (capability_architecture capabilities).
Definition mma_policy_profileb capabilities profile :=
  existsb (String.eqb profile) (capability_mma_policy_profiles capabilities).

Theorem capability_selectedb_spec : forall capability capabilities architecture,
  capability_selectedb capability capabilities architecture=true <->
  capability capabilities=true /\ architecture=capability_architecture capabilities.
Proof.
  intros;unfold capability_selectedb;rewrite Bool.andb_true_iff,String.eqb_eq;tauto.
Qed.
Theorem mma_policy_profileb_spec : forall capabilities profile,
  mma_policy_profileb capabilities profile=true <-> In profile (capability_mma_policy_profiles capabilities).
Proof.
  intros;unfold mma_policy_profileb;rewrite existsb_exists;split.
  - intros [name [Member Same]];apply String.eqb_eq in Same;subst;exact Member.
  - intros Member;exists profile;split;[exact Member|apply String.eqb_refl].
Qed.
(** The asynchronous Hopper families (#577). *)
Definition hopper_capabilities : list (target_capabilities->bool) :=
  [capability_wgmma;capability_tma_bulk_tensor;capability_mbarrier;capability_clusters].
Theorem no_target_capabilities_select_nothing : forall architecture capability selected,
  In capability ([capability_dp4a;capability_readonly_cache;capability_ordered_shared_tree;
    capability_tf32_mma_m16n8k8;capability_f16_mma_m16n8k16;
    capability_bf16_mma_m16n8k16;capability_bf16_wgmma]++hopper_capabilities) ->
  capability_selectedb capability (no_target_capabilities architecture) selected=false /\
  forall profile,mma_policy_profileb (no_target_capabilities architecture) profile=false.
Proof.
  intros architecture capability selected Member;split;[|reflexivity].
  repeat (destruct Member as [<-|Member];[reflexivity|]);destruct Member.
Qed.
Theorem no_target_capabilities_no_fp8_wgmma : forall architecture selected,
  capability_selectedb capability_fp8_wgmma (no_target_capabilities architecture) selected=false.
Proof. reflexivity. Qed.
Theorem no_target_capabilities_no_stmatrix : forall architecture selected,
  capability_selectedb capability_stmatrix (no_target_capabilities architecture) selected=false.
Proof. reflexivity. Qed.
Theorem no_target_capabilities_no_redux_sync : forall architecture selected,
  capability_selectedb capability_redux_sync (no_target_capabilities architecture) selected=false.
Proof. reflexivity. Qed.
Theorem no_target_capabilities_no_fp16_wgmma : forall architecture selected,
  capability_selectedb capability_fp16_wgmma (no_target_capabilities architecture) selected=false.
Proof. reflexivity. Qed.
