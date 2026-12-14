(** * Portable baseline resource checks
    Declared storage and inspected binary usage are different inputs. These
    arithmetic checks do not establish inspection or allocation conformance. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import StaticAttributions.
Import ListNotations.
Open Scope Z_scope.
Record resource_limits := {
  resource_static_workgroup_limit : Z;
  resource_register_thread_limit : Z;
  resource_register_block_limit : Z;
  resource_local_thread_limit : Z;
  resource_stack_thread_policy : Z;
  resource_register_allocation_unit : Z;
  resource_register_sub_partitions : Z;
}.
Definition resource_limits_valid limits : Prop :=
  0<=resource_static_workgroup_limit limits /\ 0<=resource_register_thread_limit limits /\
  0<=resource_register_block_limit limits /\ 0<=resource_local_thread_limit limits /\ 0<=resource_stack_thread_policy limits /\
  0<resource_register_allocation_unit limits /\ 0<resource_register_sub_partitions limits.
Definition check_resource_limits limits :=
  (0<=?resource_static_workgroup_limit limits) && (0<=?resource_register_thread_limit limits) &&
  (0<=?resource_register_block_limit limits) && (0<=?resource_local_thread_limit limits) && (0<=?resource_stack_thread_policy limits) &&
  (0<?resource_register_allocation_unit limits) && (0<?resource_register_sub_partitions limits).
Theorem check_resource_limits_spec : forall limits, check_resource_limits limits=true <-> resource_limits_valid limits.
Proof. intros. unfold check_resource_limits,resource_limits_valid. rewrite !Bool.andb_true_iff,!Z.leb_le,!Z.ltb_lt. tauto. Qed.
Definition declared_workgroup_bytes declarations := fold_right Z.add 0
  (map attribution_bytes (filter (fun declaration => match attribution_kind_id declaration with WorkgroupAttribution => true | _ => false end) declarations)).
Definition declared_storage_valid limits declarations : Prop :=
  Forall (fun declaration => 0<=attribution_bytes declaration) declarations /\
  declared_workgroup_bytes declarations<=resource_static_workgroup_limit limits.
Definition check_declared_storage limits declarations :=
  forallb (fun declaration => 0<=?attribution_bytes declaration) declarations &&
  (declared_workgroup_bytes declarations<=?resource_static_workgroup_limit limits).
Theorem check_declared_storage_spec : forall limits declarations,
  check_declared_storage limits declarations=true <-> declared_storage_valid limits declarations.
Proof.
  intros. unfold check_declared_storage,declared_storage_valid. rewrite Bool.andb_true_iff,Z.leb_le,forallb_forall,Forall_forall.
  setoid_rewrite Z.leb_le. tauto.
Qed.
Record binary_resources := {
  binary_registers_thread : Z;
  binary_allocated_registers_block : Z;
  binary_static_workgroup_bytes : Z;
  binary_local_bytes_thread : Z;
  binary_stack_bytes_thread : Z;
  binary_maximum_block_threads : Z;
}.
(** The registers the hardware launch check assumes for one block (#1115). An SM's register file is
    [resource_register_sub_partitions] sub-partitions, and a warp takes its registers from one of them: each warp
    allocates [32 * registers] rounded up to [resource_register_allocation_unit], and the warp count is rounded up
    to the sub-partitions (CUDA 12.3 cuda_occupancy.h, cudaOccMaxBlocksPerSMRegsLimit). On the A100 a block of 288
    threads at 200 registers (57,600 registers, 76,800 assumed) is refused with "too many resources requested for
    launch". *)
Definition round_up_to (value unit : Z) := (value+unit-1)/unit*unit.
Definition launch_registers_block limits shape resources :=
  round_up_to (binary_registers_thread resources*32) (resource_register_allocation_unit limits)*
  round_up_to ((dimensions_volume (launch_block shape)+31)/32) (resource_register_sub_partitions limits).
Definition binary_resources_valid limits shape resources : Prop :=
  0<=binary_registers_thread resources<=resource_register_thread_limit limits /\
  0<=binary_allocated_registers_block resources<=resource_register_block_limit limits /\
  binary_registers_thread resources*dimensions_volume (launch_block shape)<=binary_allocated_registers_block resources /\
  launch_registers_block limits shape resources<=resource_register_block_limit limits /\
  0<=binary_static_workgroup_bytes resources<=resource_static_workgroup_limit limits /\
  0<=binary_local_bytes_thread resources<=resource_local_thread_limit limits /\
  0<=binary_stack_bytes_thread resources<=resource_stack_thread_policy limits /\
  binary_local_bytes_thread resources+binary_stack_bytes_thread resources<=resource_local_thread_limit limits /\
  0<binary_maximum_block_threads resources /\ dimensions_volume (launch_block shape)<=binary_maximum_block_threads resources.
Definition in_limitb usage limit := (0<=?usage)&&(usage<=?limit).
Lemma in_limitb_spec : forall usage limit, in_limitb usage limit=true <-> 0<=usage<=limit.
Proof. intros. unfold in_limitb. rewrite Bool.andb_true_iff,!Z.leb_le. tauto. Qed.
Definition check_binary_resources limits shape resources :=
  in_limitb (binary_registers_thread resources) (resource_register_thread_limit limits) &&
  in_limitb (binary_allocated_registers_block resources) (resource_register_block_limit limits) &&
  (binary_registers_thread resources*dimensions_volume (launch_block shape)<=?binary_allocated_registers_block resources) &&
  (launch_registers_block limits shape resources<=?resource_register_block_limit limits) &&
  in_limitb (binary_static_workgroup_bytes resources) (resource_static_workgroup_limit limits) &&
  in_limitb (binary_local_bytes_thread resources) (resource_local_thread_limit limits) &&
  in_limitb (binary_stack_bytes_thread resources) (resource_stack_thread_policy limits) &&
  (binary_local_bytes_thread resources+binary_stack_bytes_thread resources<=?resource_local_thread_limit limits) &&
  (0<?binary_maximum_block_threads resources) && (dimensions_volume (launch_block shape)<=?binary_maximum_block_threads resources).
Theorem check_binary_resources_spec : forall limits shape resources,
  check_binary_resources limits shape resources=true <-> binary_resources_valid limits shape resources.
Proof.
  intros. unfold check_binary_resources,binary_resources_valid.
  rewrite !Bool.andb_true_iff,!in_limitb_spec,!Z.leb_le,Z.ltb_lt. tauto.
Qed.
Definition check_baseline_resources limits shape declarations resources dynamic_workgroup_bytes :=
  check_resource_limits limits && check_declared_storage limits declarations && check_binary_resources limits shape resources &&
  (dynamic_workgroup_bytes=?0).
Definition baseline_resources_valid limits shape declarations resources dynamic_workgroup_bytes : Prop :=
  resource_limits_valid limits /\ declared_storage_valid limits declarations /\ binary_resources_valid limits shape resources /\ dynamic_workgroup_bytes=0.
Theorem check_baseline_resources_spec : forall limits shape declarations resources dynamic_workgroup_bytes,
  check_baseline_resources limits shape declarations resources dynamic_workgroup_bytes=true <->
  baseline_resources_valid limits shape declarations resources dynamic_workgroup_bytes.
Proof.
  intros. unfold check_baseline_resources,baseline_resources_valid. rewrite !Bool.andb_true_iff,
    check_resource_limits_spec,check_declared_storage_spec,check_binary_resources_spec,Z.eqb_eq. tauto.
Qed.
Theorem checked_baseline_static_storage : forall limits shape declarations resources dynamic,
  check_baseline_resources limits shape declarations resources dynamic=true ->
  declared_workgroup_bytes declarations<=resource_static_workgroup_limit limits /\
  binary_static_workgroup_bytes resources<=resource_static_workgroup_limit limits /\ dynamic=0.
Proof. intros. apply check_baseline_resources_spec in H. unfold baseline_resources_valid,declared_storage_valid,binary_resources_valid in H. tauto. Qed.
Theorem checked_baseline_register_budget : forall limits shape declarations resources dynamic,
  check_baseline_resources limits shape declarations resources dynamic=true ->
  binary_registers_thread resources*dimensions_volume (launch_block shape)<=resource_register_block_limit limits.
Proof.
  intros. apply check_baseline_resources_spec in H. unfold baseline_resources_valid,binary_resources_valid in H. intuition lia.
Qed.
Theorem declared_workgroup_bytes_append : forall first second,
  declared_workgroup_bytes (first++second)=declared_workgroup_bytes first+declared_workgroup_bytes second.
Proof.
  induction first as [|declaration rest IH];intros second;[reflexivity|].
  unfold declared_workgroup_bytes in *. cbn. destruct (attribution_kind_id declaration);cbn;rewrite IH;lia.
Qed.
Definition resource_restriction smaller larger : Prop :=
  resource_static_workgroup_limit smaller<=resource_static_workgroup_limit larger /\
  resource_register_thread_limit smaller<=resource_register_thread_limit larger /\
  resource_register_block_limit smaller<=resource_register_block_limit larger /\
  resource_local_thread_limit smaller<=resource_local_thread_limit larger /\
  resource_stack_thread_policy smaller<=resource_stack_thread_policy larger /\
  resource_register_allocation_unit smaller=resource_register_allocation_unit larger /\
  resource_register_sub_partitions smaller=resource_register_sub_partitions larger.
Definition check_resource_restriction smaller larger :=
  (resource_static_workgroup_limit smaller<=?resource_static_workgroup_limit larger) &&
  (resource_register_thread_limit smaller<=?resource_register_thread_limit larger) &&
  (resource_register_block_limit smaller<=?resource_register_block_limit larger) &&
  (resource_local_thread_limit smaller<=?resource_local_thread_limit larger) &&
  (resource_stack_thread_policy smaller<=?resource_stack_thread_policy larger) &&
  (resource_register_allocation_unit smaller=?resource_register_allocation_unit larger) &&
  (resource_register_sub_partitions smaller=?resource_register_sub_partitions larger).
Theorem check_resource_restriction_spec : forall smaller larger,
  check_resource_restriction smaller larger=true <-> resource_restriction smaller larger.
Proof. intros. unfold check_resource_restriction,resource_restriction. rewrite !Bool.andb_true_iff,!Z.leb_le,!Z.eqb_eq. tauto. Qed.
Theorem restricted_declared_storage : forall smaller larger declarations,
  resource_restriction smaller larger -> declared_storage_valid smaller declarations -> declared_storage_valid larger declarations.
Proof. intros. unfold resource_restriction,declared_storage_valid in *. intuition lia. Qed.
Theorem restricted_binary_resources : forall smaller larger shape resources,
  resource_restriction smaller larger -> binary_resources_valid smaller shape resources -> binary_resources_valid larger shape resources.
Proof.
  intros smaller larger shape resources Restricted Valid.
  assert (Same:launch_registers_block smaller shape resources=launch_registers_block larger shape resources)
    by (unfold launch_registers_block,resource_restriction in *;destruct Restricted as (_&_&_&_&_&Hu&Hp);rewrite Hu,Hp;reflexivity).
  unfold resource_restriction,binary_resources_valid in *. rewrite Same in Valid. intuition lia.
Qed.
Theorem checked_restricted_resources : forall smaller larger shape declarations resources dynamic,
  check_resource_restriction smaller larger=true -> check_resource_limits larger=true ->
  check_baseline_resources smaller shape declarations resources dynamic=true ->
  check_baseline_resources larger shape declarations resources dynamic=true.
Proof.
  intros. apply check_resource_restriction_spec in H. apply check_resource_limits_spec in H0.
  apply check_baseline_resources_spec in H1. destruct H1 as [_ [Hd [Hb Hz]]].
  apply check_baseline_resources_spec. split;[exact H0|]. split;[eapply restricted_declared_storage;eassumption|].
  split;[eapply restricted_binary_resources;eassumption|exact Hz].
Qed.

(** The native workgroup arena is separate from the modeled source's static
    attributions. Check its bytes alongside the inspected binary's static
    shared memory. A zero opt-in limit disables this native path. *)
Definition check_native_optin_workgroup limits optin_limit static_bytes dynamic_bytes :=
  in_limitb static_bytes (resource_static_workgroup_limit limits) &&
  (0 <? dynamic_bytes) && (static_bytes+dynamic_bytes <=? optin_limit).

Theorem check_native_optin_workgroup_spec : forall limits optin_limit static_bytes dynamic_bytes,
  check_native_optin_workgroup limits optin_limit static_bytes dynamic_bytes=true <->
  0<=static_bytes<=resource_static_workgroup_limit limits /\
  0<dynamic_bytes /\ static_bytes+dynamic_bytes<=optin_limit.
Proof.
  intros;unfold check_native_optin_workgroup.
  rewrite !Bool.andb_true_iff,in_limitb_spec,Z.ltb_lt,Z.leb_le;tauto.
Qed.
