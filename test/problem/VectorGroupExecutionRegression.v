(** Checked group templates and restored source schedules.
    These are shared execution gates, not a registered pass. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome StructuredIR NormalizedTypes NormalizedVector.
From Kcert.Spec.machine Require Import ByteEncoding Memref TypedStorage VectorTransport.
From Kcert.Analyses Require Import vector.VectorScalarRenaming vector.VectorLanePlan vector.VectorLaneSchedule vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorScheduleCounts.
From Kcert.Analyses Require Import vector.VectorGroupIndices.
From Kcert.Forms.loop_vectorize Require Import VectorNormalizedCorrespondence.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck.
Import ListNotations.
Open Scope Z_scope.

Definition group_copy_body:=RegionDo (LoadInstruction 3 0 [2%nat])
  (RegionDo (StoreInstruction 1 3 [2%nat]) (RegionEnd YieldExit [])).
Definition group_copy_lanes:lane_four nat:={|lane_zero:=23%nat;lane_one:=31%nat;lane_two:=39%nat;lane_three:=47%nat|}.
Definition group_copy_canonical:list nat:=[22%nat;30%nat;38%nat;46%nat].
Definition group_copy_transport mode view base kind ty:normalized_vector_transport:=
  {|normalized_vector_mode:=mode;normalized_vector_kind:=kind;normalized_vector_view:=view;
    normalized_vector_view_type:=ty;normalized_vector_index:=10;normalized_vector_lanes:=group_copy_lanes;
    normalized_vector_fresh_base:=base|}.
Definition group_copy_i32_load:=group_copy_transport NormalizedVectorLoad 0 52 (IntegerStorage Store32)
  (NormalizedMemref 32 GlobalSpace [Some 8] NormalizedIdentity).
Definition group_copy_i32_store:=group_copy_transport NormalizedVectorStore 1 58 (IntegerStorage Store32)
  (NormalizedMemref 32 GlobalSpace [Some 8] NormalizedIdentity).
Definition group_copy_expanded load store:=vector_prefix_region (vector_group_index_prefix load)
  (vector_prefix_region (vector_memory_instructions load)
    (vector_prefix_region (vector_group_index_prefix store)
      (vector_prefix_region (vector_memory_instructions store) (RegionEnd YieldExit [])))).
Definition group_copy_check transports actual:=
  match vector_check_template [] 8 20 [2%nat;3%nat] group_copy_canonical 10 transports group_copy_body actual with
  | Some _=>true | None=>false end.
Example complete_integer_copy_template:
  group_copy_check [group_copy_i32_load;group_copy_i32_store]
    (group_copy_expanded group_copy_i32_load group_copy_i32_store)=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_store_descriptor_rejected:
  group_copy_check [group_copy_i32_load] (group_copy_expanded group_copy_i32_load group_copy_i32_store)=false.
Proof. vm_compute;reflexivity. Qed.
Example unused_descriptor_rejected:
  group_copy_check [group_copy_i32_load;group_copy_i32_store;group_copy_i32_load]
    (group_copy_expanded group_copy_i32_load group_copy_i32_store)=false.
Proof. vm_compute;reflexivity. Qed.
Example stale_expanded_body_rejected:
  group_copy_check [group_copy_i32_load;group_copy_i32_store] group_copy_body=false.
Proof. vm_compute;reflexivity. Qed.
Definition group_copy_wrong_base:=group_copy_transport NormalizedVectorLoad 0 51 (IntegerStorage Store32)
  (NormalizedMemref 32 GlobalSpace [Some 8] NormalizedIdentity).
Example macro_namespace_collision_rejected:
  group_copy_check [group_copy_wrong_base;group_copy_i32_store]
    (group_copy_expanded group_copy_wrong_base group_copy_i32_store)=false.
Proof. vm_compute;reflexivity. Qed.
Definition group_copy_wrong_view:=group_copy_transport NormalizedVectorLoad 1 52 (IntegerStorage Store32)
  (NormalizedMemref 32 GlobalSpace [Some 8] NormalizedIdentity).
Example changed_original_view_rejected:
  group_copy_check [group_copy_wrong_view;group_copy_i32_store]
    (group_copy_expanded group_copy_wrong_view group_copy_i32_store)=false.
Proof. vm_compute;reflexivity. Qed.
Definition group_copy_f32_load:=group_copy_transport NormalizedVectorLoad 0 52 (FloatingStorage Binary32)
  (NormalizedFloatingMemref Binary32 GlobalSpace [Some 8] NormalizedIdentity).
Definition group_copy_f32_store:=group_copy_transport NormalizedVectorStore 1 58 (FloatingStorage Binary32)
  (NormalizedFloatingMemref Binary32 GlobalSpace [Some 8] NormalizedIdentity).
Example complete_floating_copy_template:
  group_copy_check [group_copy_f32_load;group_copy_f32_store]
    (group_copy_expanded group_copy_f32_load group_copy_f32_store)=true.
Proof. vm_compute;reflexivity. Qed.
Example operation_schedule_restores_scalar_iteration_order:
  vector_lane_schedule_reordering (vector_operation_major 4 2) (vector_iteration_major 4 2).
Proof. apply vector_operation_iteration_reordering. Qed.
Example interleaved_lane_partition:
  vector_lane_schedule_reordering [0%nat;1%nat;2%nat;0%nat;3%nat;2%nat;1%nat;3%nat]
    [0%nat;0%nat;1%nat;1%nat;2%nat;2%nat;3%nat;3%nat].
Proof. apply (vector_lane_sorted_reordering [0%nat;1%nat;2%nat;3%nat]). Qed.
Example reordered_lanes_retain_each_source_projection:
  filter (Nat.eqb 2) (vector_operation_major 4 3)=filter (Nat.eqb 2) (vector_iteration_major 4 3).
Proof. apply vector_lane_schedule_projection;apply vector_operation_iteration_reordering. Qed.

(** Width eight: two consecutive transports per access. The second packet
    uses the canonical induction of lane four as its index. *)
Definition group_eight_canonical:list nat:=[22%nat;30%nat;38%nat;46%nat;54%nat;62%nat;70%nat;78%nat].
Definition group_eight_transport mode view base index lanes kind ty:normalized_vector_transport:=
  {|normalized_vector_mode:=mode;normalized_vector_kind:=kind;normalized_vector_view:=view;
    normalized_vector_view_type:=ty;normalized_vector_index:=index;normalized_vector_lanes:=lanes;
    normalized_vector_fresh_base:=base|}.
Definition group_eight_ty:=NormalizedFloatingMemref Binary32 GlobalSpace [Some 16] NormalizedIdentity.
Definition group_eight_low:lane_four nat:={|lane_zero:=23%nat;lane_one:=31%nat;lane_two:=39%nat;lane_three:=47%nat|}.
Definition group_eight_high:lane_four nat:={|lane_zero:=55%nat;lane_one:=63%nat;lane_two:=71%nat;lane_three:=79%nat|}.
Definition group_eight_transports:=
  [group_eight_transport NormalizedVectorLoad 0 84 10 group_eight_low (FloatingStorage Binary32) group_eight_ty;
   group_eight_transport NormalizedVectorLoad 0 90 54 group_eight_high (FloatingStorage Binary32) group_eight_ty;
   group_eight_transport NormalizedVectorStore 1 96 10 group_eight_low (FloatingStorage Binary32) group_eight_ty;
   group_eight_transport NormalizedVectorStore 1 102 54 group_eight_high (FloatingStorage Binary32) group_eight_ty].
Definition group_eight_expanded transports:=fold_right (fun transport tail=>vector_prefix_region (vector_group_index_prefix transport)
  (vector_prefix_region (vector_memory_instructions transport) tail)) (RegionEnd YieldExit []) transports.
Definition group_eight_check transports actual:=
  match vector_check_template [] 8 20 [2%nat;3%nat] group_eight_canonical 10 transports group_copy_body actual with
  | Some _=>true | None=>false end.
Example complete_width_eight_copy_template:
  group_eight_check group_eight_transports (group_eight_expanded group_eight_transports)=true.
Proof. vm_compute;reflexivity. Qed.
Example width_eight_second_packet_index_checked:
  group_eight_check
    [group_eight_transport NormalizedVectorLoad 0 84 10 group_eight_low (FloatingStorage Binary32) group_eight_ty;
     group_eight_transport NormalizedVectorLoad 0 90 10 group_eight_high (FloatingStorage Binary32) group_eight_ty;
     group_eight_transport NormalizedVectorStore 1 96 10 group_eight_low (FloatingStorage Binary32) group_eight_ty;
     group_eight_transport NormalizedVectorStore 1 102 54 group_eight_high (FloatingStorage Binary32) group_eight_ty]
    (group_eight_expanded group_eight_transports)=false.
Proof. vm_compute;reflexivity. Qed.
Example width_eight_single_packet_rejected:
  group_eight_check [group_eight_transport NormalizedVectorLoad 0 84 10 group_eight_low (FloatingStorage Binary32) group_eight_ty;
    group_eight_transport NormalizedVectorStore 1 96 10 group_eight_low (FloatingStorage Binary32) group_eight_ty]
    (group_eight_expanded group_eight_transports)=false.
Proof. vm_compute;reflexivity. Qed.
Example width_eight_schedule_restores_scalar_iteration_order:
  vector_lane_schedule_reordering (vector_operation_major 8 2) (vector_iteration_major 8 2).
Proof. apply vector_operation_iteration_reordering. Qed.

