(** * Three-dimensional launch context and physical owner identities
    Linearization is a mathematical identity inside one launch.
    GPU queries do not implement synchronization or scheduling. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive dimension_axis := AxisX | AxisY | AxisZ.
Definition axis_component (a : dimension_axis) (d : dimensions) : Z :=
  match a with AxisX => dim_x d | AxisY => dim_y d | AxisZ => dim_z d end.

Definition coordinates_in_bounds (p d : dimensions) : Prop :=
  0 <= dim_x p < dim_x d /\ 0 <= dim_y p < dim_y d /\ 0 <= dim_z p < dim_z d.
Definition coordinates_check (p d : dimensions) : bool :=
  (0 <=? dim_x p) && (dim_x p <? dim_x d) &&
  (0 <=? dim_y p) && (dim_y p <? dim_y d) && (0 <=? dim_z p) && (dim_z p <? dim_z d).

Lemma coordinates_check_spec : forall p d,
  coordinates_check p d = true <-> coordinates_in_bounds p d.
Proof. intros. unfold coordinates_check, coordinates_in_bounds. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. tauto. Qed.

Record launch_context := {
  context_launch : launch_shape;
  context_block_coordinates : dimensions;
  context_thread_coordinates : dimensions;
}.
Definition launch_context_valid (l : launch_limits) (c : launch_context) : Prop :=
  launch_limits_well_formed l /\ launch_valid l (context_launch c) /\
  coordinates_in_bounds (context_block_coordinates c) (launch_grid (context_launch c)) /\
  coordinates_in_bounds (context_thread_coordinates c) (launch_block (context_launch c)).
Definition check_launch_context (l : launch_limits) (c : launch_context) : execution_outcome unit :=
  bind_execution (check_launch l (context_launch c)) (fun _ =>
    if coordinates_check (context_block_coordinates c) (launch_grid (context_launch c)) &&
       coordinates_check (context_thread_coordinates c) (launch_block (context_launch c)) then Returned tt
    else Undefined "launch coordinates out of bounds").

Theorem check_launch_context_sound : forall l c,
  check_launch_context l c = Returned tt -> launch_context_valid l c.
Proof.
  intros l c H. unfold check_launch_context in H.
  destruct (check_launch l (context_launch c)) as [[]|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (coordinates_check (context_block_coordinates c) (launch_grid (context_launch c)) &&
    coordinates_check (context_thread_coordinates c) (launch_block (context_launch c))) eqn:Ep; [|discriminate].
  pose proof (check_launch_sound l _ E) as [Hl Hs].
  apply Bool.andb_true_iff in Ep as [Hb Ht].
  unfold launch_context_valid. split; [exact Hl|]. split; [exact Hs|].
  split; apply coordinates_check_spec; assumption.
Qed.

Definition check_bound_launch_context (l : launch_limits) (shape : launch_shape) (c : launch_context)
    : execution_outcome unit :=
  if launch_shape_eqb (context_launch c) shape then check_launch_context l c
  else Unsupported "context launch binding mismatch".

Theorem check_bound_launch_context_sound : forall l shape c,
  check_bound_launch_context l shape c = Returned tt ->
  context_launch c = shape /\ launch_context_valid l c.
Proof.
  intros. unfold check_bound_launch_context in H.
  destruct (launch_shape_eqb (context_launch c) shape) eqn:E; [|discriminate].
  split; [apply launch_shape_eqb_spec; exact E|apply check_launch_context_sound; exact H].
Qed.

Lemma axis_dimensions_range : forall iw d a,
  dimensions_positive d -> dimensions_representable iw d -> 0 < axis_component a d < scalar_half iw Index.
Proof. intros iw d [| |] Hp Hr; unfold dimensions_positive, dimensions_representable in *; cbn; tauto. Qed.
Lemma axis_coordinates_range : forall p d a,
  coordinates_in_bounds p d -> 0 <= axis_component a p < axis_component a d.
Proof. intros p d [| |] H; unfold coordinates_in_bounds in H; cbn; tauto. Qed.

Definition linearize_coordinates (p d : dimensions) : Z :=
  dim_x p + dim_x d * (dim_y p + dim_y d * dim_z p).

Theorem linearize_coordinates_bounds : forall p d,
  dimensions_positive d -> coordinates_in_bounds p d ->
  0 <= linearize_coordinates p d < dimensions_volume d.
Proof.
  intros [x y z] [dx dy dz] Hp Hb.
  unfold dimensions_positive, coordinates_in_bounds in *; cbn in *.
  unfold linearize_coordinates, dimensions_volume; cbn.
  assert (Hyz : 0 <= y + dy * z < dy * dz) by nia.
  nia.
Qed.

Theorem linearize_coordinates_injective : forall p q d,
  dimensions_positive d -> coordinates_in_bounds p d -> coordinates_in_bounds q d ->
  linearize_coordinates p d = linearize_coordinates q d -> p = q.
Proof.
  intros [x y z] [u v w] [dx dy dz] Hp Hb Hq He.
  unfold dimensions_positive, coordinates_in_bounds, linearize_coordinates in *; cbn in *.
  set (a := y + dy * z) in He. set (b := v + dy * w) in He.
  assert (Eab : a = b) by nia.
  assert (Ex : x = u) by nia.
  unfold a, b in Eab. assert (Ez : z = w) by nia. assert (Ey : y = v) by nia.
  subst. reflexivity.
Qed.

Theorem linearized_owner_injective : forall p q d,
  dimensions_positive d -> coordinates_in_bounds p d -> coordinates_in_bounds q d ->
  Z.to_N (linearize_coordinates p d) = Z.to_N (linearize_coordinates q d) -> p = q.
Proof.
  intros p q d Hp Hb Hq He. apply (f_equal Z.of_N) in He.
  pose proof (linearize_coordinates_bounds p d Hp Hb) as [Hpn _].
  pose proof (linearize_coordinates_bounds q d Hp Hq) as [Hqn _].
  rewrite !Z2N.id in He by assumption. eapply linearize_coordinates_injective; eassumption.
Qed.

Definition physical_access_context (c : launch_context) : access_context :=
  {| context_block := Z.to_N (linearize_coordinates (context_block_coordinates c) (launch_grid (context_launch c)));
     context_thread := Z.to_N (linearize_coordinates (context_thread_coordinates c) (launch_block (context_launch c))) |}.

Theorem physical_owner_coordinates_unique : forall l c d,
  launch_context_valid l c -> launch_context_valid l d -> context_launch c = context_launch d ->
  physical_access_context c = physical_access_context d ->
  context_block_coordinates c = context_block_coordinates d /\
  context_thread_coordinates c = context_thread_coordinates d.
Proof.
  intros l c d Hc Hd Hshape He.
  destruct Hc as [Hl [Hs [Hb Ht]]]. destruct Hd as [_ [_ [Hbd Htd]]].
  destruct Hs as [Hg [Hblock _]].
  pose proof (f_equal context_block He) as Eb. pose proof (f_equal context_thread He) as Et.
  cbn in Eb, Et. rewrite <- Hshape in Hbd, Htd, Eb, Et.
  split.
  - eapply (linearized_owner_injective _ _ (launch_grid (context_launch c))); eassumption.
  - eapply (linearized_owner_injective _ _ (launch_block (context_launch c))); eassumption.
Qed.

Inductive gpu_identity_kind := GpuThreadId | GpuBlockId | GpuBlockDim | GpuGridDim.
Definition gpu_identity_value (c : launch_context) (k : gpu_identity_kind) (a : dimension_axis) : Z :=
  axis_component a (match k with
  | GpuThreadId => context_thread_coordinates c | GpuBlockId => context_block_coordinates c
  | GpuBlockDim => launch_block (context_launch c) | GpuGridDim => launch_grid (context_launch c) end).

Theorem gpu_identity_value_range : forall l c k a,
  launch_context_valid l c -> 0 <= gpu_identity_value c k a < scalar_half (launch_index_width l) Index.
Proof.
  intros l c k a [Hl [Hs [Hb Ht]]].
  pose proof (launch_dimensions_representable l _ Hl Hs) as [Rgrid Rblock].
  destruct Hs as [Pgrid [Pblock _]]. unfold gpu_identity_value.
  pose proof (axis_dimensions_range _ _ a Pgrid Rgrid) as Eg.
  pose proof (axis_dimensions_range _ _ a Pblock Rblock) as Eb.
  pose proof (axis_coordinates_range _ _ a Hb) as Cb.
  pose proof (axis_coordinates_range _ _ a Ht) as Ct.
  destruct k; cbn; lia.
Qed.

(** This bound uses mathematical integers. Index arithmetic needs its own overflow premise. *)
Theorem global_axis_index_bounds : forall l c a,
  launch_context_valid l c ->
  0 <= gpu_identity_value c GpuBlockId a * gpu_identity_value c GpuBlockDim a +
       gpu_identity_value c GpuThreadId a <
       gpu_identity_value c GpuGridDim a * gpu_identity_value c GpuBlockDim a.
Proof.
  intros l c a [_ [Hs [Hb Ht]]]. destruct Hs as [Pg [Pb _]].
  pose proof (axis_coordinates_range _ _ a Hb) as Eb.
  pose proof (axis_coordinates_range _ _ a Ht) as Et.
  unfold gpu_identity_value. nia.
Qed.

Inductive identity_property := IdentityUpperBound (bound : Z) | UnknownIdentityProperty (name : string).
Record gpu_identity_operation := {
  identity_kind : gpu_identity_kind;
  identity_axis : dimension_axis;
  identity_result : scalar_type;
  identity_operands : list scalar_type;
  identity_properties : list identity_property;
}.
Definition identity_declaration_check (o : gpu_identity_operation) : bool :=
  scalar_type_eqb (identity_result o) Index &&
  match identity_operands o, identity_properties o with [], [] => true | _, _ => false end.

Definition eval_gpu_identity (iw : index_width) (l : launch_limits) (c : launch_context)
    (o : gpu_identity_operation) (args : list scalar_value) : execution_outcome scalar_value :=
  if identity_declaration_check o && index_width_eqb iw (launch_index_width l) then
    match args with
    | [] => bind_execution (check_launch_context l c) (fun _ =>
        Returned (Bits Index (gpu_identity_value c (identity_kind o) (identity_axis o))))
    | _ => Unsupported "GPU identity operand arity"
    end
  else Unsupported "GPU identity declaration or index contract".

Theorem eval_gpu_identity_exact : forall iw l c o args v,
  eval_gpu_identity iw l c o args = Returned v ->
  iw = launch_index_width l /\ identity_result o = Index /\ args = [] /\
  launch_context_valid l c /\ v = Bits Index (gpu_identity_value c (identity_kind o) (identity_axis o)).
Proof.
  intros iw l c o args v H. unfold eval_gpu_identity in H.
  destruct (identity_declaration_check o && index_width_eqb iw (launch_index_width l)) eqn:E; [|discriminate].
  apply Bool.andb_true_iff in E as [Ed Ei]. apply index_width_eqb_spec in Ei.
  unfold identity_declaration_check in Ed. apply Bool.andb_true_iff in Ed as [Et _].
  apply scalar_type_eqb_spec in Et. destruct args; [|discriminate].
  destruct (check_launch_context l c) as [[]|r| |r|r] eqn:Ec; cbn in H; try discriminate.
  inversion H; subst v. split; [exact Ei|]. split; [exact Et|]. split; [reflexivity|].
  split; [apply check_launch_context_sound; exact Ec|reflexivity].
Qed.

Theorem eval_gpu_identity_typed : forall iw l c o args v,
  eval_gpu_identity iw l c o args = Returned v ->
  value_type v = Index /\ value_well_formed iw v.
Proof.
  intros iw l c o args v H.
  pose proof (eval_gpu_identity_exact _ _ _ _ _ _ H) as [Ei [_ [_ [Hc Ev]]]].
  subst. split; [reflexivity|]. cbn.
  pose proof (gpu_identity_value_range l c (identity_kind o) (identity_axis o) Hc).
  pose proof (index_half_below_modulus (launch_index_width l)). lia.
Qed.

Inductive thread_execution_context :=
  | LogicalContext (owner : access_context)
  | PhysicalContext (limits : launch_limits) (context : launch_context).

Definition execution_access_context (c : thread_execution_context) : access_context :=
  match c with LogicalContext owner => owner | PhysicalContext _ context => physical_access_context context end.
Definition check_execution_context (iw : index_width) (c : thread_execution_context) : execution_outcome unit :=
  match c with
  | LogicalContext _ => Returned tt
  | PhysicalContext l context =>
      if index_width_eqb iw (launch_index_width l) then check_launch_context l context
      else Unsupported "execution index contract mismatch"
  end.

Theorem check_physical_execution_context_sound : forall iw l c,
  check_execution_context iw (PhysicalContext l c) = Returned tt ->
  iw = launch_index_width l /\ launch_context_valid l c.
Proof.
  intros iw l c H. cbn in H.
  destruct (index_width_eqb iw (launch_index_width l)) eqn:E; [|discriminate].
  split; [apply index_width_eqb_spec; exact E|apply check_launch_context_sound; exact H].
Qed.
