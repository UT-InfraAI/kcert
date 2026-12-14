(** * Exact identity-view layout for guarded vector addresses.
    Runtime type checks establish descriptor offset zero and lane stride one.
    Actual native pointer alignment is a separate guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue RuntimeBinding RuntimeTypes
  NormalizedTypes StaticTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref RankedLayout TypedStorage.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_cast_identity_rank_one_layout : forall iw descriptor constraints,
  constraint_identity constraints=true -> List.length (constraint_extents constraints)=1%nat ->
  eval_memref_cast iw descriptor constraints=Returned descriptor ->
  exists extent,view_offset descriptor=0 /\ view_extents descriptor=[extent] /\ view_strides descriptor=[1].
Proof.
  intros iw descriptor constraints Hidentity Hrank E.
  destruct (memref_cast_type_guarantee _ _ _ _ E)
    as [_ [Hshape [Helement [Hspace [Hoffset [Hextents [Hstrides Hlayout]]]]]]].
  pose proof (Forall2_length Hextents) as Hlength;rewrite Hrank in Hlength.
  specialize (Hlayout Hidentity);destruct Hlayout as [Eoffset Estrides].
  destruct (view_extents descriptor) as [|extent [|other rest]] eqn:Eextents;cbn in Hlength;try lia.
  exists extent;cbn [row_major_strides extent_product] in Estrides.
  auto.
Qed.
Theorem vector_cast_rank_one_extent_portable : forall iw descriptor constraints extent,
  eval_memref_cast iw descriptor constraints=Returned descriptor ->
  view_extents descriptor=[extent] -> 0<=extent<scalar_half iw Index.
Proof.
  intros iw descriptor constraints extent E Hextent.
  destruct (memref_cast_type_guarantee _ _ _ _ E) as [_ [Hshape _]].
  destruct Hshape as [_ [_ [Hextents _]]];rewrite Hextent in Hextents.
  inversion Hextents;assumption.
Qed.
Theorem vector_integer_runtime_identity_layout : forall iw descriptor constraints,
  constraint_identity constraints=true -> List.length (constraint_extents constraints)=1%nat ->
  runtime_binding_check iw (MemrefType constraints) (MemrefBinding descriptor)=true ->
  exists extent,view_offset descriptor=0 /\ view_extents descriptor=[extent] /\ view_strides descriptor=[1].
Proof.
  intros;eapply vector_cast_identity_rank_one_layout;[exact H|exact H0|].
  apply runtime_memref_type_keeps_descriptor;exact H1.
Qed.
Theorem vector_floating_runtime_identity_layout : forall iw format actual descriptor constraints,
  constraint_identity constraints=true -> List.length (constraint_extents constraints)=1%nat ->
  runtime_binding_check iw (FloatingMemrefType format constraints) (FloatingMemrefBinding actual descriptor)=true ->
  exists extent,view_offset descriptor=0 /\ view_extents descriptor=[extent] /\ view_strides descriptor=[1].
Proof.
  intros iw format actual descriptor constraints Hidentity Hrank Hbinding.
  apply runtime_floating_memref_binding_spec in Hbinding as [Hformat [Hvalid Ecast]].
  eapply vector_cast_identity_rank_one_layout;eassumption.
Qed.
Theorem vector_normalized_integer_identity_constraints : forall iw extent constraints,
  decode_normalized_type iw (NormalizedMemref 32 GlobalSpace [extent] NormalizedIdentity)=Some (MemrefType constraints) ->
  constraint_identity constraints=true /\ constraint_offset constraints=Some 0 /\
  constraint_strides constraints=[Some 1] /\ List.length (constraint_extents constraints)=1%nat.
Proof.
  intros iw extent constraints E;apply decode_normalized_type_sound in E.
  destruct (normalized_identity_retains_layout _ _ _ _ _ E) as [Hidentity [Hoffset Hstrides]].
  split;[exact Hidentity|];split;[exact Hoffset|];split;[exact Hstrides|].
  inversion E;subst;reflexivity.
Qed.
Theorem vector_normalized_floating_identity_constraints : forall iw extent constraints,
  decode_normalized_type iw (NormalizedFloatingMemref Binary32 GlobalSpace [extent] NormalizedIdentity)=
    Some (FloatingMemrefType Binary32 constraints) ->
  constraint_identity constraints=true /\ constraint_offset constraints=Some 0 /\
  constraint_strides constraints=[Some 1] /\ List.length (constraint_extents constraints)=1%nat.
Proof.
  intros iw extent constraints E;unfold decode_normalized_type in E;cbn [layout_constraints] in E.
  destruct (memref_type_validb iw _) eqn:Evalid;[|discriminate].
  inversion E;subst;repeat split;reflexivity.
Qed.
