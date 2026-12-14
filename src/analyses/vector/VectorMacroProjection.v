(** * Fresh macro arithmetic retains every source-lane projection.
    The computed macro indices equal separately allocated induction values.
    These facts connect transport expansion to actual scalar memory execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured NormalizedVector.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext VectorTransport.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefix vector.VectorScalarRenaming vector.VectorLaneProjection vector.VectorGroupIndices vector.VectorIndexAliases.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_lane_name_below_macro : forall bound fresh width lane local_ids id,
  (bound<=fresh)%nat -> (lane<width)%nat -> (id<bound)%nat ->
  (vector_lane_rename bound fresh lane local_ids id<fresh+width*bound)%nat.
Proof.
  intros bound fresh width lane local_ids id Hfresh Hlane Hid;unfold vector_lane_rename.
  destruct (existsb (Nat.eqb id) local_ids);nia.
Qed.

Theorem vector_pure_instruction_scope : forall iw context instruction before after id,
  eval_pure_instruction iw context instruction before=Returned after ->
  ~In id (instruction_result_ids instruction) -> after id=before id.
Proof.
  intros iw context instruction before after id E Houtside;unfold eval_pure_instruction in E.
  destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  destruct instruction;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
        let equation:=fresh "Eoperation" in destruct outcome as [payload|reason| |reason|reason] eqn:equation;
        cbn [bind_execution] in E;try discriminate
    end.
  all:eapply bind_fresh_frame;[exact E|intros Heq;subst id;apply Houtside;left;reflexivity].
Qed.

Theorem vector_pure_scalar_prefix_scope : forall prefix iw context before after id,
  ~In id (flat_map instruction_result_ids prefix) ->
  eval_pure_prefix iw context prefix before=Returned after -> after id=before id.
Proof.
  induction prefix as [|instruction following IH];intros iw context before after id Houtside E.
  - cbn [eval_pure_prefix] in E;inversion E;reflexivity.
  - cbn [eval_pure_prefix] in E.
    destruct (eval_pure_instruction iw context instruction before) as [middle|r| |r|r] eqn:Emiddle;
      cbn [bind_execution] in E;try discriminate.
    rewrite (IH iw context middle after id ltac:(intros Hin;apply Houtside;apply in_or_app;right;exact Hin) E).
    eapply vector_pure_instruction_scope;[exact Emiddle|].
    intros Hin;apply Houtside;cbn [flat_map];apply in_or_app;left;exact Hin.
Qed.

Theorem vector_macro_prefix_scope : forall transport iw context before after id,
  (id<normalized_vector_fresh_base transport)%nat ->
  eval_pure_prefix iw context (vector_group_index_prefix transport) before=Returned after -> after id=before id.
Proof.
  intros transport iw context before after id Hid E.
  eapply (vector_pure_scalar_prefix_scope (vector_group_index_prefix transport) iw context before after id);[|exact E].
  unfold vector_group_index_prefix;cbn [flat_map instruction_result_ids app];intros Hin;
      repeat destruct Hin as [Heq|Hin];try contradiction;lia.
Qed.

Theorem vector_macro_preserves_lane_projection : forall transport iw context before after bound fresh width lane local_ids source,
  (bound<=fresh)%nat -> (lane<width)%nat -> (fresh+width*bound<=normalized_vector_fresh_base transport)%nat ->
  vector_renamed_environment bound (vector_lane_rename bound fresh lane local_ids) source before ->
  eval_pure_prefix iw context (vector_group_index_prefix transport) before=Returned after ->
  vector_renamed_environment bound (vector_lane_rename bound fresh lane local_ids) source after.
Proof.
  intros transport iw context before after bound fresh width lane local_ids source Hfresh Hlane Hmacro Hprojection E id Hid.
  rewrite (vector_macro_prefix_scope transport iw context before after
    (vector_lane_rename bound fresh lane local_ids id) ltac:(pose proof (vector_lane_name_below_macro bound fresh width lane local_ids id Hfresh Hlane Hid);lia) E).
  apply Hprojection;exact Hid.
Qed.

Definition vector_macro_index_aliases transport (canonical:lane_four nat) :=
  combine (four_lanes canonical) (four_lanes (normalized_vector_indices transport)).

Theorem vector_macro_index_alias_values : forall transport canonical iw context before after index,
  check_execution_context iw context=Returned tt ->
  before (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index)) ->
  before (lane_zero canonical)=Some (ScalarBinding (Bits Index index)) ->
  before (lane_one canonical)=Some (ScalarBinding (Bits Index (index+1))) ->
  before (lane_two canonical)=Some (ScalarBinding (Bits Index (index+2))) ->
  before (lane_three canonical)=Some (ScalarBinding (Bits Index (index+3))) ->
  0<=index -> index+3<scalar_half iw Index ->
  eval_pure_prefix iw context (vector_group_index_prefix transport) before=Returned after ->
  vector_index_alias_agreement (vector_macro_index_aliases transport canonical) after.
Proof.
  intros transport [zero one two three] iw context before after index Hcontext Hindex Hzero Hone Htwo Hthree Hnonnegative Hbound E.
  destruct (vector_group_index_values transport iw context before after index Hcontext Hindex Hnonnegative Hbound E)
    as [Vzero [Vone [Vtwo Vthree]]].
  pose proof (vector_group_prefix_preserves _ _ _ _ _ _ _ E Hzero) as Pzero.
  pose proof (vector_group_prefix_preserves _ _ _ _ _ _ _ E Hone) as Pone.
  pose proof (vector_group_prefix_preserves _ _ _ _ _ _ _ E Htwo) as Ptwo.
  pose proof (vector_group_prefix_preserves _ _ _ _ _ _ _ E Hthree) as Pthree.
  cbn [lane_zero lane_one lane_two lane_three normalized_vector_indices] in Pzero,Pone,Ptwo,Pthree,Vzero,Vone,Vtwo,Vthree.
  intros original alias Hin;unfold vector_macro_index_aliases in Hin;cbn [four_lanes lane_zero lane_one lane_two lane_three combine] in Hin.
  destruct Hin as [Heq|[Heq|[Heq|[Heq|Hfalse]]]];[| | | |contradiction];inversion Heq;subst original alias;congruence.
Qed.
