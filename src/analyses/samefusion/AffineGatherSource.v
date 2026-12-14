(** A canonical destination-indexed gather over a checked flat tensor layout. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR.
From Kcert.Analyses.execution Require Import IterationFootprints RegionComparison.
From Kcert.Analyses.samefusion Require Import AffineLayoutFusion SameIndexForm.
Import ListNotations.
Open Scope Z_scope.

Definition alf_other_layout layout :=
  match layout with ALFChannelsFirst => ALFChannelsLast | ALFChannelsLast => ALFChannelsFirst end.

Definition alf_checked_strides layout channels spatial (strides : Z*Z*Z) :=
  let '(batch,channel,pixel) := strides in
  (0 <=? batch) && (0 <=? channel) && (0 <=? pixel) &&
  alf_strides_checkb layout (Z.to_nat channels) (Z.to_nat spatial)
    (Z.to_nat batch) (Z.to_nat channel) (Z.to_nat pixel).

Record alf_gather_plan := {
  alf_destination : alf_layout;
  alf_batches : Z;
  alf_channels : Z;
  alf_spatial : Z;
  alf_input_strides : Z*Z*Z;
  alf_output_strides : Z*Z*Z
}.

Definition alf_capacity plan := alf_batches plan * alf_channels plan * alf_spatial plan.

Definition alf_plan_checkb plan :=
  (0 <? alf_batches plan) && (0 <? alf_channels plan) && (0 <? alf_spatial plan) &&
  (alf_capacity plan <? 2^62) &&
  alf_checked_strides (alf_destination plan) (alf_channels plan) (alf_spatial plan) (alf_output_strides plan) &&
  alf_checked_strides (alf_other_layout (alf_destination plan)) (alf_channels plan) (alf_spatial plan)
    (alf_input_strides plan).

Definition alf_root_literal prefix identity value :=
  match find_constant identity prefix with
  | Some operation => scalar_operation_eqb operation
      {| scalar_instruction := Constant value; scalar_operands := [];
         scalar_result := Index; scalar_properties := [] |}
  | None => false end.

Definition alf_instruction output operation left right :=
  ScalarInstruction output
    {| scalar_instruction := Binary operation; scalar_operands := [Index;Index];
       scalar_result := Index;
       scalar_properties := if supports_overflow_flags (Binary operation)
                            then [OverflowFlags false false] else [] |} [left;right].

Definition alf_serial_gather iv first second row pixel batch channel base point position address source loaded :=
  [alf_instruction row DivU iv first;
   alf_instruction pixel RemU iv first;
   alf_instruction batch DivU row second;
   alf_instruction channel RemU row second;
   alf_instruction base Mul batch first;
   alf_instruction point Add base pixel;
   alf_instruction position Mul point second;
   alf_instruction address Add position channel;
   LoadInstruction loaded source [address]].

Definition alf_view_checkb params view extent :=
  match find_iteration_view params view with
  | Some (_,_,actual) => actual =? extent
  | None => false end.

Definition alf_gather_loop_checkb params (plan : alf_gather_plan) (loop : store_loop) :=
  let iv := sl_induction loop in let prefix := sl_prefix loop in
  let '(first_width,second_width) :=
    match alf_destination plan with
    | ALFChannelsFirst => (alf_spatial plan, alf_channels plan)
    | ALFChannelsLast => (alf_channels plan, alf_spatial plan)
    end in
  match sl_body loop with
  | [ScalarInstruction row _ [_;first]; ScalarInstruction pixel _ _;
     ScalarInstruction batch _ [_;second]; ScalarInstruction channel _ _;
     ScalarInstruction base _ _; ScalarInstruction point _ _;
     ScalarInstruction position _ _; ScalarInstruction address _ _;
     LoadInstruction loaded source [_]] =>
      alf_root_literal prefix (sl_lower loop) 0 && alf_root_literal prefix (sl_step loop) 1 &&
      alf_root_literal prefix first first_width && alf_root_literal prefix second second_width &&
      Nat.eqb loaded (sl_value loop) &&
      alf_view_checkb params source (alf_capacity plan) &&
      alf_view_checkb params (sl_view loop) (alf_capacity plan) &&
      instructions_eqb (sl_body loop)
        (alf_serial_gather iv first second row pixel batch channel base point position address source loaded)
  | _ => false end.

Definition alf_gather_checkb params body plan :=
  alf_plan_checkb plan &&
  match describe_store_loop body with
  | Some loop => alf_gather_loop_checkb params plan loop
  | None => false end.

Definition alf_radix_address (first second index : nat) :=
  ((((index / first) / second) * first + (index mod first)) * second + ((index / first) mod second))%nat.

Lemma alf_radix_is_gather layout channels spatial i :
  (match layout with
   | ALFChannelsFirst => alf_radix_address spatial channels i
   | ALFChannelsLast => alf_radix_address channels spatial i
   end) = alf_gather layout channels spatial i.
Proof. destruct layout; reflexivity. Qed.

Theorem alf_checked_gather_has_bijection params body plan :
  alf_gather_checkb params body plan = true ->
  let channels := Z.to_nat (alf_channels plan) in
  let spatial := Z.to_nat (alf_spatial plan) in
  let batches := Z.to_nat (alf_batches plan) in
  let extent := (batches*channels*spatial)%nat in
  (forall i, (i < extent)%nat -> (alf_gather (alf_destination plan) channels spatial i < extent)%nat /\
     alf_gather (alf_other_layout (alf_destination plan)) channels spatial
       (alf_gather (alf_destination plan) channels spatial i) = i).
Proof.
  unfold alf_gather_checkb, alf_plan_checkb.
  intros Check; cbn zeta.
  set (channels := Z.to_nat (alf_channels plan)).
  set (spatial := Z.to_nat (alf_spatial plan)).
  set (batches := Z.to_nat (alf_batches plan)).
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[[[_ C] P] _] _] _] _].
  apply Z.ltb_lt in C,P.
  assert (Nc:(0<channels)%nat) by (unfold channels; lia).
  assert (Np:(0<spatial)%nat) by (unfold spatial; lia).
  destruct (alf_cf_to_cl_bijection channels spatial batches Nc Np) as [ToLast ToFirst].
  destruct (alf_destination plan); assumption.
Qed.
