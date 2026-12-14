(** * Actual typed unit-stride loop evaluation as an ordered effect fold.
    Every callback's result check and every execution outcome is retained.
    The finite source bound excludes induction overflow; fuel is explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.tiling Require Import PartialWindowOrder.
Import ListNotations.
Open Scope Z_scope.

Definition typed_unit_iteration {A:Type}(check:list A->bool)(body:typed_loop_body A)
  (state:execution_outcome(typed_region_result A))(index:nat) :=
  bind_execution state(fun '(values,memory)=>check_typed_region_result check(body(Z.of_nat index)values memory)).

Lemma typed_unit_fold_bind : forall(A:Type)check(body:typed_loop_body A)indices state,
  fold_left(typed_unit_iteration check body)indices state=
  bind_execution state(fun initial=>fold_left(typed_unit_iteration check body)indices(Returned initial)).
Proof.
  intros A check body indices state;destruct state;[reflexivity| | | |];
    induction indices;cbn[fold_left typed_unit_iteration bind_execution];auto.
Qed.

Theorem typed_unit_loop_is_ordered_fold : forall(A:Type)count fuel iw check(body:typed_loop_body A)start values memory,
  (count<=fuel)%nat -> Z.of_nat(start+count)<scalar_half iw Index ->
  run_typed_for fuel iw check body(Z.of_nat start)(Z.of_nat(start+count))1 values memory=
  fold_left(typed_unit_iteration check body)(seq start count)(Returned(values,memory)).
Proof.
  intros A count;induction count as[|count IH];intros fuel iw check body start values memory Fuel Bound.
  - rewrite Nat.add_0_r;rewrite run_typed_for_zero_iterations by lia;reflexivity.
  - destruct fuel as[|fuel];[lia|].
    assert(Active:(Z.of_nat start<?Z.of_nat(start+S count))=true)by(apply Z.ltb_lt;lia).
    assert(Update:signed_index_rangeb iw(Z.of_nat start+1)=true).
    { apply signed_index_rangeb_spec;unfold signed_index_range;lia. }
    cbn[run_typed_for];rewrite Active,Update;cbn[seq fold_left typed_unit_iteration bind_execution].
    rewrite typed_unit_fold_bind.
    destruct(check_typed_region_result check(body(Z.of_nat start)values memory))
      as[[next middle]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
    replace(Z.of_nat start+1)with(Z.of_nat(S start))by lia.
    replace(start+S count)%nat with(S start+count)%nat by lia.
    apply IH;lia.
Qed.

Theorem typed_unit_loop_is_partial_window_fold : forall(A:Type)count fuel iw check(body:typed_loop_body A)width values memory,
  (0<width)%nat -> (count<=fuel)%nat -> Z.of_nat count<scalar_half iw Index ->
  run_typed_for fuel iw check body 0(Z.of_nat count)1 values memory=
  fold_left(fun state group=>fold_left(typed_unit_iteration check body)
    (partial_window_indices width count group)state)(seq 0(partial_window_count width count))(Returned(values,memory)).
Proof.
  intros A count fuel iw check body width values memory Positive Fuel Bound.
  rewrite partial_windows_grouped_fold_exact_order by exact Positive.
  exact(typed_unit_loop_is_ordered_fold A count fuel iw check body 0 values memory Fuel Bound).
Qed.

Definition typed_fold_state_valid {A:Type}(check:list A->bool)
  (state:execution_outcome(typed_region_result A)) :=
  match state with Returned(values,_)=>check values=true|_=>True end.
Definition guarded_typed_loop_body {A:Type}(active:Z->bool)(body:typed_loop_body A):typed_loop_body A :=
  fun index values memory=>if active index then body index values memory else Returned(values,memory).

Lemma typed_unit_iteration_keeps_result_check : forall(A:Type)check(body:typed_loop_body A)state index,
  typed_fold_state_valid check(typed_unit_iteration check body state index).
Proof.
  intros A check body [[values memory]|reason| |reason|reason]index;
    cbn[typed_unit_iteration bind_execution typed_fold_state_valid];try exact I.
  unfold check_typed_region_result.
  destruct(body(Z.of_nat index)values memory)as[[next middle]|reason| |reason|reason];
    cbn[bind_execution typed_fold_state_valid];try exact I.
  destruct(check next)eqn:Checked;cbn[typed_fold_state_valid];auto.
Qed.

Lemma typed_unit_guarded_iteration : forall(A:Type)check(body:typed_loop_body A)active state index,
  typed_fold_state_valid check state ->
  typed_unit_iteration check(guarded_typed_loop_body active body)state index=
  if active(Z.of_nat index)then typed_unit_iteration check body state index else state.
Proof.
  intros A check body active state index Valid.
  unfold typed_unit_iteration,guarded_typed_loop_body.
  destruct state as[[values memory]|reason| |reason|reason];
    cbn[bind_execution];
    destruct(active(Z.of_nat index));try reflexivity.
  cbn[typed_fold_state_valid]in Valid;unfold check_typed_region_result;cbn[bind_execution];now rewrite Valid.
Qed.

Theorem typed_guarded_fold_filters_only_inactive_positions :
  forall(A:Type)check(body:typed_loop_body A)active positions state,
  typed_fold_state_valid check state ->
  fold_left(typed_unit_iteration check(guarded_typed_loop_body active body))positions state=
  fold_left(typed_unit_iteration check body)
    (filter(fun index=>active(Z.of_nat index))positions)state.
Proof.
  intros A check body active positions;induction positions as[|index rest IH];intros state Valid;[reflexivity|].
  cbn[fold_left filter];rewrite typed_unit_guarded_iteration by exact Valid.
  destruct(active(Z.of_nat index));cbn[fold_left];apply IH;
    [apply typed_unit_iteration_keeps_result_check|exact Valid].
Qed.

Theorem typed_guarded_full_window_is_actual_partial_fold :
  forall(A:Type)width fuel iw check(body:typed_loop_body A)count group values memory,
  (width<=fuel)%nat -> Z.of_nat(group*width+width)<scalar_half iw Index -> check values=true ->
  run_typed_for fuel iw check
    (guarded_typed_loop_body(fun index=>Z.ltb index(Z.of_nat count))body)
    (Z.of_nat(group*width))(Z.of_nat(group*width+width))1 values memory=
  fold_left(typed_unit_iteration check body)(partial_window_indices width count group)(Returned(values,memory)).
Proof.
  intros A width fuel iw check body count group values memory Fuel Bound Typed.
  rewrite typed_unit_loop_is_ordered_fold by assumption.
  rewrite typed_guarded_fold_filters_only_inactive_positions by exact Typed.
  replace(filter(fun index=>Z.ltb(Z.of_nat index)(Z.of_nat count))(seq(group*width)width))with
    (filter(fun index=>Nat.ltb index count)(seq(group*width)width)).
  - rewrite filter_source_positions;reflexivity.
  - apply filter_ext;intros index.
    destruct(Nat.ltb index count)eqn:Flag.
    + symmetry;apply Z.ltb_lt;apply Nat.ltb_lt in Flag;lia.
    + symmetry;apply Z.ltb_ge;apply Nat.ltb_ge in Flag;lia.
Qed.
