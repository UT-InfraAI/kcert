(** * Values and environments of one staged-candidate thread.
    A thread of workgroup [block] and lane [lane] owns member rows
    [block*R+i]. Its prefix binds every launch-derived index and the first
    tile's prefetched values; each tile iteration binds its start, the row
    owner's carry and the prefetched values of that tile. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ScalarSteps ViewAccess.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps.
Import ListNotations.
Open Scope Z_scope.

Definition extend (env:runtime_environment) id value : runtime_environment :=
  fun other=>if Nat.eqb other id then Some value else env other.
Lemma bind_fresh_extend : forall env id value,env id=None -> bind_fresh env id value=Returned (extend env id value).
Proof. intros env id value Fresh;unfold bind_fresh;rewrite Fresh;reflexivity. Qed.
Lemma extend_same : forall env id value,extend env id value id=Some value.
Proof. intros;unfold extend;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma extend_other : forall env id value other,other<>id -> extend env id value other=env other.
Proof. intros env id value other Different;unfold extend;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.

Section Thread.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Variable rows block lane:Z.

Definition v_first:=block*Z.of_nat R.
Definition v_row member:=v_first+Z.of_nat member.
Definition v_active member:=v_row member<?rows.
Definition v_row_base member:=v_row member*C.
(** A lane's scan position in its row, and that position's column: the same, or mirrored for a
    reverse scan. *)
Definition v_column chunk:=32*Z.of_nat chunk+lane.
Definition v_flip column:=s_flip shape column.
Definition v_offset_value chunk:=if shape_reverse shape then C-1-32*Z.of_nat chunk else 32*Z.of_nat chunk.
Definition v_place chunk:=v_flip (v_column chunk).
Definition v_global member chunk:=v_row_base member+v_place chunk.
(** The element at scan position [v_column chunk+start] of a member row. *)
Definition v_at member chunk start:=v_row_base member+v_flip (v_column chunk+start).
Definition v_cell_offset member chunk:=Z.of_nat member*P+32*Z.of_nat chunk.
Definition v_cell member chunk:=v_cell_offset member chunk+lane.
Definition v_owner_lane:=lane<?Z.of_nat R.
Definition v_owner_active:=v_first+lane<?rows.
Definition v_owner:=v_owner_lane&&v_owner_active.
(** Owner lanes scan the whole tile row; other lanes scan nothing. *)
Definition v_scan_bound:=if v_owner then W else 0.

(** A masked scan's mask words: member row [member]'s word [32*chunk+lane] of the tile, in its
    word row of [C/4] words, and its cell in the word tile of pitch [8K+1]. *)
Definition v_wfirst:=v_first*(C/4).
Definition v_row_wbase member:=v_row member*(C/4).
Definition v_wcolumn chunk:=32*Z.of_nat chunk+lane.
Definition v_wglobal member chunk:=v_row_wbase member+v_wcolumn chunk.
Definition v_wcell_offset member chunk:=Z.of_nat member*s_mpitch shape+32*Z.of_nat chunk.
Definition v_wcell member chunk:=v_wcell_offset member chunk+lane.

Definition index_value value:=Some (ScalarBinding (Bits Index value)).
Definition flag_binding condition:=Some (ScalarBinding (Bits (Integer W1) (flag_value condition))).

(** Bindings shared by every phase after the prefix. *)
Record prefix_spec (input_value:Z->runtime_binding) (env:runtime_environment) : Prop := {
  ps_zero:env id_zero=index_value 0;ps_one:env id_one=index_value 1;ps_group:env id_group=index_value (Z.of_nat R);
  ps_width:env id_width=index_value W;ps_pitch:env id_pitch=index_value P;ps_columns:env id_columns=index_value C;
  ps_initial:env id_initial=Some (FloatingBinding (FloatBits Binary32 (shape_initial_bits shape)));
  ps_filler:env id_filler=Some (FloatingBinding (FloatBits Binary32 0));
  ps_lane:env id_lane=index_value lane;ps_block:env id_block=index_value block;ps_first:env id_first=index_value v_first;
  ps_own_row:env id_own_row=index_value (v_first+lane);ps_owner_lane:env id_owner_lane=flag_binding v_owner_lane;
  ps_owner_active:env id_owner_active=flag_binding v_owner_active;ps_owner:env id_owner=flag_binding v_owner;
  ps_own_base:env id_own_base=index_value (lane*P);
  ps_member:forall member,(member<R)%nat ->
    env (id_member member)=index_value (Z.of_nat member) /\ env (id_row member)=index_value (v_row member) /\
    env (id_active member)=flag_binding (v_active member) /\ env (id_row_base member)=index_value (v_row_base member);
  ps_chunk:forall chunk,(chunk<K)%nat ->
    env (id_offset chunk)=index_value (v_offset_value chunk) /\ env (id_column chunk)=index_value (v_place chunk);
  ps_pair:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_global (s_pair shape (member,chunk)))=index_value (v_global member chunk) /\
    env (id_cell_offset (s_pair shape (member,chunk)))=index_value (v_cell_offset member chunk) /\
    env (id_tile_cell (s_pair shape (member,chunk)))=index_value (v_cell member chunk) /\
    env (id_first_value (s_pair shape (member,chunk)))=
      Some (if v_active member then input_value (v_global member chunk) else FloatingBinding (FloatBits Binary32 0));
}.
End Thread.

Lemma v_flip_range : forall shape column,0<=column<shape_columns shape -> 0<=v_flip shape column<shape_columns shape.
Proof. intros shape column Range;unfold v_flip,s_flip;destruct (shape_reverse shape);lia. Qed.
Lemma v_flip_injective : forall shape first second,v_flip shape first=v_flip shape second -> first=second.
Proof. intros shape first second Same;unfold v_flip,s_flip in Same;destruct (shape_reverse shape);lia. Qed.
Lemma v_at_zero : forall shape block lane member chunk,v_at shape block lane member chunk 0=v_global shape block lane member chunk.
Proof. intros;unfold v_at,v_global,v_place;rewrite Z.add_0_r;reflexivity. Qed.
Lemma v_at_step : forall shape block lane member chunk start,v_at shape block lane member chunk start=
  if shape_reverse shape then v_global shape block lane member chunk-start else v_global shape block lane member chunk+start.
Proof. intros;unfold v_at,v_global,v_place,v_flip,s_flip;destruct (shape_reverse shape);lia. Qed.
Lemma v_offset_place : forall shape lane chunk,v_place shape lane chunk=
  if shape_reverse shape then v_offset_value shape chunk-lane else v_offset_value shape chunk+lane.
Proof. intros;unfold v_place,v_offset_value,v_flip,s_flip,v_column;destruct (shape_reverse shape);lia. Qed.
