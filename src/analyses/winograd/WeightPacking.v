(** Forward weights are [OC,IC,3,3]. The fused kernel loads [IC,OC,3,3]
    and reverses the tap. This producer gathers the original raw words into
    a separate buffer. Its address expression is checked against the decoded
    load/store loop by the existing indexed-gather validator. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingBits RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext WinogradConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherKernel PhaseGatherContract.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
Import ListNotations.
Open Scope Z_scope.

Definition winograd_pack_geometry ic oc :=
  let words := ic*oc*9 in PgIndexed words words false None.
Definition winograd_pack_phase ic oc :=
  let pair := PgDiv PgIndex 9 in
  let source_pair := PgAdd (PgMul (PgRem pair oc) (PgConst ic)) (PgDiv pair oc) in
  let tap := PgRem PgIndex 9 in
  let flipped := PgRem (PgMul (PgAdd tap (PgConst 1)) (PgConst 8)) 9 in
  PgIndexedAddress 11 (PgAdd (PgMul source_pair (PgConst 9)) flipped).

Lemma winograd_pack_address : forall ni no ic oc k l,
  0<=ic<ni -> 0<=oc<no -> 0<=k<3 -> 0<=l<3 ->
  let packed := (ic*no+oc)*9+(8-(3*k+l)) in
  pg_source_index (winograd_pack_geometry ni no) (winograd_pack_phase ni no) packed =
    (oc*ni+ic)*9+3*k+l.
Proof.
  intros ni no ic oc k l I O K L packed.
  unfold winograd_pack_geometry, winograd_pack_phase, pg_source_index, pg_address_expr.
  cbn [pg_eval].
  assert (Pair : packed/9=ic*no+oc) by (symmetry; apply Z.div_unique with (8-(3*k+l)); unfold packed; [left;lia|ring]).
  assert (Tap : packed mod 9=8-(3*k+l)) by (symmetry; apply Z.mod_unique with (ic*no+oc); unfold packed; [left;lia|ring]).
  assert (Out : (ic*no+oc) mod no=oc) by (symmetry; apply Z.mod_unique with ic; [left;lia|ring]).
  assert (InCh : (ic*no+oc)/no=ic) by (symmetry; apply Z.div_unique with oc; [left;lia|ring]).
  rewrite Pair, Tap, Out, InCh, (pg_reverse 9) by lia. ring.
Qed.

(** Every tap actually read by [wg_filter] comes from its forward-layout
    source address. The producer leaves the other allocations untouched. *)
Theorem winograd_pack_stage_words : forall cfg context parameters schema ni no input output kernel
    values entries env fuel returned final,
  let memory := listed_memory entries in
  pg_stage_check parameters schema (winograd_pack_geometry ni no) input
    [(output,winograd_pack_phase ni no)] kernel=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env ->
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env memory=Returned (returned,final) ->
  exists src dst, env input=Some (FloatingMemrefBinding Binary32 src) /\
    env output=Some (FloatingMemrefBinding Binary32 dst) /\ returned=[] /\
    (forall ic oc k l, 0<=ic<ni -> 0<=oc<no -> 0<=k<3 -> 0<=l<3 ->
      pg_at_word cfg final (view_allocation dst) ((ic*no+oc)*9+(8-(3*k+l)))
        (tc_load_word cfg context memory src ((oc*ni+ic)*9+3*k+l))) /\
    (forall alloc, alloc<>view_allocation dst -> final alloc=memory alloc).
Proof.
  intros cfg context parameters schema ni no input output kernel values entries env fuel returned final memory Checked Contract Parameters C Run.
  destruct (phase_krsc_contract_words cfg context parameters schema (winograd_pack_geometry ni no)
    input output (winograd_pack_phase ni no) [] kernel values entries env fuel returned final
    Checked Contract Parameters ltac:(intros ? E; discriminate) C Run)
    as [views [Input [Outputs [_ [Return [Written Frame]]]]]].
  assert (Member : In (output,winograd_pack_phase ni no) [(output,winograd_pack_phase ni no)]) by (left; reflexivity).
  exists (views input),(views output). split; [exact Input|]. split; [exact (proj1 (Outputs _ _ Member))|].
  split; [exact Return|]. split.
  - intros ic oc k l I O K L.
    pose proof (pg_flat_bound ic oc ni no I O) as Pair.
    pose proof (pg_flat_bound _ (8-(3*k+l)) _ 9 Pair ltac:(lia)) as Index.
    destruct (Written _ _ Member _ Index) as [_ Word].
    rewrite (winograd_pack_address ni no ic oc k l I O K L) in Word. exact Word.
  - intros alloc Apart. apply Frame. cbn. intros [E|[]]. apply Apart; symmetry; exact E.
Qed.
