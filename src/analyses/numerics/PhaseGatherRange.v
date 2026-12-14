(** The guard-free convolution's weight precondition follows from the
    caller's model weights and the actual phase gather run. Read the final
    bytes in the consumer's execution context, including the zero that the
    source word function returns outside its view. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR
  FloatingBits FloatingValue RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref TypedStorage LaunchContext FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.coalesce Require Import CoalescedAccessBounds.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceSteps Tf32SourceValues.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherKernel PhaseGatherContract.
From Kcert.Analyses.numerics Require Import WgmmaConvPremised.
Import ListNotations.
Open Scope Z_scope.

Lemma pg_read_words_in_range : forall cfg context m v n,
  view_element v=Store32 -> view_offset v=0 -> view_extents v=[n] -> view_strides v=[1] ->
  (forall i,0<=i<n -> exists word,pg_at_word cfg m (view_allocation v) i word /\
      floating_raw_valid Binary32 word /\ wcf_wordb word=true) ->
  wcf_words_in_range (tc_view_words cfg context m v).
Proof.
  intros * Width Offset Extent Strides Words index. unfold tc_view_words,tc_load_word.
  rewrite runtime_load_erasure_equation.
  destruct (runtime_view_check (FloatingMemrefBinding Binary32 v));[|exact wcf_zero].
  cbn [runtime_view_layout]. unfold eval_memref_load.
  destruct (admit_descriptor Index64 cfg m v) as [[]| | | |] eqn:Admit;cbn [bind_execution];try exact wcf_zero.
  set (i:=Z.of_nat index).
  destruct (resolve_memref_access Index64 v [Bits Index i]) as [offset| | | |] eqn:R;cbn [bind_execution];try exact wcf_zero.
  destruct (coalesced_resolved_rank_one_bounds _ _ _ _ _ Extent R) as [_ Range].
  assert (Address:offset=4*i).
  { rewrite (resolve_rank_one_access _ _ _ _ _ _ Admit Offset Extent Strides Range),Width in R.
    injection R as R;exact (eq_sym R). }
  rewrite Address.
  destruct (Words i Range) as [word [[a [Present Bytes]] [Valid Ok]]].
  unfold eval_byte_load;rewrite Width,Present.
  destruct (allocation_validb cfg a);[|exact wcf_zero].
  destruct (byte_access_check cfg (execution_access_context context) ReadAccess a (4*i) Store32);[|exact wcf_zero].
  change (storage_bytes Store32) with 4%nat. rewrite Bytes;cbn [bind_execution].
  rewrite (decode_encode_integer Index64) by exact Valid.
  change (storage_type Store32) with (Integer W32).
  rewrite tc_make_word_small by exact Valid. exact Ok.
Qed.

Definition pg_operand_wordb g := if pg_rounded g then wcf_model_wordb else wcf_wordb.

Theorem phase_krsc_weight_precondition : forall cfg context parameters schema g input output first tail kernel
    values entries env w fuel returned final,
  let group:=(output,first)::tail in let m:=listed_memory entries in
  pg_stage_check parameters schema g input group kernel=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env -> check_execution_context Index64 context=Returned tt ->
  (forall id,pg_upper_parameter g=Some id -> env id=Some (ScalarBinding (Bits Index (pg_count g first)))) ->
  env input=Some (FloatingMemrefBinding Binary32 w) ->
  (forall j,0<=j<pg_input_words g -> pg_operand_wordb g (tc_load_word cfg context m w j)=true) ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env m=Returned(returned,final) ->
  forall id p v,In (id,p) group -> env id=Some (FloatingMemrefBinding Binary32 v) ->
  forall consumer,wcf_words_in_range (tc_view_words cfg consumer final v).
Proof.
  intros cfg context parameters schema g input output first tail kernel values entries env w fuel returned final group m Checked Contract Params C Upper Input Model Run id p v Member Output consumer.
  destruct (phase_krsc_contract_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Contract Params Upper C Run)
    as [views [W [Outputs [Extents [_ [Writes _]]]]]].
  rewrite Input in W;injection W as Win.
  destruct (Outputs _ _ Member) as [V [Width [Offset Strides]]].
  rewrite Output in V;injection V as ->.
  apply (pg_read_words_in_range _ _ _ _ _ Width Offset (Extents _ _ Member) Strides).
  intros i Range;destruct (Writes _ _ Member _ Range) as [Bound Word].
  rewrite <- Win in Word.
  eexists;split;[exact Word|].
  specialize (Model _ Bound);unfold pg_transform,pg_operand_wordb in *;destruct (pg_rounded g).
  - split;[apply tf32_rna_word_valid|apply wcf_rna_in_range];auto using tc_load_word_valid.
  - split;auto using tc_load_word_valid.
Qed.
