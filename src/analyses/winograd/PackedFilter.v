(** Relate the byte-level result of the gather producer to the words loaded by
    a consumer with the same dense FP32 view. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits FloatingValue StructuredIR RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext FiniteMemory TypedMemory WinogradConv.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.transpose Require Import PhaseGatherContract PhaseGatherKernel.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.winograd Require Import WeightPacking.
Import ListNotations.
Open Scope Z_scope.

Lemma winograd_packed_load : forall cfg ctx memory view extent i raw value,
  view_offset view=0 -> view_strides view=[1] -> view_extents view=[extent] -> view_element view=Store32 ->
  0<=i<extent -> floating_raw_valid Binary32 raw -> pg_at_word cfg memory (view_allocation view) i raw ->
  eval_runtime_memref_load Index64 cfg (execution_access_context ctx) memory (FloatingMemrefBinding Binary32 view)
     [Bits Index i]=Returned value -> tc_load_word cfg ctx memory view i=raw.
Proof.
  intros cfg ctx memory view extent i raw value Offset Stride Extent Width I Valid [a [A Bytes]] Load.
  unfold tc_load_word;rewrite Load. rewrite runtime_load_erasure_equation in Load.
  destruct (runtime_view_check _) eqn:Check;[|discriminate]. cbn [runtime_view_layout] in Load.
  unfold eval_memref_load in Load. destruct (admit_descriptor Index64 cfg memory view) as [[]| | | |] eqn:Admit;
    cbn [bind_execution] in Load;try discriminate.
  rewrite (resolve_rank_one_access _ _ _ _ _ _ Admit Offset Extent Stride I),Width in Load.
  cbn [bind_execution] in Load. unfold eval_byte_load in Load. rewrite A in Load.
  destruct (allocation_validb cfg a);[|discriminate].
  change (Z.of_nat (storage_bytes Store32)) with 4 in Load.
  destruct (byte_access_check _ _ _ _ _ _);[|discriminate].
  change (storage_bytes Store32) with 4%nat in Load. rewrite Bytes in Load. cbn [bind_execution] in Load.
  assert (Well:value_well_formed Index64 (Bits (storage_type Store32) raw)) by exact Valid.
  rewrite (decode_encode_integer Index64 _ _ _ Well) in Load.
  unfold make_bits in Load. rewrite normalize_bits_small in Load by exact Well.
  injection Load as <-. reflexivity.
Qed.

(** A consumer needs a successful load at each addressed weight word. That
    follows from its usual allocation and initialization checks. The producer
    supplies the value of each such load and the frame for the input image. *)
Theorem winograd_pack_consumer_words : forall cfg producer_ctx consumer_ctx parameters schema s input output kernel
    values entries env fuel returned final,
  let memory:=listed_memory entries in let ni:=Z.of_nat (wg_ic s) in let no:=Z.of_nat (wg_oc s) in
  pg_stage_check parameters schema (winograd_pack_geometry ni no) input [(output,winograd_pack_phase ni no)] kernel=true ->
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  parameter_environment parameters values env -> check_execution_context Index64 producer_ctx=Returned tt ->
  eval_region_in_context fuel Index64 cfg producer_ctx ReturnExit [] kernel env memory=Returned (returned,final) ->
  exists src dst, env input=Some (FloatingMemrefBinding Binary32 src) /\ env output=Some (FloatingMemrefBinding Binary32 dst) /\
    (forall alloc,alloc<>view_allocation dst -> final alloc=memory alloc) /\
    (view_offset dst=0 -> view_strides dst=[1] -> view_extents dst=[ni*no*9] -> view_element dst=Store32 ->
     (forall i,0<=i<ni*no*9 -> exists v,eval_runtime_memref_load Index64 cfg (execution_access_context consumer_ctx) final
        (FloatingMemrefBinding Binary32 dst) [Bits Index i]=Returned v) ->
     forall oc ic k l,(oc<wg_oc s)%nat -> (ic<wg_ic s)%nat -> (k<3)%nat -> (l<3)%nat ->
     wg_filter s (tc_view_words cfg consumer_ctx final dst) oc ic k l=
       tc_view_words cfg producer_ctx memory src ((oc*wg_ic s+ic)*9+3*k+l)%nat).
Proof.
  intros cfg producer_ctx consumer_ctx parameters schema s input output kernel values entries env fuel returned final memory ni no
    Check Contract Env Context Run.
  destruct (winograd_pack_stage_words _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Contract Env Context Run)
    as [src [dst [In [Out [Returned [Written Frame]]]]]].
  exists src,dst;split;[exact In|];split;[exact Out|];split;[exact Frame|].
  intros Off Stride Extent Width Loads oc ic k l O I K L. unfold wg_filter,tc_view_words.
  rewrite Nat2Z.inj_add,Nat2Z.inj_sub by lia. repeat rewrite Nat2Z.inj_add. repeat rewrite Nat2Z.inj_mul. repeat rewrite Nat2Z.inj_add. repeat rewrite Nat2Z.inj_mul.
  change (Z.of_nat 8) with 8. change (Z.of_nat 9) with 9. change (Z.of_nat 3) with 3.
  fold ni no. set (i:=(Z.of_nat ic*no+Z.of_nat oc)*9+(8-(3*Z.of_nat k+Z.of_nat l))).
  replace (Z.of_nat ic*(no*9)+Z.of_nat oc*9+(8-(3*Z.of_nat k+Z.of_nat l))) with i by (unfold i;ring).
  assert (Range:0<=i<ni*no*9) by (unfold i,ni,no;nia).
  destruct (Loads i Range) as [v Load]. eapply winograd_packed_load;try eassumption.
  - apply tc_load_word_valid.
  - apply Written;unfold ni,no;lia.
Qed.
