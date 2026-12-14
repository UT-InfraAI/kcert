(** The accepted finisher applies exactly its active pixel rows. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Reals.Reals Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingBits FloatingOps
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext Memref.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingSubtraction PolicyOperations.
From Kcert.Analyses.grid Require Import RnnSourceRun.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactArithmetic CompactTailEffects CompactTailGather
  CompactTailInvocation CompactTailPixel CompactTailPixelWrites CompactTailRow CompactTailSerial.
Import ListNotations.
Local Open Scope Z_scope.

Lemma l49_decoded_counted_invariant : forall cfg context fuel expected lower upper step induction body
    env memory final start limit (invariant:Z->byte_memory->Prop),
  check_execution_context Index64 context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index start)) ->
  env upper=Some (ScalarBinding (Bits Index limit)) ->
  env step=Some (ScalarBinding (Bits Index 1)) ->
  0<=start<scalar_half Index64 Index -> 0<=limit<scalar_half Index64 Index -> start<=limit ->
  eval_region_in_context fuel Index64 cfg context expected []
    (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd expected [])) env memory
    =Returned ([],final) ->
  invariant start memory ->
  (forall inner_fuel index entered before after,
    start<=index<limit -> bind_fresh env induction (ScalarBinding (Bits Index index))=Returned entered ->
    invariant index before -> eval_region_in_context inner_fuel Index64 cfg context YieldExit [] body entered before=Returned ([],after) ->
    invariant (index+1) after) ->
  invariant limit final.
Proof.
  intros cfg context fuel expected lower upper step induction body env memory final start limit invariant
    Context Lower Upper Step LoRange HiRange Range Run Initial Next.
  destruct (l49_decoded_counted_run cfg context fuel expected lower upper step induction body env memory final
    start limit Context Lower Upper Step LoRange HiRange Run) as [inner_fuel Ran].
  refine (rs_unit_loop invariant inner_fuel _ start limit memory [] final Range Initial _ Ran).
  intros index before values after At Previous Body.
  destruct (l49_decoded_counted_body cfg context inner_fuel env induction body index before values after
    ltac:(lia) Body) as [entered [Bound Execute]].
  exact (Next inner_fuel index entered before after At Bound Previous Execute).
Qed.

Definition l49_ordered_words (count:nat) (words:nat->list (Z*Z)) := flat_map words (seq 0 count).

Lemma l49_ordered_words_succ : forall n words,l49_ordered_words (S n) words=l49_ordered_words n words++words n.
Proof. intros. unfold l49_ordered_words. rewrite seq_S,flat_map_app. cbn [flat_map Nat.add]. now rewrite app_nil_r. Qed.

Lemma l49_apply_words_app : forall cfg output_view memory before after,
  l49_apply_words cfg output_view memory (before++after)=
  l49_apply_words cfg output_view (l49_apply_words cfg output_view memory before) after.
Proof. intros. unfold l49_apply_words. apply fold_left_app. Qed.

Lemma l49_decoded_pixel_prefix : forall cfg context fuel steps env before after,
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo (RegionEnd YieldExit []) steps)
    env before=Returned ([],after) ->
  exists remaining final,eval_instruction_prefix fuel Index64 cfg context steps env before=Returned (remaining,(final,after)).
Proof.
  intros cfg context fuel steps env before after Context Run.
  destruct (region_prefix_returned steps fuel Index64 cfg context YieldExit [] (RegionEnd YieldExit [])
    env before [] after Run) as (remaining & final & state & Prefix & End).
  assert (Same:state=after).
  { destruct remaining;cbn [eval_region_in_context] in End;rewrite Context in End;
      cbn [exit_eqb check_runtime_region_result check_typed_region_result lookup_bindings bind_execution runtime_arguments_check]
        in End;[discriminate|now injection End as <-]. }
  subst state. now exists remaining,final.
Qed.

Definition l49_batch_words hw (logits:nat->nat->nat->Z) batch pixels :=
  l49_ordered_words pixels (fun pixel=>l49_pixel_words hw (logits batch pixel) batch (Z.of_nat pixel)).

Definition l49_finish_words hw logits batches :=
  l49_ordered_words batches (fun batch=>l49_batch_words hw logits batch 131072).

Lemma l49_to_nat_next : forall index,0<=index -> Z.to_nat (index+1)=S (Z.to_nat index).
Proof. intros. rewrite Z2Nat.inj_add by lia. cbn [Z.to_nat]. lia. Qed.

Theorem l49_decoded_finish_applies_words : forall function decoded cfg context fuel entry input result inputs bias_view output_view
    batches spread,
  let hw:=config_hardware cfg in
  let logits b p:=l49_pixel_logit cfg context input inputs bias_view (Z.of_nat b) (Z.of_nat p) in
  fp32_hardware_documented hw ->
  vcr_match function=true -> decode_normalized_function Index64 function=Some decoded ->
  check_execution_context Index64 context=Returned tt ->
  Forall2 (l49_gather_view entry output_view) (map fst (firstn 8 (decoded_function_parameters decoded))) inputs ->
  length inputs=8%nat ->
  (forall bias bias_type output output_type count,
    skipn 8 (decoded_function_parameters decoded)=[(bias,bias_type);(output,output_type);(count,ScalarType Index)] ->
    entry count=Some (ScalarBinding (Bits Index (Z.of_nat batches))) /\
    entry output=Some (FloatingMemrefBinding Binary32 output_view) /\ l49_gather_view entry output_view bias bias_view) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] -> (batches<=16)%nat ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (decoded_body (decoded_function_region decoded)) entry input
    =Returned ([],result) ->
  (forall b p,(b<batches)%nat -> (p<131072)%nat ->
    let row:=logits b p in
    (forall j,(j<64)%nat -> policy_finite (row j)) /\
    (forall a b,(a<64)%nat -> (b<64)%nat -> (fp32_word_real (row a)-fp32_word_real (row b)<=spread)%R) /\
    (forall c,(c<64)%nat ->
      let prob:=l49_native_probability hw (l49_row_term hw row (l49_owned_maximum row)) c in
      let div:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 prob)) in
      policy_finite prob /\ (bpow radix2 (-126)<=Rabs (fp32_word_real div)<bpow radix2 126)%R)) ->
  result=l49_apply_words cfg output_view input (l49_finish_words hw logits batches) /\
  l49_only_output input output_view result.
Proof.
  intros function decoded cfg context fuel entry input result inputs bias_view output_view batches spread hw logits
    Documented Match Decode Context Views Count Bindings Width Offset Stride Capacity Run Numerics.
  destruct (vcr_match_checked function Match) as (parsed & root & steps & bias & bias_type & output & output_type &
    batch_parameter & lower & outer_step & batch_id & inner_begin & inner_end & inner_step & pixel_id & Parsed & Shape).
  rewrite Decode in Parsed. injection Parsed as <-. cbn zeta in Shape.
  destruct Shape as (Parameters & PhaseTypes & BiasType & OutputType & Code & Checked &
    Lower & Begin & End & OuterStep & InnerStep & Allowed & PixelPlan).
  destruct (Bindings _ _ _ _ _ Parameters) as [BatchBinding [OutputBinding Bias]].
  rewrite Code in Run.
  destruct (region_prefix_returned root fuel Index64 cfg context ReturnExit [] _ entry input [] result Run)
    as (outer_fuel & outer_env & current & Root & Outer).
  destruct (l49_decoded_root_values cfg context fuel root entry input outer_fuel outer_env current Context Checked Root)
    as [-> [IndexValues [WordValues Controls]]].
  assert (Entrypoint:forall identity binding,entry identity=Some binding -> outer_env identity=Some binding).
  { eapply instruction_prefix_preserves_existing;exact Root. }
  assert (ZeroRange:0<=0<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (BatchRange:0<=Z.of_nat batches<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (PixelRange:0<=131072<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  set (only:=l49_only_output input output_view).
  set (batches_invariant:=fun b memory=>
    memory=l49_apply_words cfg output_view input (l49_finish_words hw logits (Z.to_nat b)) /\ only memory).
  assert (OuterInitial:batches_invariant 0 input) by (split;[reflexivity|unfold only,l49_only_output;intros;reflexivity]).
  assert (Result:batches_invariant (Z.of_nat batches) result).
  { eapply (l49_decoded_counted_invariant cfg context outer_fuel ReturnExit lower batch_parameter outer_step batch_id _
      outer_env input result 0 (Z.of_nat batches) batches_invariant Context (Controls _ _ Lower) (Entrypoint _ _ BatchBinding)
      (Controls _ _ OuterStep) ZeroRange BatchRange ltac:(lia) Outer OuterInitial).
    intros inner_fuel batch inner_env before after Batch BoundBatch Prior Inner.
    set (b:=Z.to_nat batch). assert (BatchWord:Z.of_nat b=batch) by (unfold b;apply Z2Nat.id;lia).
    assert (Active:(b<batches)%nat) by (apply Nat2Z.inj_lt;rewrite BatchWord;lia).
    assert (Inherited:forall id binding,outer_env id=Some binding -> inner_env id=Some binding).
    { intros id binding Known. exact (tc_fresh_keep _ _ _ _ id binding BoundBatch Known). }
    set (pixels_invariant:=fun p current=>
      current=l49_apply_words cfg output_view before (l49_batch_words hw logits b (Z.to_nat p)) /\ only current).
    assert (InnerInitial:pixels_invariant 0 before) by (split;[reflexivity|exact (proj2 Prior)]).
    assert (InnerFinal:pixels_invariant 131072 after).
    { eapply (l49_decoded_counted_invariant cfg context inner_fuel YieldExit inner_begin inner_end inner_step pixel_id _
        inner_env before after 0 131072 pixels_invariant Context (Inherited _ _ (Controls _ _ Begin))
        (Inherited _ _ (Controls _ _ End)) (Inherited _ _ (Controls _ _ InnerStep)) ZeroRange PixelRange ltac:(lia)
        Inner InnerInitial).
      intros pixel_fuel pixel entered current state Pixel BoundPixel Earlier Body.
      set (p:=Z.to_nat pixel). assert (PixelWord:Z.of_nat p=pixel) by (unfold p;apply Z2Nat.id;lia).
      assert (Spatial:(p<131072)%nat).
      { apply (proj2 (Nat2Z.inj_lt p 131072)). rewrite PixelWord.
        change (pixel<131072). exact (proj2 Pixel). }
      destruct (l49_decoded_pixel_prefix cfg context pixel_fuel steps entered current state Context Body) as [remaining [final Executed]].
      assert (PixelEntry:forall id binding,inner_env id=Some binding -> entered id=Some binding).
      { intros id binding Known. exact (tc_fresh_keep _ _ _ _ id binding BoundPixel Known). }
      assert (Keeps:forall id binding,outer_env id=Some binding -> final id=Some binding).
      { intros id binding Known. eapply instruction_prefix_preserves_existing;[exact Executed|now apply PixelEntry,Inherited]. }
      assert (FromCaller:forall id binding,entry id=Some binding -> final id=Some binding) by (intros;now apply Keeps,Entrypoint).
      assert (Output:entered output=Some (FloatingMemrefBinding Binary32 output_view)) by (apply PixelEntry,Inherited,Entrypoint;exact OutputBinding).
      assert (FinalViews:Forall2 (l49_gather_view final output_view) (map fst (firstn 8 (decoded_function_parameters decoded))) inputs).
      { clear -Views FromCaller. induction Views;constructor;[eapply l49_caller_gather_view;eassumption|assumption]. }
      assert (IndexConstants:l49_root_index_values root final) by (intros id word Member;now apply Keeps,IndexValues).
      assert (FloatConstants:forall id word,In (FloatingInstruction id (FloatConstant Binary32 word) []) root -> vcr_read_word final id word).
      { intros id word Member. destruct (WordValues id word Member) as [Known Valid]. now split;[apply Keeps|]. }
      assert (BatchIndex:l49_index_value final batch_id (Z.of_nat b)).
      { rewrite BatchWord. eapply instruction_prefix_preserves_existing;[exact Executed|]. apply PixelEntry.
        eapply tc_fresh;exact BoundBatch. }
      assert (PixelIndex:l49_index_value final pixel_id pixel).
      { eapply instruction_prefix_preserves_existing;[exact Executed|]. eapply tc_fresh;exact BoundPixel. }
      assert (Row:l49_pixel_logit cfg context current inputs bias_view (Z.of_nat b) pixel=logits b p).
      { rewrite <-PixelWord. exact (l49_caller_logit_frame _ _ _ _ _ _ _ _ _ _ _ _ Views Bias (proj2 Earlier)). }
      destruct (Numerics b p Active Spatial) as [Finite [Span Divisor]].
      assert (Safe: (forall j,(j<64)%nat -> policy_finite (l49_pixel_logit cfg context current inputs bias_view (Z.of_nat b) pixel j)) /\
        (forall i j,(i<64)%nat -> (j<64)%nat -> (fp32_word_real (l49_pixel_logit cfg context current inputs bias_view (Z.of_nat b) pixel i)-
          fp32_word_real (l49_pixel_logit cfg context current inputs bias_view (Z.of_nat b) pixel j)<=spread)%R) /\
        (forall c,(c<64)%nat ->
          let logs:=l49_pixel_logit cfg context current inputs bias_view (Z.of_nat b) pixel in
          let q:=l49_native_probability hw (l49_row_term hw logs (l49_owned_maximum logs)) c in
          let d:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 q)) in
          policy_finite q /\ (bpow radix2 (-126)<=Rabs (fp32_word_real d)<bpow radix2 126)%R)) by (rewrite Row;now split).
      destruct Safe as [Valid [Bound Division]].
      destruct (l49_decoded_pixel_native_words cfg context steps entered final current pixel_fuel remaining state root
        (map fst (firstn 8 (decoded_function_parameters decoded))) inputs bias bias_view output output_view batch_id pixel_id
        b pixel spread Documented ltac:(lia) Pixel Executed Allowed Output Width Offset Stride IndexConstants FloatConstants FinalViews Count
        (l49_caller_gather_view _ _ _ _ _ FromCaller Bias) BatchIndex PixelIndex PixelPlan Valid Bound Division) as [_ [_ Effect]].
      unfold pixels_invariant. split.
      - rewrite Effect,Row,(proj1 Earlier),l49_to_nat_next by lia.
        unfold l49_batch_words. rewrite l49_ordered_words_succ,l49_apply_words_app.
        fold p. change (config_hardware cfg) with hw.
        exact (f_equal (fun i=>l49_apply_words cfg output_view
          (l49_apply_words cfg output_view before (l49_ordered_words p
            (fun q=>l49_pixel_words hw (logits b q) b (Z.of_nat q))))
          (l49_pixel_words hw (logits b p) b i)) (eq_sym PixelWord)).
      - intros other Separate.
        rewrite (l49_pixel_region_frame _ _ _ _ _ _ _ _ _ Context Allowed Output Body other Separate).
        exact (proj2 Earlier other Separate). }
    unfold batches_invariant. split.
    - rewrite (proj1 InnerFinal),(proj1 Prior),l49_to_nat_next by lia.
      change (Z.to_nat 131072) with 131072%nat.
      unfold l49_finish_words. rewrite l49_ordered_words_succ,l49_apply_words_app. reflexivity.
    - exact (proj2 InnerFinal). }
  unfold batches_invariant in Result. now rewrite Nat2Z.id in Result.
Qed.

Lemma l49_finish_words_member : forall hw logits batches index raw,
  In (index,raw) (l49_finish_words hw logits batches) ->
  exists batch pixel channel,
    (batch<batches)%nat /\ (pixel<131072)%nat /\ (channel<64)%nat /\
    index=l49_store_index batch (Z.of_nat pixel) channel /\ raw=l49_native_channel_word hw (logits batch pixel) channel.
Proof.
  intros hw logits batches index raw Member. unfold l49_finish_words,l49_ordered_words in Member.
  apply in_flat_map in Member as [batch [Batch Member]]. unfold l49_batch_words,l49_ordered_words in Member.
  apply in_flat_map in Member as [pixel [Pixel Member]]. unfold l49_pixel_words in Member.
  apply in_map_iff in Member as [channel [Same Channel]]. injection Same as Index Word.
  apply in_seq in Batch,Pixel,Channel. exists batch,pixel,channel. cbn [Nat.add] in Batch,Pixel,Channel.
  exact (conj (proj2 Batch) (conj (proj2 Pixel) (conj (proj2 Channel) (conj (eq_sym Index) (eq_sym Word))))).
Qed.

Lemma l49_finish_words_contains : forall hw logits batches batch pixel channel,
  (batch<batches)%nat -> (pixel<131072)%nat -> (channel<64)%nat ->
  In (l49_store_index batch (Z.of_nat pixel) channel,l49_native_channel_word hw (logits batch pixel) channel)
    (l49_finish_words hw logits batches).
Proof.
  intros hw logits batches batch pixel channel Batch Pixel Channel. unfold l49_finish_words,l49_ordered_words.
  apply in_flat_map. exists batch. split;[apply in_seq;lia|]. unfold l49_batch_words,l49_ordered_words.
  apply in_flat_map. exists pixel. split;[apply in_seq;lia|]. unfold l49_pixel_words.
  apply in_map_iff. exists channel. split;[reflexivity|apply in_seq;lia].
Qed.

Lemma l49_model_word_index_range : forall pixel,(pixel<131072)%nat -> 0<=Z.of_nat pixel<131072.
Proof.
  intros pixel Range. split;[lia|]. change (Z.of_nat pixel<Z.of_nat 131072). exact (proj1 (Nat2Z.inj_lt _ _) Range).
Qed.

Theorem l49_finish_word_published : forall cfg hw logits batches batch pixel channel input output_view,
  (batch<batches)%nat -> (pixel<131072)%nat -> (channel<64)%nat -> input (view_allocation output_view)<>None ->
  word_at (l49_apply_words cfg output_view input (l49_finish_words hw logits batches)) (view_allocation output_view)
    (l49_store_index batch (Z.of_nat pixel) channel)
    (encode_integer (config_byte_order cfg) Store32 (l49_native_channel_word hw (logits batch pixel) channel)).
Proof.
  intros cfg hw logits batches batch pixel channel input output_view Batch Pixel Channel Present.
  apply l49_apply_words_writes_value;[exact Present|now apply l49_finish_words_contains|].
  intros other Member. apply l49_finish_words_member in Member as (b & p & c & Active & Spatial & Bound & Index & ->).
  destruct (l49_store_coordinates_injective batch (Z.of_nat pixel) channel b (Z.of_nat p) c
    (l49_model_word_index_range _ Pixel) (l49_model_word_index_range _ Spatial) Channel Bound Index) as (B & P & C).
  apply Nat2Z.inj in P. now rewrite B,P,C.
Qed.

Theorem l49_finish_inactive_word_preserved : forall cfg hw logits batches input output_view position bytes,
  Z.of_nat batches*64*131072<=position -> word_at input (view_allocation output_view) position bytes ->
  word_at (l49_apply_words cfg output_view input (l49_finish_words hw logits batches))
    (view_allocation output_view) position bytes.
Proof.
  intros cfg hw logits batches input output_view position bytes Inactive Before.
  apply l49_apply_words_preserves;[|exact Before]. intro Member.
  apply in_map_iff in Member as [[index raw] [Index Member]]. cbn in Index. subst index.
  apply l49_finish_words_member in Member as (batch & pixel & channel & Batch & Pixel & Channel & Position & _).
  unfold l49_store_index in Position. pose proof (l49_model_word_index_range _ Pixel). lia.
Qed.
