(** Apply every checked pixel store in interpreter order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeMemory ExecutionOutcome FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext Memref.
From Kcert.Analyses.execution Require Import ParallelCoordinateExecution StructuredBindingFrame.
From Kcert.Analyses.integer Require Import I32SubgroupEpilogue I32SubgroupMemory.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Analyses.prefix Require Import PrefixExecution ScalarPrefixProvenance.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution CompactChannelFootprint.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactTailSerial.
Import ListNotations.
Local Open Scope Z_scope.

Definition l49_apply_words cfg (output_view:memref_descriptor) memory words :=
  fold_left (fun memory '(index,word)=>store_word memory (view_allocation output_view) index
    (encode_integer (config_byte_order cfg) Store32 word)) words memory.

Lemma l49_matched_step_memory : forall cfg context fuel run env final memory local state output output_view index word instruction,
  (forall identity binding,env identity=Some binding -> final identity=Some binding) ->
  final output=Some (FloatingMemrefBinding Binary32 output_view) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] ->
  l49_matched_store final output index word instruction ->
  eval_instruction_in_context Index64 cfg context fuel run instruction env memory=Returned (local,state) ->
  state=store_word memory (view_allocation output_view) index (encode_integer (config_byte_order cfg) Store32 word).
Proof.
  intros cfg context fuel run env final memory local state output output_view index word instruction
    Frame Output Width Offset Stride [address [data [-> [Index [Value Valid]]]]] Run.
  destruct (subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ Run)
    as (-> & descriptor & value & arguments & View & Data & Address & Write).
  pose proof (lookup_runtime_view_preserved _ _ _ _ Frame View) as ActualView.
  unfold lookup_runtime_view in ActualView. rewrite Output in ActualView. injection ActualView as <-.
  pose proof (lookup_scalars_existing_transport _ _ _ _ Frame Address) as ActualAddress.
  cbn [lookup_scalars] in ActualAddress. unfold l49_index_value in Index.
  rewrite Index in ActualAddress. cbn [bind_execution] in ActualAddress. injection ActualAddress as <-.
  apply Frame in Data. rewrite Value in Data. injection Data as <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Stride Write)
    as (stored & allocation & Same & Raw & Before & Effect).
  injection Same as <-. unfold store_word. now rewrite Before.
Qed.

Lemma l49_store_word_keeps_allocation : forall memory allocation index bytes,
  memory allocation<>None -> store_word memory allocation index bytes allocation<>None.
Proof.
  intros memory allocation index bytes Present. unfold store_word.
  destruct (memory allocation);[rewrite replace_allocation_same;discriminate|contradiction].
Qed.

Lemma l49_apply_words_preserves : forall words cfg output_view memory observed bytes,
  ~In observed (map fst words) -> word_at memory (view_allocation output_view) observed bytes ->
  word_at (l49_apply_words cfg output_view memory words) (view_allocation output_view) observed bytes.
Proof.
  induction words as [|[index raw] words IH];intros cfg output_view memory observed bytes Apart Known.
  - exact Known.
  - cbn [map fst] in Apart. cbn [l49_apply_words fold_left]. apply IH.
    + intro Member. apply Apart. now right.
    + apply word_at_store_other;[exact (proj1 (store_bytes_shape cfg raw))| |exact Known].
      right. intro Same. apply Apart. now left.
Qed.

Lemma l49_apply_words_keeps_value : forall words cfg output_view memory index raw,
  (forall other,In (index,other) words -> other=raw) ->
  word_at memory (view_allocation output_view) index (encode_integer (config_byte_order cfg) Store32 raw) ->
  word_at (l49_apply_words cfg output_view memory words) (view_allocation output_view) index
    (encode_integer (config_byte_order cfg) Store32 raw).
Proof.
  induction words as [|[position data] tail IH];intros cfg output_view memory index raw Same Found.
  - exact Found.
  - cbn [l49_apply_words fold_left]. apply IH;[intros other Member;apply Same;now right|].
    destruct (Z.eq_dec position index) as [->|Separate].
    + rewrite (Same data ltac:(now left)). apply word_at_store_same.
      * eapply word_at_headers_present;exact Found.
      * exact (proj1 (store_bytes_shape cfg raw)).
      * exact (proj2 (store_bytes_shape cfg raw)).
    + apply word_at_store_other;[exact (proj1 (store_bytes_shape cfg data))|right;congruence|exact Found].
Qed.

Lemma l49_apply_words_writes_value : forall words cfg output_view memory index raw,
  memory (view_allocation output_view)<>None ->
  In (index,raw) words -> (forall other,In (index,other) words -> other=raw) ->
  word_at (l49_apply_words cfg output_view memory words) (view_allocation output_view) index
    (encode_integer (config_byte_order cfg) Store32 raw).
Proof.
  induction words as [|[position data] tail IH];intros cfg output_view memory index raw Present Member Same;
    [contradiction|].
  cbn [l49_apply_words fold_left]. destruct Member as [First|Rest].
  - injection First as <- <-. apply l49_apply_words_keeps_value.
    + intros other Member. apply Same. now right.
    + destruct (store_bytes_shape cfg data) as [Length Valid]. now apply word_at_store_same.
  - apply IH;[now apply l49_store_word_keeps_allocation|exact Rest|]. intros other Member. apply Same. now right.
Qed.

Lemma l49_store_coordinates_injective : forall batch pixel channel other spatial lane,
  0<=pixel<131072 -> 0<=spatial<131072 -> (channel<64)%nat -> (lane<64)%nat ->
  l49_store_index batch pixel channel=l49_store_index other spatial lane ->
  batch=other /\ pixel=spatial /\ channel=lane.
Proof.
  intros batch pixel channel other spatial lane Pixel Spatial Channel Lane Same. unfold l49_store_index in Same.
  assert (Packed:Z.of_nat batch*64+Z.of_nat channel=Z.of_nat other*64+Z.of_nat lane) by lia.
  assert (B:batch=other) by lia. split;[exact B|]. split;lia.
Qed.

Lemma l49_pixel_nonstore_readonly : forall output step,
  vcr_pixel_memoryb output step=true -> vcr_store_stepb step=false -> readonly_primitiveb step=true.
Proof. intros output [];cbn [vcr_pixel_memoryb vcr_store_stepb readonly_primitiveb];congruence. Qed.

Theorem l49_decoded_prefix_applies_words : forall steps cfg context fuel initial memory remaining final state
    output output_view words,
  forallb (vcr_pixel_memoryb output) steps=true ->
  Forall2 (fun instruction '(index,word)=>l49_matched_store final output index word instruction) (vcr_stores steps) words ->
  final output=Some (FloatingMemrefBinding Binary32 output_view) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] ->
  eval_instruction_prefix fuel Index64 cfg context steps initial memory=Returned (remaining,(final,state)) ->
  state=l49_apply_words cfg output_view memory words.
Proof.
  induction steps as [|head steps IH];intros cfg context fuel initial memory remaining final state output output_view words
    Allowed Effects Output Width Offset Stride Run.
  - cbn [vcr_stores filter] in Effects. destruct words;[now injection Run as _ _ <-|inversion Effects].
  - cbn [eval_instruction_prefix] in Run.
    destruct (check_execution_context Index64 context) as [[]| | | |] eqn:Context;
      cbn [bind_execution] in Run;try discriminate.
    destruct fuel as [|step];[discriminate|].
    destruct (eval_instruction_in_context Index64 cfg context step (eval_region_in_context step Index64 cfg context)
      head initial memory) as [[local middle]| | | |] eqn:Executed;
      cbn [bind_execution] in Run;try discriminate.
    cbn [forallb] in Allowed. apply andb_true_iff in Allowed as [Head Tail].
    cbn [vcr_stores filter] in Effects.
    destruct (vcr_store_stepb head) eqn:Store.
    + destruct words as [|[index word] words];[inversion Effects|].
      apply Forall2_cons_iff in Effects as [Matched More].
      assert (Frame:forall id binding,initial id=Some binding -> final id=Some binding).
      { intros id binding Known. eapply instruction_prefix_preserves_existing;[exact Run|].
        eapply structured_instruction_preserves_existing;eassumption. }
      pose proof (l49_matched_step_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame Output Width Offset Stride
        Matched Executed) as Middle.
      rewrite (IH cfg context step local middle remaining final state output output_view words Tail More Output Width Offset Stride Run).
      now rewrite Middle.
    + pose proof (readonly_primitive_memory _ _ _ _ _ _ _ _ _ _
        (l49_pixel_nonstore_readonly _ _ Head Store) Executed) as ->.
      exact (IH cfg context step local memory remaining final state output output_view words Tail Effects Output Width Offset Stride Run).
Qed.
