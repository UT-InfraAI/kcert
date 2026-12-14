(** Transport an ordered SCF consumer from distinct materialized pool cells to
    their inlined computations. Both callbacks are read-only and have the
    same arithmetic on the same words. The final store preserves the frame
    outside the dead pool allocation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext MemoryEquivalence.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.samefusion Require Import SameIndexFold SameIndexMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch WarpFoldSourceEvents WarpFoldWrites.
Import ListNotations.
Open Scope nat_scope.

Fixpoint opc_writes iw cfg ctx binding
    (stores : list (list scalar_value * runtime_binding)) memory :=
  match stores with
  | [] => Returned memory
  | (indices,word)::rest =>
      bind_execution (eval_runtime_memref_store iw cfg ctx memory binding indices word)
        (opc_writes iw cfg ctx binding rest)
  end.

Definition opc_disjoint_cell iw view selected indices :=
  exists offset other,
    resolve_memref_access iw view selected = Returned offset /\
    resolve_memref_access iw view indices = Returned other /\
    ((other + Z.of_nat (storage_bytes (view_element view)) <= offset)%Z \/
     (offset + Z.of_nat (storage_bytes (view_element view)) <= other)%Z).

Lemma opc_compact_distinct_cell iw view selected index selected_byte index_byte :
  view_element view = Store32 -> view_offset view = 0%Z -> view_strides view = [1%Z] ->
  selected <> index ->
  resolve_memref_access iw view [Bits Index selected] = Returned selected_byte ->
  resolve_memref_access iw view [Bits Index index] = Returned index_byte ->
  opc_disjoint_cell iw view [Bits Index selected] [Bits Index index].
Proof.
  intros Element Base Stride Different Selected Index'.
  pose proof (successful_direct_iteration_offset _ _ _ _ Base Stride Selected) as A.
  pose proof (successful_direct_iteration_offset _ _ _ _ Base Stride Index') as B.
  exists selected_byte,index_byte; split; [exact Selected|split; [exact Index'|]].
  rewrite Element in *; cbn [storage_bytes] in *.
  destruct (Z.lt_trichotomy selected index) as [Less|[Same|More]]; [right|contradiction|left]; lia.
Qed.

Lemma opc_store_present iw cfg ctx binding view indices word input final :
  runtime_view_layout binding = Some view ->
  eval_runtime_memref_store iw cfg ctx input binding indices word = Returned final ->
  final (view_allocation view) <> None.
Proof.
  intros Layout Store.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)
    as [offset [allocation [ty [bits [_ [_ [_ [_ [_ Written]]]]]]]]].
  rewrite Written, replace_allocation_same; discriminate.
Qed.

Lemma opc_writes_preserve_cell iw cfg ctx binding view selected stores input final :
  runtime_view_layout binding = Some view ->
  Forall (fun store => opc_disjoint_cell iw view selected (fst store)) stores ->
  input (view_allocation view) <> None ->
  opc_writes iw cfg ctx binding stores input = Returned final ->
  index_cells_agree iw view selected input final.
Proof.
  intros Layout Disjoint; revert input final.
  induction Disjoint as [|[address word] rest Offset Disjoint IH]; intros input final Present Execute.
  - cbn [opc_writes] in Execute; injection Execute as <-.
    apply index_cells_agree_allocation; [exact Present|apply allocation_agree_refl].
  - cbn [opc_writes] in Execute.
    destruct (eval_runtime_memref_store iw cfg ctx input binding address word)
      as [middle|r| |r|r] eqn:Store; cbn [bind_execution] in Execute; try discriminate.
    destruct Offset as [offset [other [Selected [Other Apart]]]].
    eapply index_cells_agree_trans.
    + eapply runtime_store_disjoint_cells; eassumption.
    + apply IH; [eapply opc_store_present; eassumption|exact Execute].
Qed.

Lemma opc_written_cell_remains iw cfg ctx binding view selected word prefix later input final :
  runtime_view_layout binding = Some view ->
  Forall (fun store => opc_disjoint_cell iw view selected (fst store)) later ->
  opc_writes iw cfg ctx binding (prefix ++ (selected,word)::later) input = Returned final ->
  exists before after,
    eval_runtime_memref_store iw cfg ctx before binding selected word = Returned after /\
    index_cells_agree iw view selected after final.
Proof.
  intros Layout Disjoint; revert input final.
  induction prefix as [|[address data] prefix IH]; intros input final Execute;
    cbn [app opc_writes] in Execute.
  - destruct (eval_runtime_memref_store iw cfg ctx input binding selected word)
      as [middle|r| |r|r] eqn:Write; cbn [bind_execution] in Execute; try discriminate.
    exists input,middle; split; [exact Write|].
    eapply opc_writes_preserve_cell; try eassumption.
    eapply opc_store_present; eassumption.
  - destruct (eval_runtime_memref_store iw cfg ctx input binding address data);
      cbn [bind_execution] in Execute; try discriminate.
    eapply IH; eassumption.
Qed.

Definition opc_step
    (read_word : Z -> byte_memory -> execution_outcome runtime_binding)
    (combine : list runtime_binding -> runtime_binding -> execution_outcome (list runtime_binding))
    : runtime_loop_body :=
  fun index carry memory =>
    bind_execution (read_word index memory) (fun word =>
    bind_execution (combine carry word) (fun update => Returned (update,memory))).

Definition opc_pool_publication iw cfg ctx staged pooled_view pooled_binding (address : Z -> list scalar_value) window :=
  runtime_view_layout pooled_binding = Some pooled_view /\
  forall index word,
    window index = Returned word ->
    exists before after,
      eval_runtime_memref_store iw cfg ctx before pooled_binding (address index) word = Returned after /\
      index_cells_agree iw pooled_view (address index) after staged.

Theorem opc_pool_trace_publishes iw cfg ctx staged input pooled_view pooled_binding
    (address : Z -> list scalar_value) window stores :
  runtime_view_layout pooled_binding = Some pooled_view ->
  opc_writes iw cfg ctx pooled_binding stores input = Returned staged ->
  (forall index word, window index = Returned word ->
    exists prefix later, stores = prefix ++ (address index,word)::later /\
      Forall (fun store => opc_disjoint_cell iw pooled_view (address index) (fst store)) later) ->
  opc_pool_publication iw cfg ctx staged pooled_view pooled_binding address window.
Proof.
  intros Layout Run Cells. split; [exact Layout|].
  intros index word Value.
  destruct (Cells index word Value) as [prefix [later [-> Disjoint]]].
  eapply opc_written_cell_remains; eassumption.
Qed.

Lemma opc_publication_load_word iw cfg ctx staged pooled_view pooled_binding address window index stored observed :
  opc_pool_publication iw cfg ctx staged pooled_view pooled_binding address window ->
  window index = Returned stored ->
  eval_runtime_memref_load iw cfg ctx staged pooled_binding (address index) = Returned observed ->
  observed = stored.
Proof.
  intros [Layout Complete] E Read.
  destruct (Complete _ _ E) as [before [after [Write Cell]]].
  eapply runtime_store_load_roundtrip; eassumption.
Qed.

Theorem opc_ordered_fold_transport iw cfg ctx staged input pooled_view pooled_binding address window combine
    check iv upper stride seed source_fuel fused_fuel source_words fused_words source_final fused_final :
  opc_pool_publication iw cfg ctx staged pooled_view pooled_binding address window ->
  run_typed_for source_fuel iw check
    (opc_step (fun index state => eval_runtime_memref_load iw cfg ctx state pooled_binding (address index)) combine)
    iv upper stride seed staged = Returned (source_words,source_final) ->
  run_typed_for fused_fuel iw check (opc_step (fun index _ => window index) combine)
    iv upper stride seed input = Returned (fused_words,fused_final) ->
  source_words = fused_words /\ source_final = staged /\ fused_final = input.
Proof.
  intros Published Source Fused.
  eapply run_typed_for_lockstep; [|exact Source|exact Fused].
  clear Source Fused.
  intros index carry next middle next' middle' Read Inline.
  unfold opc_step in Read,Inline.
  destruct (eval_runtime_memref_load iw cfg ctx staged pooled_binding (address index))
    as [observed|r| |r|r] eqn:Load; cbn [bind_execution] in Read; try discriminate.
  destruct (window index) as [stored|r| |r|r] eqn:Window; cbn [bind_execution] in Inline; try discriminate.
  pose proof (opc_publication_load_word _ _ _ _ _ _ _ _ _ _ _ Published Window Load) as Equal; subst observed.
  destruct (combine carry stored) as [update|r| |r|r];
    cbn [bind_execution] in Read,Inline; try discriminate.
  injection Read as <- <-; injection Inline as <- <-; auto.
Qed.

Theorem opc_runtime_fold_transport iw cfg ctx staged input pooled_view pooled_binding address window combine
    types lower upper step seed source_fuel fused_fuel source_words fused_words source_final fused_final :
  opc_pool_publication iw cfg ctx staged pooled_view pooled_binding address window ->
  eval_runtime_for source_fuel iw types
    (opc_step (fun index state => eval_runtime_memref_load iw cfg ctx state pooled_binding (address index)) combine)
    lower upper step seed staged = Returned (source_words,source_final) ->
  eval_runtime_for fused_fuel iw types (opc_step (fun index _ => window index) combine)
    lower upper step seed input = Returned (fused_words,fused_final) ->
  source_words = fused_words /\ source_final = staged /\ fused_final = input.
Proof.
  intros Published Source Fused.
  unfold eval_runtime_for,eval_typed_for in Source,Fused.
  destruct (_ && _) eqn:Arguments; try discriminate.
  destruct lower,upper,step; try discriminate.
  destruct (0 <? signed_bits iw Index bits1)%Z; try discriminate.
  eapply opc_ordered_fold_transport; eassumption.
Qed.

Theorem opc_result_store_frame iw cfg ctx staged input bound view address word result dead :
  runtime_view_layout bound = Some view -> view_allocation view <> dead ->
  byte_memory_equiv_outside dead staged input ->
  eval_runtime_memref_store iw cfg ctx staged bound address word = Returned result ->
  exists output,
    eval_runtime_memref_store iw cfg ctx input bound address word = Returned output /\
    byte_memory_equiv_outside dead result output.
Proof.
  intros Layout Separate Frame Store.
  destruct (runtime_store_agree _ _ _ _ _ _ _ _ _ _ Layout (Frame _ Separate) Store)
    as [other [Other Same]].
  exists other; split; [exact Other|].
  intros id Live; destruct (Nat.eq_dec id (view_allocation view)) as [->|Different]; [exact Same|].
  unfold allocation_agree.
  rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ Layout Store Different).
  rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ Layout Other Different).
  now apply Frame.
Qed.

Theorem opc_result_trace_frame iw cfg ctx bound view dead stores staged input result :
  runtime_view_layout bound = Some view -> view_allocation view <> dead ->
  byte_memory_equiv_outside dead staged input ->
  opc_writes iw cfg ctx bound stores staged = Returned result ->
  exists output,
    opc_writes iw cfg ctx bound stores input = Returned output /\
    byte_memory_equiv_outside dead result output.
Proof.
  intros Layout Separate; revert staged input result.
  induction stores as [|[address word] rest IH]; intros staged input result Frame Run; cbn [opc_writes] in *.
  - injection Run as <-; exists input; auto.
  - destruct (eval_runtime_memref_store iw cfg ctx staged bound address word)
      as [middle|r| |r|r] eqn:Store; cbn [bind_execution] in Run; try discriminate.
    destruct (opc_result_store_frame iw cfg ctx staged input bound view address word middle dead
      Layout Separate Frame Store)
      as [native [Inline Frame']].
    rewrite Inline; cbn [bind_execution].
    eapply IH; eassumption.
Qed.

Lemma opc_reference_cells_equiv payload active first second :
  (forall address, first address = second address) ->
  forall address,
    warp_fold_reference_cells payload active first address = warp_fold_reference_cells payload active second address.
Proof.
  intros Same; induction active as [|index rest IH]; [exact Same|].
  cbn [warp_fold_reference_cells]; now apply write_bytes_equiv.
Qed.

Theorem opc_paired_kernel_frame cfg context source_syntax fused_syntax staged input source_events fused_events
    source_final fused_final output dead columns payload active source_allocation fused_allocation :
  byte_memory_equiv_outside dead staged input ->
  output <> dead ->
  staged output = Some source_allocation -> input output = Some fused_allocation ->
  wf_chain source_syntax cfg context staged source_events source_final ->
  wf_chain fused_syntax cfg context input fused_events fused_final ->
  Forall (wf_event_write output columns payload) source_events ->
  Forall (wf_event_write output columns payload) fused_events ->
  Permutation (map (wf_event_output columns) source_events) (seq 0 active) ->
  Permutation (map (wf_event_output columns) fused_events) (seq 0 active) ->
  (forall index, length (payload index) = 4) ->
  byte_memory_equiv_outside dead source_final fused_final.
Proof.
  intros Frame Separate Source Fused SourceChain FusedChain SourceWrites FusedWrites SourceCover FusedCover Length.
  pose proof (wf_source_complete_bytes _ _ _ _ _ _ _ _ _ _ _
    SourceChain SourceWrites Source SourceCover Length) as A.
  pose proof (wf_source_complete_bytes _ _ _ _ _ _ _ _ _ _ _
    FusedChain FusedWrites Fused FusedCover Length) as B.
  pose proof (Frame output Separate) as Output; unfold allocation_agree in Output.
  rewrite Source,Fused in Output; destruct Output as [Header Cells].
  intros id Live; eapply allocation_agree_trans; [exact (A id)|].
  eapply allocation_agree_trans; [|apply allocation_agree_sym; exact (B id)].
  unfold subgroup_output_memory,allocation_agree.
  destruct (Nat.eq_dec id output) as [->|Other].
  - rewrite !replace_allocation_same; split; [exact Header|].
    now apply opc_reference_cells_equiv.
  - rewrite !replace_allocation_other by exact Other.
    now apply Frame.
Qed.
