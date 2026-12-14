From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeTypes
  RuntimeMemory RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext
  AccessEvents AddressBinding.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotSyntax halfdot.HalfDotSourceContextTrace.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling.
From Kcert.Test.ir Require Import GuardedHalfDotLoopCouplingRegression.
Import ListNotations.
Open Scope Z_scope.

Definition memory_coupling_view : memref_descriptor := {|view_allocation:=0;
  view_element:=Store16;view_space:=GlobalSpace;view_offset:=0;view_extents:=[];view_strides:=[]|}.
Definition memory_coupling_cells offset := if Z.eqb offset 1 then Some 60 else Some 0.
Definition memory_coupling_allocation : byte_allocation := {|allocation_domain:=GlobalDomain;
  allocation_base:=4096;allocation_size:=16;allocation_live:=true;
  allocation_readable:=true;allocation_writable:=true;allocation_cells:=memory_coupling_cells|}.
Definition memory_coupling_source : byte_memory := fun id=>
  if Nat.eqb id 0 then Some memory_coupling_allocation else None.
Definition memory_coupling_target_cells offset :=
  if Z.leb 8 offset then Some 89 else memory_coupling_cells offset.
Definition memory_coupling_target : byte_memory := fun id=>if Nat.eqb id 0 then
  Some (with_cells memory_coupling_allocation memory_coupling_target_cells) else None.
Definition memory_coupling_prefix := [LoadInstruction 1 12 [];
  FloatingInstruction 2 (FloatConstant Binary16 13312) []].
Definition memory_coupling_form := {|half_dot_prefix:=memory_coupling_prefix;half_dot_suffix:=coupling_tail|}.
Definition memory_coupling_source_env : runtime_environment := fun id=>match id with
  | 0%nat=>Some coupling_original_zero
  | 12%nat=>Some (FloatingMemrefBinding Binary16 memory_coupling_view)
  | _=>None end.
Definition memory_coupling_target_env : runtime_environment := fun id=>match id with
  | 0%nat=>Some guarded_dot_half_zero
  | 7%nat=>Some (guarded_dot_flag_binding true)
  | 101%nat=>Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))
  | 102%nat=>Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))
  | _=>memory_coupling_source_env id end.

Example memory_coupling_distinct : memory_coupling_source<>memory_coupling_target.
Proof.
  intro Same;apply (f_equal (fun memory=>option_map (fun a=>allocation_cells a 8) (memory 0%nat))) in Same.
  vm_compute in Same;discriminate.
Qed.
Example memory_coupling_headers : memory_headers_equal memory_coupling_source memory_coupling_target.
Proof.
  intros id;unfold memory_coupling_source,memory_coupling_target;destruct (Nat.eqb id 0);reflexivity.
Qed.
Example memory_coupling_described : describe_half_dot_body 0
  (half_dot_form_region memory_coupling_form)=Some memory_coupling_form.
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_checked : readonly_prefix_checkb memory_coupling_prefix=true.
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_readset : readonly_prefix_required_ids memory_coupling_prefix
  [half_dot_left coupling_tail;half_dot_right coupling_tail]=[12%nat].
Proof. reflexivity. Qed.
Example memory_coupling_agreement : environments_agree_on
  (readonly_prefix_required_ids memory_coupling_prefix
    [half_dot_left coupling_tail;half_dot_right coupling_tail])
  memory_coupling_source_env memory_coupling_target_env.
Proof. rewrite memory_coupling_readset;intros id [<-|[]];reflexivity. Qed.
Example memory_coupling_fresh : prefix_results_fresh memory_coupling_prefix memory_coupling_target_env.
Proof. intros id Hin;change (1%nat=id \/2%nat=id \/False) in Hin;destruct Hin as [<-|[<-|[]]];reflexivity. Qed.

Lemma memory_coupling_event_origin : forall args value event,
  traced_runtime_memref_load Index64 coupling_config (execution_access_context coupling_context)
    memory_coupling_source (FloatingMemrefBinding Binary16 memory_coupling_view) args=
      Returned (value,event) ->
  event_allocation event=0%nat /\event_offset event=0 /\event_width event=Store16.
Proof.
  intros args value event Recorded.
  destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ Recorded) as
    [view [container [Layout [Read Value]]]].
  cbn in Layout;inversion Layout;subst view.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Read) as
    [_ [_ [_ [Allocation [Width [_ Resolve]]]]]].
  cbn in Allocation,Width;split;[exact Allocation|]. split;[|exact Width].
  unfold resolve_memref_access in Resolve.
  destruct (decode_indices Index64 args) as [indices|] eqn:Indices;[|discriminate].
  destruct indices as [|index following];[|discriminate].
  vm_compute in Resolve;injection Resolve as Offset;symmetry;exact Offset.
Qed.
Lemma memory_coupling_reads : prefix_load_memory_agreement Index64 coupling_config
  (execution_access_context coupling_context) memory_coupling_prefix memory_coupling_source_env
  memory_coupling_source memory_coupling_target.
Proof.
  apply prefix_load_memory_from_recorded_cells.
  intros id binding args value event Hin Known Recorded.
  change (12%nat=id \/False) in Hin;destruct Hin as [<-|[]].
  cbn in Known;inversion Known;subst binding.
  destruct (memory_coupling_event_origin _ _ _ Recorded) as [Allocation [Offset Width]].
  exists memory_coupling_allocation,(with_cells memory_coupling_allocation memory_coupling_target_cells).
  rewrite Allocation,Offset,Width;split;[reflexivity|]. split;[reflexivity|].
  intros i Hin;cbn [storage_bytes] in Hin;
    assert (i=0%nat \/i=1%nat) by lia;destruct H as [-> | ->];reflexivity.
Qed.
Example memory_coupling_original_prefix_raw : original_half_prefix_raw 20 Index64
  coupling_config coupling_context memory_coupling_form memory_coupling_source_env memory_coupling_source.
Proof.
  intros remaining local Prefix;vm_compute in Prefix;inversion Prefix;subst.
  exists 15360,13312;split;reflexivity.
Qed.
Example memory_coupling_source_body_actual : eval_region_in_context 20 Index64
  coupling_config coupling_context YieldExit [FloatingType Binary32]
  (half_dot_form_region memory_coupling_form) memory_coupling_source_env memory_coupling_source=
  Returned ([FloatingBinding (FloatBits Binary32 1048576000)],memory_coupling_source).
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_target_body_actual : eval_region_in_context 20 Index64
  coupling_config coupling_context YieldExit [FloatingType Binary16;ScalarType (Integer W1)]
  (guarded_half_dot_form_region memory_coupling_form coupling_ids)
  memory_coupling_target_env memory_coupling_target=
  Returned ([FloatingBinding (FloatBits Binary16 13312);guarded_dot_flag_binding true],memory_coupling_target).
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_actual_body_pair : exists left right source_result half_result flag,
  [FloatingBinding (FloatBits Binary32 1048576000)]=[source_result] /\
  [FloatingBinding (FloatBits Binary16 13312);guarded_dot_flag_binding true]=
    [half_result;guarded_dot_flag_binding flag] /\
  half_dot_scalar_trace Index64 coupling_tail
    (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right))
    coupling_original_zero source_result /\
  guarded_half_dot_step_trace Index64 guarded_dot_half_zero true
    (FloatingBinding (FloatBits Binary16 left)) (FloatingBinding (FloatBits Binary16 right)) half_result flag.
Proof.
  destruct (original_guarded_half_dot_memory_body_coupling
    (half_dot_form_region memory_coupling_form) 0 memory_coupling_form coupling_ids 20 Index64
    coupling_config coupling_context memory_coupling_source_env memory_coupling_target_env
    memory_coupling_source memory_coupling_target coupling_original_zero 0 true
    _ memory_coupling_source _ memory_coupling_target memory_coupling_described
    memory_coupling_checked memory_coupling_agreement memory_coupling_fresh memory_coupling_headers
    memory_coupling_reads memory_coupling_original_prefix_raw
    ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
    memory_coupling_source_body_actual memory_coupling_target_body_actual) as
    (left&right&source_result&half_result&flag&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Observation).
  exists left,right,source_result,half_result,flag;repeat split;assumption.
Qed.

Lemma memory_coupling_observed_body_pair : forall left right,
  observed_half_dot_memory_body Index64 coupling_tail (coupling_source left right)
    (coupling_candidate left right)
    (observe_half_dot_source_loop_body coupling_form 20 Index64 coupling_config coupling_context
      (coupling_original_parent left right) 9 0)
    memory_coupling_source memory_coupling_target.
Proof.
  intros left right;apply canonical_half_dot_observed_memory_body_pair with
    (body:=half_dot_form_region coupling_form) (carry_id:=0%nat).
  - exact coupling_described.
  - exact coupling_checked.
  - intros index source_seed half_seed valid original candidate SourceBind CandidateBind.
    split;[eapply coupling_local_facts;eassumption|]. split;[exact memory_coupling_headers|].
    intros id binding args value event Hin;contradiction.
Qed.

(** Full loop induction also permits prior approximate bytes to remain distinct. *)
Lemma memory_coupling_full_body_pair : forall left right,
  paired_half_dot_memory_body Index64 coupling_tail (coupling_source left right)
    (coupling_candidate left right) memory_coupling_source memory_coupling_target.
Proof.
  intros left right;apply canonical_half_dot_memory_body_pair with
    (body:=half_dot_form_region coupling_form) (carry_id:=0%nat).
  - exact coupling_described.
  - exact coupling_checked.
  - intros index source_seed half_seed valid original candidate SourceBind CandidateBind.
    split;[eapply coupling_local_facts;eassumption|]. split;[exact memory_coupling_headers|].
    intros id binding args value event Hin;contradiction.
Qed.
Example memory_coupling_full_source_actual : run_runtime_for 4 Index64 [FloatingType Binary32]
  (coupling_source 15360 13312) 0 3 1 [coupling_original_zero] memory_coupling_source=
  Returned ([FloatingBinding (FloatBits Binary32 1061158912)],memory_coupling_source).
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_full_candidate_actual : run_runtime_for 5 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 15360 13312)
  0 3 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] memory_coupling_target=
  Returned ([FloatingBinding (FloatBits Binary16 14848);guarded_dot_flag_binding true],memory_coupling_target).
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_full_shared_samples : exists samples,
  half_dot_fold_trace Index64 coupling_tail coupling_original_zero samples
    (FloatingBinding (FloatBits Binary32 1061158912)) /\
  guarded_half_dot_fold_trace Index64 guarded_dot_half_zero true samples
    (FloatingBinding (FloatBits Binary16 14848)) true /\
  map fst samples=half_dot_iteration_indices 0 3.
Proof.
  destruct (paired_runtime_half_dot_memory_loops 4 5 Index64 coupling_tail
    (coupling_source 15360 13312) (coupling_candidate 15360 13312) 0 3 1 coupling_original_zero 0 true
    memory_coupling_source memory_coupling_target _ memory_coupling_source _ memory_coupling_target
    (memory_coupling_full_body_pair _ _) memory_coupling_full_source_actual memory_coupling_full_candidate_actual) as
    (samples&source_result&half_result&flag&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Indices).
  inversion SourceValues;subst source_result.
  assert (half_result=FloatingBinding (FloatBits Binary16 14848)) by congruence;subst half_result.
  assert (flag=true).
  { unfold guarded_dot_flag_binding,guarded_dot_flag_value in CandidateValues.
    destruct flag;[reflexivity|discriminate CandidateValues]. }
  subst flag.
  exists samples;repeat split;try assumption;exact (Indices eq_refl).
Qed.

Example memory_coupling_exact_observer_samples : exists samples,
  collect_ordered_half_dot_source 4 Index64
    (observe_half_dot_source_loop_body coupling_form 20 Index64 coupling_config coupling_context
      (coupling_original_parent 15360 13312) 9 0) 0 3 coupling_original_zero memory_coupling_source=
      Returned (samples,(FloatingBinding (FloatBits Binary32 1061158912),memory_coupling_source)) /\
  guarded_half_dot_fold_trace Index64 guarded_dot_half_zero true samples
    (FloatingBinding (FloatBits Binary16 14848)) true /\
  map fst samples=half_dot_iteration_indices 0 3.
Proof.
  destruct (paired_runtime_observed_half_dot_memory_loops 4 5 Index64 coupling_tail
    (coupling_source 15360 13312) (coupling_candidate 15360 13312)
    (observe_half_dot_source_loop_body coupling_form 20 Index64 coupling_config coupling_context
      (coupling_original_parent 15360 13312) 9 0) 0 3 coupling_original_zero 0 true
    memory_coupling_source memory_coupling_target _ memory_coupling_source _ memory_coupling_target
    (memory_coupling_observed_body_pair _ _) memory_coupling_full_source_actual memory_coupling_full_candidate_actual) as
    (samples&source_result&half_result&flag&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Indices&Collected).
  inversion SourceValues;subst source_result.
  assert (half_result=FloatingBinding (FloatBits Binary16 14848)) by congruence;subst half_result.
  assert (flag=true).
  { unfold guarded_dot_flag_binding,guarded_dot_flag_value in CandidateValues.
    destruct flag;[reflexivity|discriminate CandidateValues]. }
  subst flag.
  exists samples;repeat split;assumption.
Qed.

Lemma memory_coupling_recompute_body_pair : forall left right,
  paired_original_memory_body (coupling_source left right) (coupling_repeated left right)
    memory_coupling_source memory_coupling_target.
Proof.
  intros left right;apply canonical_original_memory_recompute_body_pair with
    (form:=coupling_form) (body:=half_dot_form_region coupling_form) (carry_id:=0%nat).
  - exact coupling_described.
  - exact coupling_checked.
  - intros index seed original repeated SourceBind RepeatedBind.
    split.
    + intros id Hin;change (1%nat=id \/2%nat=id \/False) in Hin.
      destruct Hin as [Same|[Same|[]]];subst id.
      * rewrite (bind_runtime_values_outside_ids _ _ _ _ SourceBind 1%nat ltac:(cbn;intuition congruence)),
          (bind_runtime_values_outside_ids _ _ _ _ RepeatedBind 1%nat ltac:(cbn;intuition congruence));reflexivity.
      * rewrite (bind_runtime_values_outside_ids _ _ _ _ SourceBind 2%nat ltac:(cbn;intuition congruence)),
          (bind_runtime_values_outside_ids _ _ _ _ RepeatedBind 2%nat ltac:(cbn;intuition congruence));reflexivity.
    + split;[intros id [];contradiction|]. split;[exact memory_coupling_headers|].
      intros id binding args value event Hin;contradiction.
Qed.
Example memory_coupling_nan_original_actual : run_runtime_for 1 Index64 [FloatingType Binary32]
  (coupling_source 32256 15360) 0 1 1 [coupling_original_zero] memory_coupling_source=
  Returned ([FloatingBinding (FloatBits Binary32 2143289344)],memory_coupling_source).
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_nan_lazy_actual : eval_runtime_if Index64 [FloatingType Binary16]
  (guarded_dot_flag_value false) (fun _=>Exhausted)
  (fun state=>half_dot_complete_original_output Index64
    (run_runtime_for 1 Index64 [FloatingType Binary32] (coupling_repeated 32256 15360)
      0 1 1 [coupling_original_zero] state)) memory_coupling_target=
  Returned ([FloatingBinding (FloatBits Binary16 32256)],memory_coupling_target).
Proof. vm_compute;reflexivity. Qed.
Example memory_coupling_nan_lazy_exact : forall values final,
  eval_runtime_if Index64 [FloatingType Binary16] (guarded_dot_flag_value false) (fun _=>Exhausted)
  (fun state=>half_dot_complete_original_output Index64
    (run_runtime_for 1 Index64 [FloatingType Binary32] (coupling_repeated 32256 15360)
      0 1 1 [coupling_original_zero] state)) memory_coupling_target=Returned (values,final) ->
  values=[FloatingBinding (FloatBits Binary16 32256)] /\final=memory_coupling_target.
Proof.
  intros values final Branch.
  destruct (actual_lazy_original_memory_recomputation_exact 1 1 Index64
    (coupling_source 32256 15360) (coupling_repeated 32256 15360) 0 1 1 coupling_original_zero
    memory_coupling_source memory_coupling_target (FloatingBinding (FloatBits Binary32 2143289344))
    memory_coupling_source (FloatingBinding (FloatBits Binary16 32256)) (fun _=>Exhausted)
    values final (memory_coupling_recompute_body_pair _ _) memory_coupling_nan_original_actual
    ltac:(vm_compute;reflexivity) Branch) as [Values [Memory _]].
  split;assumption.
Qed.
