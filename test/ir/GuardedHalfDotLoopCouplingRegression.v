From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeTypes
  RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext AddressBinding.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport halfdot.GuardedHalfDotSyntax.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold GuardedHalfDotOutputCorrectness.
From Kcert.Analyses Require Import halfdot.GuardedHalfDotLoopCoupling.
Import ListNotations.
Open Scope Z_scope.

Definition coupling_tail := {|half_dot_left:=1;half_dot_right:=2;
  half_dot_left_extended:=3;half_dot_right_extended:=4;half_dot_product:=5;
  half_dot_carry:=0;half_dot_next:=6;half_dot_multiply_operands:=[4%nat;3%nat];
  half_dot_add_operands:=[0%nat;5%nat]|}.
Definition coupling_form := {|half_dot_prefix:=[];half_dot_suffix:=coupling_tail|}.
Definition coupling_ids := {|guarded_dot_valid_carry:=7;
  guarded_dot_negative_constant:=101;guarded_dot_positive_constant:=102;
  guarded_dot_lower_ok:=103;guarded_dot_upper_ok:=104;
  guarded_dot_pair_ok:=105;guarded_dot_next_ok:=106|}.
Definition coupling_original_parent left right : runtime_environment := fun id=>
  if Nat.eqb id 1 then Some (FloatingBinding (FloatBits Binary16 left))
  else if Nat.eqb id 2 then Some (FloatingBinding (FloatBits Binary16 right)) else None.
Definition coupling_candidate_parent left right : runtime_environment := fun id=>
  if Nat.eqb id 101 then Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))
  else if Nat.eqb id 102 then Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))
  else coupling_original_parent left right id.
Definition coupling_repeated_parent left right : runtime_environment := fun id=>
  if Nat.eqb id 150 then Some (FloatingBinding (FloatBits Binary16 64512))
  else coupling_candidate_parent left right id.
Definition coupling_memory : byte_memory := fun _=>None.
Definition coupling_config : byte_memory_config :=
  {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
    config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition coupling_context := LogicalContext
  {|context_thread:=0;context_block:=0|}.
Definition coupling_source left right := half_dot_source_loop_body 20 Index64
  coupling_config coupling_context (coupling_original_parent left right) 9 0
  (half_dot_form_region coupling_form).
Definition coupling_candidate left right := guarded_half_dot_loop_body 20 Index64
  coupling_config coupling_context (coupling_candidate_parent left right) 9 coupling_form coupling_ids.
Definition coupling_repeated left right := half_dot_source_loop_body 20 Index64
  coupling_config coupling_context (coupling_repeated_parent left right) 9 0
  (half_dot_form_region coupling_form).
Definition coupling_original_zero := FloatingBinding (FloatBits Binary32 0).

Example coupling_described : describe_half_dot_body 0 (half_dot_form_region coupling_form)=Some coupling_form.
Proof. vm_compute;reflexivity. Qed.
Example coupling_checked : readonly_prefix_checkb (half_dot_prefix coupling_form)=true.
Proof. reflexivity. Qed.

Lemma coupling_local_facts : forall left right index source_seed half_seed valid original candidate memory,
  bind_runtime_values (coupling_original_parent left right) [9%nat;0%nat]
    [ScalarBinding (make_bits Index64 Index index);source_seed]=Returned original ->
  bind_runtime_values (coupling_candidate_parent left right) [9%nat;0%nat;7%nat]
    [ScalarBinding (make_bits Index64 Index index);
      FloatingBinding (FloatBits Binary16 half_seed);guarded_dot_flag_binding valid]=Returned candidate ->
  canonical_half_dot_local_facts 20 Index64 coupling_config coupling_context
    coupling_form coupling_ids original candidate memory.
Proof.
  intros left right index source_seed half_seed valid original candidate memory SourceBind CandidateBind.
  assert (SourceLeft:original 1%nat=Some (FloatingBinding (FloatBits Binary16 left))).
  { rewrite (bind_runtime_values_outside_ids _ _ _ _ SourceBind 1%nat ltac:(cbn;intuition congruence));reflexivity. }
  assert (SourceRight:original 2%nat=Some (FloatingBinding (FloatBits Binary16 right))).
  { rewrite (bind_runtime_values_outside_ids _ _ _ _ SourceBind 2%nat ltac:(cbn;intuition congruence));reflexivity. }
  assert (CandidateLeft:candidate 1%nat=Some (FloatingBinding (FloatBits Binary16 left))).
  { rewrite (bind_runtime_values_outside_ids _ _ _ _ CandidateBind 1%nat ltac:(cbn;intuition congruence));reflexivity. }
  assert (CandidateRight:candidate 2%nat=Some (FloatingBinding (FloatBits Binary16 right))).
  { rewrite (bind_runtime_values_outside_ids _ _ _ _ CandidateBind 2%nat ltac:(cbn;intuition congruence));reflexivity. }
  unfold canonical_half_dot_local_facts.
  split.
  - intros id Hin;change (1%nat=id \/2%nat=id \/False) in Hin.
    destruct Hin as [Same|[Same|[]]];subst id;
      [rewrite SourceLeft,CandidateLeft|rewrite SourceRight,CandidateRight];reflexivity.
  - split;[intros id [];contradiction|]. split.
    + intros remaining local Prefix;cbn [coupling_form half_dot_prefix eval_instruction_prefix] in Prefix.
      inversion Prefix;subst;exists left,right;split;assumption.
    + split.
      * change (candidate 101%nat=Some (FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits))).
        rewrite (bind_runtime_values_outside_ids _ _ _ _ CandidateBind 101%nat ltac:(cbn;intuition congruence));reflexivity.
      * change (candidate 102%nat=Some (FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits))).
        rewrite (bind_runtime_values_outside_ids _ _ _ _ CandidateBind 102%nat ltac:(cbn;intuition congruence));reflexivity.
Qed.

Lemma coupling_all_raw_pairs : forall left right,
  paired_half_dot_body Index64 coupling_tail (coupling_source left right)
    (coupling_candidate left right) coupling_memory.
Proof.
  intros left right;apply canonical_half_dot_body_pair with (body:=half_dot_form_region coupling_form) (carry_id:=0%nat).
  - exact coupling_described.
  - exact coupling_checked.
  - intros;eapply coupling_local_facts;eassumption.
Qed.

Example coupling_normal_source_actual : run_runtime_for 4 Index64 [FloatingType Binary32]
  (coupling_source 15360 13312) 0 3 1 [coupling_original_zero] coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary32 1061158912)],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_normal_candidate_actual : run_runtime_for 5 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 15360 13312)
  0 3 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary16 14848);guarded_dot_flag_binding true],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_normal_shared_samples : exists samples,
  half_dot_fold_trace Index64 coupling_tail coupling_original_zero samples
    (FloatingBinding (FloatBits Binary32 1061158912)) /\
  guarded_half_dot_fold_trace Index64 guarded_dot_half_zero true samples
    (FloatingBinding (FloatBits Binary16 14848)) true /\
  map fst samples=half_dot_iteration_indices 0 3.
Proof.
  destruct (paired_runtime_half_dot_loops 4 5 Index64 coupling_tail
    (coupling_source 15360 13312) (coupling_candidate 15360 13312) 0 3 1
    coupling_original_zero 0 true coupling_memory _ coupling_memory _ coupling_memory
    (coupling_all_raw_pairs _ _) coupling_normal_source_actual coupling_normal_candidate_actual)
    as (samples&source_result&half_result&flag&SourceValues&SourceMemory&CandidateValues&CandidateMemory&SourceTrace&CandidateTrace&Indices).
  inversion SourceValues;subst source_result.
  assert (half_result=FloatingBinding (FloatBits Binary16 14848)) by congruence;subst half_result.
  assert (flag=true) by (destruct flag;[reflexivity|discriminate]);subst flag.
  exists samples;repeat split;try assumption;exact (Indices eq_refl).
Qed.

Example coupling_nan_source_actual : run_runtime_for 1 Index64 [FloatingType Binary32]
  (coupling_source 32256 15360) 0 1 1 [coupling_original_zero] coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary32 2143289344)],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_nan_candidate_actual : run_runtime_for 1 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 32256 15360)
  0 1 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary16 32256);guarded_dot_flag_binding false],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_infinity_candidate_actual : run_runtime_for 1 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 31744 15360)
  0 1 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary16 31744);guarded_dot_flag_binding false],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_failed_flag_still_finishes : run_runtime_for 3 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 32256 15360)
  0 3 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary16 32256);guarded_dot_flag_binding false],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_zero_trip_actual : run_runtime_for 0 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 32256 31744)
  0 0 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=
  Returned ([guarded_dot_half_zero;guarded_dot_flag_binding true],coupling_memory).
Proof. reflexivity. Qed.
Example coupling_reversed_trip_actual : run_runtime_for 0 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 32256 31744)
  3 0 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=
  Returned ([guarded_dot_half_zero;guarded_dot_flag_binding true],coupling_memory).
Proof. reflexivity. Qed.
Example coupling_insufficient_fuel : run_runtime_for 0 Index64
  [FloatingType Binary16;ScalarType (Integer W1)] (coupling_candidate 15360 15360)
  0 1 1 [guarded_dot_half_zero;guarded_dot_flag_binding true] coupling_memory=Exhausted.
Proof. reflexivity. Qed.

Lemma coupling_recompute_all_raw : forall left right,
  paired_original_body (coupling_source left right) (coupling_repeated left right) coupling_memory.
Proof.
  intros left right;apply canonical_original_recompute_body_pair with
    (form:=coupling_form) (body:=half_dot_form_region coupling_form) (carry_id:=0%nat).
  - exact coupling_described.
  - exact coupling_checked.
  - intros index seed original repeated SourceBind RepeatedBind;split.
    + intros id Hin;change (1%nat=id \/2%nat=id \/False) in Hin.
      destruct Hin as [Same|[Same|[]]];subst id.
      * rewrite (bind_runtime_values_outside_ids _ _ _ _ SourceBind 1%nat ltac:(cbn;intuition congruence)),
          (bind_runtime_values_outside_ids _ _ _ _ RepeatedBind 1%nat ltac:(cbn;intuition congruence));reflexivity.
      * rewrite (bind_runtime_values_outside_ids _ _ _ _ SourceBind 2%nat ltac:(cbn;intuition congruence)),
          (bind_runtime_values_outside_ids _ _ _ _ RepeatedBind 2%nat ltac:(cbn;intuition congruence));reflexivity.
    + intros id [];contradiction.
Qed.

Example coupling_nan_lazy_fallback_actual : eval_runtime_if Index64 [FloatingType Binary16]
  (guarded_dot_flag_value false) (fun _=>Exhausted)
  (fun state=>half_dot_complete_original_output Index64
    (run_runtime_for 1 Index64 [FloatingType Binary32] (coupling_repeated 32256 15360)
      0 1 1 [coupling_original_zero] state)) coupling_memory=
  Returned ([FloatingBinding (FloatBits Binary16 32256)],coupling_memory).
Proof. vm_compute;reflexivity. Qed.
Example coupling_nan_lazy_fallback_exact : forall values final,
  eval_runtime_if Index64 [FloatingType Binary16] (guarded_dot_flag_value false)
    (fun _=>Exhausted)
    (fun state=>half_dot_complete_original_output Index64
      (run_runtime_for 1 Index64 [FloatingType Binary32] (coupling_repeated 32256 15360)
        0 1 1 [coupling_original_zero] state)) coupling_memory=Returned (values,final) ->
  values=[FloatingBinding (FloatBits Binary16 32256)] /\final=coupling_memory.
Proof.
  intros values final Branch.
  destruct (actual_lazy_original_recomputation_exact 1 1 Index64
    (coupling_source 32256 15360) (coupling_repeated 32256 15360) 0 1 1
    coupling_original_zero coupling_memory (FloatingBinding (FloatBits Binary32 2143289344))
    coupling_memory (FloatingBinding (FloatBits Binary16 32256)) (fun _=>Exhausted)
    values final (coupling_recompute_all_raw _ _) coupling_nan_source_actual
    ltac:(vm_compute;reflexivity) Branch) as [Values [Memory _]].
  split;assumption.
Qed.
