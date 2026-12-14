(** * The serial source's actual run for every caller.
    For a caller of the checked contract, the source's single thread runs from
    its argument environment to its finish, and its final memory is the
    caller's memory with every row's scan written to the output. A masked
    scan's elements read the caller's mask words. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingMode FloatingCompute FloatingOps StructuredIR
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep ThreadCorrespondence
  SerialInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import base.ContractArguments.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedStructured StagedValues StagedNext SerialScan SerialOutcome StagedContract.
Import ListNotations.
Open Scope Z_scope.

Definition scan_signature (masked:bool) capacity : list (nat*runtime_type) :=
  [(0%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 capacity));
   (1%nat,FloatingMemrefType Binary32 (rank_one_constraints Store32 capacity));(2%nat,ScalarType Index)]++
  (if masked then [(3%nat,MemrefType (rank_one_constraints Store32 (capacity/4)))] else []).

Section Final.
Variable shape:staged_shape.
Local Notation C:=(shape_columns shape).
Variables (cfg:byte_memory_config) (limits:launch_limits).
Local Notation context:=(PhysicalContext limits serial_launch_context).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Variables (capacity limit:Z).
Hypothesis columns_range:0<C.
Hypothesis size_bound:limit*C+C<2^62.
Hypothesis square_bound:C*C<2^62.
Hypothesis capacity_range:limit*C<=capacity.
Hypothesis capacity_bound:4*capacity<2^63.
Hypothesis alignment:config_alignment cfg Store32=4.
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits shape).
Hypothesis masked_forward:shape_masked shape=true -> shape_reverse shape=false.
Variable schema:input_contract_schema.
Hypothesis schema_ok:scan_schema_ok (shape_masked shape) schema capacity limit=true.

(** The caller's mask view and allocation; an unmasked scan reads none, and names the input. *)
Definition caller_mask (rest:list runtime_binding) (input:memref_descriptor) :=
  match rest with [MemrefBinding mask]=>mask | _=>input end.

Theorem serial_final : forall values entries,
  input_contract_valid Index64 cfg (scan_parameters (shape_masked shape) capacity) schema values entries ->
  exists arguments final input output input_allocation output_allocation rows rest mask_allocation,
    attach_arguments (scan_signature (shape_masked shape) capacity) values=Returned arguments /\
    values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++rest /\
    0<=rows<=limit /\ listed_memory entries (view_allocation input)=Some input_allocation /\
    listed_memory entries (view_allocation output)=Some output_allocation /\ view_allocation input<>view_allocation output /\
    (shape_masked shape=true -> listed_memory entries (view_allocation (caller_mask rest input))=Some mask_allocation) /\
    thread_execution Index64 cfg context (initial_thread_control (serial_body shape) (argument_environment arguments))
      (listed_memory entries) ThreadFinished final /\
    final=apply_writes (listed_memory entries) (serial_events shape cfg context rows (word_bytes input_allocation) (word_bytes mask_allocation)
      input GlobalDomain (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation)
      (caller_mask rest input) GlobalDomain (allocation_base mask_allocation)).
Proof.
  intros values entries Valid.
  destruct (scan_caller_facts Index64 cfg schema values entries capacity limit (shape_masked shape) Valid schema_ok)
    as [input [output [input_allocation [output_allocation [rows [rest [Values [Rest [Input [Readable [Initialized [Output [Writable
      [Separate [Rows Disjoint]]]]]]]]]]]]]]].
  assert (Mask:exists mask_allocation,(shape_masked shape=true ->
      rest=[MemrefBinding (caller_mask rest input)] /\
      view_facts Index64 cfg (listed_memory entries) (caller_mask rest input) (capacity/4) mask_allocation /\
      allocation_readable mask_allocation=true /\ initialized_bytes mask_allocation 0 (4*(capacity/4)) /\
      view_allocation (caller_mask rest input)<>view_allocation output /\ capacity mod 4=0)).
  { destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
    - destruct (mask_caller_facts Index64 cfg schema values entries capacity limit (shape_masked shape) Valid schema_ok
        input output rows rest Values Masked) as [mask [mask_allocation [-> Facts]]].
      exists mask_allocation;intros _;split;[reflexivity|exact Facts].
    - exists input_allocation;intros Masked;contradiction. }
  destruct Mask as [mask_allocation Mask].
  set (mask:=caller_mask rest input) in *.
  subst values.
  set (base_arguments:=[{|argument_identity:=0;argument_type:=FloatingMemrefType Binary32 (rank_one_constraints Store32 capacity);
      argument_binding:=FloatingMemrefBinding Binary32 input|};
    {|argument_identity:=1;argument_type:=FloatingMemrefType Binary32 (rank_one_constraints Store32 capacity);
      argument_binding:=FloatingMemrefBinding Binary32 output|};
    {|argument_identity:=2;argument_type:=ScalarType Index;argument_binding:=ScalarBinding (Bits Index rows)|}]).
  set (arguments:=base_arguments++if shape_masked shape then
    [{|argument_identity:=3;argument_type:=MemrefType (rank_one_constraints Store32 (capacity/4));argument_binding:=MemrefBinding mask|}]
    else []).
  assert (Attached:attach_arguments (scan_signature (shape_masked shape) capacity)
      ([FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++rest)=Returned arguments).
  { unfold arguments,scan_signature;destruct (shape_masked shape) eqn:Masked.
    - destruct (Mask eq_refl) as [Rest_mask _];rewrite Rest_mask;reflexivity.
    - rewrite (Rest eq_refl);reflexivity. }
  assert (Seed:seed shape rows input output mask (argument_environment arguments)).
  { split;[reflexivity|reflexivity| |reflexivity|].
    - intros Masked;unfold argument_environment,arguments;rewrite Masked;reflexivity.
    - intros id Range;unfold argument_environment,arguments;unfold sr_param in Range.
      destruct (shape_masked shape);cbn [lookup_argument argument_identity base_arguments app].
      + destruct (Nat.eqb_spec id 0);[lia|];destruct (Nat.eqb_spec id 1);[lia|];destruct (Nat.eqb_spec id 2);[lia|].
        destruct (Nat.eqb_spec id 3);[lia|];reflexivity.
      + destruct (Nat.eqb_spec id 0);[lia|];destruct (Nat.eqb_spec id 1);[lia|];destruct (Nat.eqb_spec id 2);[lia|];reflexivity. }
  assert (Memory:serial_memory shape cfg context rows (word_bytes input_allocation) (word_bytes mask_allocation) input GlobalDomain
    (allocation_base input_allocation) output GlobalDomain (allocation_base output_allocation) mask GlobalDomain
    (allocation_base mask_allocation) capacity (capacity/4) (listed_memory entries)).
  { split;[apply view_facts_ready;[exact Input|exact Readable|exact alignment|change (scalar_half Index64 Index) with (2^63);lia]|].
    split;[apply view_facts_ready;[exact Output|exact Writable|exact alignment|change (scalar_half Index64 Index) with (2^63);lia]|].
    split.
    - intros g Range;destruct Input as [Found _];apply (initialized_words _ _ _ capacity g Found Initialized).
      assert (rows*C<=limit*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    - intros Masked;destruct (Mask Masked) as [_ [Mask_facts [Mask_readable [Mask_initialized [_ Divides]]]]].
      split;[apply view_facts_ready;[exact Mask_facts|exact Mask_readable|exact alignment|change (scalar_half Index64 Index) with (2^63)]|].
      { pose proof (Z.mul_div_le capacity 4 ltac:(lia));lia. }
      intros q Range;destruct Mask_facts as [Found _];apply (initialized_words _ _ _ (capacity/4) q Found Mask_initialized);lia. }
  assert (Size:rows*C+C<2^62) by (assert (rows*C<=limit*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
  assert (Capacity:rows*C<=capacity) by (assert (rows*C<=limit*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
  destruct (serial_run shape cfg context checked rows ltac:(lia) columns_range Size square_bound mode code operation initial_ok
    masked_forward (word_bytes input_allocation) (word_bytes mask_allocation) input GlobalDomain (allocation_base input_allocation)
    output GlobalDomain (allocation_base output_allocation) mask GlobalDomain (allocation_base mask_allocation) capacity Capacity Separate
    (fun Masked=>proj1 (proj2 (proj2 (proj2 (proj2 (Mask Masked)))))) (capacity/4)
    (fun Masked=>ltac:(pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (Mask Masked)))))) as Divides;
      pose proof (Z.div_mod capacity 4 ltac:(lia));lia))
    (argument_environment arguments) (listed_memory entries) Seed Memory)
    as [steps [final [Run Events]]].
  exists arguments,final,input,output,input_allocation,output_allocation,rows,rest,mask_allocation.
  split;[exact Attached|split;[reflexivity|split;[lia|split;[exact (proj1 Input)|split;[exact (proj1 Output)|split;[exact Separate|split]]]]]].
  - intros Masked;destruct (Mask Masked) as [_ [[Found _] _]];exact Found.
  - split;[exact (phase_run_execution _ _ _ _ _ _ _ _ Run)|].
    rewrite (phase_run_memory _ _ _ _ _ _ _ _ Run),Events;reflexivity.
Qed.
End Final.
