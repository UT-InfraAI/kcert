(** The serial gather reads disjoint phase views and selects one by parity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding ExecutionOutcome FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration Tf32SourceSteps.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution CompactChannelMemory.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactTailSerial.
Import ListNotations.
Local Open Scope Z_scope.

Definition l49_phase_ordinal (deep high wide:bool) : nat :=
  ((if deep then 4 else 0)+(if high then 2 else 0)+(if wide then 1 else 0))%nat.

Lemma l49_choose_phase_word : forall deep high wide words,
  length words=8%nat ->
  vcr_pair_words deep (vcr_pair_words high (vcr_pair_words wide words))=
  [nth (l49_phase_ordinal deep high wide) words 0].
Proof.
  intros deep high wide [|a [|b [|c [|d [|e [|f [|g [|h words]]]]]]]] Size;try discriminate.
  destruct words;[|discriminate]. now destruct deep,high,wide.
Qed.

Section GatherExecution.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable program:list structured_instruction.
Variable initial final:runtime_environment.
Variable memory:byte_memory.
Variable output:nat.
Variable output_view:memref_descriptor.
Hypothesis execution:exists fuel remaining state,
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)).
Hypothesis allowed:forallb (vcr_pixel_memoryb output) program=true.
Hypothesis target:initial output=Some (FloatingMemrefBinding Binary32 output_view).

Let full_execution : exists fuel ctx env cells remaining state,
  eval_instruction_prefix fuel Index64 cfg ctx program env cells=Returned (remaining,(final,state)) :=
  ltac:(destruct execution as (fuel & remaining & state & Run);now exists fuel,context,initial,memory,remaining,state).

Definition l49_gather_view identity descriptor :=
  final identity=Some (FloatingMemrefBinding Binary32 descriptor) /\
  view_allocation descriptor<>view_allocation output_view.

Lemma l49_run_gather_load : forall view descriptor address index code result rest,
  (exists prefix,program=prefix++code) ->
  vcr_load view address code=Some (result,rest) ->
  l49_gather_view view descriptor -> l49_index_value final address index ->
  (exists used,code=used++rest) /\ vcr_read_word final result (tc_load_word cfg context memory descriptor index).
Proof.
  intros view descriptor address index code result rest [prefix Before] Checked [View Separate] Index.
  pose proof execution as Running.
  destruct Running as (fuel & remaining & state & Run).
  rewrite Before in Run,allowed.
  exact (vcr_checked_readonly_word output output_view view descriptor address index code result rest prefix
    cfg context fuel initial memory remaining final state allowed target Separate Checked Run View Index).
Qed.

Theorem l49_decoded_channel_logit : forall root phases inputs bias bias_view packed d h w
    (deep high wide:bool) packed_index channel code result rest,
  l49_root_index_values root final ->
  Forall2 l49_gather_view phases inputs -> length inputs=8%nat -> l49_gather_view bias bias_view ->
  l49_index_value final packed packed_index -> 0<=packed_index<16777216 -> (channel<64)%nat ->
  final d=Some (ScalarBinding (make_bits Index64 (Integer W1) (if deep then 1 else 0))) ->
  final h=Some (ScalarBinding (make_bits Index64 (Integer W1) (if high then 1 else 0))) ->
  final w=Some (ScalarBinding (make_bits Index64 (Integer W1) (if wide then 1 else 0))) ->
  (exists prefix,program=prefix++code) ->
  vcr_channel_logit root phases bias packed w h d channel code=Some (result,rest) ->
  let words:=map (fun descriptor=>tc_load_word cfg context memory descriptor (packed_index+Z.of_nat channel)) inputs in
  (exists used,code=used++rest) /\
  vcr_read_word final result (policy_binary ComputeAdd (nth (l49_phase_ordinal deep high wide) words 0)
    (tc_load_word cfg context memory bias_view (Z.of_nat channel))).
Proof.
  intros root phases inputs bias bias_view packed d h w deep high wide packed_index channel code result rest
    Constants Views Count Bias Packed Bound Channel Deep High Wide Prefix Checked words.
  unfold vcr_channel_logit,vcr_bind in Checked.
  destruct (vcr_k root (Z.of_nat channel) code) as [[c at_index]|] eqn:C;[|discriminate].
  apply vcr_k_checked in C as [-> C].
  destruct (vcr_index Add packed c code) as [[index load]|] eqn:AddressCheck;[|discriminate].
  destruct Prefix as [prefix Whole].
  pose proof execution as Running.
  destruct Running as (fuel & remaining & state & Run).
  rewrite Whole in Run.
  assert (Range:0<=tc_binary_value Add packed_index (Z.of_nat channel)<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808. cbn [tc_binary_value]. lia. }
  destruct (vcr_checked_index_value Add packed c code index load prefix cfg context fuel initial memory remaining
    final state packed_index (Z.of_nat channel) AddressCheck Run Packed (Constants _ _ C) ltac:(now left) Range)
    as [IUsed IValue].
  assert (FirstPrefix:exists pre, program=pre++load).
  { exact (vcr_program_suffix program code load (ex_intro _ prefix Whole) IUsed). }
  destruct (vcr_traverse (fun phase=>vcr_load phase index) phases load) as [[choices select_w]|] eqn:Loads;[|discriminate].
  set (interpret:=fun phase word=>exists descriptor,l49_gather_view phase descriptor /\
    word=tc_load_word cfg context memory descriptor (packed_index+Z.of_nat channel)).
  assert (Operands:Forall2 interpret phases words).
  { unfold words,interpret. clear -Views. induction Views as [|phase descriptor phases inputs View Views IH];
      cbn;[constructor|]. constructor;[now exists descriptor|exact IH]. }
  destruct (vcr_traverse_preserves_relation nat nat Z (fun phase=>vcr_load phase index)
    interpret (vcr_read_word final) program phases words load choices select_w
    ltac:(intros phase code' value tail word Before Load (descriptor & View & ->);
      exact (l49_run_gather_load phase descriptor index (packed_index+Z.of_nat channel) code' value tail
        Before Load View IValue)) FirstPrefix Operands Loads) as [LUsed Read].
  assert (SecondPrefix:=vcr_program_suffix program load select_w FirstPrefix LUsed).
  destruct (vcr_choose_pairs w choices select_w) as [[width select_h]|] eqn:W;[|discriminate].
  destruct (vcr_exact_pair_choices cfg program final full_execution choices words w wide select_w width select_h
    SecondPrefix Wide Read W) as [WUsed WValues].
  assert (ThirdPrefix:=vcr_program_suffix program select_w select_h SecondPrefix WUsed).
  destruct (vcr_choose_pairs h width select_h) as [[height select_d]|] eqn:H;[|discriminate].
  destruct (vcr_exact_pair_choices cfg program final full_execution width _ h high select_h height select_d
    ThirdPrefix High WValues H) as [HUsed HValues].
  assert (FourthPrefix:=vcr_program_suffix program select_h select_d ThirdPrefix HUsed).
  destruct (vcr_choose_pairs d height select_d) as [[depth more]|] eqn:D;[|discriminate].
  destruct (vcr_exact_pair_choices cfg program final full_execution height _ d deep select_d depth more
    FourthPrefix Deep HValues D) as [DUsed DValues].
  rewrite l49_choose_phase_word in DValues by (unfold words;now rewrite length_map).
  destruct depth as [|chosen [|unexpected other]];try discriminate.
  apply Forall2_cons_iff in DValues as [Selected _].
  assert (FifthPrefix:=vcr_program_suffix program select_d more FourthPrefix DUsed).
  destruct (vcr_load bias c more) as [[b add]|] eqn:B;[|discriminate].
  destruct (l49_run_gather_load bias bias_view c (Z.of_nat channel) more b add FifthPrefix B Bias (Constants _ _ C))
    as [BUsed BValue].
  assert (SixthPrefix:=vcr_program_suffix program more add FifthPrefix BUsed).
  destruct (vcr_exact_binary_trace cfg program final full_execution ComputeAdd chosen b add result rest _ _
    SixthPrefix Checked Selected BValue) as [AUsed AValue].
  split;[|exact AValue].
  destruct IUsed as [i ->],LUsed as [l ->],WUsed as [pw ->],HUsed as [ph ->],
    DUsed as [pd ->],BUsed as [bl ->],AUsed as [a ->].
  exists (i++l++pw++ph++pd++bl++a). now repeat rewrite <-app_assoc.
Qed.
End GatherExecution.
