(** Original KernelBench softmax, from six successful structured evaluations to
    the output word in caller memory and the exact real softmax. *)
From Stdlib Require Import Lists.List ZArith.ZArith Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceRules SourceWords
 SourceNormalize SourceCombine CombineExecution SourcePartial PartialExecution SourceRow.
Import ListNotations.
Open Scope Z_scope.

Definition stage_returns cfg ctx body env initial final :=
  exists fuel raw, eval_region_in_context fuel Index64 cfg ctx ReturnExit [] body env initial = Returned ([],raw) /\
    byte_memory_equiv raw final.
Definition softmax_source_run cfg ctx rows initial final :=
  exists m1 m2 m3 m4 m5,
    stage_returns cfg ctx partial_body (partial_input rows) initial m1 /\
    stage_returns cfg ctx (combine_body MaxColumns) (combine_input MaxColumns rows) m1 m2 /\
    stage_returns cfg ctx (combine_body MaxRow) (combine_input MaxRow rows) m2 m3 /\
    stage_returns cfg ctx (combine_body SumColumns) (combine_input SumColumns rows) m3 m4 /\
    stage_returns cfg ctx (combine_body InvertRow) (combine_input InvertRow rows) m4 m5 /\
    stage_returns cfg ctx normalize_body (normalize_args (rows*393216)) m5 final.

Lemma stage_returns_post : forall cfg ctx body env initial final post,
  region_post cfg ctx ReturnExit [] body env initial post ->
  (forall raw, byte_memory_equiv raw final -> post [] raw -> post [] final) ->
  stage_returns cfg ctx body env initial final -> post [] final.
Proof. intros * P Stable [fuel [raw [Run Eq]]]; apply (Stable raw Eq); eapply P; exact Run. Qed.

Lemma flat_word_equiv : forall cfg a b, byte_memory_equiv a b ->
  forall id j, flat_word cfg b id j = flat_word cfg a id j.
Proof.
  intros * Eq id j. specialize (Eq id); unfold flat_word.
  destruct (a id) as [a'|], (b id) as [b'|]; try contradiction; [|reflexivity].
  destruct Eq as [_ Cells]. rewrite (read_bytes_extensional 4 (allocation_cells b') (allocation_cells a') (4*j))
    by (intros; symmetry; apply Cells). reflexivity.
Qed.

Ltac stable_output :=
  intros raw Eq [_ P]; split; [reflexivity|intros id j; rewrite (flat_word_equiv _ _ _ Eq); apply P].

Theorem softmax_source_word : forall cfg ctx rows initial final r i,
  0<=rows<=4096 -> softmax_source_run cfg ctx rows initial final -> 0<=r<rows -> Z.of_nat i<393216 ->
  flat_word cfg final 7 (r*393216+Z.of_nat i) =
    softmax_output 16 16 24 64 (row_input cfg initial r) i.
Proof.
  intros cfg ctx rows initial final r i Rows [m1 [m2 [m3 [m4 [m5 [A [B [C [D [E F]]]]]]]]]] R I.
  apply (stage_returns_post _ _ _ _ _ _ _ (partial_execution cfg ctx initial rows Rows) ltac:(stable_output)) in A as [_ A].
  apply (stage_returns_post _ _ _ _ _ _ _ (combine_execution cfg ctx m1 rows Rows MaxColumns) ltac:(stable_output)) in B as [_ B].
  apply (stage_returns_post _ _ _ _ _ _ _ (combine_execution cfg ctx m2 rows Rows MaxRow) ltac:(stable_output)) in C as [_ C].
  apply (stage_returns_post _ _ _ _ _ _ _ (combine_execution cfg ctx m3 rows Rows SumColumns) ltac:(stable_output)) in D as [_ D].
  apply (stage_returns_post _ _ _ _ _ _ _ (combine_execution cfg ctx m4 rows Rows InvertRow) ltac:(stable_output)) in E as [_ E].
  apply (stage_returns_post _ _ _ _ _ _ _ (normalize_execution cfg ctx m5 (rows*393216) ltac:(lia)) ltac:(stable_output)) in F as [_ F].
  pose proof (partial_output_row cfg initial rows m1 r A R) as [PacketMax PacketSum].
  set (x:=row_input cfg initial r) in *.
  assert (Q:row_words cfg m2 3 64 r (softmax_q 16 16 24 64 x)).
  { eapply (combine_output_row MaxColumns); [exact B|exact R|apply rowmax_a_model;exact PacketMax]. }
  assert (Max:row_words cfg m3 4 1 r (fun _=>softmax_maximum 16 16 24 64 x)).
  { eapply (combine_output_row MaxRow); [exact C|exact R|apply rowmax_b_model;exact Q]. }
  assert (T:row_words cfg m4 5 64 r (softmax_t 16 16 24 64 x)).
  { eapply (combine_output_row SumColumns); [exact D|exact R|apply sum_a_model].
    - eapply row_words_frame; [exact C|discriminate|]. eapply row_words_frame; [exact B|discriminate|exact PacketMax].
    - eapply row_words_frame; [exact C|discriminate|]. eapply row_words_frame; [exact B|discriminate|exact PacketSum].
    - apply singleton_word; exact Max. }
  assert (Inv:row_words cfg m5 6 1 r (fun _=>softmax_inverse 16 16 24 64 x)).
  { eapply (combine_output_row InvertRow); [exact E|exact R|apply sum_b_model;exact T]. }
  rewrite (prefix_active _ _ _ _ _ _ _ F) by lia. unfold normalize_at.
  replace ((r*393216+Z.of_nat i)/393216) with r
    by (rewrite Z.add_comm,Z.div_add,Z.div_small by lia;lia).
  rewrite (singleton_word _ _ _ _ _ Inv).
  repeat first [rewrite (prefix_frame _ _ _ _ _ _ _ _ E) by discriminate |
                rewrite (prefix_frame _ _ _ _ _ _ _ _ D) by discriminate].
  rewrite (singleton_word _ _ _ _ _ Max).
  rewrite (prefix_frame _ _ _ _ _ _ _ _ C), (prefix_frame _ _ _ _ _ _ _ _ B) by discriminate.
  rewrite (partial_read _ _ _ _ _ A). reflexivity.
Qed.

Theorem softmax_source_accuracy : forall cfg ctx rows initial final r i,
  0<=rows<=4096 -> softmax_source_run cfg ctx rows initial final -> 0<=r<rows ->
  softmax_row_finite (softmax_width 16 16 24 64) (row_input cfg initial r) ->
  Z.of_nat i<393216 ->
  let actual := flat_word cfg final 7 (r*393216+Z.of_nat i) in
  let exact := softmax_exact (softmax_width 16 16 24 64) (row_input cfg initial r) i in
  policy_finite actual /\ (Rabs (fp32_word_real actual-exact) <= 395/10000000*exact+22/1000000000)%R.
Proof.
  intros * Rows Run R Finite I; cbv zeta.
  rewrite (softmax_source_word cfg ctx rows initial final r i Rows Run R I).
  apply softmax_online_bound; [exact Finite|apply Nat2Z.inj_lt; exact I].
Qed.

Theorem softmax_source_initialized : forall cfg ctx rows initial final, 0<=rows<=4096 ->
  softmax_source_run cfg ctx rows initial final -> initialized_prefix final 7 (rows*393216).
Proof.
  intros cfg ctx rows initial final Rows Stages.
  destruct Stages as (m1 & m2 & m3 & m4 & m5 & _ & _ & _ & _ & _ & fuel & raw & Run & Eq).
  destruct (normalize_execution_bytes cfg ctx m5 (rows*393216) ltac:(lia) fuel [] raw Run) as [_ [_ Init]].
  intros j J. destruct (Init j J) as [a [bs [A Read]]].
  specialize (Eq 7%nat); rewrite A in Eq. destruct (final 7%nat) as [b|] eqn:B; [|contradiction].
  destruct Eq as [_ Cells]; exists b,bs; split; [reflexivity|].
  rewrite (read_bytes_extensional 4 (allocation_cells b) (allocation_cells a) (4*j))
    by (intros;symmetry;apply Cells). exact Read.
Qed.
