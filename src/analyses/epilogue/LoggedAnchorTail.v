(** * Machine-and-source logged anchor abstraction (M3, rank 1).
    Captures a tile anchor whose maximal machine runs finish and log every
    active output index once with a word related to the anchor's source word
    ([eq] for exact anchors, or a budget relation for approximate anchors).
    Composing any pointwise [tail_word] via [ge_publish_log] preserves
    completion, uniqueness, bounds, and output correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm ByteMemory ByteEncoding MemoryEquivalence.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueWord GemmLoggedTail.
From Kcert.Analyses.warpfold Require Import WarpFoldKernelBytes.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.

Record logged_anchor_spec (State Action : Type) := {
  las_outputs  : nat;
  las_source   : nat -> Z;
  las_related  : nat -> Z -> Z -> Prop;
  las_run      : list Action -> State -> Prop;
  las_step     : Action -> State -> State -> Prop;
  las_finished : State -> Prop;
  las_log      : State -> list (nat * Z);
  las_exists   : exists actions state, las_run actions state /\ las_finished state;
  las_maximal  : forall actions state,
    las_run actions state ->
    (forall a next, ~ las_step a state next) ->
    las_finished state /\
    NoDup (map fst (las_log state)) /\
    (forall i w, In (i, w) (las_log state) -> (i < las_outputs)%nat) /\
    logged_anchor_outputs las_outputs las_source las_related (las_log state);
}.

Lemma ge_publish_log_keys : forall (tail_word : nat -> Z -> Z) (log : list (nat * Z)),
  map fst (ge_publish_log tail_word log) = map fst log.
Proof.
  intros tail_word log; unfold ge_publish_log; rewrite map_map.
  apply map_ext; intros [i w]; reflexivity.
Qed.

Lemma ge_publish_log_in : forall (tail_word : nat -> Z -> Z) (log : list (nat * Z)) i w,
  In (i, w) (ge_publish_log tail_word log) ->
  exists w0, In (i, w0) log /\ w = tail_word i w0.
Proof.
  intros tail_word log i w Hin; unfold ge_publish_log in Hin.
  apply in_map_iff in Hin as [[i0 w0] [Heq Hmem]].
  injection Heq as -> <-; exists w0; split; [exact Hmem|reflexivity].
Qed.

Theorem logged_anchor_publish_refinement :
  forall State Action (anchor : logged_anchor_spec State Action) (tail_word : nat -> Z -> Z),
    (exists actions state, las_run _ _ anchor actions state /\ las_finished _ _ anchor state) /\
    (forall actions state,
      las_run _ _ anchor actions state ->
      (forall a next, ~ las_step _ _ anchor a state next) ->
      las_finished _ _ anchor state /\
      let published := ge_publish_log tail_word (las_log _ _ anchor state) in
      NoDup (map fst published) /\
      (forall i w, In (i, w) published -> (i < las_outputs _ _ anchor)%nat) /\
      forall i, (i < las_outputs _ _ anchor)%nat ->
        exists w, gt_log_word (las_log _ _ anchor state) i = Some w /\
          las_related _ _ anchor i (las_source _ _ anchor i) w /\
          gt_log_word published i = Some (tail_word i w)).
Proof.
  intros State Action anchor tail_word; split; [exact (las_exists _ _ anchor)|].
  intros actions state Hrun Hmax.
  destruct (las_maximal _ _ anchor actions state Hrun Hmax) as [Hfin [Hnd [Hbnd Hout]]].
  repeat split; try assumption.
  - rewrite ge_publish_log_keys; exact Hnd.
  - intros i w Hin; destruct (ge_publish_log_in _ _ _ _ Hin) as [w0 [Hmem _]].
    eapply Hbnd; exact Hmem.
  - intros i Hi; destruct (Hout i Hi) as [w [Hget Hrel]].
    exists w; repeat split; try assumption.
    rewrite ge_publish_lookup, Hget; reflexivity.
Qed.

Corollary logged_anchor_exact_publish :
  forall State Action (anchor : logged_anchor_spec State Action) (tail_word : nat -> Z -> Z),
    (forall i a b, las_related _ _ anchor i a b -> a = b) ->
    (exists actions state, las_run _ _ anchor actions state /\ las_finished _ _ anchor state) /\
    (forall actions state,
      las_run _ _ anchor actions state ->
      (forall a next, ~ las_step _ _ anchor a state next) ->
      las_finished _ _ anchor state /\
      let published := ge_publish_log tail_word (las_log _ _ anchor state) in
      NoDup (map fst published) /\
      (forall i w, In (i, w) published -> (i < las_outputs _ _ anchor)%nat) /\
      forall i, (i < las_outputs _ _ anchor)%nat ->
        gt_log_word published i = Some (tail_word i (las_source _ _ anchor i))).
Proof.
  intros State Action anchor tail_word Hexact.
  destruct (logged_anchor_publish_refinement State Action anchor tail_word) as [Hex Hmax].
  split; [exact Hex|intros actions state Hrun Hstop].
  destruct (Hmax actions state Hrun Hstop) as [Hfin [Hnd [Hbnd Hout]]].
  repeat split; try assumption.
  intros i Hi; destruct (Hout i Hi) as [w [_ [Hrel Hpub]]].
  rewrite (Hexact _ _ _ Hrel); exact Hpub.
Qed.
