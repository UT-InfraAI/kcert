(** Byte-level connection to the intermediate workspace of [wc_stage_relation]
    and [wce_stage_relation]. A store hook can use the registers directly;
    these lemmas identify its operands with what the separate stage would
    read from that same execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Tf32MmaContraction.
From Kcert.Analyses.numerics Require Import WgmmaFoldTrace WgmmaFoldOrders WgmmaConvNumerics.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
Import ListNotations.

Lemma wfold_latest_member : forall log i v, tc_log_word log i=Some v -> In (i,v) log.
Proof.
  induction log as [|[j w] older IH]; intros i v Found; [discriminate|].
  cbn [tc_log_word] in Found. destruct (Nat.eqb_spec j i).
  - injection Found as <-. left. congruence.
  - right. apply IH, Found.
Qed.

Theorem wfold_workspace_bytes : forall cfg pre log cells i v,
  tc_log_word log i=Some v ->
  read_bytes (wp_log_cells cfg (wce_log pre log) cells) (4*Z.of_nat i) 4 =
  Returned (encode_integer (config_byte_order cfg) Store32 (pre i v)).
Proof.
  intros cfg pre log. induction log as [|[j w] older IH]; intros cells i v Found; [discriminate|].
  cbn [tc_log_word] in Found. unfold wce_log. cbn [map wp_log_cells fst snd].
  destruct (Nat.eqb_spec j i) as [->|Ne].
  - injection Found as <-. pose proof (read_bytes_write_same
      (wp_log_cells cfg (wce_log pre older) cells) (4*Z.of_nat i)
      (encode_integer (config_byte_order cfg) Store32 (pre i w)) (encode_integer_valid _ _ _)) as Read.
    rewrite encode_integer_length in Read. exact Read.
  - rewrite read_bytes_write_disjoint.
    + apply IH, Found.
    + rewrite encode_integer_length. cbn [storage_bytes]. lia.
Qed.

Lemma wfold_workspace_order : forall A (op : A -> Z -> A) pre order y seed,
  fold_left (wfold_word_step op pre) (wfold_stream order y) seed =
  fold_left op (map (fun i => pre i (y i)) order) seed.
Proof. intros A op pre order. induction order; intros; [reflexivity|apply IHorder]. Qed.

(** Instantiating [pre] with the identity gives the plain conv workspace.
    With [tge_recipe_word] it gives the fused pointwise workspace. The
    newest write is selected even for a log with repeated addresses. *)
Theorem wfold_workspace_compose : forall params s w x rows cfg log cells pre
    A eqA (op : A -> Z -> A) seed extra order y chunks carries out,
  (forall i v, In (i,v) log -> wc_published_related params s w x rows i v) ->
  (forall i, In i (extra++order) -> tc_log_word log i=Some (y i)) ->
  wfold_check eqA (wfold_word_step op pre) seed order y chunks carries out=true ->
  out=fold_left op (map (fun i => pre i (y i)) order) seed /\
  forall i, In i (extra++order) ->
    wc_published_related params s w x rows i (y i) /\
    read_bytes (wp_log_cells cfg (wce_log pre log) cells) (4*Z.of_nat i) 4 =
      Returned (encode_integer (config_byte_order cfg) Store32 (pre i (y i))).
Proof.
  intros params s w x rows cfg log cells pre A eqA op seed extra order y chunks carries out
    Published Reads Check.
  split; [rewrite <-wfold_workspace_order; eapply wfold_check_sound; exact Check|].
  intros i I. split.
  - apply Published,wfold_latest_member,Reads,I.
  - apply wfold_workspace_bytes,Reads,I.
Qed.
