(** The native transposed publication and the serial channel order have the
    same effect on the caller's byte memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Logic.FunctionalExtensionality Lia.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryEquivalence MemoryTotality Memref.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactLayout CompactTailAddress CompactTailCaller
  CompactTailComplete CompactTailEffects CompactTailMemory CompactTailRow CompactTailSerial.
Import ListNotations.
Local Open Scope Z_scope.

Definition l49_encode cfg := encode_integer (config_byte_order cfg) Store32.

Fixpoint l49_write_cells cfg (words:list (Z*Z)) cells :=
  match words with
  | []=>cells
  | (index,word)::older=>write_bytes (l49_write_cells cfg older cells) (4*index) (l49_encode cfg word)
  end.

Lemma l49_apply_words_cell_log : forall words cfg view memory allocation,
  memory (view_allocation view)=Some allocation ->
  l49_apply_words cfg view memory words=
  subgroup_output_memory memory (view_allocation view) allocation (l49_write_cells cfg (rev words) (allocation_cells allocation)).
Proof.
  induction words using rev_ind;intros cfg view memory allocation Present.
  - change (memory=replace_allocation memory (view_allocation view) (with_cells allocation (allocation_cells allocation))).
    destruct allocation;cbn [with_cells] in *.
    apply functional_extensionality;intros id.
    destruct (Nat.eq_dec id (view_allocation view)) as [->|Apart].
    + now rewrite replace_allocation_same.
    + now rewrite replace_allocation_other by exact Apart.
  - destruct x as [index raw]. rewrite l49_apply_words_app,rev_app_distr.
    rewrite (IHwords _ _ _ _ Present).
    unfold l49_apply_words at 1. cbn [fold_left rev app l49_write_cells].
    unfold store_word,subgroup_output_memory. rewrite replace_allocation_same.
    cbn [allocation_cells with_cells].
    apply functional_extensionality;intros id.
    destruct (Nat.eq_dec id (view_allocation view)) as [->|Apart].
    + now rewrite !replace_allocation_same.
    + now rewrite !replace_allocation_other by exact Apart.
Qed.

Lemma l49_wp_log_cells : forall cfg words cells,
  wp_log_cells cfg words cells=l49_write_cells cfg (map (fun '(index,raw)=>(Z.of_nat index,raw)) words) cells.
Proof. intros cfg words;induction words as [|[index raw] older IH];intros cells;cbn;[reflexivity|now rewrite IH]. Qed.

Lemma l49_write_word_byte : forall cfg cells index offset raw,
  0<=offset<4 ->
  write_bytes cells (4*index) (l49_encode cfg raw) (4*index+offset)=nth_error (l49_encode cfg raw) (Z.to_nat offset).
Proof.
  intros cfg cells index offset raw Bound. unfold write_bytes.
  assert (At:((4*index<=?4*index+offset) && (4*index+offset<?4*index+Z.of_nat (length (l49_encode cfg raw))))=true).
  { apply andb_true_iff. unfold l49_encode. rewrite encode_integer_length.
    change (Z.of_nat (storage_bytes Store32)) with 4. split;[apply Z.leb_le|apply Z.ltb_lt];lia. }
  rewrite At. f_equal. f_equal. lia.
Qed.

Lemma l49_write_other_byte : forall cfg cells position index offset raw,
  0<=offset<4 -> position<>index ->
  write_bytes cells (4*position) (l49_encode cfg raw) (4*index+offset)=cells (4*index+offset).
Proof.
  intros cfg cells position index offset raw Bound Separate. apply write_bytes_frame.
  unfold l49_encode. rewrite encode_integer_length. change (Z.of_nat (storage_bytes Store32)) with 4.
  destruct (Z.lt_trichotomy position index) as [Before|[Same|After]];lia.
Qed.

Lemma l49_log_unwritten_cell : forall cfg words cells index offset,
  0<=offset<4 -> (forall raw,~In (index,raw) words) ->
  l49_write_cells cfg words cells (4*index+offset)=cells (4*index+offset).
Proof.
  induction words as [|[position data] tail IH];intros cells index offset Range Absent;[reflexivity|].
  cbn [l49_write_cells]. rewrite l49_write_other_byte by (try exact Range;intros ->;apply (Absent data);now left).
  apply IH;[exact Range|intros raw Member;apply (Absent raw);now right].
Qed.

Lemma l49_log_written_cell : forall cfg words cells index offset raw,
  0<=offset<4 -> In (index,raw) words -> (forall other,In (index,other) words -> other=raw) ->
  l49_write_cells cfg words cells (4*index+offset)=nth_error (l49_encode cfg raw) (Z.to_nat offset).
Proof.
  induction words as [|[position data] tail IH];intros cells index offset raw Range Member Same;[contradiction|].
  cbn [l49_write_cells]. destruct (Z.eq_dec position index) as [->|Different].
  - rewrite (Same data ltac:(now left)). now apply l49_write_word_byte.
  - rewrite l49_write_other_byte by assumption. apply IH;[exact Range| |intros other Found;apply Same;now right].
    destruct Member as [Equal|Rest];[congruence|exact Rest].
Qed.

Lemma l49_same_publication_cells : forall cfg first second cells,
  (forall index raw,In (index,raw) first <-> In (index,raw) second) ->
  (forall index raw other,In (index,raw) first -> In (index,other) first -> raw=other) ->
  l49_write_cells cfg first cells=l49_write_cells cfg second cells.
Proof.
  intros cfg first second cells Same Unique. apply functional_extensionality;intro address.
  pose proof (Z.div_mod address 4 ltac:(lia)) as At. rewrite At at 1 2.
  pose proof (Z.mod_pos_bound address 4 ltac:(lia)) as Range.
  destruct (Classical_Prop.classic (exists raw,In (address/4,raw) first)) as [[raw Present]|Absent].
  - rewrite (l49_log_written_cell _ _ _ _ _ _ Range Present) by (intros; eapply Unique;eassumption).
    symmetry. apply l49_log_written_cell;[exact Range|now apply Same|].
    intros other Found. eapply Unique;[apply Same;exact Found|exact Present].
  - rewrite !l49_log_unwritten_cell by (try exact Range;intros raw Found;apply Absent;exists raw;first [exact Found|now apply Same]).
    reflexivity.
Qed.

Theorem l49_native_publication_matches_serial_memory : forall cfg hw logits batches log memory view allocation,
  (batches<=16)%nat -> memory (view_allocation view)=Some allocation ->
  l49_tail_publication batches (fun batch channel pixel=>l49_native_channel_word hw (logits batch pixel) channel) log ->
  wp_log_memory cfg memory view allocation log=l49_apply_words cfg view memory (l49_finish_words hw logits batches).
Proof.
  intros cfg hw logits batches log memory view allocation Capacity Present [Only Every].
  rewrite (l49_apply_words_cell_log _ cfg view memory allocation Present). unfold wp_log_memory. rewrite l49_wp_log_cells.
  f_equal. apply l49_same_publication_cells.
  - intros index raw. rewrite <-in_rev. split.
    + intros At. apply in_map_iff in At as [[address word] [Same Member]]. injection Same as <- <-.
      destruct (Only _ _ Member) as (block & warp & iteration & lane & segment & Block & Active & W & I & L & S & -> & ->).
      destruct (l49_tail_store_coordinates block warp iteration lane segment W I L S) as [Channel Pixel].
      unfold l49_tail_store_index,l49_output_address.
      rewrite (Nat2Z.inj_add (_ * _) _),Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul.
      change (Z.of_nat (pt_volume (pt_double l49_pinned_size))) with 131072.
      now apply l49_finish_words_contains.
    + intros At. apply l49_finish_words_member in At as (batch & pixel & channel & Active & Pixel & Ch & -> & ->).
      destruct (l49_tail_store_covers batches batch channel pixel Capacity Active Ch Pixel)
        as (block & warp & iteration & lane & segment & Block & B & W & I & L & S & Address).
      pose proof (Every _ _ _ _ _ Block B W I L S) as Member.
      destruct (l49_tail_store_coordinates block warp iteration lane segment W I L S) as [OtherChannel OtherPixel].
      unfold l49_tail_store_index in Address,Member.
      destruct (l49_logical_store_injective _ _ _ _ _ _ Ch Pixel OtherChannel OtherPixel (eq_sym Address)) as [B' [C' P']].
      rewrite Address,<-B',<-C',<-P' in Member.
      apply in_map_iff. exists (l49_output_address l49_pinned_size 64 batch channel pixel,
        l49_native_channel_word hw (logits batch pixel) channel).
      split;[|exact Member]. cbn [fst snd]. unfold l49_store_index,l49_output_address.
      repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul].
      change (Z.of_nat (pt_volume (pt_double l49_pinned_size))) with 131072. reflexivity.
  - intros index raw other A B. apply in_map_iff in A as [[a x] [Ax First]],B as [[b y] [By Second]].
    injection Ax as Index <-. injection By as Other <-.
    assert (a=b) by (apply Nat2Z.inj;congruence). subst b.
    destruct (Only _ _ First) as (block & warp & iteration & lane & segment & Block & Active & W & I & L & S & Address & ->).
    destruct (Only _ _ Second) as (block' & warp' & iteration' & lane' & segment' & Block' & Active' & W' & I' & L' & S' & Address' & ->).
    assert (AddressSame:l49_tail_store_index block warp iteration lane segment=
      l49_tail_store_index block' warp' iteration' lane' segment') by now rewrite <-Address,<-Address'.
    destruct (l49_tail_store_unique _ _ _ _ _ _ _ _ _ _ W I L S W' I' L' S' AddressSame) as (-> & -> & -> & -> & ->).
    reflexivity.
Qed.
