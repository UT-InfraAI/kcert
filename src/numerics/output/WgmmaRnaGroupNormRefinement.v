(** Connect the register GroupNorm to the covered publication log of the
    wide GEMM. On each output row the 64 operands are the same sites the
    separately admitted gathered tail reads from the intermediate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import OrderedTileGemm ByteMemory ByteEncoding Tf32MmaContraction WgmmaTf32Contraction.
From Kcert.Analyses.numerics Require Import WgmmaRnaGroupNormArithmetic.
From Kcert.Numerics.output Require Import Tf32PipelineStage WgmmaFoldPipeline.
Import ListNotations.
Open Scope nat_scope.

Definition wgn_channel_group column := column/64*64.
Definition wgn_group_site columns row column member := row*columns+wgn_channel_group column+member.
Definition wgn_group_lane column := (column mod 64 mod 8)/2.

Lemma wgn_group_lane_register : forall column,wgn_group_lane column=(column mod 8)/2.
Proof.
  intros column;unfold wgn_group_lane.
  pose proof (Nat.div_mod column 64 ltac:(lia)) as D.
  assert (R:column mod 8=(column mod 64) mod 8).
  { replace column with (column mod 64+(8*(column/64))*8) at 1 by lia.
    apply Nat.Div0.mod_add. }
  now rewrite R.
Qed.

Lemma wgn_group_fits : forall columns column member,
  columns mod 64=0 -> column<columns -> member<64 -> wgn_channel_group column+member<columns.
Proof.
  intros columns column member Multiple Column Member.
  pose proof (Nat.div_mod columns 64 ltac:(lia)) as N.
  pose proof (Nat.div_mod column 64 ltac:(lia)) as C.
  unfold wgn_channel_group;rewrite Multiple in N;lia.
Qed.

Lemma wgn_group_site_active : forall rows columns row column member,
  columns mod 64=0 -> row<rows -> column<columns -> member<64 ->
  wgn_group_site columns row column member<rows*columns.
Proof.
  intros rows columns row column member Even R C M.
  pose proof (wgn_group_fits _ _ _ Even C M).
  unfold wgn_group_site;nia.
Qed.

Lemma wgn_member_for_column : forall columns row column,
  wgn_group_site columns row column (column mod 64)=row*columns+column.
Proof.
  intros;unfold wgn_group_site,wgn_channel_group.
  pose proof (Nat.div_mod column 64 ltac:(lia));lia.
Qed.

Definition wgn_publication_word log index :=
  match tc_log_word log index with Some word=>word | None=>0%Z end.

Definition wgn_epilogue_outputs ops columns log linear_bias extra gain offset row column :=
  let element member:=
    let j:=wgn_channel_group column+member mod 64 in
    wgrn_prefix ops (wgn_publication_word log (row*columns+j)) (linear_bias j) (extra j) in
  wgrn_group_output ops element (wgn_group_lane column) (column mod 64) (gain column) (offset column).

(** Every operand consumed by a group is the published word at the matching
    logical source site, and reading it from the unfused workspace would
    return exactly its encoded bytes. The conformance and numerical budget
    of the GEMM are kept as the stage relation, independently of the tail. *)
Theorem wgn_register_group_workspace : forall cfg rows columns row column log cells (R:nat->Z->Prop),
  columns mod 64=0 -> row<rows -> column<columns ->
  (forall i,i<rows*columns -> exists word,tc_log_word log i=Some word) ->
  (forall i word,In (i,word) log -> R i word) ->
  forall member,member<64 ->
    let index:=wgn_group_site columns row column member in
    let word:=wgn_publication_word log index in
    R index word /\
    read_bytes (wp_log_cells cfg (wce_log (fun _ value=>value) log) cells) (4*Z.of_nat index)%Z 4 =
    Returned (encode_integer (config_byte_order cfg) Store32 word).
Proof.
  intros cfg rows columns row column log cells R Columns Row Column Covered Bounds member Member index word.
  destruct (Covered index (wgn_group_site_active rows columns row column member Columns Row Column Member)) as [known Publishes].
  assert (Reads:tc_log_word log index=Some word) by (unfold word,wgn_publication_word;rewrite Publishes;reflexivity).
  split;[apply Bounds,wfold_latest_member,Reads|exact (wfold_workspace_bytes cfg (fun _ v=>v) log cells index word Reads)].
Qed.

From Kcert.Spec.target Require Import TmaBulkStore.
From Kcert.Numerics.output Require Import WgmmaWideHopper.

Definition wgn_output_epoch ops columns rows row0 col0 log linear extra gain offset :=
  ww_store_epoch columns rows col0 row0 (fun i=>
    wgn_epilogue_outputs ops columns log linear extra gain offset (row0+i/128) (col0+i mod 128)).

Theorem wgn_publish_groupnorm_word : forall native ops columns rows row0 col0 log linear extra gain offset initial final row col,
  h100_tma_bulk_store_conformance native ->
  native [wgn_output_epoch ops columns rows row0 col0 log linear extra gain offset] initial final ->
  row<64 -> col<128 -> row0+row<rows -> col0+col<columns ->
  final ((row0+row)*columns+(col0+col))=
    wgn_epilogue_outputs ops columns log linear extra gain offset (row0+row) (col0+col).
Proof.
  intros native ops columns rows row0 col0 log linear extra gain offset initial final row col [Lands _] Run R C Active Fits.
  eapply Lands;[exact Run|].
  unfold bulk_stored,wgn_output_epoch;cbn [fold_left].
  rewrite ww_bulk_output_word_active by assumption.
  replace (row*128+col) with (col+row*128) by lia.
  rewrite Nat.Div0.mod_add,(Nat.mod_small col 128 C),Nat.div_add,(Nat.div_small col 128 C) by lia.
  reflexivity.
Qed.

Theorem wgn_preserve_inactive_output : forall native columns rows epochs initial final index,
  h100_tma_bulk_store_conformance native ->
  native epochs initial final ->
  Forall (fun ep=>bb_n0 (be_box ep)=columns /\ bb_n1 (be_box ep)=rows /\ bb_n2 (be_box ep)=1) epochs ->
  columns*rows<=index -> final index=initial index.
Proof.
  intros native columns rows epochs initial final index [_ Clips] Run Extents Inactive.
  eapply Clips;[exact Run|].
  clear Run Clips.
  unfold bulk_stored;induction Extents as [|ep rest [C [R D]] Rest IH];[reflexivity|cbn [fold_left]].
  rewrite (ww_bulk_output_word_clips columns rows ep index C R D Inactive);exact IH.
Qed.

Definition wgn_group_site_epoch ops columns rows log linear extra gain offset ep :=
  exists row0 col0,ep=wgn_output_epoch ops columns rows row0 col0 log linear extra gain offset.

Lemma wgn_epoch_value_site : forall ops columns rows log linear extra gain offset ep r c value,
  r<rows -> c<columns ->
  wgn_group_site_epoch ops columns rows log linear extra gain offset ep ->
  bulk_epoch_value ep (r*columns+c)=Some value ->
  value=wgn_epilogue_outputs ops columns log linear extra gain offset r c.
Proof.
  intros ops columns rows log linear extra gain offset ep r c value R C [row0 [col0 ->]] E.
  assert (Parts: (r*columns+c) mod columns=c /\
    ((r*columns+c)/columns) mod rows=r /\ (r*columns+c)/(columns*rows)=0).
  { replace (r*columns+c) with (c+r*columns) by lia.
    rewrite Nat.Div0.mod_add,(Nat.mod_small c columns C),Nat.div_add,(Nat.div_small c columns C) by lia.
    rewrite Nat.add_0_l,(Nat.mod_small r rows R);repeat split.
    apply Nat.div_small;nia. }
  destruct Parts as [First [Second Third]].
  pose proof E as Inside.
  unfold bulk_epoch_value,wgn_output_epoch,ww_store_epoch,ww_store_box in Inside.
  cbn [be_box bb_n0 bb_n1 bb_n2 bb_o0 bb_o1 bb_o2 bb_d0 bb_d1 bb_d2] in Inside.
  rewrite First,Second,Third in Inside.
  destruct (_ && _ && _ && _) eqn:Test in Inside;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Test.
  destruct Test as [[[_ Col] Row] _].
  unfold bulk_inside in Col,Row.
  apply Bool.andb_true_iff in Col as [Left Width];apply Bool.andb_true_iff in Row as [Top Height].
  apply Nat.leb_le in Left,Top;apply Nat.ltb_lt in Width,Height.
  assert (RowEq:row0+(r-row0)=r) by lia.
  assert (ColEq:col0+(c-col0)=c) by lia.
  replace (r*columns+c) with ((row0+(r-row0))*columns+(col0+(c-col0))) in E by
    now rewrite RowEq,ColEq.
  unfold wgn_output_epoch in E.
  rewrite ww_bulk_output_word_active in E by lia.
  replace ((r-row0)*128+(c-col0)) with ((c-col0)+(r-row0)*128) in E by lia.
  rewrite Nat.Div0.mod_add,(Nat.mod_small _ _ Width),Nat.div_add,(Nat.div_small _ _ Width) in E by lia.
  rewrite Nat.add_0_l in E.
  rewrite RowEq,ColEq in E.
  congruence.
Qed.

Theorem wgn_publish_live_run : forall native ops columns rows log linear extra gain offset
  epochs initial final row0 col0 r c,
  h100_tma_bulk_store_conformance native ->
  native epochs initial final ->
  Forall (wgn_group_site_epoch ops columns rows log linear extra gain offset) epochs ->
  In (wgn_output_epoch ops columns rows row0 col0 log linear extra gain offset) epochs ->
  r<64 -> c<128 -> row0+r<rows -> col0+c<columns ->
  final ((row0+r)*columns+(col0+c))=
    wgn_epilogue_outputs ops columns log linear extra gain offset (row0+r) (col0+c).
Proof.
  intros native ops columns rows log linear extra gain offset epochs init final row0 col0 r c
    [Lands _] Run All Live Row Col Active Fits.
  set (i:=((row0+r)*columns+(col0+c))).
  set (v:=wgn_epilogue_outputs ops columns log linear extra gain offset (row0+r) (col0+c)).
  set (tile:=wgn_output_epoch ops columns rows row0 col0 log linear extra gain offset) in *.
  apply (Lands _ _ _ Run).
  assert (Written:bulk_epoch_value tile i=Some v).
  { unfold tile,i,v,wgn_output_epoch;rewrite ww_bulk_output_word_active by assumption.
    replace (r*128+c) with (c+r*128) by lia.
    rewrite Nat.Div0.mod_add,(Nat.mod_small c 128 Col),Nat.div_add,(Nat.div_small c 128 Col) by lia.
    now rewrite Nat.add_0_l. }
  assert (Only:forall e w,In e epochs -> bulk_epoch_value e i=Some w -> w=v).
  { intros e w Member;apply (wgn_epoch_value_site ops columns rows log linear extra gain offset e
      (row0+r) (col0+c) w Active Fits).
    rewrite Forall_forall in All;apply All,Member. }
  clear Lands Run All;unfold bulk_stored.
  assert (Fold:forall (xs:list bulk_epoch) acc,
    (forall e w,In e xs -> bulk_epoch_value e i=Some w -> w=v) ->
    (acc=Some v \/ In tile xs) ->
    fold_left (fun previous e=>match bulk_epoch_value e i with Some w=>Some w | None=>previous end) xs acc=Some v).
  { induction xs as [|e xs IH];intros acc Values Found;[destruct Found as [->|Bad];[reflexivity|contradiction]|].
    cbn [fold_left]. apply IH.
    - intros ee w Member;apply Values;right;exact Member.
    - destruct (bulk_epoch_value e i) as [w|] eqn:Word.
      + left;rewrite (Values e w (or_introl eq_refl) Word);reflexivity.
      + destruct Found as [Acc|[Same|Rest]];[left;exact Acc| |right;exact Rest].
        subst e;rewrite Written in Word;discriminate. }
  apply Fold;[exact Only|right;exact Live].
Qed.
