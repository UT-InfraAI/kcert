(** L2 #68/#56/#59 run a separate exact reduce over the partial workspace.
    [split.py:reduce_source] loads q*(M*N) + i*N + c in increasing q,
    starting at +0 and rounding each add to FP32. The bytes come from the
    WGMMA log applied to the caller's cells in [wp_log_memory]. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory OrderedTileGemm WgmmaTf32Contraction WgmmaPresplitContraction.
From Kcert.Spec.numerics Require Import PolicyOperations PolicyChains.
From Kcert.Analyses.wgmma Require Import WgmmaPresplitPlan WgmmaFinishedCover WgmmaTileCover.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
Import ListNotations.
Open Scope nat_scope.

(** Newest publication wins, as in [wp_log_cells]. *)
Fixpoint wp_latest_word (log:list (nat*Z)) (i:nat) : option Z :=
  match log with
  | []=>None
  | (j,v)::rest=>if Nat.eqb i j then Some v else wp_latest_word rest i
  end.

Lemma wp_latest_published log i :
  (exists word,In (i,word) log) ->
  exists raw,wp_latest_word log i=Some raw /\ In (i,raw) log.
Proof.
  induction log as [|[j v] rest IH];intros [word Written];[contradiction|].
  cbn [wp_latest_word]. destruct (Nat.eqb_spec i j) as [->|Ne].
  - exists v;split;[reflexivity|left;reflexivity].
  - destruct Written as [E|Earlier];[injection E as E _;congruence|].
    destruct (IH (ex_intro _ word Earlier)) as [raw [Found Present]].
    exists raw;split;[exact Found|right;exact Present].
Qed.

Lemma wp_latest_stored_bytes cfg log cells i raw : wp_latest_word log i=Some raw ->
  read_bytes (wp_log_cells cfg log cells) (4*Z.of_nat i) 4 =
    Returned (encode_integer (config_byte_order cfg) Store32 raw).
Proof.
  induction log as [|[j v] rest IH];cbn [wp_latest_word wp_log_cells];[discriminate|].
  destruct (Nat.eqb_spec i j) as [->|Ne].
  - intros [= ->]. replace 4 with (length (encode_integer (config_byte_order cfg) Store32 raw))
      by (rewrite encode_integer_length;reflexivity).
    apply read_bytes_write_same,encode_integer_valid.
  - intros Found. rewrite read_bytes_write_disjoint;[apply IH;exact Found|].
    rewrite encode_integer_length;change (4*Z.of_nat i+4<=4*Z.of_nat j \/ 4*Z.of_nat j+4<=4*Z.of_nat i)%Z;lia.
Qed.

Definition wpi_slice_index rows cols r c q := q*(rows*cols)+r*cols+c.

Definition wpi_read_partial cfg cells i :=
  match read_bytes cells (4*Z.of_nat i) 4 with
  | Returned bytes=>Some (decode_integer (config_byte_order cfg) bytes)
  | _=>None
  end.

(** The exact reducer stops if a required load fails. *)
Fixpoint wpi_reduce_slices cfg cells rows cols r c slices : option Z :=
  match slices with
  | 0=>Some 0%Z
  | S q=>match wpi_reduce_slices cfg cells rows cols r c q,
           wpi_read_partial cfg cells (wpi_slice_index rows cols r c q) with
         | Some acc,Some x=>Some (policy_add acc x)
         | _,_=>None end
  end.

Lemma wpi_reduce_reads_exact cfg cells rows cols r c slices partial :
  (forall q,q<slices -> wpi_read_partial cfg cells (wpi_slice_index rows cols r c q)=Some (partial q)) ->
  wpi_reduce_slices cfg cells rows cols r c slices =
    Some (policy_fold (fun q acc=>policy_add acc (partial q)) 0%Z slices).
Proof.
  induction slices as [|q IH];intros Reads;[reflexivity|].
  cbn [wpi_reduce_slices policy_fold]. rewrite IH by (intros;apply Reads;lia).
  rewrite Reads by lia;reflexivity.
Qed.

Theorem wpi_finished_split_reduce native fast gs slices rows kact grid base xa xb acts final cfg cells r c :
  0<grid -> r<rows -> let s:=wpl_shape gs (slices*rows) kact in let cols:=wg_cols s in c<cols ->
  wpm_brun native fast s (wpl_plan s grid base) grid xa xb acts wg_initial final ->
  wp_schedule_exhausted s grid final ->
  exists partial,
    (forall q,q<slices -> let i:=wpi_slice_index rows cols r c q in
      exists raw,In (i,raw) (wg_log final) /\
        read_bytes (wp_log_cells cfg (wg_log final) cells) (4*Z.of_nat i) 4 =
          Returned (encode_integer (config_byte_order cfg) Store32 raw) /\
        partial q=decode_integer (config_byte_order cfg) (encode_integer (config_byte_order cfg) Store32 raw)) /\
    wpi_reduce_slices cfg (wp_log_cells cfg (wg_log final) cells) rows cols r c slices=
      Some (policy_fold (fun q acc=>policy_add acc (partial q)) 0%Z slices).
Proof.
  intros G R s cols C Run Done.
  pose proof (wp_presplit_finished_covers native fast gs (slices*rows) kact base grid xa xb acts final G Run Done) as Cover.
  set (index:=wpi_slice_index rows cols r c).
  set (partial:=fun q=>match wp_latest_word (wg_log final) (index q) with
      | Some raw=>decode_integer (config_byte_order cfg) (encode_integer (config_byte_order cfg) Store32 raw)
      | None=>0%Z end).
  assert (Slice:forall q,q<slices -> exists raw,In (index q,raw) (wg_log final) /\
     read_bytes (wp_log_cells cfg (wg_log final) cells) (4*Z.of_nat (index q)) 4=
       Returned (encode_integer (config_byte_order cfg) Store32 raw) /\
     partial q=decode_integer (config_byte_order cfg) (encode_integer (config_byte_order cfg) Store32 raw)).
  { intros q Q. pose proof (Cover (q*rows+r) c ltac:(nia) C) as Written.
    change (exists v,In ((q*rows+r)*cols+c,v) (wg_log final)) in Written.
    replace ((q*rows+r)*cols+c) with (index q) in Written by (unfold index,wpi_slice_index;nia).
    destruct (wp_latest_published _ _ Written) as [raw [Found Member]]. exists raw;split;[exact Member|].
    split;[apply wp_latest_stored_bytes;exact Found|unfold partial;rewrite Found;reflexivity]. }
  exists partial;split;[exact Slice|]. apply wpi_reduce_reads_exact;intros q Q.
  destruct (Slice q Q) as [raw [_ [Read Word]]].
  unfold wpi_read_partial;fold index;rewrite Read,Word;reflexivity.
Qed.

(** The partial GEMM uses one workspace row per (slice, source row).
    On the L2 row-major X / transposed W layout, both operands address
    the same contiguous interval of K and every term belongs to one slice. *)
Theorem wpi_split_k_operands s slices rows depth width r c k :
  depth=slices*width -> k<depth -> r<rows ->
  gt_a_transposed (gt_operands s)=false -> gt_a_batched (gt_operands s)=true ->
  gt_b_transposed (gt_operands s)=true -> gt_batch_rows (gt_operands s)=rows ->
  gt_pitch s=depth -> gt_b_pitch (gt_operands s)=depth ->
  gt_a_batch_stride (gt_operands s)=width -> gt_batch_stride (gt_operands s)=width ->
  exists q j,q<slices /\ j<width /\ q*width+j=k /\
    gt_a_index s (q*rows+r) j=r*depth+k /\ gt_b_index s (q*rows+r) j c=c*depth+k /\
    forall q' j',j'<width -> q'*width+j'=k -> q'=q /\ j'=j.
Proof.
  intros D K R AT AB BT BR AP BP AS BS. assert (W:0<width) by nia.
  set (q:=k/width);set (j:=k mod width).
  assert (Q:q<slices) by (unfold q;apply Nat.div_lt_upper_bound;nia).
  assert (J:j<width) by (unfold j;apply Nat.mod_upper_bound;lia).
  assert (Term:q*width+j=k) by (unfold q,j;pose proof (Nat.div_mod k width ltac:(lia));nia).
  destruct (wg_cover_digits rows q r R) as [Row Slice]. exists q,j;split;[exact Q|];split;[exact J|];split;[exact Term|].
  split;[unfold gt_a_index;rewrite AT,AB,BR,Row,Slice,AP,AS;lia|].
  split.
  - unfold gt_b_index,gt_b_inner;rewrite BR,BT,BP,BS. destruct rows;[lia|];rewrite Row;lia.
  - intros q' j' JJ EQ;destruct (wg_cover_digits width q' j' JJ) as [Y X].
    rewrite EQ in Y,X;unfold q,j;auto.
Qed.
