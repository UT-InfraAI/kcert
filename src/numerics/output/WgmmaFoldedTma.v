(** The cropped folded launch uses a packed rank-3 output map. Its epochs cover one
    output row and eight channels, in the non-swizzled buffer order. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Spec.target Require Import TmaBulkStore TmaIm2col.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveIndex.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout.
Import ListNotations.
Local Open Scope nat_scope.

Definition wcf_final_address batch channel phase y width :=
  ((batch*64+channel)*256+(2*y+phase))*256+width.

Definition wcf_physical_position phase y x := (y+phase)*129+(x+1).

(** Crop origin [x,y] is the padded source origin [x+1,y+phase]. The padding is
    removed before adding the tap, including at the right and lower boundary. *)
Theorem wcf_tap_origin phase x y kw kh :
  (x+1-1+kw,y+phase-phase+kh) = (x+kw,y+kh).
Proof. f_equal; lia. Qed.

Local Open Scope Z_scope.

Definition wcf_origin_map batches : im2col_map :=
  {|i2_channels:=64;i2_width:=128;i2_height:=128;i2_images:=batches;
    i2_lower_w:=0;i2_lower_h:=0;i2_upper_w:=0;i2_upper_h:=0;i2_pixels:=256|}.

Definition wcf_origin_load dst channel batch y kw kh : im2col_load :=
  {|i2_dst:=dst;i2_c:=channel;i2_w:=0;i2_h:=y;i2_n:=batch;i2_off_w:=kw;i2_off_h:=kh|}.

(** The producer starts at x=0 on an even row. Its 256 pixels are exactly two
    rows of one image. The same shifted taps are either inside the input or +0,
    including x=127 and y=127. *)
Theorem wcf_origin_element batches dst channel batch y row x kw kh c :
  0<=y<127 -> 0<=row<2 -> 0<=x<128 ->
  i2_element (wcf_origin_map batches) (wcf_origin_load dst channel batch y kw kh) (128*row+x) c =
  if (batch<?batches) && (0<=?y+row+kh) && (y+row+kh<?128) && (0<=?x+kw) && (x+kw<?128)
  then Some (((batch*128+(y+row+kh))*128+(x+kw))*64+channel+c) else None.
Proof.
  intros Y R X. unfold i2_element,i2_pixel_n,i2_pixel_h,i2_pixel_w.
  change (let linear:=i2_linear (wcf_origin_map batches) (wcf_origin_load dst channel batch y kw kh) (128*row+x) in
    (if (linear/(128*128)<?batches) && (0<=?(linear/128) mod 128+kh) && ((linear/128) mod 128+kh<?128) &&
       (0<=?linear mod 128+kw) && (linear mod 128+kw<?128)
     then Some (((linear/(128*128)*128+((linear/128) mod 128+kh))*128+(linear mod 128+kw))*64+channel+c)
     else None) =
    (if (batch<?batches) && (0<=?y+row+kh) && (y+row+kh<?128) && (0<=?x+kw) && (x+kw<?128)
     then Some (((batch*128+(y+row+kh))*128+(x+kw))*64+channel+c) else None)).
  replace (i2_linear (wcf_origin_map batches) (wcf_origin_load dst channel batch y kw kh) (128*row+x))
    with ((batch*128+(y+row))*128+x) by (unfold i2_linear,i2_box_h,i2_box_w,wcf_origin_map,wcf_origin_load;cbn [i2_n i2_w i2_h i2_lower_w i2_lower_h i2_upper_w i2_upper_h i2_height i2_width];ring).
  cbv zeta. rewrite <- Z.div_div by lia.
  destruct (tgi_digit (batch*128+(y+row)) x 128 X) as (D&M).
  destruct (tgi_digit batch (y+row) 128 ltac:(lia)) as (B&Y').
  now rewrite D,M,B,Y'.
Qed.
Local Close Scope Z_scope.

(** Register [4*g+2*p+b] supplies two adjacent width parities with the
    same NCHW channel and position. The next accumulator half adds 64 pixels. *)
Theorem wcf_fragment_coordinates lane g p b :
  p<2 -> b<2 ->
  wg_d_row lane (4*g+2*p+b)=16*(lane/32)+(lane mod 32)/4+8*p /\
  wg_d_col lane (4*g+2*p+b)=2*(4*g+lane mod 4)+b.
Proof.
  intros P B. unfold wg_d_row,wg_d_col.
  assert (H:(4*g+2*p+b)/2=2*g+p).
  { replace (4*g+2*p+b) with (b+(2*g+p)*2) by lia.
    rewrite Nat.div_add,(Nat.div_small b) by lia;lia. }
  replace (4*g+2*p+b) with (2*p+b+g*4) in * by lia.
  rewrite H. replace (2*g+p) with (p+g*2) by lia.
  rewrite !Nat.Div0.mod_add, (Nat.mod_small p 2) by lia.
  rewrite Nat.div_add,(Nat.div_small (2*p+b) 4) by lia.
  assert (Low:(2*p+b+g*4) mod 2=b).
  { replace (2*p+b+g*4) with (b+(p+2*g)*2) by lia.
    now rewrite Nat.Div0.mod_add, (Nat.mod_small b 2) by lia. }
  rewrite Low. split;lia.
Qed.

Lemma wcf_full_batch_rows batch channel parity rows :
  channel<64 -> parity<2 -> (batch+1)*128<=rows -> batch*128+channel*2+parity<rows.
Proof. lia. Qed.

Lemma wcf_inactive_batch_rows batch channel parity rows :
  rows<=batch*128 -> rows<=batch*128+channel*2+parity.
Proof. lia. Qed.

Theorem wcf_folded_address batch channel phase y x parity :
  channel<64 -> phase<2 -> y<128 -> x<128 -> parity<2 ->
  wc_fold_store 256 256
    {|wc_phase_pitch:=129;wc_phase_top:=Z.of_nat phase;wc_phase_left:=1;
      wc_phase_y:=Z.of_nat phase;wc_phase_x:=0|}
    (Z.of_nat (2*(batch*64+channel)+parity)) (Z.of_nat (wcf_physical_position phase y x)) =
  Some (Z.of_nat (wcf_final_address batch channel phase y (2*x+parity))).
Proof.
  intros Channel Phase Y X Parity.
  unfold wcf_physical_position,wcf_final_address,wc_fold_store,wc_phase_store.
  repeat (rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul).
  cbn [wc_fold_layout wc_phase_top wc_phase_pitch wc_phase_left wc_phase_y wc_phase_x].
  change (Z.of_nat 1) with 1%Z; change (Z.of_nat 2) with 2%Z; change (Z.of_nat 64) with 64%Z.
  change (Z.of_nat 129) with 129%Z; change (Z.of_nat 256) with 256%Z.
  destruct (tgi_digit (Z.of_nat y + Z.of_nat phase) (Z.of_nat x + 1) 129 ltac:(lia)) as [DY MX].
  destruct (tgi_digit (Z.of_nat batch * 64 + Z.of_nat channel) (Z.of_nat parity) 2 ltac:(lia)) as [DR MP].
  rewrite Z.mul_comm in DR,MP.
  rewrite DY,MX,DR,MP.
  unfold wc_phase_axis.
  replace ((Z.of_nat y+Z.of_nat phase-Z.of_nat phase)*2+Z.of_nat phase)%Z
    with (Z.of_nat y*2+Z.of_nat phase)%Z by ring.
  replace ((Z.of_nat x+1-1)*2+Z.of_nat parity)%Z
    with (Z.of_nat x*2+Z.of_nat parity)%Z by ring.
  repeat match goal with
  | |- context[Z.leb ?a ?b] => replace (Z.leb a b) with true by (symmetry;apply Z.leb_le;lia)
  | |- context[Z.ltb ?a ?b] => replace (Z.ltb a b) with true by (symmetry;apply Z.ltb_lt;lia)
  end.
  cbn [andb]; f_equal; ring.
Qed.

Definition wcf_bulk_epoch batches batch group phase y (word:nat->nat->Z) : bulk_epoch :=
  {|be_box:=
    {|bb_o0:=(2*y+phase)*256;bb_o1:=group*8;bb_o2:=batch;
      bb_d0:=256;bb_d1:=8;bb_d2:=1;
      bb_n0:=(256*256);bb_n1:=64;bb_n2:=batches|};
    be_buffer:=fun k=>word (group*8+k/256) (k mod 256)|}.

Lemma wcf_pack batch channel phase y width :
  channel<64 -> phase<2 -> y<128 -> width<256 ->
  let gw:=wcf_final_address batch channel phase y width in
  gw mod (256*256)=(2*y+phase)*256+width /\
  gw/(256*256) mod 64=channel /\ gw/((256*256)*64)=batch.
Proof.
  intros C P Y W gw.
  set (first:=(2*y+phase)*256+width).
  assert (First:first<(256*256)) by (unfold first;lia).
  change (gw mod (256*256)=first /\ gw/(256*256) mod 64=channel /\ gw/((256*256)*64)=batch).
  assert (Split:gw=first+(batch*64+channel)*(256*256)) by (unfold gw,wcf_final_address,first;lia).
  assert (Quotient:gw/(256*256)=batch*64+channel).
  { rewrite Split,Nat.div_add,(Nat.div_small first) by lia;reflexivity. }
  split.
  - rewrite Split,Nat.Div0.mod_add,(Nat.mod_small first) by lia;reflexivity.
  - split.
    + rewrite Quotient. replace (batch*64+channel) with (channel+batch*64) by lia.
      rewrite Nat.Div0.mod_add,(Nat.mod_small channel) by lia;reflexivity.
    + rewrite <- Nat.Div0.div_div,Quotient.
      replace (batch*64+channel) with (channel+batch*64) by lia.
      rewrite Nat.div_add,(Nat.div_small channel) by lia;reflexivity.
Qed.

(** An epoch contains its row exactly when the packed global address has the same
    batch and output height and an output channel in the epoch's channel block. *)
Lemma wcf_epoch_at batches batch group phase y word n oc py r x :
  n<batches -> oc<64 -> py<2 -> r<128 -> x<256 ->
  let gw:=wcf_final_address n oc py r x in
  bulk_epoch_value (wcf_bulk_epoch batches batch group phase y word) gw =
  if (Nat.eqb n batch && Nat.eqb (2*r+py) (2*y+phase) &&
        bulk_inside (group*8) 8 oc)
  then Some (word oc x) else None.
Proof.
  intros B C P Y X gw.
  pose proof (wcf_pack n oc py r x C P Y X) as (I0&I1&I2);fold gw in I0,I1,I2.
  unfold bulk_epoch_value,wcf_bulk_epoch; cbn [be_box be_buffer bb_o0 bb_o1 bb_o2 bb_d0 bb_d1 bb_d2 bb_n0 bb_n1 bb_n2].
  rewrite I0,I1,I2.
  replace (gw <? (256*256)*64*batches) with true
    by (symmetry;apply Nat.ltb_lt;unfold gw,wcf_final_address;lia).
  assert (Rows:bulk_inside ((2*y+phase)*256) 256 ((2*r+py)*256+x)=
    Nat.eqb (2*r+py) (2*y+phase)).
  { unfold bulk_inside.
    destruct (Nat.eqb_spec (2*r+py) (2*y+phase)) as [E|E].
    - rewrite E.
      replace ((2*y+phase)*256 <=? (2*y+phase)*256+x) with true
        by (symmetry;apply Nat.leb_le;lia).
      replace (((2*y+phase)*256+x-(2*y+phase)*256) <? 256) with true
        by (symmetry;apply Nat.ltb_lt;lia). reflexivity.
    - destruct (((2*y+phase)*256 <=? (2*r+py)*256+x) &&
        ((2*r+py)*256+x-(2*y+phase)*256 <? 256)) eqn:R;[|reflexivity].
      apply andb_true_iff in R as (L&H);apply Nat.leb_le in L;apply Nat.ltb_lt in H;lia. }
  assert (Batch:bulk_inside batch 1 n=Nat.eqb n batch).
  { unfold bulk_inside.
    destruct (Nat.eqb_spec n batch) as [->|E].
    - rewrite Nat.leb_refl,Nat.sub_diag;reflexivity.
    - destruct ((batch <=? n) && (n-batch <? 1)) eqn:R;[|reflexivity].
      apply andb_true_iff in R as (L&H);apply Nat.leb_le in L;apply Nat.ltb_lt in H;lia. }
  rewrite Rows,Batch.
  destruct (Nat.eqb_spec n batch) as [->|N], (Nat.eqb_spec (2*r+py) (2*y+phase)) as [R|R],
    (bulk_inside (group*8) 8 oc) eqn:Inside; cbn [andb]; try reflexivity.
  unfold bulk_inside in Inside;apply andb_true_iff in Inside as (Lo&Hi);
    apply Nat.leb_le in Lo;apply Nat.ltb_lt in Hi.
  rewrite R,Nat.sub_diag.
  replace ((2*y+phase)*256+x-(2*y+phase)*256+256*(oc-group*8+8*0))
    with (x+(oc-group*8)*256) by lia.
  rewrite Nat.Div0.mod_add, Nat.div_add, (Nat.mod_small x), (Nat.div_small x) by lia.
  f_equal;replace (group*8+(0+(oc-group*8))) with oc by lia;reflexivity.
Qed.

(** Each full batch gets eight channel blocks at each of its 128 selected output rows. *)
Definition wcf_bulk_program batches active phase (words:nat->nat->nat->nat->Z) :=
  flat_map (fun batch=>flat_map (fun y=>map (fun group=>
    wcf_bulk_epoch batches batch group phase y (fun channel x=>words batch channel y x))
    (seq 0 8)) (seq 0 128)) (seq 0 active).

Lemma wcf_fold_value prog gw v :
  In (Some v) (map (fun epoch=>bulk_epoch_value epoch gw) prog) ->
  (forall epoch w, In epoch prog -> bulk_epoch_value epoch gw=Some w -> w=v) ->
  bulk_stored prog gw=Some v.
Proof.
  unfold bulk_stored.
  assert (Step:forall acc, In (Some v) (map (fun epoch=>bulk_epoch_value epoch gw) prog) \/ acc=Some v ->
    (forall epoch w,In epoch prog -> bulk_epoch_value epoch gw=Some w -> w=v) ->
    fold_left (fun a ep=>match bulk_epoch_value ep gw with Some w=>Some w | None=>a end) prog acc=Some v).
  { induction prog as [|ep rest IH]; intros acc [H|H] All.
    - contradiction.
    - exact H.
    - cbn in H |- *; apply IH.
      + destruct H as [Head|Tail].
        * right;now rewrite Head.
        * now left.
      + intros e w Member Value; apply (All e w);[right;exact Member|exact Value].
    - cbn; apply IH.
      + right;destruct (bulk_epoch_value ep gw) as [w|] eqn:E;[|exact H].
        f_equal;apply (All ep w);[left;reflexivity|exact E].
      + intros e w Member Value; apply (All e w);[right;exact Member|exact Value]. }
  intros Hit All; apply Step;auto.
Qed.

(** Complete publication and preservation for the epochs issued by full batches.
    Remaining channels of a partial batch use the guarded scalar store. *)
Theorem wcf_bulk_publication_refines device batches active phase words initial final :
  h100_tma_bulk_store_conformance device ->
  phase<2 -> active<=batches ->
  device (wcf_bulk_program batches active phase words) initial final ->
  forall n c py y x, n<batches -> c<64 -> py<2 -> y<128 -> x<256 ->
  let addr:=wcf_final_address n c py y x in
  final addr=if (n <? active) && Nat.eqb py phase then words n c y x else initial addr.
Proof.
  intros (Lands&Clips) P A Run n c py y x N C PY Y X addr.
  assert (From:forall epoch w, In epoch (wcf_bulk_program batches active phase words) ->
    bulk_epoch_value epoch addr=Some w -> n<active /\ py=phase /\ w=words n c y x).
  { intros e w Member Hit. unfold wcf_bulk_program in Member.
    apply in_flat_map in Member as (b&B&Rest); apply in_flat_map in Rest as (r&R&Rest);
      apply in_map_iff in Rest as (g&<-&G).
    apply in_seq in B,R,G.
    rewrite (wcf_epoch_at batches b g phase r _ n c py y x N C PY Y X) in Hit.
    destruct (Nat.eqb n b && Nat.eqb (2*y+py) (2*r+phase) && bulk_inside (g*8) 8 c) eqn:Live;
      [|discriminate].
    apply andb_true_iff in Live as (Both&_);apply andb_true_iff in Both as (Bt&Rw).
    apply Nat.eqb_eq in Bt,Rw. injection Hit as E.
    assert (py=phase /\ y=r) as (P0&Y0) by lia.
    subst;repeat split;try reflexivity;lia. }
  destruct ((n <? active) && Nat.eqb py phase) eqn:Active.
  - apply andb_true_iff in Active as (B0&P0);apply Nat.ltb_lt in B0;apply Nat.eqb_eq in P0;subst py.
    eapply Lands;[exact Run|]. apply wcf_fold_value;[|intros ep w E W;apply (proj2 (proj2 (From ep w E W)))].
    apply in_map_iff. exists (wcf_bulk_epoch batches n (c/8) phase y (fun ch k=>words n ch y k)). split.
    + rewrite (wcf_epoch_at batches n (c/8) phase y _ n c phase y x N C P Y X).
      rewrite !Nat.eqb_refl. cbn [andb]. unfold bulk_inside.
      replace (c / 8 * 8 <=? c) with true by (symmetry;apply Nat.leb_le;pose proof (Nat.div_mod_eq c 8);lia).
      replace (c-c/8*8 <? 8) with true by
        (symmetry;apply Nat.ltb_lt;pose proof (Nat.div_mod_eq c 8);pose proof (Nat.mod_upper_bound c 8 ltac:(lia));lia).
      reflexivity.
    + unfold wcf_bulk_program;apply in_flat_map;exists n;split;[apply in_seq;lia|].
      apply in_flat_map;exists y;split;[apply in_seq;lia|].
      apply in_map_iff;exists (c/8);split;[reflexivity|]. apply in_seq;split;[lia|apply Nat.Div0.div_lt_upper_bound;lia].
  - eapply Clips;[exact Run|]. destruct (bulk_stored _ _) as [w|] eqn:Stored;[|reflexivity].
    apply bulk_stored_some in Stored as (e&E&Hit).
    destruct (From e w E Hit) as (A0&P0&_).
    rewrite (proj2 (Nat.ltb_lt n active) A0),P0,Nat.eqb_refl in Active;discriminate.
Qed.
