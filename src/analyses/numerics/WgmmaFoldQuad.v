(** The quad's first butterfly compares lanes 0/1 and 2/3; the
    second compares their winners in lane 0. Both the value and the
    channel travel through the shuffles. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Floats.SpecFloat
  Structures.Orders Structures.OrdersEx Structures.GenericMinMax Sorting.Permutation Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
From Kcert.Spec.numerics Require Import PolicySelection.
From Kcert.Analyses.numerics Require Import WgmmaFoldOrders.
From Kcert.Analyses.wgmma Require Import WgmmaQuadRankOrder.
Import ListNotations.
Open Scope nat_scope.

(** A key for the very same comparison as [SFcompare]. NaNs precede
    negative infinity. Both zero encodings have the same numerical
    key, so the channel index breaks their tie. *)
Local Definition rank (v : spec_float) : FloatRank.t :=
  match v with
  | S754_nan => (0,(0,0))
  | S754_infinity true => (1,(0,0))
  | S754_finite true m e => (2,(-e,-Z.pos m))
  | S754_zero _ => (3,(0,0))
  | S754_finite false m e => (4,(e,Z.pos m))
  | S754_infinity false => (5,(0,0))
  end%Z.

Local Definition decoded w :=
  if floating_raw_validb Binary32 w then floating_compute_decode Binary32 w else S754_nan.

Local Lemma ordered_compare a b :
  policy_compare FloatOrderedLessEqual a b =
  floating_compare_result FloatOrderedLessEqual (SFcompare (decoded a) (decoded b)).
Proof.
  unfold policy_compare,floating_compute_compare,decoded.
  destruct (floating_raw_validb Binary32 a), (floating_raw_validb Binary32 b);
    cbn [andb]; try reflexivity; destruct (floating_compute_decode Binary32 a); reflexivity.
Qed.

(** [Eq] covers all NaN/NaN pairs. Using the index even there
    preserves the first NaN payload. *)
Definition wfold_quad_compare (a b : spec_float) :=
  match a,b with
  | S754_nan,S754_nan => Eq
  | S754_nan,_ => Lt
  | _,S754_nan => Gt
  | _,_ => match SFcompare a b with Some c => c | None => Eq end
  end.

Local Lemma ranked_compare a b :
  FloatRank.compare (rank a) (rank b) = wfold_quad_compare a b.
Proof.
  destruct a as [[]|[]| |[] m e], b as [[]|[]| |[] n f];
    try reflexivity.
  unfold FloatRank.compare,ExponentMantissa.compare,rank,wfold_quad_compare.
  cbn [fst snd SFcompare]. change (Z.compare 2 2) with Eq.
  change (match Z.compare (-e) (-f) with Eq => Z.compare (-Z.pos m) (-Z.pos n) | c => c end = match Z.compare e f with Eq => CompOpp (Pos.compare m n) | Lt => Gt | Gt => Lt end).
  rewrite !Z.compare_opp.
  pose proof (Z.compare_antisym e f) as E. pose proof (Pos.compare_antisym m n) as M.
  change (Z.compare (Z.pos n) (Z.pos m)) with (Pos.compare n m).
  destruct (Z.compare e f), (Z.compare f e); try discriminate;
    destruct (Pos.compare m n), (Pos.compare n m); reflexivity || discriminate.
Qed.

(** Zero denotes the +inf seed, and channel k has ordinal S k. Only
    relative index order is used. [word] includes the seed at zero. *)
Definition wfold_quad_pick (word:nat->Z) i j :=
  match wfold_quad_compare (decoded (word i)) (decoded (word j)) with
  | Lt => i | Gt => j | Eq => if i <=? j then i else j
  end.

Local Definition key (word:nat->Z) i : IndexedRank.t := (rank (decoded (word i)),i).

Local Lemma pick_key word i j :
  key word (wfold_quad_pick word i j) = RankMin.min (key word i) (key word j).
Proof.
  change (key word (wfold_quad_pick word i j) =
    match (match FloatRank.compare (rank (decoded (word i))) (rank (decoded (word j))) with
           | Eq => Nat.compare i j | c => c end) with
    | Gt => key word j | _ => key word i end).
  unfold wfold_quad_pick. rewrite ranked_compare.
  destruct (wfold_quad_compare _ _); try reflexivity.
  destruct (Nat.compare_spec i j); destruct (Nat.leb_spec i j); try reflexivity; lia.
Qed.

Local Lemma key_index word i j : IndexedRank.eq (key word i) (key word j) -> i=j.
Proof. intros [_ E]; exact E. Qed.

Local Lemma pick_assoc word i j k :
  wfold_quad_pick word i (wfold_quad_pick word j k) =
  wfold_quad_pick word (wfold_quad_pick word i j) k.
Proof. apply (key_index word); rewrite !pick_key; apply RankLaws.min_assoc. Qed.
Local Lemma pick_comm word i j :
  wfold_quad_pick word i j = wfold_quad_pick word j i.
Proof. apply (key_index word); rewrite !pick_key; apply RankLaws.min_comm. Qed.
Local Lemma pick_id word i : wfold_quad_pick word i i = i.
Proof. apply (key_index word); rewrite pick_key; apply RankLaws.min_id. Qed.

Local Lemma float_self (v:spec_float) :
  SFcompare v v = match v with S754_nan=>None | _=>Some Eq end.
Proof.
  destruct v as [[]|[]| |[] m e]; try reflexivity;
    cbn [SFcompare]; rewrite Z.compare_refl;
    change (Pos.compare_cont Eq m m) with (Pos.compare m m);
    rewrite Pos.compare_refl; reflexivity.
Qed.

Local Lemma pick_in_order word i j : i<=j ->
  word (wfold_quad_pick word i j) = wfold_min (word i) (word j).
Proof.
  intros H. unfold wfold_quad_pick,wfold_min. rewrite !ordered_compare,float_self.
  rewrite (proj2 (Nat.leb_le i j) H).
  destruct (decoded (word i)) as [[]|[]| |[] m e],
           (decoded (word j)) as [[]|[]| |[] n f];
    cbn [wfold_quad_compare SFcompare floating_compare_result]; try reflexivity;
    destruct (Z.compare e f); try reflexivity;
    destruct (Pos.compare_cont Eq m n); reflexivity.
Qed.

Definition wfold_quad_channel q t := 8*(t/2)+2*q+t mod 2.
Definition wfold_quad_register r t := 4*(t/2)+2*r+t mod 2.

Lemma wfold_quad_layout thread r t : r<2 -> t<32 ->
  let reg:=wfold_quad_register r t in
  reg<wg_d_registers 128 /\
  wg_d_col thread reg=wfold_quad_channel (thread mod 4) t /\
  wg_d_row thread reg=16*(thread/32)+(thread mod 32)/4+8*r.
Proof.
  intros R T reg.
  assert (Tmod:t mod 2<2) by (apply Nat.mod_upper_bound; lia).
  assert (Tdiv:t/2<16) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Reg:reg=4*(t/2)+2*r+t mod 2) by reflexivity.
  assert (J:t/2=reg/4) by (apply Nat.div_unique with (r:=2*r+t mod 2); lia).
  assert (H:2*(t/2)+r=reg/2) by (apply Nat.div_unique with (r:=t mod 2); lia).
  assert (E:t mod 2=reg mod 2) by (apply Nat.mod_unique with (q:=2*(t/2)+r); lia).
  assert (Row:r=(2*(t/2)+r) mod 2) by (apply Nat.mod_unique with (q:=t/2); lia).
  unfold wg_d_registers,wg_d_col,wg_d_row,wfold_quad_channel.
  rewrite <-J,<-H,<-E,<-Row. change (128/2) with 64. lia.
Qed.

Definition wfold_quad_words (lane:nat->Z) i :=
  match i with 0=>wfold_pos_inf | S k=>lane k end.
Definition wfold_quad_sites q := map (wfold_quad_channel q) (seq 0 32).
Definition wfold_quad_partial lane q :=
  fold_left (wfold_quad_pick (wfold_quad_words lane)) (map S (wfold_quad_sites q)) 0.
Definition wfold_quad_min lane :=
  let word:=wfold_quad_words lane in
  let pick:=wfold_quad_pick word in
  let partial:=wfold_quad_partial lane in
  word (pick (pick (partial 0) (partial 1)) (pick (partial 2) (partial 3))).

Local Lemma pick_shift word xs a b :
  fold_left (wfold_quad_pick word) xs (wfold_quad_pick word a b) =
  wfold_quad_pick word a (fold_left (wfold_quad_pick word) xs b).
Proof.
  revert a b; induction xs as [|v xs IH]; intros; [reflexivity|].
  cbn [fold_left]. rewrite <-pick_assoc. apply IH.
Qed.

Local Lemma pick_union word xs ys :
  wfold_quad_pick word (fold_left (wfold_quad_pick word) xs 0)
                       (fold_left (wfold_quad_pick word) ys 0) =
  fold_left (wfold_quad_pick word) (xs++ys) 0.
Proof.
  rewrite fold_left_app, <-pick_shift. f_equal.
  rewrite pick_comm, <-pick_shift, pick_id. reflexivity.
Qed.

Local Lemma pick_permutation word xs ys : Permutation xs ys ->
  forall i, fold_left (wfold_quad_pick word) xs i=fold_left (wfold_quad_pick word) ys i.
Proof.
  induction 1; intros i; cbn [fold_left]; auto.
  - rewrite <-!pick_assoc,(pick_comm word y x). reflexivity.
  - now rewrite IHPermutation1,IHPermutation2.
Qed.

Local Lemma quad_partition :
  Permutation ((wfold_quad_sites 0++wfold_quad_sites 1)++
               (wfold_quad_sites 2++wfold_quad_sites 3)) (seq 0 128).
Proof.
  set (sites:=(wfold_quad_sites 0++wfold_quad_sites 1)++
              (wfold_quad_sites 2++wfold_quad_sites 3)).
  assert (Coverage: forallb (fun k=>existsb (Nat.eqb k) sites) (seq 0 128)=true)
    by (vm_compute; reflexivity).
  symmetry. apply NoDup_Permutation_bis; [apply seq_NoDup|reflexivity|].
  intros k InRange. apply (proj1 (forallb_forall _ _) Coverage) in InRange.
  apply existsb_exists in InRange as [j [Member Eq]]. now apply Nat.eqb_eq in Eq; subst.
Qed.

Local Lemma pick_operand word i j : wfold_quad_pick word i j=i \/ wfold_quad_pick word i j=j.
Proof.
  unfold wfold_quad_pick. destruct (wfold_quad_compare _ _); [destruct (i<=?j)| |]; auto.
Qed.

Local Lemma pick_source lane n :
  let word:=wfold_quad_words lane in
  let acc:=fold_left (wfold_quad_pick word) (map S (seq 0 n)) 0 in
  acc<=n /\ word acc=wfold_indexed (fun k a => wfold_min a (lane k)) wfold_pos_inf n.
Proof.
  intros word. induction n as [|n [Bound IH]]; [split; reflexivity|].
  rewrite seq_S,map_app,fold_left_app. cbn [map fold_left wfold_indexed Nat.add].
  set (i:=fold_left _ _ 0) in *.
  split.
  - destruct (pick_operand word i (S n)); lia.
  - rewrite pick_in_order by lia. now rewrite IH.
Qed.

(** With lower-index tie breaking between two NaNs as well, this
    equality holds even for distinct NaN payloads and infinities. *)
Theorem wfold_quad_min_source lane :
  wfold_quad_min lane =
  wfold_indexed (fun k acc => wfold_min acc (lane k)) wfold_pos_inf 128.
Proof.
  unfold wfold_quad_min,wfold_quad_partial. rewrite !pick_union, <-!map_app.
  rewrite (pick_permutation _ _ _ (Permutation_map S quad_partition)).
  exact (proj2 (pick_source lane 128)).
Qed.

(** ** Groups of channels (#1064 on the pair route, #1065)
    With [n] groups of [128/n] channels, group [a] holds the channels [a*(128/n) + k], [k < 128/n]. A thread's
    32 channel registers of a pixel row split [32/n] per group: register slot [t] of group [a] is
    [a*(32/n) <= t < (a+1)*(32/n)], whose channel [wfold_quad_channel q t] lies in group [a]. The group's lane is
    numbered locally ([k] is channel [a*(128/n) + k]), and the quad combine is the one of [wfold_quad_min] over the
    group's local ordinals. For [n = 1] the group is every channel; for [n = 2] the parity halves of the pair route. *)
Definition wfold_quad_group_sites n a q :=
  map (fun t=>wfold_quad_channel q t-a*(128/n)) (seq (a*(32/n)) (32/n)).
Definition wfold_quad_group_partial n a lane q :=
  fold_left (wfold_quad_pick (wfold_quad_words lane)) (map S (wfold_quad_group_sites n a q)) 0.
Definition wfold_quad_group_min n a lane :=
  let word:=wfold_quad_words lane in
  let pick:=wfold_quad_pick word in
  let partial:=wfold_quad_group_partial n a lane in
  word (pick (pick (partial 0) (partial 1)) (pick (partial 2) (partial 3))).

Local Lemma group_partition n a : (n=1 \/ n=2) -> a<n ->
  Permutation ((wfold_quad_group_sites n a 0++wfold_quad_group_sites n a 1)++
               (wfold_quad_group_sites n a 2++wfold_quad_group_sites n a 3)) (seq 0 (128/n)).
Proof.
  intros N A. symmetry. apply NoDup_Permutation_bis; [apply seq_NoDup| |].
  - unfold wfold_quad_group_sites. rewrite !length_app,!length_map,!length_seq.
    destruct N as [->| ->]; [|]; cbn; lia.
  - assert (Coverage: forallb (fun k=>existsb (Nat.eqb k)
        ((wfold_quad_group_sites n a 0++wfold_quad_group_sites n a 1)++
         (wfold_quad_group_sites n a 2++wfold_quad_group_sites n a 3))) (seq 0 (128/n))=true).
    { destruct N as [->| ->]; [assert (a=0) by lia|assert (a=0 \/ a=1) as [| ] by lia]; subst a;
        vm_compute; reflexivity. }
    intros k InRange. apply (proj1 (forallb_forall _ _) Coverage) in InRange.
    apply existsb_exists in InRange as [j [Member Eq]]. now apply Nat.eqb_eq in Eq; subst.
Qed.

(** Each group's quad combine is its source-order fold, bit for bit, as [wfold_quad_min_source] for all 128. *)
Theorem wfold_quad_group_min_source n a lane : (n=1 \/ n=2) -> a<n ->
  wfold_quad_group_min n a lane =
  wfold_indexed (fun k acc => wfold_min acc (lane k)) wfold_pos_inf (128/n).
Proof.
  intros N A. unfold wfold_quad_group_min,wfold_quad_group_partial. rewrite !pick_union, <-!map_app.
  rewrite (pick_permutation _ _ _ (Permutation_map S (group_partition n a N A))).
  exact (proj2 (pick_source lane (128/n))).
Qed.

(** The group's registers: slot [t] of group [a] is a register of the thread's row whose channel is in group [a],
    at local index [wfold_quad_channel q t - a*(128/n)]. *)
Lemma wfold_quad_group_channel n a q t : (n=1 \/ n=2) -> a<n -> q<4 -> a*(32/n)<=t<(a+1)*(32/n) ->
  a*(128/n)<=wfold_quad_channel q t<(a+1)*(128/n).
Proof.
  intros N A Q T. unfold wfold_quad_channel.
  assert (Tmod:t mod 2<2) by (apply Nat.mod_upper_bound; lia).
  pose proof (Nat.div_mod t 2 ltac:(lia)) as D.
  destruct N as [->| ->]; change (128/1) with 128 in *; change (32/1) with 32 in *;
    change (128/2) with 64 in *; change (32/2) with 16 in *; lia.
Qed.

(** ** The quad chain: an ordered fold carried across the quad (#1093, the channel softmax of L2 #91)
    A fold whose step is not associative (the source's sum of exponentials, an FP32 addition) cannot use the
    butterfly combine. The chain keeps the source order instead: it visits the blocks [j < blocks] of 8 channels,
    in each block the quad lanes [q < 4] in increasing order and in each lane its two slots [2 j + e], [e < 2],
    whose channel is [wfold_quad_channel q (2 j + e) = 8 j + 2 q + e]. In the kernel, step [(j, q)] is computed by
    every lane of the quad on its own slots and the accumulator of lane [q] is then broadcast to the quad
    ([shfl.sync.idx]), so after the last step every lane holds the chain. The lane function is over local
    ordinals: for [n] channel groups, group [a]'s slot [16 a + 2 j + e] has local channel [8 j + 2 q + e]. *)
Definition wfold_chain_steps blocks :=
  flat_map (fun j=>flat_map (fun q=>map (fun e=>(j,q,e)) (seq 0 2)) (seq 0 4)) (seq 0 blocks).
Definition wfold_quad_chain {A} blocks (step:A->Z->A) (seed:A) (lane:nat->Z) :=
  fold_left (fun acc (jqe:nat*nat*nat)=>let '(j,q,e):=jqe in step acc (lane (wfold_quad_channel q (2*j+e))))
    (wfold_chain_steps blocks) seed.

Local Lemma chain_block_channels j :
  map (fun jqe:nat*nat*nat=>let '(j,q,e):=jqe in wfold_quad_channel q (2*j+e))
    (flat_map (fun q=>map (fun e=>(j,q,e)) (seq 0 2)) (seq 0 4)) = seq (8*j) 8.
Proof.
  unfold wfold_quad_channel. cbn [seq flat_map map app].
  assert (D0:(2*j+0)/2=j) by (symmetry;apply Nat.div_unique with (r:=0);lia).
  assert (D1:(2*j+1)/2=j) by (symmetry;apply Nat.div_unique with (r:=1);lia).
  assert (M0:(2*j+0) mod 2=0) by (symmetry;apply Nat.mod_unique with (q:=j);lia).
  assert (M1:(2*j+1) mod 2=1) by (symmetry;apply Nat.mod_unique with (q:=j);lia).
  rewrite D0,D1,M0,M1. cbn [seq]. repeat match goal with |- (_ :: _ = _ :: _) => f_equal end. all: lia.
Qed.

Local Lemma chain_channels blocks :
  map (fun jqe:nat*nat*nat=>let '(j,q,e):=jqe in wfold_quad_channel q (2*j+e)) (wfold_chain_steps blocks) =
  seq 0 (8*blocks).
Proof.
  induction blocks as [|b IH];[reflexivity|].
  unfold wfold_chain_steps in *. rewrite (seq_S b 0),flat_map_app,map_app,IH. cbn [flat_map]. rewrite app_nil_r.
  rewrite chain_block_channels. replace (8*S b) with (8*b+8) by lia. rewrite seq_app. cbn [Nat.add]. reflexivity.
Qed.

Local Lemma fold_left_seq_indexed {A} (step:A->Z->A) seed (lane:nat->Z) n :
  fold_left (fun acc k=>step acc (lane k)) (seq 0 n) seed = wfold_indexed (fun k acc=>step acc (lane k)) seed n.
Proof.
  induction n as [|n IH];[reflexivity|]. rewrite seq_S,fold_left_app,IH. reflexivity.
Qed.

(** The chain is the source-order fold of its [8 * blocks] lanes, bit for bit, for every step. *)
Theorem wfold_quad_chain_source {A} blocks (step:A->Z->A) seed lane :
  wfold_quad_chain blocks step seed lane = wfold_indexed (fun k acc=>step acc (lane k)) seed (8*blocks).
Proof.
  unfold wfold_quad_chain. rewrite <-fold_left_seq_indexed,<-chain_channels.
  generalize (wfold_chain_steps blocks) seed. intros steps. induction steps as [|[[j q] e] rest IH];
    intros acc;[reflexivity|]. cbn [map fold_left]. apply IH.
Qed.
