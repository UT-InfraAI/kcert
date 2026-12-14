(** Register-A (RS) operand geometry of the direct TF32-RNE WGMMA GEMM (#1384).

    The MN-major operand X ([K, P] words, P contiguous) lands through an FP32
    tiled map in four SW128 boxes of 32 P-columns by 32 K-rows per 128-row
    stage slot. Each consumer thread loads its m64k8 A fragments
    ([wg_a_row], [wg_a_col], spec/machine/WgmmaTf32Contraction.v) as word
    pairs and rounds each word with the integer RNE graph. A warpgroup's
    WGMMA row [rho] reads physical X row [wra_perm rho]: the two rows of a
    thread are adjacent (one vector load, one vector store), and the chunks of
    a warp spread its loads over every bank. The facts below are the plan-level
    side of the printer: the permutation is a bijection with adjacent pairs,
    each printed fragment word address is the SW128 box byte of the element
    the fragment holds, and the rounding graph is [tf32_rne_word] on the
    admitted operand words. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import TmaTfloat32Rne.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction OrderedTileGemm.
Import ListNotations.
Open Scope nat_scope.

(** ** Row permutation *)
Definition wra_chunk (warp g:nat) := (if Nat.odd warp then 2 else 0) + (g/2) mod 2 + 4*(g/4).
Definition wra_perm (rho:nat) :=
  let w:=rho/16 in let r:=rho mod 16 in let g:=r mod 8 in
  (w/2)*32 + wra_chunk w g*4 + 2*(g mod 2) + r/8.
Definition wra_perm_inv (p:nat) :=
  let box:=p/32 in let c:=(p mod 32)/4 in let j:=p mod 4 in
  let odd:=(c/2) mod 2 in let idx:=c mod 2 + 2*(c/4) in
  (box*2+odd)*16 + (idx*2 + j/2) + 8*(j mod 2).

Definition wra_perm_checkb :=
  forallb (fun rho=>(wra_perm rho<?64) && Nat.eqb (wra_perm_inv (wra_perm rho)) rho &&
    (if rho mod 16<?8 then Nat.eqb (wra_perm (rho+8)) (wra_perm rho+1) && Nat.even (wra_perm rho) else true))
    (seq 0 64).
Lemma wra_perm_checkb_true : wra_perm_checkb=true.
Proof. vm_compute;reflexivity. Qed.

Theorem wra_perm_bijective : forall rho,rho<64 ->
  wra_perm rho<64 /\ wra_perm_inv (wra_perm rho)=rho.
Proof.
  intros rho Rho.
  pose proof wra_perm_checkb_true as Check;unfold wra_perm_checkb in Check.
  rewrite forallb_forall in Check.
  specialize (Check rho ltac:(apply in_seq;lia)).
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[Lt Inv] _].
  apply Nat.ltb_lt in Lt;apply Nat.eqb_eq in Inv;auto.
Qed.

Theorem wra_perm_pair : forall rho,rho<64 -> rho mod 16<8 ->
  wra_perm (rho+8)=wra_perm rho+1 /\ Nat.even (wra_perm rho)=true.
Proof.
  intros rho Rho Low.
  pose proof wra_perm_checkb_true as Check;unfold wra_perm_checkb in Check.
  rewrite forallb_forall in Check.
  specialize (Check rho ltac:(apply in_seq;lia)).
  apply Nat.ltb_lt in Low;rewrite Low in Check.
  repeat rewrite andb_true_iff in Check.
  destruct Check as [_ [Pair Even]].
  apply Nat.eqb_eq in Pair;auto.
Qed.

(** Every physical row of a warpgroup is read by exactly one WGMMA row. *)
Theorem wra_perm_onto : forall p,p<64 -> exists rho,rho<64 /\ wra_perm rho=p.
Proof.
  assert (Check:forallb (fun p=>(wra_perm_inv p<?64) && Nat.eqb (wra_perm (wra_perm_inv p)) p) (seq 0 64)=true)
    by (vm_compute;reflexivity).
  intros p P.
  rewrite forallb_forall in Check.
  specialize (Check p ltac:(apply in_seq;lia)).
  apply andb_true_iff in Check as [Lt Eq].
  apply Nat.ltb_lt in Lt;apply Nat.eqb_eq in Eq.
  exists (wra_perm_inv p);auto.
Qed.

(** ** Fragment addresses
    The X slot of a stage: box [p/32] at [4096*(p/32)] bytes, K row [k] at
    [128*k], its 16-byte chunk [(p mod 32)/4] swizzled by [k mod 8]. *)
Definition wra_x_byte (p k:nat) :=
  (p/32)*4096 + k*128 + Nat.lxor ((p mod 32)/4) (k mod 8)*16 + (p mod 4)*4.

(** The printed per-thread base (consumer [j], thread [t], K half [h]) in
    32-bit words, and its K-step offset of [256] words. *)
Definition wra_thread_word (j t h:nat) :=
  let warp:=t/32 in let g:=(t mod 32)/4 in let kq:=t mod 4+4*h in
  j*2048 + (warp/2)*1024 + kq*32 + Nat.lxor (wra_chunk warp g) kq*4 + (g mod 2)*2.
Definition wra_fragment_word (j t step i:nat) := wra_thread_word j t (i/2) + 256*step + i mod 2.

(** The coordinates of the element a fragment register holds, checked on
    every consumer, thread and register (small values only). *)
Definition wra_coordinate_checkb :=
  forallb (fun j=>forallb (fun t=>forallb (fun i=>
    let p:=64*j+wra_perm (wg_a_row t i) in let warp:=t/32 in let g:=(t mod 32)/4 in
    Nat.eqb (p/32) (2*j+warp/2) && Nat.eqb ((p mod 32)/4) (wra_chunk warp g) &&
    Nat.eqb (p mod 4) (2*(g mod 2)+i mod 2) && Nat.eqb (wg_a_col t i) (t mod 4+4*(i/2)))
    (seq 0 4)) (seq 0 128)) (seq 0 2).
Lemma wra_coordinate_checkb_true : wra_coordinate_checkb=true.
Proof. vm_compute;reflexivity. Qed.

(** Register [i] of thread [t] at K step [step] of consumer [j] is loaded from
    the box byte of X element (row [64 j + perm (wg_a_row t i)], K
    [8 step + wg_a_col t i]): the fragment element the RS form multiplies. *)
Theorem wra_fragment_address : forall j t step i,j<2 -> t<128 -> i<4 ->
  4*wra_fragment_word j t step i=wra_x_byte (64*j+wra_perm (wg_a_row t i)) (8*step+wg_a_col t i).
Proof.
  intros j t step i J T I.
  pose proof wra_coordinate_checkb_true as Check;unfold wra_coordinate_checkb in Check.
  rewrite forallb_forall in Check;specialize (Check j ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Check;specialize (Check t ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Check;specialize (Check i ltac:(apply in_seq;lia)).
  cbv zeta in Check. repeat rewrite andb_true_iff in Check.
  destruct Check as [[[Box Chunk] Word] Col]. apply Nat.eqb_eq in Box,Chunk,Word,Col.
  unfold wra_x_byte,wra_fragment_word,wra_thread_word. cbv zeta.
  rewrite Box,Chunk,Word,Col.
  assert (Kq:t mod 4+4*(i/2)<8) by (pose proof (Nat.mod_upper_bound t 4 ltac:(lia));
    assert (i/2<2) by (apply Nat.Div0.div_lt_upper_bound;lia);lia).
  assert (KM:(8*step+(t mod 4+4*(i/2))) mod 8=t mod 4+4*(i/2)).
  { replace (8*step+(t mod 4+4*(i/2))) with (t mod 4+4*(i/2)+step*8) by lia.
    rewrite Nat.Div0.mod_add. apply Nat.mod_small;exact Kq. }
  rewrite KM. lia.
Qed.

(** The epilogue's physical rows: register pair [(4 c + 2 h + e)] of thread
    [t] belongs to WGMMA row [16 warp + g + 8 h], that is physical row
    [wra_row_base t + h] of the consumer's 64 rows. *)
Definition wra_row_base (t:nat) :=
  let warp:=t/32 in let g:=(t mod 32)/4 in (warp/2)*32 + wra_chunk warp g*4 + 2*(g mod 2).
Theorem wra_row_base_perm : forall t h,t<128 -> h<2 ->
  wra_perm (16*(t/32)+(t mod 32)/4+8*h)=wra_row_base t+h.
Proof.
  assert (Check:forallb (fun t=>forallb (fun h=>
    Nat.eqb (wra_perm (16*(t/32)+(t mod 32)/4+8*h)) (wra_row_base t+h)) (seq 0 2)) (seq 0 128)=true)
    by (vm_compute;reflexivity).
  intros t h T H.
  rewrite forallb_forall in Check;specialize (Check t ltac:(apply in_seq;lia)).
  rewrite forallb_forall in Check;specialize (Check h ltac:(apply in_seq;lia)).
  apply Nat.eqb_eq in Check;exact Check.
Qed.

(** ** Triangular masks (#14, #15)
    A masked NN source keeps C[r][c] by [gt_keepb mask r c]; the kernel's
    D[p][q] is C[q][p]. A CTA tile of P rows [p0, p0+128) and Q columns
    [q0, q0+256) is a zero tile when the mask drops all its outputs. *)
Definition wra_zero_tileb (mask:gt_mask_kind) (p0 q0:nat) :=
  match mask with
  | GtMaskNone=>false
  | GtMaskUpper=>p0+128 <=? q0
  | GtMaskLower=>q0+256 <=? p0 end.

Theorem wra_zero_tile_dropped : forall mask p0 q0 p q,wra_zero_tileb mask p0 q0=true ->
  p0<=p<p0+128 -> q0<=q<q0+256 -> gt_keepb mask q p=false.
Proof.
  intros [| |] p0 q0 p q Zero P Q;simpl in *;[discriminate| |];apply Nat.leb_le in Zero;apply Nat.leb_gt;lia.
Qed.

(** The epilogue's pair predicate: [cmpi uge p, q] (upper) or [cmpi ule p, q]
    (lower) is [gt_keepb mask q p]. *)
Definition wra_keep_pairb (mask:gt_mask_kind) (p q:nat) :=
  match mask with GtMaskLower=>p <=? q | _=>q <=? p end.
Theorem wra_keep_pair_source : forall mask p q,mask<>GtMaskNone ->
  wra_keep_pairb mask p q=gt_keepb mask q p.
Proof. intros [| |] p q Masked;[contradiction|reflexivity|reflexivity]. Qed.

(** ** Triangular tile order
    A persistent CTA visits pair [k] (two 128-row P tiles of row group [g]
    and Q column group [c]). The masked route lists the [R C] pairs with the
    nonzero ones first, column by column, so a CTA's share of real work is
    balanced, then the zero pairs, whose tiles only publish +0. A pair is
    nonzero exactly when neither of its tiles is a zero tile
    ([wra_pair_nonzero_tiles]). [wra_tri_orderb] is evaluated at admission
    for the bound [R] and [C]; [wra_tri_order_sound] makes the listing a
    duplicate-free cover of the pairs in which the first
    [wra_tri_pairs] entries are exactly the nonzero ones. *)
Definition wra_pair_nonzerob (mask:gt_mask_kind) (g c:nat) :=
  match mask with GtMaskUpper=>c <=? g | GtMaskLower=>g <=? c | GtMaskNone=>true end.
Definition wra_tri_count (mask:gt_mask_kind) (R c:nat) :=
  match mask with GtMaskUpper=>R-c | GtMaskLower=>Nat.min (c+1) R | GtMaskNone=>R end.
Fixpoint wra_prefix (f:nat->nat) (c:nat) := match c with 0=>0 | S c'=>wra_prefix f c'+f c' end.
Definition wra_tri_offset mask R c := wra_prefix (wra_tri_count mask R) c.
Definition wra_tri_zero_offset mask R c := wra_prefix (fun c'=>R-wra_tri_count mask R c') c.
Definition wra_tri_pairs mask R C := wra_tri_offset mask R C.
(** The column of entry [k] of a listing with column starts [offset]: the
    number of later columns [c' in [1, C)] whose start is at most [k], and
    that column's start. *)
Definition wra_tri_column (offset:nat->nat) (C k:nat) : nat*nat :=
  fold_left (fun acc c'=>if offset c'<=?k then (fst acc+1,offset c') else acc) (seq 1 (C-1)) (0,0).
Definition wra_tri_pair mask R C k : nat*nat :=
  let n:=wra_tri_pairs mask R C in
  if k<?n then
    let '(c,start):=wra_tri_column (wra_tri_offset mask R) C k in let d:=k-start in
    ((match mask with GtMaskLower=>d | _=>c+d end),c)
  else
    let z:=k-n in let '(c,start):=wra_tri_column (wra_tri_zero_offset mask R) C z in let d:=z-start in
    ((match mask with GtMaskLower=>c+1+d | _=>d end),c).
Fixpoint wra_nodupb (l:list (nat*nat)) := match l with
  | []=>true
  | x::rest=>negb (existsb (fun y=>Nat.eqb (fst x) (fst y) && Nat.eqb (snd x) (snd y)) rest) && wra_nodupb rest end.
Definition wra_tri_orderb mask R C :=
  forallb (fun k=>let '(g,c):=wra_tri_pair mask R C k in (g<?R) && (c<?C) &&
    Bool.eqb (k<?wra_tri_pairs mask R C) (wra_pair_nonzerob mask g c)) (seq 0 (R*C)) &&
  wra_nodupb (map (wra_tri_pair mask R C) (seq 0 (R*C))).

Lemma wra_nodupb_sound : forall l,wra_nodupb l=true -> NoDup l.
Proof.
  induction l as [|[a b] rest IH];simpl;intros Check;[constructor|].
  apply andb_true_iff in Check as [Fresh Rest].
  constructor;[|exact (IH Rest)].
  intros Member. apply negb_true_iff in Fresh.
  assert (Found:existsb (fun y=>Nat.eqb a (fst y) && Nat.eqb b (snd y)) rest=true).
  { apply existsb_exists. exists (a,b). split;[exact Member|simpl;now rewrite !Nat.eqb_refl]. }
  rewrite Found in Fresh;discriminate.
Qed.

Theorem wra_tri_order_sound : forall mask R C,wra_tri_orderb mask R C=true ->
  (forall k,k<R*C -> fst (wra_tri_pair mask R C k)<R /\ snd (wra_tri_pair mask R C k)<C /\
     (k<wra_tri_pairs mask R C <->
      wra_pair_nonzerob mask (fst (wra_tri_pair mask R C k)) (snd (wra_tri_pair mask R C k))=true)) /\
  NoDup (map (wra_tri_pair mask R C) (seq 0 (R*C))).
Proof.
  intros mask R C Check;unfold wra_tri_orderb in Check;apply andb_true_iff in Check as [Each Distinct].
  split;[|exact (wra_nodupb_sound _ Distinct)].
  intros k K. rewrite forallb_forall in Each. specialize (Each k ltac:(apply in_seq;lia)).
  destruct (wra_tri_pair mask R C k) as [g c]. simpl.
  repeat rewrite andb_true_iff in Each. destruct Each as [[G Cc] Same].
  apply Nat.ltb_lt in G,Cc. split;[exact G|split;[exact Cc|]].
  apply Bool.eqb_prop in Same. rewrite <- Same. split;intros H;[now apply Nat.ltb_lt|now apply Nat.ltb_lt in H].
Qed.

(** A pair is nonzero exactly when neither of its two tiles (P rows from
    [256 g + 128 rank], Q columns from [256 c]) is a zero tile. *)
Theorem wra_pair_nonzero_tiles : forall mask g c rank,mask<>GtMaskNone -> rank<2 ->
  wra_pair_nonzerob mask g c=negb (wra_zero_tileb mask (256*g+128*rank) (256*c)).
Proof.
  intros [| |] g c rank Masked Rank;[contradiction| |];unfold wra_pair_nonzerob,wra_zero_tileb.
  - destruct (Nat.leb_spec c g) as [H|H];symmetry.
    + apply negb_true_iff,Nat.leb_gt;lia.
    + apply negb_false_iff,Nat.leb_le;lia.
  - destruct (Nat.leb_spec g c) as [H|H];symmetry.
    + apply negb_true_iff,Nat.leb_gt;lia.
    + apply negb_false_iff,Nat.leb_le;lia.
Qed.

(** ** The NT transpose (#16)
    The transpose launch moves one 64 x 64 tile of A [K, M] per block: in
    phase 1 thread [t] reads, for [i < 4], the 4 words of row [r] at columns
    [4 c4 + j] (idx = t + 256 i, r = idx / 16, c4 = idx mod 16) into tile
    cell [(r, 4 c4 + j)]; in phase 2 it gathers cells [(4 r4 + j, c)]
    (c = idx / 16, r4 = idx mod 16) and stores them as 4 contiguous words of W
    row [c0 + c] at column [r0 + 4 r4 + j]. Both phases cover the tile's
    cells exactly once, so W [m K + k] = A [k M + m] for every word of the
    tile. *)
Definition wra_tr_phase1 (t i j:nat) := let idx:=t+256*i in (idx/16,4*(idx mod 16)+j).
Definition wra_tr_phase2 (t i j:nat) := let idx:=t+256*i in (4*(idx mod 16)+j,idx/16).
Definition wra_tr_cells (f:nat->nat->nat->nat*nat) :=
  flat_map (fun t=>flat_map (fun i=>map (fun j=>f t i j) (seq 0 4)) (seq 0 4)) (seq 0 256).
Definition wra_tr_coverb (f:nat->nat->nat->nat*nat) :=
  let cells:=wra_tr_cells f in
  Nat.eqb (length cells) 4096 && forallb (fun rc=>(fst rc<?64) && (snd rc<?64)) cells && wra_nodupb cells.
Lemma wra_tr_cover_true : wra_tr_coverb wra_tr_phase1=true /\ wra_tr_coverb wra_tr_phase2=true.
Proof. split;vm_compute;reflexivity. Qed.

(** Each phase visits every tile cell exactly once: 4096 distinct cells of
    the 64 x 64 tile. *)
Theorem wra_tr_phases_cover : forall f,f=wra_tr_phase1 \/ f=wra_tr_phase2 ->
  NoDup (wra_tr_cells f) /\ length (wra_tr_cells f)=64*64 /\
  forall rc,In rc (wra_tr_cells f) -> fst rc<64 /\ snd rc<64.
Proof.
  intros f F.
  assert (Check:wra_tr_coverb f=true) by (destruct wra_tr_cover_true;destruct F as [->| ->];assumption).
  unfold wra_tr_coverb in Check. repeat rewrite andb_true_iff in Check.
  destruct Check as [[Length Bounds] Distinct].
  apply Nat.eqb_eq in Length. split;[exact (wra_nodupb_sound _ Distinct)|split;[exact Length|]].
  intros rc Member. rewrite forallb_forall in Bounds. specialize (Bounds rc Member).
  apply andb_true_iff in Bounds as [R C]. apply Nat.ltb_lt in R,C. auto.
Qed.

(** The global words: cell [(r, c)] of block tile [(r0, c0)] is read from A
    word [(r0 + r) M + c0 + c] and written to W word [(c0 + c) K + r0 + r]:
    the same element at its transposed index. *)
Definition wra_tr_a_word (M r0 c0 r c:nat) := (r0+r)*M+(c0+c).
Definition wra_tr_w_word (K r0 c0 r c:nat) := (c0+c)*K+(r0+r).
Theorem wra_tr_transposed : forall M K r0 c0 r c,
  wra_tr_w_word K r0 c0 r c=(c0+c)*K+(r0+r) /\ wra_tr_a_word M r0 c0 r c=(r0+r)*M+(c0+c).
Proof. intros;split;reflexivity. Qed.

(** ** The integer RNE graph
    [w' = (w + 4095 + ((w >> 13) & 1)) & -8192] on 32-bit words, written with
    the wrapping add and the low-bit clear it prints. *)
Open Scope Z_scope.
Definition wra_rne_graph (w:Z) :=
  let x:=(w + 4095 + (w/8192) mod 2) mod 2^32 in x - x mod 8192.

Theorem wra_rne_graph_word : forall w,tma_rne_inputb w=true -> wra_rne_graph w=tf32_rne_word w.
Proof.
  intros w Input;unfold tma_rne_inputb in Input;apply andb_true_iff in Input as [Valid Magnitude].
  apply floating_raw_validb_spec in Valid;change (0<=w<4294967296) in Valid.
  cbn [Z.pow_pos Pos.pow] in Magnitude.
  set (m:=w mod 2147483648) in *.
  change (((m=?0) || ((8388608<=?m)&&(m<?2139090944)))=true) in Magnitude.
  rewrite orb_true_iff,Z.eqb_eq,andb_true_iff,Z.leb_le,Z.ltb_lt in Magnitude.
  assert (MBound:0<=m<2139090944) by (unfold m;destruct Magnitude;[lia|];pose proof (Z.mod_pos_bound w 2147483648);lia).
  set (s:=w/2147483648).
  assert (W:w=2147483648*s+m) by (unfold s,m;apply Z.div_mod;lia).
  assert (S:0<=s<2) by (unfold s;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  set (q:=m/8192). set (r:=m mod 8192).
  assert (M:m=8192*q+r) by (unfold q,r;apply Z.div_mod;lia).
  assert (R:0<=r<8192) by (unfold r;apply Z.mod_pos_bound;lia).
  assert (Q:0<=q) by (unfold q;apply Z.div_pos;lia).
  assert (Shift:w/8192=262144*s+q).
  { rewrite W,M. replace (2147483648*s+(8192*q+r)) with (r+(262144*s+q)*8192) by lia.
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia. }
  assert (Lsb:(w/8192) mod 2=q mod 2).
  { rewrite Shift. replace (262144*s+q) with (q+(131072*s)*2) by lia. rewrite Z.mod_add by lia. reflexivity. }
  set (b:=q mod 2).
  assert (B:0<=b<2) by (unfold b;apply Z.mod_pos_bound;lia).
  unfold wra_rne_graph. rewrite Lsb. fold b.
  assert (NoWrap:(w+4095+b) mod 2^32=w+4095+b).
  { apply Z.mod_small. rewrite W. lia. }
  rewrite NoWrap.
  set (c:=(r+4095+b)/8192).
  assert (C:0<=c<2) by (unfold c;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (Low:(w+4095+b) mod 8192=(r+4095+b) mod 8192).
  { rewrite W,M. replace (2147483648*s+(8192*q+r)+4095+b) with ((r+4095+b)+(262144*s+q)*8192) by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  rewrite Low.
  pose proof (Z.div_mod (r+4095+b) 8192 ltac:(lia)) as D. fold c in D.
  assert (Round:(if (4096<?r) || ((r=?4096) && Z.odd q) then q+1 else q)=q+c).
  { destruct (Z.ltb_spec 4096 r) as [Above|Below].
    - assert (c=1) by (unfold c;symmetry;apply Z.div_unique with (r+4095+b-8192);lia). simpl. lia.
    - destruct (Z.eqb_spec r 4096) as [Tie|NoTie];simpl.
      + assert (c=b) by (unfold c;rewrite Tie;symmetry;apply Z.div_unique with (8191+b-8192*b);lia).
        pose proof (Zmod_odd q) as Odd. fold b in Odd.
        destruct (Z.odd q);lia.
      + assert (c=0) by (unfold c;apply Z.div_small;lia). lia. }
  unfold tf32_rne_word,tf32_rne_magnitude. cbv zeta. change (2^31) with 2147483648. fold m. fold q r.
  rewrite Round. lia.
Qed.

(** ** The irregular NN pad (#1384, L1 #8)
    The padded register-A GEMM reads B' [K', P'] and A' [Q', K'] with
    P' = up N 256, Q' = up M 256, K' = up K 128 and a leading zero block of
    [z = K' - K] words in K: the k order of TF32 eager's kernel puts the K
    residue first, and zero products before it leave the +0 accumulator. *)
Local Open Scope nat_scope.
Definition wra_pad_up (n q:nat) := (n+(q-1))/q*q.

Theorem wra_pad_up_bounds : forall n q,0<q -> n<=wra_pad_up n q<n+q /\ wra_pad_up n q mod q=0.
Proof.
  intros n q Q;unfold wra_pad_up.
  pose proof (Nat.div_mod (n+(q-1)) q ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound (n+(q-1)) q ltac:(lia)) as M.
  split;[nia|]. apply Nat.Div0.mod_mul.
Qed.

(** Thread [t < 256] of a pad block writes columns [t + 256 u + 1024 s],
    [u < 4]: every column exactly once. *)
Theorem wra_pad_column_cover : forall c,exists t u s,t<256 /\ u<4 /\ c=t+256*u+1024*s.
Proof.
  intros c. exists (c mod 256),((c/256) mod 4),(c/1024).
  split;[apply Nat.mod_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|]].
  pose proof (Nat.div_mod c 256 ltac:(lia)) as H1.
  pose proof (Nat.div_mod (c/256) 4 ltac:(lia)) as H2.
  rewrite Nat.Div0.div_div in H2. change (256*4) with 1024 in H2. lia.
Qed.

Theorem wra_pad_column_unique : forall t u s t' u' s',t<256 -> u<4 -> t'<256 -> u'<4 ->
  t+256*u+1024*s=t'+256*u'+1024*s' -> t=t' /\ u=u' /\ s=s'.
Proof. intros;lia. Qed.

(** The source word of A'[q][c] and of B'[r][c] (None: +0). *)
Definition wra_pad_a_source (M K Kp q c:nat) :=
  if (Kp-K<=?c) && (q<?M) then Some (q*K+(c-(Kp-K))) else None.
Definition wra_pad_x_source (K N Kp r c:nat) :=
  if (Kp-K<=?r) && (c<?N) then Some ((r-(Kp-K))*N+c) else None.

Theorem wra_pad_a_source_bound : forall M K Kp q c i,K<=Kp -> c<Kp ->
  wra_pad_a_source M K Kp q c=Some i -> q<M /\ c-(Kp-K)<K /\ i=q*K+(c-(Kp-K)) /\ i<M*K.
Proof.
  intros M K Kp q c i Le C;unfold wra_pad_a_source.
  destruct (Kp-K<=?c) eqn:Z;[|discriminate]. destruct (q<?M) eqn:Q;[|discriminate].
  apply Nat.leb_le in Z;apply Nat.ltb_lt in Q. intros H;injection H as <-.
  assert (L:c-(Kp-K)<K) by lia. repeat split;try lia. nia.
Qed.

Theorem wra_pad_x_source_bound : forall K N Kp r c i,K<=Kp -> r<Kp ->
  wra_pad_x_source K N Kp r c=Some i -> c<N /\ r-(Kp-K)<K /\ i=(r-(Kp-K))*N+c /\ i<K*N.
Proof.
  intros K N Kp r c i Le R;unfold wra_pad_x_source.
  destruct (Kp-K<=?r) eqn:Z;[|discriminate]. destruct (c<?N) eqn:Cn;[|discriminate].
  apply Nat.leb_le in Z;apply Nat.ltb_lt in Cn. intros H;injection H as <-.
  assert (L:r-(Kp-K)<K) by lia. repeat split;try lia. nia.
Qed.

(** The ragged publication stores D'[p][q] at C[q N + p] for [p < N], [q < M]
    only: in bounds and one word per output. *)
Theorem wra_pad_publish_index : forall M N q p,q<M -> p<N -> q*N+p<M*N.
Proof. intros;nia. Qed.

Theorem wra_pad_publish_injective : forall N q p q' p',p<N -> p'<N -> q*N+p=q'*N+p' -> q=q' /\ p=p'.
Proof.
  intros N q p q' p' P P' E.
  assert (Q:q=(q*N+p)/N) by (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  assert (Q':q'=(q'*N+p')/N) by (rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia).
  split;[rewrite Q,Q',E;reflexivity|]. assert (q=q') by (rewrite Q,Q',E;reflexivity). subst;lia.
Qed.

(** ** Split K (#1384, L1 #6)
    The K chunks [g < S CS] go to split [g / CS] at its local chunk
    [g mod CS]; split [s]'s partial is slab [s] of the workspace ([s PQ + i]);
    the reduce thread [t] owns words [4 t .. 4 t + 3]; and the reduce sums the
    slabs in one left fold over s = 0 .. S - 1. *)
Theorem wra_split_chunk_cover : forall S CS g,0<CS -> g<S*CS ->
  g/CS<S /\ g=g/CS*CS+g mod CS /\ g mod CS<CS.
Proof.
  intros S CS g C G. pose proof (Nat.div_mod g CS ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound g CS ltac:(lia)) as M.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|split;[lia|exact M]].
Qed.

Theorem wra_split_chunk_unique : forall CS s l s' l',l<CS -> l'<CS -> s*CS+l=s'*CS+l' -> s=s' /\ l=l'.
Proof. intros CS s l s' l' L L' E. exact (wra_pad_publish_injective CS s l s' l' L L' E). Qed.

Theorem wra_split_slab_index : forall S PQ s i,s<S -> i<PQ -> s*PQ+i<S*PQ.
Proof. intros;nia. Qed.

Theorem wra_split_reduce_cover : forall MN i,MN mod 4=0 -> i<MN -> i/4<MN/4 /\ i=4*(i/4)+i mod 4 /\ i mod 4<4.
Proof.
  intros MN i Mod I. pose proof (Nat.div_mod i 4 ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound i 4 ltac:(lia)) as M.
  pose proof (Nat.div_mod MN 4 ltac:(lia)) as D2. rewrite Mod in D2.
  split;[|split;[lia|exact M]]. apply Nat.Div0.div_lt_upper_bound. lia.
Qed.

(** The reduce order: [wra_split_fold add d S] is D_0 + D_1 + ... + D_{S-1}
    folded left from D_0, one more slab per step. *)
Definition wra_split_fold {T} (add:T->T->T) (d:nat->T) (S:nat) :=
  fold_left (fun acc s=>add acc (d s)) (seq 1 (S-1)) (d 0).

Theorem wra_split_order : forall {T} (add:T->T->T) d S,1<=S ->
  wra_split_fold add d (S+1)=add (wra_split_fold add d S) (d S).
Proof.
  intros T add d S One. unfold wra_split_fold.
  replace (S+1-1) with ((S-1)+1) by lia. rewrite seq_app,fold_left_app.
  cbn [seq fold_left]. f_equal. f_equal. lia.
Qed.

(** ** The streaming 1x1 (#1517, KernelBench L3 #21)
    One register-A NN launch over all [B] images of a 1x1 convolution
    C[b][q][p] = sum_k W[q][k] X[b][k][p] (W [OC, K] shared, X [B, K, N],
    C [B, OC, N]). Only W is padded, residue-last: W' [Q'b, K'] with
    Q'b = up OC 256 and K' = up K 128 holds W[q][k] for [q < OC], [k < K]
    and +0 elsewhere, the same k order as the X map's out-of-bounds +0 rows
    [k >= K]. The kernel's Q index runs over the flat tile space [B Q'b]:
    image [b = q' / Q'b], local row [q = q' mod Q'b]. *)
Definition wra_stream_w_source (OC K q k:nat) :=
  if (k<?K) && (q<?OC) then Some (q*K+k) else None.

Theorem wra_stream_w_source_bound : forall OC K q k i,
  wra_stream_w_source OC K q k=Some i -> q<OC /\ k<K /\ i=q*K+k /\ i<OC*K.
Proof.
  intros OC K q k i;unfold wra_stream_w_source.
  destruct (k<?K) eqn:Kk;[|discriminate]. destruct (q<?OC) eqn:Q;[|discriminate].
  apply Nat.ltb_lt in Kk,Q. intros H;injection H as <-. repeat split;try lia. nia.
Qed.

(** The K residue is +0 in W' (residue-last), as the X rows past K are the
    map's out-of-bounds +0: every product of a residue step is +0 x +0. *)
Theorem wra_stream_w_residue : forall OC K q k,K<=k -> wra_stream_w_source OC K q k=None.
Proof.
  intros OC K q k Le;unfold wra_stream_w_source.
  destruct (Nat.ltb_spec k K);[lia|reflexivity].
Qed.

Theorem wra_stream_w_rows : forall OC K q k,OC<=q -> wra_stream_w_source OC K q k=None.
Proof.
  intros OC K q k Le;unfold wra_stream_w_source.
  destruct (Nat.ltb_spec q OC);[lia|]. rewrite andb_false_r;reflexivity.
Qed.

(** The pad launch: thread [t] of block [g] writes W' word [256 g + t], that
    is row [i / K'], column [i mod K']: every word of W' exactly once. *)
Theorem wra_stream_pad_cover : forall W i,W mod 256=0 -> i<W ->
  i/256<W/256 /\ i=256*(i/256)+i mod 256 /\ i mod 256<256.
Proof.
  intros W i Mod I. pose proof (Nat.div_mod i 256 ltac:(lia)) as D.
  pose proof (Nat.mod_upper_bound i 256 ltac:(lia)) as M.
  pose proof (Nat.div_mod W 256 ltac:(lia)) as D2. rewrite Mod in D2.
  split;[|split;[lia|exact M]]. apply Nat.Div0.div_lt_upper_bound. lia.
Qed.

Theorem wra_stream_pad_unique : forall g t g' t',t<256 -> t'<256 -> 256*g+t=256*g'+t' -> g=g' /\ t=t'.
Proof. intros;lia. Qed.

Theorem wra_stream_pad_word : forall Kp i,0<Kp -> i=i/Kp*Kp+i mod Kp /\ i mod Kp<Kp.
Proof.
  intros Kp i K. split;[rewrite Nat.mul_comm;apply Nat.div_mod;lia|apply Nat.mod_upper_bound;lia].
Qed.

(** The flat tile space: kernel row [q' = b Q'b + q] ([q < Q'b]) is image
    [b], local row [q]; a 256-row tile never straddles images when
    [Q'b mod 256 = 0] ([gfr_rs_tile_one_batch]). *)
Theorem wra_stream_image : forall Qb b q,q<Qb -> (b*Qb+q)/Qb=b /\ (b*Qb+q) mod Qb=q.
Proof.
  intros Qb b q Q. split.
  - rewrite Nat.div_add_l by lia. rewrite Nat.div_small by lia. lia.
  - rewrite Nat.add_comm,Nat.Div0.mod_add. apply Nat.mod_small;lia.
Qed.

(** The publication: kernel word D[p][b Q'b + q] with [q < OC] is source row
    [b OC + q], stored at C[(b OC + q) N + p] (the source's [row N + column]);
    rows [q >= OC] of each image are not stored. In bounds and one word per
    output. *)
Theorem wra_stream_publish_index : forall B OC N b q p,b<B -> q<OC -> p<N -> (b*OC+q)*N+p<B*OC*N.
Proof. intros B OC N b q p Bb Q P. assert (b*OC+q<B*OC) by nia. nia. Qed.

Theorem wra_stream_publish_injective : forall OC N b q p b' q' p',q<OC -> q'<OC -> p<N -> p'<N ->
  (b*OC+q)*N+p=(b'*OC+q')*N+p' -> b=b' /\ q=q' /\ p=p'.
Proof.
  intros OC N b q p b' q' p' Q Q' P P' E.
  destruct (wra_pad_publish_injective N (b*OC+q) p (b'*OC+q') p' P P' E) as [R Pe].
  destruct (wra_pad_publish_injective OC b q b' q' Q Q' R) as [Be Qe]. auto.
Qed.
