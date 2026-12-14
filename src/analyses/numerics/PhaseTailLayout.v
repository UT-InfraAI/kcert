(** Live sites of a stride-two 3D phase tail. D, H and W are the half
    extents of the even logical output. Physical planes may have different
    pitches and unused borders. *)
From Stdlib Require Import Arith.PeanoNat Lia.

Record pt_xyz := pt_coords { pt_d : nat; pt_h : nat; pt_w : nat }.

Definition pt_inside size q :=
  pt_d q < pt_d size /\ pt_h q < pt_h size /\ pt_w q < pt_w size.
Definition pt_volume size := pt_d size * pt_h size * pt_w size.
Definition pt_pack size q := (pt_d q * pt_h size + pt_h q) * pt_w size + pt_w q.
Definition pt_unpack size i :=
  pt_coords (i / pt_w size / pt_h size) (i / pt_w size mod pt_h size) (i mod pt_w size).
Definition pt_pair f a b :=
  pt_coords (f (pt_d a) (pt_d b)) (f (pt_h a) (pt_h b)) (f (pt_w a) (pt_w b)).
Definition pt_bits := pt_coords 2 2 2.
Definition pt_double size := pt_pair Nat.add size size.
Definition pt_zip := pt_pair (fun hi lo => 2*hi+lo).
Definition pt_half q := pt_coords (pt_d q/2) (pt_h q/2) (pt_w q/2).
Definition pt_parity q := pt_coords (pt_d q mod 2) (pt_h q mod 2) (pt_w q mod 2).

Lemma pt_divmod : forall a b r, r<b ->
  (a*b+r)/b=a /\ (a*b+r) mod b=r.
Proof.
  intros a b r R. split.
  - rewrite Nat.div_add_l, Nat.div_small by lia. lia.
  - rewrite Nat.add_comm, Nat.Div0.mod_add. now apply Nat.mod_small.
Qed.

Lemma pt_digit_bound : forall a n b r, a<n -> r<b -> a*b+r<n*b.
Proof. intros. pose proof (Nat.mul_le_mono_r (S a) n b H). lia. Qed.

Lemma pt_pack_bound : forall s q, pt_inside s q -> pt_pack s q < pt_volume s.
Proof.
  intros s q [D [H W]]. unfold pt_pack, pt_volume.
  apply pt_digit_bound; [apply pt_digit_bound|]; assumption.
Qed.

Lemma pt_unpack_pack : forall s q, pt_inside s q -> pt_unpack s (pt_pack s q)=q.
Proof.
  intros [d h w] [x y z] [D [H W]]. cbn in *.
  unfold pt_pack, pt_unpack; cbn.
  destruct (pt_divmod (x*h+y) w z W) as [A B].
  destruct (pt_divmod x h y H) as [C E]. now rewrite A,B,C,E.
Qed.

Lemma pt_decode : forall s i, i<pt_volume s ->
  pt_inside s (pt_unpack s i) /\ pt_pack s (pt_unpack s i)=i.
Proof.
  intros [d h w] i I. unfold pt_volume in I; cbn in I.
  assert (W:0<w) by nia. assert (H:0<h) by nia.
  assert (Row:i/w<d*h) by (apply Nat.Div0.div_lt_upper_bound; nia).
  unfold pt_inside, pt_unpack, pt_pack; cbn.
  repeat split; try (apply Nat.mod_upper_bound; lia).
  - apply Nat.Div0.div_lt_upper_bound; nia.
  - pose proof (Nat.div_mod_eq i w). pose proof (Nat.div_mod_eq (i/w) h). nia.
Qed.

Lemma pt_zip_inside : forall s q a, pt_inside s q -> pt_inside pt_bits a ->
  pt_inside (pt_double s) (pt_zip q a).
Proof. intros [d h w] [x y z] [ad ah aw]; unfold pt_inside; cbn; lia. Qed.

Lemma pt_unzip : forall q a, pt_inside pt_bits a ->
  pt_half (pt_zip q a)=q /\ pt_parity (pt_zip q a)=a.
Proof.
  intros [d h w] [x y z] [X [Y Z]]. cbn in X,Y,Z.
  unfold pt_half, pt_parity, pt_zip, pt_pair; cbv beta iota delta [pt_d pt_h pt_w].
  replace (2*d) with (d*2) by lia. replace (2*h) with (h*2) by lia.
  replace (2*w) with (w*2) by lia.
  destruct (pt_divmod d 2 x X), (pt_divmod h 2 y Y), (pt_divmod w 2 z Z).
  split; congruence.
Qed.

Lemma pt_split_site : forall s q, pt_inside (pt_double s) q ->
  pt_inside s (pt_half q) /\ pt_inside pt_bits (pt_parity q) /\
  pt_zip (pt_half q) (pt_parity q)=q.
Proof.
  intros [d h w] [x y z] [D [H W]].
  cbn in D,H,W. unfold pt_inside, pt_half, pt_parity, pt_zip, pt_pair.
  cbv beta iota delta [pt_d pt_h pt_w pt_bits].
  repeat split; try (apply Nat.Div0.div_lt_upper_bound; lia);
    try (apply Nat.mod_upper_bound; lia).
  f_equal; apply eq_sym, Nat.div_mod_eq.
Qed.

(** The flat logical destination for local live rank u of plane p. *)
Definition pt_logical s p u :=
  pt_pack (pt_double s) (pt_zip (pt_unpack s u) (pt_unpack pt_bits p)).
Definition pt_plane_of s i := pt_pack pt_bits (pt_parity (pt_unpack (pt_double s) i)).
Definition pt_local_of s i := pt_pack s (pt_half (pt_unpack (pt_double s) i)).

Theorem pt_phase_to_logical : forall s p u, p<8 -> u<pt_volume s ->
  let i:=pt_logical s p u in
  i<pt_volume (pt_double s) /\ pt_plane_of s i=p /\ pt_local_of s i=u.
Proof.
  intros s p u P U i.
  destruct (pt_decode pt_bits p P) as [A Ap]. destruct (pt_decode s u U) as [B Bu].
  pose proof (pt_zip_inside _ _ _ B A) as Live.
  destruct (pt_unzip (pt_unpack s u) _ A) as [Half Parity].
  unfold i, pt_plane_of, pt_local_of, pt_logical.
  split; [now apply pt_pack_bound|]. rewrite pt_unpack_pack by exact Live.
  now rewrite Half,Parity.
Qed.

Theorem pt_logical_to_phase : forall s i, i<pt_volume (pt_double s) ->
  pt_plane_of s i<8 /\ pt_local_of s i<pt_volume s /\
  pt_logical s (pt_plane_of s i) (pt_local_of s i)=i.
Proof.
  intros s i I. destruct (pt_decode _ _ I) as [Q Qi].
  destruct (pt_split_site _ _ Q) as [Half [Parity Zip]].
  split; [exact (pt_pack_bound _ _ Parity)|]. split; [now apply pt_pack_bound|].
  unfold pt_logical, pt_plane_of, pt_local_of.
  rewrite !pt_unpack_pack by assumption. now rewrite Zip.
Qed.

(** Layout of y_p is [rows, computed_d, computed_h, computed_w].
    Cropping happens before flattening, also for #38's extended width. *)
Definition pt_address size offset row q :=
  row * pt_volume size + pt_pack size (pt_pair Nat.add q offset).
Definition pt_live_box live size offset :=
  pt_d live + pt_d offset <= pt_d size /\
  pt_h live + pt_h offset <= pt_h size /\
  pt_w live + pt_w offset <= pt_w size.

Lemma pt_address_in_row : forall live size offset row q,
  pt_live_box live size offset -> pt_inside live q ->
  row*pt_volume size <= pt_address size offset row q < (S row)*pt_volume size.
Proof.
  intros live size offset row q Box Q. unfold pt_address.
  assert (B:pt_inside size (pt_pair Nat.add q offset)).
  { unfold pt_live_box in Box. unfold pt_inside in *. cbn. lia. }
  pose proof (pt_pack_bound _ _ B). lia.
Qed.

Lemma pt_address_next_width : forall s o row d h w,
  pt_address s o row (pt_coords d h (S w))=S (pt_address s o row (pt_coords d h w)).
Proof. intros. unfold pt_address, pt_pack, pt_pair. cbn. lia. Qed.

(** #34 fixes logical d,h and visits the even width words, then the odd.
    This same placement scatters a pointwise tail (#26) to logical NCDHW. *)
Lemma pt_width_site : forall d h aw u, aw<2 ->
  pt_zip (pt_coords (d/2) (h/2) u) (pt_coords (d mod 2) (h mod 2) aw) =
  pt_coords d h (2*u+aw).
Proof.
  intros. unfold pt_zip,pt_pair; cbv beta iota delta [pt_d pt_h pt_w].
  rewrite <-!(Nat.div_mod_eq _ 2). reflexivity.
Qed.
(** Read from the cropped planes; read takes a physical plane id and word
    address. The logical view uses the inverse placement. *)
Definition pt_load {A:Type} live size offset row (read:nat->nat->A) p u :=
  read p (pt_address (size p) (offset p) row (pt_unpack live u)).
Definition pt_gather {A:Type} live size offset row (read:nat->nat->A) i :=
  pt_load live size offset row read (pt_plane_of live i) (pt_local_of live i).

Theorem pt_load_gather : forall A live size offset row (read:nat->nat->A) p u,
  p<8 -> u<pt_volume live ->
  pt_load live size offset row read p u =
  pt_gather live size offset row read (pt_logical live p u).
Proof.
  intros. destruct (pt_phase_to_logical _ _ _ H H0) as [_ [P U]].
  unfold pt_gather. now rewrite P,U.
Qed.

Definition pt_width_plane d h aw := (d mod 2*2 + h mod 2)*2 + aw.
Definition pt_width_load {A:Type} size offset row (read:nat->nat->A) d h aw u :=
  let p:=pt_width_plane d h aw in
  read p (pt_address (size p) (offset p) row (pt_coords (d/2) (h/2) u)).

Theorem pt_width_gather : forall A live size offset row (read:nat->nat->A) d h aw u,
  d<pt_d (pt_double live) -> h<pt_h (pt_double live) -> aw<2 -> u<pt_w live ->
  pt_width_load size offset row read d h aw u =
  pt_gather live size offset row read (pt_pack (pt_double live) (pt_coords d h (2*u+aw))).
Proof.
  intros A live size offset row read d h aw u D H Par U.
  set (site:=pt_coords d h (2*u+aw)).
  assert (Q:pt_inside (pt_double live) site).
  { unfold pt_inside,site. cbn in *. lia. }
  destruct (pt_split_site _ _ Q) as [Half _].
  unfold pt_gather,pt_load,pt_plane_of,pt_local_of.
  rewrite pt_unpack_pack by exact Q. rewrite pt_unpack_pack by exact Half.
  unfold site,pt_half,pt_parity,pt_width_load,pt_width_plane,pt_pack.
  cbv beta iota delta [pt_bits pt_d pt_h pt_w].
  replace (2*u) with (u*2) by lia.
  destruct (pt_divmod u 2 aw Par) as [Hi Lo]. now rewrite Hi,Lo.
Qed.
