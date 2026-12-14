(** The phase-interleaved output index of Tf32ConvInterleaveTemplate.v is a pure, injective index map.

    [tgi_decode] recovers the row and the position from an address ([tgi_decode_address]): the address is the
    mixed-radix number with digits [wp < SW], [qw < WQ], [HP < SH], [qh < HQ], [c < OCT] and the image, so distinct
    outputs of a stage have distinct addresses ([tgi_address_injective]). [tgi_address_bound] bounds every address
    of the first [rows] rows by [rows*span], and [tgi_address_steps] every intermediate of the source's index
    computation by the address. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveTemplate.
Import ListNotations.
Open Scope Z_scope.

Record tgi_layout_facts (oc lout:Z) (l:tgi_layout) : Prop := {
  tglf_oct:0<tgl_oct l;tglf_wq:0<tgl_wq l;tglf_hq:0<tgl_hq l;tglf_sh:0<tgl_sh l;tglf_hp:0<=tgl_hp l<tgl_sh l;
  tglf_sw:0<tgl_sw l;tglf_oc:oc=tgl_oct l*tgl_sw l;tglf_lout:lout=tgl_hq l*tgl_wq l}.

Lemma tgi_layout_validb_facts : forall s l,tgi_layout_validb s l=true ->
  tgi_layout_facts (Z.of_nat (tg_out_channels s)) (Z.of_nat (tg_out_plane s)) l.
Proof.
  intros s l Valid;unfold tgi_layout_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[Oct Wq] Hq] Sh] _] Hp0] Hp] Sw] Oc] Lout].
  apply Z.ltb_lt in Oct,Wq,Hq,Sh,Hp,Sw;apply Z.leb_le in Hp0;apply Z.eqb_eq in Oc,Lout.
  constructor;try lia;assumption.
Qed.
Lemma tgi_layout_validb_sh : forall s l,tgi_layout_validb s l=true -> tgl_sh l<=4096.
Proof.
  intros s l Valid;unfold tgi_layout_validb in Valid;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[[[[[[[_ _] _] _] ShMax] _] _] _] _] _];apply Z.leb_le;exact ShMax.
Qed.

Definition tgi_decode (oc:Z) (l:tgi_layout) (a:Z) : Z*Z :=
  let wp:=a mod tgl_sw l in let t8:=a/tgl_sw l in let qw:=t8 mod tgl_wq l in let t6:=t8/tgl_wq l in
  let t4:=t6/tgl_sh l in let qh:=t4 mod tgl_hq l in let t2:=t4/tgl_hq l in
  let c:=t2 mod tgl_oct l in let img:=t2/tgl_oct l in
  (img*oc+(wp*tgl_oct l+c),qh*tgl_wq l+qw).

Lemma tgi_digit : forall high digit base,0<=digit<base -> (high*base+digit)/base=high /\ (high*base+digit) mod base=digit.
Proof.
  intros high digit base Digit;split;symmetry;[apply Z.div_unique with (r:=digit)|apply Z.mod_unique with (q:=high)];lia.
Qed.

Lemma tgi_mono : forall a m,0<=a -> 1<=m -> a<=a*m.
Proof. intros a m A M;rewrite <-(Z.mul_1_r a) at 1;apply Z.mul_le_mono_nonneg_l;lia. Qed.
Lemma tgi_step_lt : forall x X b d,0<=x -> x<X -> 0<=d<b -> x*b+d<X*b.
Proof.
  intros x X b d X0 XX D.
  assert (x*b+b<=X*b) by (replace (x*b+b) with ((x+1)*b) by ring;apply Z.mul_le_mono_nonneg_r;lia);lia.
Qed.

Section Layout.
Variables (oc lout:Z) (l:tgi_layout).
Hypothesis Facts:tgi_layout_facts oc lout l.

Lemma tgi_oc_positive : 0<oc.
Proof. destruct Facts;subst oc;nia. Qed.

(** The digits of a row and a position. *)
Lemma tgi_row_digits : forall r,0<=r ->
  let ch:=r mod oc in 0<=ch/tgl_oct l<tgl_sw l /\ 0<=ch mod tgl_oct l<tgl_oct l /\ 0<=r/oc /\
  r=r/oc*oc+((ch/tgl_oct l)*tgl_oct l+ch mod tgl_oct l).
Proof.
  intros r R ch.
  pose proof tgi_oc_positive as Oc.
  destruct Facts as [Oct _ _ _ _ Sw OcIs _].
  assert (Ch:0<=ch<oc) by (apply Z.mod_pos_bound;lia).
  split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]|].
  split;[apply Z.mod_pos_bound;exact Oct|].
  split;[apply Z.div_pos;lia|].
  assert (E1:ch/tgl_oct l*tgl_oct l+ch mod tgl_oct l=ch) by (rewrite Z.mul_comm;symmetry;apply Z.div_mod;lia).
  rewrite E1;unfold ch;rewrite Z.mul_comm;apply Z.div_mod;lia.
Qed.
Lemma tgi_position_digits : forall j,0<=j<lout ->
  0<=j/tgl_wq l<tgl_hq l /\ 0<=j mod tgl_wq l<tgl_wq l /\ j=j/tgl_wq l*tgl_wq l+j mod tgl_wq l.
Proof.
  intros j J;destruct Facts as [_ Wq Hq _ _ _ _ LoutIs].
  split;[split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]|].
  split;[apply Z.mod_pos_bound;exact Wq|].
  rewrite Z.mul_comm;apply Z.div_mod;lia.
Qed.

Theorem tgi_decode_address : forall r j,0<=r -> 0<=j<lout -> tgi_decode oc l (tgi_address oc l r j)=(r,j).
Proof.
  intros r j R J.
  destruct (tgi_row_digits r R) as [Wp [C [Img RowIs]]].
  destruct (tgi_position_digits j J) as [Qh [Qw ColumnIs]].
  destruct Facts as [Oct Wq Hq Sh Hp Sw _ _].
  unfold tgi_decode,tgi_address;set (oct:=tgl_oct l) in *;set (wq:=tgl_wq l) in *;set (hq:=tgl_hq l) in *;set (sh:=tgl_sh l) in *;
  set (hp:=tgl_hp l) in *;set (sw:=tgl_sw l) in *.
  set (ch:=r mod oc) in *.
  set (wp:=ch/oct) in *;set (c:=ch mod oct) in *;set (img:=r/oc) in *;set (qh:=j/wq) in *;set (qw:=j mod wq) in *.
  destruct (tgi_digit (((((img*oct+c)*hq+qh)*sh+hp)*wq+qw)) wp sw ltac:(lia)) as [D8 M8].
  rewrite D8,M8.
  destruct (tgi_digit ((((img*oct+c)*hq+qh)*sh+hp)) qw wq ltac:(lia)) as [D6 M6].
  rewrite D6,M6.
  destruct (tgi_digit (((img*oct+c)*hq+qh)) hp sh ltac:(lia)) as [D4 _].
  rewrite D4.
  destruct (tgi_digit ((img*oct+c)) qh hq ltac:(lia)) as [D2 M2].
  rewrite D2,M2.
  destruct (tgi_digit img c oct ltac:(lia)) as [D0 M0].
  rewrite D0,M0.
  f_equal;lia.
Qed.

Theorem tgi_address_injective : forall r j r' j',0<=r -> 0<=j<lout -> 0<=r' -> 0<=j'<lout ->
  tgi_address oc l r j=tgi_address oc l r' j' -> r=r' /\ j=j'.
Proof.
  intros r j r' j' R J R' J' Same.
  pose proof (tgi_decode_address r j R J) as D;pose proof (tgi_decode_address r' j' R' J') as D'.
  rewrite Same,D' in D;injection D as -> ->;split;reflexivity.
Qed.

(** The source's intermediate index values, in order. *)
Definition tgi_steps (r j:Z) :=
  let oct:=tgl_oct l in let wq:=tgl_wq l in let hq:=tgl_hq l in let sh:=tgl_sh l in let hp:=tgl_hp l in let sw:=tgl_sw l in
  let ch:=r mod oc in
  let wp:=ch/oct in let c:=ch mod oct in let img:=r/oc in let qh:=j/wq in let qw:=j mod wq in
  let t1:=img*oct in let t2:=t1+c in let t3:=t2*hq in let t4:=t3+qh in let t5:=t4*sh in let t6:=t5+hp in
  let t7:=t6*wq in let t8:=t7+qw in let t9:=t8*sw in
  [wp;c;img;qh;qw;t1;t2;t3;t4;t5;t6;t7;t8;t9;t9+wp]%list.

Lemma tgi_address_is : forall r j,tgi_address oc l r j=
  (((((((r/oc)*tgl_oct l+(r mod oc) mod tgl_oct l)*tgl_hq l+j/tgl_wq l)*tgl_sh l+tgl_hp l)*tgl_wq l+j mod tgl_wq l)*tgl_sw l)+
    (r mod oc)/tgl_oct l).
Proof. reflexivity. Qed.

(** Every intermediate is between 0 and the address. *)
Theorem tgi_address_steps : forall r j,0<=r -> 0<=j<lout ->
  List.Forall (fun v=>0<=v<=tgi_address oc l r j) (tgi_steps r j).
Proof.
  intros r j R J.
  destruct (tgi_row_digits r R) as [Wp [C [Img RowIs]]].
  destruct (tgi_position_digits j J) as [Qh [Qw _]].
  destruct Facts as [Oct Wq Hq Sh Hp Sw _ _].
  unfold tgi_steps;rewrite tgi_address_is;cbv zeta;
  set (oct:=tgl_oct l) in *;set (wq:=tgl_wq l) in *;set (hq:=tgl_hq l) in *;set (sh:=tgl_sh l) in *;
  set (hp:=tgl_hp l) in *;set (sw:=tgl_sw l) in *.
  set (ch:=r mod oc) in *.
  set (wp:=ch/oct) in *;set (c:=ch mod oct) in *;set (img:=r/oc) in *;set (qh:=j/wq) in *;set (qw:=j mod wq) in *.
  assert (Mono:forall a m,0<=a -> 1<=m -> a<=a*m) by (intros a m A M;apply tgi_mono;assumption).
  set (t1:=img*oct);set (t2:=t1+c);set (t3:=t2*hq);set (t4:=t3+qh);set (t5:=t4*sh);set (t6:=t5+hp);
  set (t7:=t6*wq);set (t8:=t7+qw);set (t9:=t8*sw).
  assert (T1:0<=t1) by (unfold t1;apply Z.mul_nonneg_nonneg;lia).
  assert (T2:t1<=t2) by (unfold t2;lia).
  assert (T3:t2<=t3) by (apply Mono;lia).
  assert (T4:t3<=t4) by (unfold t4;lia).
  assert (T5:t4<=t5) by (apply Mono;lia).
  assert (T6:t5<=t6) by (unfold t6;lia).
  assert (T7:t6<=t7) by (apply Mono;lia).
  assert (T8:t7<=t8) by (unfold t8;lia).
  assert (T9:t8<=t9) by (apply Mono;lia).
  assert (ImgT:img<=t1) by (apply Mono;lia).
  assert (CT:c<=t2) by (unfold t2;lia).
  assert (QhT:qh<=t4) by (unfold t4;lia).
  assert (QwT:qw<=t8) by (unfold t8;lia).
  repeat (apply Forall_cons;[lia|]);apply Forall_nil.
Qed.

(** Every address of a row below [rows] lies below [rows*span]. *)
Theorem tgi_address_bound : forall rows r j,0<=r<rows -> 0<=j<lout ->
  0<=tgi_address oc l r j<((rows-1)/oc+1)*tgi_span l.
Proof.
  intros rows r j R J.
  destruct (tgi_row_digits r ltac:(lia)) as [Wp [C [Img RowIs]]].
  destruct (tgi_position_digits j J) as [Qh [Qw _]].
  pose proof tgi_oc_positive as Oc.
  destruct Facts as [Oct Wq Hq Sh Hp Sw _ _].
  rewrite tgi_address_is;unfold tgi_span;set (oct:=tgl_oct l) in *;set (wq:=tgl_wq l) in *;set (hq:=tgl_hq l) in *;set (sh:=tgl_sh l) in *;
  set (hp:=tgl_hp l) in *;set (sw:=tgl_sw l) in *.
  set (ch:=r mod oc) in *.
  set (wp:=ch/oct) in *;set (c:=ch mod oct) in *;set (img:=r/oc) in *;set (qh:=j/wq) in *;set (qw:=j mod wq) in *.
  assert (ImgRows:img+1<=(rows-1)/oc+1).
  { assert (img<=(rows-1)/oc) by (apply Z.div_le_mono;lia);lia. }
  (* the mixed-radix number stays below its top digit's next value *)
  assert (A2:img*oct+c<(img+1)*oct) by (apply tgi_step_lt;lia).
  assert (A4:(img*oct+c)*hq+qh<(img+1)*oct*hq) by (apply tgi_step_lt;[repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg);lia|lia|lia]).
  assert (A6:((img*oct+c)*hq+qh)*sh+hp<(img+1)*oct*hq*sh) by (apply tgi_step_lt;[repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg);lia|lia|lia]).
  assert (A8:(((img*oct+c)*hq+qh)*sh+hp)*wq+qw<(img+1)*oct*hq*sh*wq) by (apply tgi_step_lt;[repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg);lia|lia|lia]).
  assert (A10:((((img*oct+c)*hq+qh)*sh+hp)*wq+qw)*sw+wp<(img+1)*oct*hq*sh*wq*sw) by (apply tgi_step_lt;[repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg);lia|lia|lia]).
  assert (Top:(img+1)*oct*hq*sh*wq*sw<=((rows-1)/oc+1)*(oct*hq*sh*wq*sw)).
  { assert (P1:0<oct*hq) by (apply Z.mul_pos;lia).
    assert (P2:0<oct*hq*sh) by (apply Z.mul_pos;lia).
    assert (P3:0<oct*hq*sh*wq) by (apply Z.mul_pos;lia).
    assert (0<oct*hq*sh*wq*sw) by (apply Z.mul_pos;lia).
    replace ((img+1)*oct*hq*sh*wq*sw) with ((img+1)*(oct*hq*sh*wq*sw)) by ring.
    apply Z.mul_le_mono_nonneg_r;lia. }
  split;[|lia].
  repeat (apply Z.add_nonneg_nonneg || apply Z.mul_nonneg_nonneg);lia.
Qed.
End Layout.
