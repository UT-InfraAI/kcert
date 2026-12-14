(** Per-word semantics of plain stores in an independent phase.  A run may
    have published only part of its plane.  Cropping filters its actual log
    and the scalar tail is applied to the actual accumulator or fallback
    word at each surviving entry. *)
From Stdlib Require Import ZArith.ZArith Lists.List Reals Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaConvContraction.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics
  WgmmaConvNumerics WgmmaConvPremised WgmmaPhaseConv WgmmaPhaseWord.
Import ListNotations.
Local Open Scope nat_scope.

(** The address of dense output [idx] under a store [store] (the phase store or the fold store), and the log of
    the words a run publishes through it. *)
Definition wc_store_index s (store : Z -> Z -> option Z) idx :=
  store (Z.of_nat (idx/tg_out_plane s)) (Z.of_nat (idx mod tg_out_plane s)).

Definition wc_store_log s store (tail : nat -> Z -> Z) (log : list (nat*Z)) :=
  flat_map (fun entry => let '(idx,v) := entry in
    match wc_store_index s store idx with
    | Some a => [(a,tail idx v)]
    | None => [] end) log.

Definition wc_phase_index s height width l idx := wc_store_index s (wc_phase_store height width l) idx.

Definition wc_phase_log s height width l (tail : nat -> Z -> Z) (log : list (nat*Z)) :=
  wc_store_log s (wc_phase_store height width l) tail log.

(** Any store: the phase store of each phase, or the fold store of a sub-pixel convolution (#1083). *)
Theorem wc_phase_run_refines params native free s g rows plan grid weights inputs actions state
    store tail address stored :
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  tg_shape_validb s = true -> tc_words_valid weights -> tc_words_valid inputs ->
  wcf_precondition free s rows weights inputs ->
  wcx_run native free s g rows plan grid weights inputs actions state ->
  In (address,stored) (wc_store_log s store tail (wc_log state)) ->
  exists idx raw, In (idx,raw) (wc_log state) /\
    wc_store_index s store idx = Some address /\ stored = tail idx raw /\
    wc_published_related params s weights inputs rows idx raw.
Proof.
  intros Profile Device Shape WV XV Pre Run.
  unfold wc_store_log. rewrite in_flat_map. intros [[idx raw] [Logged Store]].
  destruct (wc_store_index s store idx) as [a|] eqn:A; [|contradiction].
  destruct Store as [E|[]]. injection E as -> <-.
  exists idx,raw. repeat split; try assumption.
  all: pose proof (wc_initial_run_outputs_related_at params Profile native s g rows plan grid weights inputs actions state
    Shape WV XV Device (wcx_run_guarded_below _ _ _ _ _ _ _ _ _ _ _ WV XV Pre Run) idx raw Logged) as Related;
    exact (proj1 Related) || exact (proj2 Related).
Qed.

(** The physical plane and offsets used by [wpc_phase_word]. *)
Definition wpc_store_layout w kw ph pw ah aw :=
  {| wc_phase_pitch := Z.of_nat (w+wpc_taps kw aw pw-1);
     wc_phase_top := Z.of_nat (wpc_offset ah ph); wc_phase_left := Z.of_nat (wpc_offset aw pw);
     wc_phase_y := Z.of_nat ah; wc_phase_x := Z.of_nat aw |}.

Definition wpc_store_position w kw ph pw oh ow :=
  (oh/2+wpc_offset (oh mod 2) ph)*(w+wpc_taps kw (ow mod 2) pw-1) +
    (ow/2+wpc_offset (ow mod 2) pw).

Theorem wpc_store_covers h w kh kw ph pw oph opw row oh ow :
  wpc_coversb h kh ph oph=true -> wpc_coversb w kw pw opw=true ->
  oh<wpc_out h kh ph oph -> ow<wpc_out w kw pw opw ->
  let height:=wpc_out h kh ph oph in let width:=wpc_out w kw pw opw in
  let l:=wpc_store_layout w kw ph pw (oh mod 2) (ow mod 2) in
  let pos:=wpc_store_position w kw ph pw oh ow in
  pos < (h+wpc_taps kh (oh mod 2) ph-1)*(w+wpc_taps kw (ow mod 2) pw-1) /\
  wc_phase_store (Z.of_nat height) (Z.of_nat width) l (Z.of_nat row) (Z.of_nat pos) =
    Some (Z.of_nat ((row*height+oh)*width+ow)).
Proof.
  intros CH CW H W height width l pos.
  destruct (wpc_coversb_sound _ _ _ _ CH _ H) as [_ QH].
  destruct (wpc_coversb_sound _ _ _ _ CW _ W) as [_ QW].
  split.
  - unfold pos,wpc_store_position.
    apply Nat.lt_le_trans with (m:=(S (oh/2+wpc_offset (oh mod 2) ph))*(w+wpc_taps kw (ow mod 2) pw-1)).
    + rewrite Nat.mul_succ_l; lia.
    + apply Nat.mul_le_mono_r; lia.
  - unfold pos,wpc_store_position.
    rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Nat2Z.inj_add.
    rewrite !(Nat2Z.inj_div _ 2), Nat2Z.inj_mul. apply wc_phase_store_inverse.
    + unfold height; lia.
    + unfold width; lia.
    + change (Z.of_nat (oh mod 2) = (Z.of_nat oh mod 2)%Z). apply Nat2Z.inj_mod.
    + change (Z.of_nat (ow mod 2) = (Z.of_nat ow mod 2)%Z). apply Nat2Z.inj_mod.
    + unfold l,wpc_store_layout. cbn [wc_phase_left wc_phase_pitch].
      pose proof (Nat2Z.inj_div ow 2) as D. change (Z.of_nat (ow/2) = (Z.of_nat ow / 2)%Z) in D. lia.
Qed.

(** Read a fused publication at a logical NCHW address.  Inverting the
    store identifies the raw accumulator at the same physical position
    that the former flat gather read. *)
Theorem wc_phase_log_at s height width l rows row pos addr log tail out :
  0 < tg_out_plane s -> row < rows -> pos < tg_out_plane s ->
  (0 < wc_phase_pitch l)%Z -> (0 <= wc_phase_y l < 2)%Z -> (0 <= wc_phase_x l < 2)%Z ->
  wc_phase_store height width l (Z.of_nat row) (Z.of_nat pos) = Some addr ->
  (forall idx raw, In (idx,raw) log -> idx < rows*tg_out_plane s) ->
  In (addr,out) (wc_phase_log s height width l tail log) ->
  exists raw, In (row*tg_out_plane s+pos,raw) log /\ out=tail (row*tg_out_plane s+pos) raw.
Proof.
  intros Plane R P Pitch Y X Expected Bound. unfold wc_phase_log,wc_store_log. rewrite in_flat_map.
  intros [[idx raw] [Logged Store]]. specialize (Bound _ _ Logged).
  destruct (wc_store_index s (wc_phase_store height width l) idx) as [a|] eqn:Hit; [|contradiction].
  destruct Store as [E|[]]. injection E as -> <-. unfold wc_store_index in Hit.
  assert (Row:idx/tg_out_plane s < rows) by (apply Nat.Div0.div_lt_upper_bound;lia).
  destruct (wc_phase_store_injective _ _ _ (Z.of_nat rows) (Z.of_nat (idx/tg_out_plane s)) (Z.of_nat (idx mod tg_out_plane s)) (Z.of_nat row) (Z.of_nat pos) addr Pitch Y X
    ltac:(lia) ltac:(lia) Hit Expected) as [RR PP].
  assert (I:idx=row*tg_out_plane s+pos).
  { apply Nat2Z.inj in RR,PP. pose proof (Nat.div_mod_eq idx (tg_out_plane s)); nia. }
  subst idx; exists raw;auto.
Qed.

(** The package can instantiate the epilogue with its own word function.
    All numerical hypotheses concern the inputs or the existing machine
    relation. No hypothesis asserts correctness of the scattered word. *)
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32ConvPrerounded.
From Kcert.Spec.numerics Require Import PolicyOperations FloatingExpInput.
Local Open Scope nat_scope.

Theorem wpc_interleaved_word ic oc h w kh kw ph pw oph opw wt x wk xn weights inputs
    b c oh ow batches rows log tail out :
  let ah:=oh mod 2 in let aw:=ow mod 2 in
  let th:=wpc_taps kh ah ph in let tw:=wpc_taps kw aw pw in
  let s:=wpc_shape ic oc h w th tw in
  let height:=wpc_out h kh ph oph in let width:=wpc_out w kw pw opw in
  let row:=b*oc+c in let l:=wpc_store_layout w kw ph pw ah aw in
  let pos:=wpc_store_position w kw ph pw oh ow in
  0<ic -> 0<h -> 0<w -> c<oc -> b<batches -> row<rows ->
  wpc_coversb h kh ph oph=true -> wpc_coversb w kw pw opw=true -> oh<height -> ow<width ->
  th*(tw*ic)<=tg_term_limit -> tg_shape_validb s=true ->
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  (forall ih iw i, ih<h -> iw<w -> i<ic -> xn (((b*h+ih)*w+iw)*ic+i) = x (((b*ic+i)*h+ih)*w+iw)) ->
  (forall j k i, j<th -> k<tw -> i<ic ->
     wk (((c*th+j)*tw+k)*ic+i) = wt (((i*oc+c)*kh+wpc_tap kh ah ph j)*kw+wpc_tap kw aw pw k)) ->
  tp_written (tg_out_channels s * tg_terms s) wk weights ->
  tp_written (batches * (tg_in_channels s * tg_plane s)) xn inputs ->
  (forall idx v, In (idx,v) log -> wc_published_related wgmma_tf32_documented_parameters s weights inputs rows idx v) ->
  In (Z.of_nat ((row*height+oh)*width+ow),out) (wc_phase_log s (Z.of_nat height) (Z.of_nat width) l tail log) ->
  exists raw, In (row*tg_out_plane s+pos,raw) log /\ out=tail (row*tg_out_plane s+pos) raw /\ wpc_phase_word ic oc h w kh kw ph pw oph opw wt x b c oh ow raw.
Proof.
  intros ah aw th tw s height width row l pos IC H W C B R CH CW OH OW K SV WV XV WS XS X T WW WX Related Stored.
  destruct (wpc_coversb_sound _ _ _ _ CH oh OH) as [TH _]. fold ah th in TH.
  destruct (wpc_coversb_sound _ _ _ _ CW ow OW) as [TW _]. fold aw tw in TW.
  destruct (wpc_store_covers _ _ _ _ _ _ _ _ row _ _ CH CW OH OW) as [P Cover].
  fold ah aw in P,Cover. fold th tw in P,Cover. fold pos l height width in P,Cover.
  assert (Plane:tg_out_plane s=(h+th-1)*(w+tw-1)).
  { unfold tg_out_plane,s. rewrite wpc_shape_out_w,wpc_shape_out_h by assumption.
    change (1*((h+th-1))*(w+tw-1)=(h+th-1)*(w+tw-1)); lia. }
  assert (Y:(0<=wc_phase_y l<2)%Z) by (change (0<=Z.of_nat (oh mod 2)<2)%Z;pose proof (Nat.mod_upper_bound oh 2 ltac:(lia));lia).
  assert (Xpar:(0<=wc_phase_x l<2)%Z) by (change (0<=Z.of_nat (ow mod 2)<2)%Z;pose proof (Nat.mod_upper_bound ow 2 ltac:(lia));lia).
  destruct (wc_phase_log_at s _ _ l rows row pos _ _ tail _ ltac:(lia) R ltac:(lia)
    ltac:(change (0<Z.of_nat (w+tw-1))%Z;lia) Y Xpar Cover
    (fun i v Hlog=>proj1 (Related i v Hlog)) Stored) as [raw [Logged Out]].
  exists raw;split;[exact Logged|split;[exact Out|]]. unfold wpc_phase_word.
  fold ah aw th tw s pos. repeat (apply conj; [assumption|]).
  exists wk,xn. repeat (apply conj;[assumption|]).
  unfold wpc_rounded_stage. exists weights,inputs,batches. repeat (apply conj;[assumption|]).
  destruct (Related _ _ Logged) as [_ Value]. cbv zeta in Value.
  assert (RR:(row*tg_out_plane s+pos)/tg_out_plane s=row)
    by (symmetry;apply Nat.div_unique with (r:=pos); [lia|nia]).
  assert (PP:(row*tg_out_plane s+pos) mod tg_out_plane s=pos)
    by (symmetry;apply Nat.mod_unique with (q:=row); [lia|nia]).
  assert (BB:row/oc=b) by (symmetry;apply Nat.div_unique with (r:=c);[lia|unfold row;nia]).
  assert (CC:row mod oc=c) by (symmetry;apply Nat.mod_unique with (q:=b);[lia|unfold row;nia]).
  rewrite RR,PP in Value. change (tg_out_channels s) with oc in Value. rewrite BB,CC in Value. exact Value.
Qed.

(** ** The W-folded (sub-pixel) store of #1083
    A fused publication of a fold store, read at a logical NCHW address, is the raw accumulator of the one folded
    row and position that the fold store sends there. *)
Local Open Scope nat_scope.
Theorem wc_fold_log_at s height width l rows row pos addr log tail out :
  0 < tg_out_plane s -> row < rows -> pos < tg_out_plane s ->
  (0 < wc_phase_pitch l)%Z -> (0 <= wc_phase_y l < 2)%Z ->
  wc_fold_store height width l (Z.of_nat row) (Z.of_nat pos) = Some addr ->
  (forall idx raw, In (idx,raw) log -> idx < rows*tg_out_plane s) ->
  In (addr,out) (wc_store_log s (wc_fold_store height width l) tail log) ->
  exists raw, In (row*tg_out_plane s+pos,raw) log /\ out=tail (row*tg_out_plane s+pos) raw.
Proof.
  intros Plane R P Pitch Y Expected Bound. unfold wc_store_log. rewrite in_flat_map.
  intros [[idx raw] [Logged Store]]. specialize (Bound _ _ Logged).
  destruct (wc_store_index s (wc_fold_store height width l) idx) as [a|] eqn:Hit; [|contradiction].
  destruct Store as [E|[]]. injection E as -> <-. unfold wc_store_index in Hit.
  assert (Row:idx/tg_out_plane s < rows) by (apply Nat.Div0.div_lt_upper_bound;lia).
  destruct (wc_fold_store_injective _ _ _ (Z.of_nat rows) (Z.of_nat (idx/tg_out_plane s))
    (Z.of_nat (idx mod tg_out_plane s)) (Z.of_nat row) (Z.of_nat pos) addr Pitch Y
    ltac:(lia) ltac:(lia) Hit Expected) as [RR PP].
  assert (I:idx=row*tg_out_plane s+pos).
  { apply Nat2Z.inj in RR,PP. pose proof (Nat.div_mod_eq idx (tg_out_plane s)); nia. }
  subst idx; exists raw;auto.
Qed.

From Flocq.Core Require Import Core.
From Kcert.Analyses.numerics Require Import Tf32ConvExactAt WgmmaSubpixelConv.
Local Open Scope nat_scope.

(** The physical plane of the folded convolution of H phase [ah] ([TW = 2], left offset 1) and the position of
    output [(oh, ow)] in it. *)
Definition wsp_store_layout w ph ah :=
  {| wc_phase_pitch := Z.of_nat (w+2-1);
     wc_phase_top := Z.of_nat (wpc_offset ah ph); wc_phase_left := 1;
     wc_phase_y := Z.of_nat ah; wc_phase_x := 0 |}.

Definition wsp_store_position w ph oh ow :=
  (oh/2+wpc_offset (oh mod 2) ph)*(w+2-1) + (ow/2+1).

Theorem wsp_store_covers h w kh ph oph row oh ow :
  wpc_coversb h kh ph oph=true -> oh<wpc_out h kh ph oph -> ow<2*w ->
  let height:=wpc_out h kh ph oph in let width:=2*w in
  let l:=wsp_store_layout w ph (oh mod 2) in
  let pos:=wsp_store_position w ph oh ow in
  pos < (h+wpc_taps kh (oh mod 2) ph-1)*(w+2-1) /\
  wc_fold_store (Z.of_nat height) (Z.of_nat width) l (Z.of_nat (2*row+ow mod 2)) (Z.of_nat pos) =
    Some (Z.of_nat ((row*height+oh)*width+ow)).
Proof.
  intros CH H W height width l pos.
  destruct (wpc_coversb_sound _ _ _ _ CH _ H) as [_ QH].
  assert (U:ow/2<w) by (apply Nat.Div0.div_lt_upper_bound;lia).
  split.
  - unfold pos,wsp_store_position.
    apply Nat.lt_le_trans with (m:=(S (oh/2+wpc_offset (oh mod 2) ph))*(w+2-1)).
    + rewrite Nat.mul_succ_l; lia.
    + apply Nat.mul_le_mono_r; lia.
  - assert (Y:wc_phase_y l=(Z.of_nat oh mod 2)%Z)
      by (unfold l,wsp_store_layout;cbn [wc_phase_y];rewrite Nat2Z.inj_mod;reflexivity).
    assert (D:Z.of_nat (ow/2)=(Z.of_nat ow/2)%Z) by (rewrite Nat2Z.inj_div;reflexivity).
    assert (Q:(0<=Z.of_nat ow/2+wc_phase_left l<wc_phase_pitch l)%Z)
      by (unfold l,wsp_store_layout;cbn [wc_phase_left wc_phase_pitch];lia).
    pose proof (wc_fold_store_inverse (Z.of_nat height) (Z.of_nat width) l (Z.of_nat row) (Z.of_nat oh) (Z.of_nat ow)
      ltac:(lia) ltac:(unfold height;lia) ltac:(unfold width;lia) Y Q) as E.
    assert (A1:Z.of_nat (2*row+ow mod 2)=(2*Z.of_nat row+Z.of_nat ow mod 2)%Z)
      by (rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_mod;reflexivity).
    assert (A2:Z.of_nat pos=((Z.of_nat oh/2+wc_phase_top l)*wc_phase_pitch l+(Z.of_nat ow/2+wc_phase_left l))%Z).
    { unfold pos,wsp_store_position,l,wsp_store_layout;cbn [wc_phase_top wc_phase_pitch wc_phase_left].
      assert (Dh:Z.of_nat (oh/2)=(Z.of_nat oh/2)%Z) by (rewrite Nat2Z.inj_div;reflexivity). lia. }
    assert (A3:Z.of_nat ((row*height+oh)*width+ow)=((Z.of_nat row*Z.of_nat height+Z.of_nat oh)*Z.of_nat width+Z.of_nat ow)%Z)
      by lia.
    rewrite A1,A2,A3;exact E.
Qed.

Lemma wsp_out_l2 : forall w,0<w -> wpc_out w 3 1 1=2*w.
Proof. intros w W;unfold wpc_out;lia. Qed.

Definition wsp_output_error ic oc h w kh ph wt x b c oh ow :=
 (wpc_exact_factor 20 (wpc_taps kh (oh mod 2) ph * (2*ic)) *
  wpc_magnitude ic oc h w kh 3 ph 1 wt x b c oh ow + bpow radix2 (-60))%R.

(** The fused publication of the folded convolutions at output [(oh, ow)] of channel row [b*OC + c] is the scalar
    tail of the raw accumulator of folded row [2*(b*OC + c) + ow mod 2], within the wgmma envelope of the transposed
    convolution's exact sum. The package instantiates [tail] with its own word function. *)
Theorem wsp_folded_word ic oc h w kh ph oph wt x wk xn weights inputs b c oh ow batches rows log tail out :
  let ah:=oh mod 2 in let bw:=ow mod 2 in let th:=wpc_taps kh ah ph in
  let s:=wpc_shape ic (2*oc) h w th 2 in
  let height:=wpc_out h kh ph oph in let width:=2*w in
  let row:=b*oc+c in let frow:=2*row+bw in let l:=wsp_store_layout w ph ah in
  let pos:=wsp_store_position w ph oh ow in
  0<ic -> 0<h -> 0<w -> c<oc -> b<batches -> frow<rows ->
  wpc_coversb h kh ph oph=true -> oh<height -> ow<width ->
  th*(2*ic)<=tg_term_limit -> tg_shape_validb s=true ->
  tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  (forall ih iw i, ih<h -> iw<w -> i<ic -> xn (((b*h+ih)*w+iw)*ic+i) = x (((b*ic+i)*h+ih)*w+iw)) ->
  (forall j k i, j<th -> k<2 -> i<ic ->
     wk ((((2*c+bw)*th+j)*2+k)*ic+i) =
     if wsp_validb bw k then wt (((i*oc+c)*kh+wpc_tap kh ah ph j)*3+wpc_tap 3 bw 1 k) else 0%Z) ->
  tp_written (tg_out_channels s * tg_terms s) wk weights ->
  tp_written (batches * (tg_in_channels s * tg_plane s)) xn inputs ->
  (forall idx v, In (idx,v) log -> wc_published_related wgmma_tf32_documented_parameters s weights inputs rows idx v) ->
  In (Z.of_nat ((row*height+oh)*width+ow),out)
    (wc_store_log s (wc_fold_store (Z.of_nat height) (Z.of_nat width) l) tail log) ->
  exists raw, In (frow*tg_out_plane s+pos,raw) log /\ out=tail (frow*tg_out_plane s+pos) raw /\
    policy_finite raw /\
    (Rabs (fp32_word_real raw-wpc_exact ic oc h w kh 3 ph 1 wt x b c oh ow)<=
     wsp_output_error ic oc h w kh ph wt x b c oh ow)%R.
Proof.
  intros ah bw th s height width row frow l pos IC H W C B R CH OH OW K SV WV XV WS XS X T WW WX Related Stored.
  destruct (wpc_coversb_sound _ _ _ _ CH oh OH) as [TH _]. fold ah th in TH.
  destruct (wsp_store_covers _ _ _ _ _ row _ _ CH OH OW) as [P Cover].
  fold ah bw th height width l pos in P,Cover. fold frow in Cover.
  assert (Plane:tg_out_plane s=(h+th-1)*(w+2-1)).
  { unfold tg_out_plane,s. rewrite wpc_shape_out_w,wpc_shape_out_h by lia.
    change (1*((h+th-1))*(w+2-1)=(h+th-1)*(w+2-1)); lia. }
  assert (Y:(0<=wc_phase_y l<2)%Z) by (change (0<=Z.of_nat (oh mod 2)<2)%Z;pose proof (Nat.mod_upper_bound oh 2 ltac:(lia));lia).
  destruct (wc_fold_log_at s _ _ l rows frow pos _ _ tail _ ltac:(lia) R ltac:(lia)
    ltac:(change (0<Z.of_nat (w+2-1))%Z;lia) Y Cover
    (fun i v Hlog=>proj1 (Related i v Hlog)) Stored) as [raw [Logged Out]].
  exists raw;split;[exact Logged|split;[exact Out|]].
  destruct (Related _ _ Logged) as [_ Value]. cbv zeta in Value.
  assert (BW:bw<2) by (apply Nat.mod_upper_bound;lia).
  assert (RR:(frow*tg_out_plane s+pos)/tg_out_plane s=frow)
    by (symmetry;apply Nat.div_unique with (r:=pos); [lia|nia]).
  assert (PP:(frow*tg_out_plane s+pos) mod tg_out_plane s=pos)
    by (symmetry;apply Nat.mod_unique with (q:=frow); [lia|nia]).
  assert (BB:frow/(2*oc)=b) by (symmetry;apply Nat.div_unique with (r:=2*c+bw);[lia|unfold frow,row;nia]).
  assert (CC:frow mod (2*oc)=2*c+bw) by (symmetry;apply Nat.mod_unique with (q:=b);[lia|unfold frow,row;nia]).
  rewrite RR,PP in Value. change (tg_out_channels s) with (2*oc) in Value. rewrite BB,CC in Value.
  pose proof (tp_workspace_output_related_at s wk xn weights inputs batches SV WV XV WW WX
    wgmma_tf32_documented_parameters b (2*c+bw) pos raw B ltac:(change (tg_out_channels s) with (2*oc);lia) Value)
    as Rounded.
  exact (wsp_output_transposed wgmma_tf32_documented_parameters wpc_profile_wgmma ic oc (2*oc) h w kh ph oph
    wt x wk xn b c (2*c+bw) oh ow raw IC H W CH OH ltac:(unfold width in OW;lia) X T K WV XV WS XS Rounded).
Qed.
