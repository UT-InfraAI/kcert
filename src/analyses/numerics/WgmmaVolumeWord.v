(** The flattened NDHWC window of a volumetric phase. The physical width
    includes #38's extra zero tap. K and the budget always use that width. *)
From Stdlib Require Import ZArith Reals Bool Lia Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicySums.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32ConvExact Tf32ConvExactAt
 WgmmaPhaseConv WgmmaPhaseConv3d WgmmaPhaseWord.

Open Scope nat_scope.
Definition wp3_shape ic oc d h w td th tw : tg_shape :=
 {|tg_out_channels:=oc; tg_in_channels:=1; tg_depth:=d; tg_height:=h; tg_width:=w*ic;
   tg_kernel_d:=td; tg_kernel_h:=th; tg_kernel_w:=tw*ic;
   tg_stride_d:=1; tg_stride_h:=1; tg_stride_w:=ic;
   tg_dilation_d:=1; tg_dilation_h:=1; tg_dilation_w:=1;
   tg_pad_d:=td-1; tg_pad_h:=th-1; tg_pad_w:=(tw-1)*ic;
   tg_bias:=false; tg_weight_flipped:=false|}.

Definition wp3_pos h w th tw qd qh qw := (qd*(h+th-1)+qh)*(w+tw-1)+qw.
Definition wp3_index th tw ic jd jh jw c := ((jd*th+jh)*tw+jw)*ic+c.
Definition wp3_input_coord n q j := q+j-(n-1).

(** Decode the stage's flat output and contraction indices, including
    padding. This is independent of the operand values and tap permutation. *)
Lemma wp3_decode : forall ic oc d h w td th tw qd qh qw jd jh jw c b o,
 let s:=wp3_shape ic oc d h w td th tw in
 let pos:=wp3_pos h w th tw qd qh qw in let k:=wp3_index th tw ic jd jh jw c in
 0<h -> 0<w -> 0<tw -> qh<h+th-1 -> qw<w+tw-1 -> jd<td -> jh<th -> jw<tw -> c<ic ->
 tg_insideb s pos k =
   (wpc_inside d td qd jd && wpc_inside h th qh jh && wpc_inside w tw qw jw) /\
 tg_weight_index s o k = ((((o*td+jd)*th+jh)*tw+jw)*ic+c) /\
 (wpc_inside w tw qw jw=true ->
 tg_input_index s b pos k =
   ((((b*d+wp3_input_coord td qd jd)*h+wp3_input_coord th qh jh)*w+wp3_input_coord tw qw jw)*ic+c)).
Proof.
 intros ic oc d h w td th tw qd qh qw jd jh jw c b o s pos k H W Tw Qh Qw Jd Jh Jw C.
 assert (Taps:tg_taps s=td*th*(tw*ic)) by reflexivity.
 assert (Digit:forall a n m r, a<n -> r<m -> a*m+r<n*m).
 { intros a n m r A R;pose proof (Nat.mul_le_mono_r (S a) n m A);lia. }
 assert (K:k<tg_taps s).
 { rewrite Taps,Nat.mul_assoc;unfold k,wp3_index;repeat apply Digit;assumption. }
 assert (Ow:tg_out_w s=w+tw-1) by (apply (wpc_shape_out_w ic oc h w th tw);lia).
 assert (Oh:tg_out_h s=h+th-1) by (apply (wpc_shape_out_h ic oc h w th tw);lia).
 destruct (wpc_divmod (qd*(h+th-1)+qh) (w+tw-1) qw Qw) as [P1 P2].
 destruct (wpc_divmod qd (h+th-1) qh Qh) as [P3 P4].
 assert (Kform:k=(jd*th+jh)*(tw*ic)+(jw*ic+c)) by (unfold k,wp3_index;ring).
 destruct (wpc_divmod (jd*th+jh) (tw*ic) (jw*ic+c) ltac:(nia)) as [K1 K2].
 rewrite <-Kform in K1,K2.
 destruct (wpc_divmod jd th jh Jh) as [K3 K4].
 assert (Sd:tg_spread_d s pos k=qd+jd).
 { unfold tg_spread_d,tg_pos_d,tg_term_kd; rewrite Ow,Oh,(Nat.mod_small k _ K).
   change (tg_kernel_w s) with (tw*ic); change (tg_kernel_h s) with th.
   unfold pos,wp3_pos; rewrite P1,P3,K1,K3; change (qd*1+jd*1=qd+jd);lia. }
 assert (Sh:tg_spread_h s pos k=qh+jh).
 { unfold tg_spread_h,tg_pos_h,tg_term_kh; rewrite Ow,Oh,(Nat.mod_small k _ K).
   change (tg_kernel_w s) with (tw*ic); change (tg_kernel_h s) with th.
   unfold pos,wp3_pos; rewrite P1,P4,K1,K4; change (qh*1+jh*1=qh+jh);lia. }
 assert (Sw:tg_spread_w s pos k=(qw+jw)*ic+c).
 { unfold tg_spread_w,tg_pos_w,tg_term_kw; rewrite Ow,(Nat.mod_small k _ K).
   change (tg_kernel_w s) with (tw*ic); unfold pos,wp3_pos;rewrite P2,K2.
   change (qw*ic+(jw*ic+c)*1=(qw+jw)*ic+c);ring. }
 split.
 - unfold tg_insideb,tg_axis_inb;rewrite Sd,Sh,Sw.
   unfold s,wp3_shape; cbn [tg_pad_d tg_pad_h tg_pad_w tg_depth tg_height tg_width].
   rewrite (wpc_scaled_leb (tw-1) (qw+jw) c ic C).
   rewrite <-Nat.mul_add_distr_r,(wpc_scaled_ltb (tw-1+w) (qw+jw) c ic C);reflexivity.
 - split.
   + unfold tg_weight_index; change (tg_weight_flipped s) with false; cbv iota.
     change (tg_terms s) with (1*(td*th*(tw*ic))); unfold k,wp3_index;ring.
   + intros In;unfold wpc_inside in In;apply andb_true_iff in In as [L _];apply Nat.leb_le in L.
     unfold tg_input_index,tg_term_channel;rewrite Sd,Sh,Sw,(Nat.div_small k _ K).
     unfold tg_input_at,tg_plane,s,wp3_shape,wp3_input_coord;
       cbn [tg_in_channels tg_depth tg_height tg_width tg_pad_d tg_pad_h tg_pad_w].
     assert (M:(tw-1)*ic<=(qw+jw)*ic) by (apply Nat.mul_le_mono_r;lia).
     replace ((qw+jw)*ic+c-(tw-1)*ic) with ((qw+jw-(tw-1))*ic+c) by (rewrite Nat.mul_sub_distr_r;lia).
     ring.
Qed.

(** Factor the flattened contraction into a sum per spatial tap. [term]
    reads the unrounded NDHWC and KRSC words at that tap. *)
Lemma wp3_window : forall ic oc d h w td th tw qd qh qw wk xn b o (F:Z->Z->R),
 let s:=wp3_shape ic oc d h w td th tw in let pos:=wp3_pos h w th tw qd qh qw in
 0<h -> 0<w -> 0<tw -> qh<h+th-1 -> qw<w+tw-1 ->
 policy_sum (tg_terms s) (fun k=>if tg_insideb s pos k then
    F (wk (tg_weight_index s o k)) (xn (tg_input_index s b pos k)) else 0%R) =
 policy_sum td (fun jd=>if wpc_inside d td qd jd then
 policy_sum th (fun jh=>if wpc_inside h th qh jh then
 policy_sum tw (fun jw=>if wpc_inside w tw qw jw then
 policy_sum ic (fun c=> F (wk ((((o*td+jd)*th+jh)*tw+jw)*ic+c))
   (xn ((((b*d+wp3_input_coord td qd jd)*h+wp3_input_coord th qh jh)*w+wp3_input_coord tw qw jw)*ic+c)))
 else 0%R) else 0%R) else 0%R).
Proof.
 intros ic oc d h w td th tw qd qh qw wk xn b o F s pos H W Tw Qh Qw.
 replace (tg_terms s) with (td*th*tw*ic) by
   (change (td*th*tw*ic=1*(td*th*(tw*ic)));ring).
 rewrite !policy_sum_split.
 (* Split the remaining left-associated products under the binders. *)
 transitivity (policy_sum td (fun jd=>policy_sum th (fun jh=>policy_sum tw (fun jw=>
   policy_sum ic (fun c=> if wpc_inside d td qd jd then if wpc_inside h th qh jh then
   if wpc_inside w tw qw jw then F (wk ((((o*td+jd)*th+jh)*tw+jw)*ic+c))
     (xn ((((b*d+wp3_input_coord td qd jd)*h+wp3_input_coord th qh jh)*w+wp3_input_coord tw qw jw)*ic+c))
   else 0%R else 0%R else 0%R))))).
 - apply policy_sum_ext;intros jd Jd;apply policy_sum_ext;intros jh Jh;
   apply policy_sum_ext;intros jw Jw;apply policy_sum_ext;intros c C.
   destruct (wp3_decode ic oc d h w td th tw qd qh qw jd jh jw c b o H W Tw Qh Qw Jd Jh Jw C)
     as [Inside [Weight Input]].
   unfold wp3_index in Inside,Weight,Input;fold s pos in Inside,Weight,Input;rewrite Inside,Weight.
   destruct (wpc_inside d td qd jd),(wpc_inside h th qh jh),(wpc_inside w tw qw jw);
     try reflexivity;rewrite Input by reflexivity;reflexivity.
 - apply policy_sum_ext;intros jd _;destruct (wpc_inside d td qd jd).
   + apply policy_sum_ext;intros jh _;destruct (wpc_inside h th qh jh).
     * apply policy_sum_ext;intros jw _;destruct (wpc_inside w tw qw jw);[reflexivity|apply wpc_sum_zero].
     * rewrite (wpc_sum_zero ic);rewrite ?(wpc_sum_zero tw);apply wpc_sum_zero || reflexivity.
   + rewrite (wpc_sum_zero ic);rewrite ?(wpc_sum_zero tw);apply wpc_sum_zero || reflexivity.
Qed.

Record wp3_axis := {wp3_extent:nat; wp3_kernel:nat; wp3_pad:nat; wp3_output:nat}.
Definition wp3_parity a := wp3_output a mod 2.
Definition wp3_t a := wpc_taps (wp3_kernel a) (wp3_parity a) (wp3_pad a).
Definition wp3_q a := wp3_output a/2+wpc_offset (wp3_parity a) (wp3_pad a).
Definition wp3_flip a := wpc_tap (wp3_kernel a) (wp3_parity a) (wp3_pad a).
Definition wp3_src a t := (wp3_output a+wp3_pad a-t)/2.

Lemma wp3_input_flip : forall a j, j<wp3_t a ->
 wpc_inside (wp3_extent a) (wp3_t a) (wp3_q a) j=true ->
 wp3_input_coord (wp3_t a) (wp3_q a) j = wp3_src a (wp3_flip a j).
Proof.
 intros a j J In;unfold wpc_inside in In;apply andb_true_iff in In as [L _];apply Nat.leb_le in L.
 assert (P:wp3_output a+wp3_pad a=2*wp3_q a+wpc_residue (wp3_parity a) (wp3_pad a)).
 { unfold wp3_q,wp3_parity;pose proof (Nat.div_mod_eq (wp3_output a) 2).
   pose proof (wpc_padded (wp3_output a mod 2) (wp3_pad a) (wp3_output a/2));lia. }
 unfold wp3_src,wp3_flip,wpc_tap;fold (wp3_t a);rewrite P; symmetry;apply wpc_tap_input; assumption.
Qed.

Definition wp3_shift (ext:bool) := if ext then 1 else 0.
Definition wp3_stored_width a ext := wp3_t a+wp3_shift ext.

Lemma wp3_width_terms : forall a ext (f:nat->nat->R),
 (ext=true -> wp3_t a=1) ->
 let sw:=wp3_stored_width a ext in let t:=wp3_t a in let q:=wp3_q a in let n:=wp3_extent a in
 policy_sum sw (fun j=>if wpc_inside n sw q j then
    if ext && (j=?0) then 0%R else f (j-wp3_shift ext) (wp3_input_coord sw q j) else 0%R) =
 policy_sum t (fun j=>if wpc_inside n t q j then f j (wp3_src a (wp3_flip a j)) else 0%R).
Proof.
 intros a [|] f Ext sw t q n.
 - assert (One:t=1) by (apply Ext;reflexivity).
   assert (Two:sw=2) by (unfold sw,wp3_stored_width,wp3_shift;fold t;lia).
   rewrite Two,One;etransitivity;[|etransitivity;[apply (wp3_zero_extension n q (f 0 q))|]].
   + apply policy_sum_ext;intros [|[|j]] J;try lia;cbn [Nat.eqb andb wp3_shift].
     * destruct (wpc_inside n 2 q 0);reflexivity.
     * destruct (wpc_inside n 2 q 1);[|reflexivity];f_equal;unfold wp3_input_coord;lia.
   + apply policy_sum_ext;intros [|j] J;[|lia];destruct (wpc_inside n 1 q 0) eqn:In;[|reflexivity].
     f_equal;rewrite <-wp3_input_flip;fold t q n;rewrite One;try exact In;unfold wp3_input_coord;lia.
 - unfold sw,wp3_stored_width;change (wp3_shift false) with 0;rewrite Nat.add_0_r;fold t.
   apply policy_sum_ext;intros j J;destruct (wpc_inside n t q j) eqn:In;[|reflexivity].
   cbn [andb];rewrite Nat.sub_0_r;f_equal;exact (wp3_input_flip a j J In).
Qed.

Definition wp3_weight_addr oc d h w o c td th tw :=
 (((c*oc+o)*wp3_kernel d+td)*wp3_kernel h+th)*wp3_kernel w+tw.
Definition wp3_input_addr ic d h w b c id ih iw :=
 (((b*ic+c)*wp3_extent d+id)*wp3_extent h+ih)*wp3_extent w+iw.

Definition wp3_model_sum ic oc d h w b o (term:nat->nat->R) :=
 wp3_transposed_sum (wp3_extent d) (wp3_extent h) (wp3_extent w)
   (wp3_kernel d) (wp3_kernel h) (wp3_kernel w)
   (wp3_output d+wp3_pad d) (wp3_output h+wp3_pad h) (wp3_output w+wp3_pad w)
   (fun td th tw=>policy_sum ic (fun c=>term (wp3_weight_addr oc d h w o c td th tw)
     (wp3_input_addr ic d h w b c (wp3_src d td) (wp3_src h th) (wp3_src w tw)))).

Definition wp3_views ic oc d h w b o ext (wt x wk xn:nat->Z) :=
 let td:=wp3_t d in let th:=wp3_t h in let sw:=wp3_stored_width w ext in
 (forall id ih iw c, id<wp3_extent d -> ih<wp3_extent h -> iw<wp3_extent w -> c<ic ->
  xn ((((b*wp3_extent d+id)*wp3_extent h+ih)*wp3_extent w+iw)*ic+c) =
  x (wp3_input_addr ic d h w b c id ih iw)) /\
 (forall jd jh jw c, jd<td -> jh<th -> jw<sw -> c<ic ->
  wk ((((o*td+jd)*th+jh)*sw+jw)*ic+c) =
  if ext && (jw=?0) then 0%Z else wt (wp3_weight_addr oc d h w o c
    (wp3_flip d jd) (wp3_flip h jh) (wp3_flip w (jw-wp3_shift ext)))).

Lemma wp3_inside_coord : forall n t q j,wpc_inside n t q j=true -> wp3_input_coord t q j<n.
Proof.
 intros n t q j In;unfold wpc_inside in In;apply andb_true_iff in In as [L U];
 apply Nat.leb_le in L;apply Nat.ltb_lt in U;unfold wp3_input_coord;lia.
Qed.

Definition wp3_stage_shape ic oc d h w ext :=
 wp3_shape ic oc (wp3_extent d) (wp3_extent h) (wp3_extent w) (wp3_t d) (wp3_t h) (wp3_stored_width w ext).
Definition wp3_stage_pos h w d ext :=
 wp3_pos (wp3_extent h) (wp3_extent w) (wp3_t h) (wp3_stored_width w ext) (wp3_q d) (wp3_q h) (wp3_q w).

Theorem wp3_stage_terms : forall ic oc d h w b o ext wt x wk xn (F:Z->Z->R),
 (forall z,F 0%Z z=0%R) -> (ext=true -> wp3_t w=1) ->
 0<wp3_extent h -> 0<wp3_extent w -> 0<wp3_stored_width w ext ->
 wp3_q h<wp3_extent h+wp3_t h-1 -> wp3_q w<wp3_extent w+wp3_stored_width w ext-1 ->
 wp3_views ic oc d h w b o ext wt x wk xn ->
 let s:=wp3_stage_shape ic oc d h w ext in let pos:=wp3_stage_pos h w d ext in
 policy_sum (tg_terms s) (fun k=>if tg_insideb s pos k then
    F (wk (tg_weight_index s o k)) (xn (tg_input_index s b pos k)) else 0%R) =
 wp3_model_sum ic oc d h w b o (fun i j=>F (wt i) (x j)).
Proof.
 intros ic oc d h w b o ext wt x wk xn F Zero Ext H W Sw Qh Qw [Input Weight] s pos.
 unfold s,pos,wp3_stage_shape,wp3_stage_pos.
 rewrite (wp3_window _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F H W Sw Qh Qw).
 unfold wp3_model_sum.
 assert (coord:forall a,wp3_output a+wp3_pad a=2*(wp3_output a/2)+wp3_parity a+wp3_pad a).
 { intro a;unfold wp3_parity;pose proof (Nat.div_mod_eq (wp3_output a) 2);lia. }
 rewrite (coord d),(coord h),(coord w),wp3_phase_terms;unfold wp3_phase_sum.
 fold (wp3_t d) (wp3_t h) (wp3_t w) (wp3_q d) (wp3_q h) (wp3_q w)
      (wp3_flip d) (wp3_flip h) (wp3_flip w).
 apply policy_sum_ext;intros jd Jd;destruct (wpc_inside _ _ _ jd) eqn:InD;[|reflexivity].
 apply policy_sum_ext;intros jh Jh;destruct (wpc_inside _ _ _ jh) eqn:InH;[|reflexivity].
 set (f:=fun jw iw=>policy_sum ic (fun c=>F
   (wt (wp3_weight_addr oc d h w o c (wp3_flip d jd) (wp3_flip h jh) (wp3_flip w jw)))
   (x (wp3_input_addr ic d h w b c (wp3_src d (wp3_flip d jd)) (wp3_src h (wp3_flip h jh)) iw)))).
 etransitivity;[|apply (wp3_width_terms w ext f Ext)].
 apply policy_sum_ext;intros jw Jw;destruct (wpc_inside _ _ _ jw) eqn:InW;[|reflexivity].
 destruct (ext && (jw=?0)) eqn:Dummy.
 - rewrite (policy_sum_ext ic _ (fun _=>0%R));[apply wpc_sum_zero|].
   intros c C;rewrite Weight by assumption;rewrite Dummy;apply Zero.
 - unfold f;apply policy_sum_ext;intros c C;rewrite Weight by assumption;rewrite Dummy.
   rewrite Input by (try exact C;eapply wp3_inside_coord;eassumption).
   rewrite (wp3_input_flip d jd Jd InD),(wp3_input_flip h jh Jh InH);reflexivity.
Qed.

Definition wp3_exact ic oc d h w b o (wt x:nat->Z) :=
 wp3_model_sum ic oc d h w b o (fun i j=>(fp32_word_real (wt i)*fp32_word_real (x j))%R).
Definition wp3_error ic oc d h w b o ext (wt x:nat->Z) :=
 (wpc_exact_factor 20 (tg_terms (wp3_stage_shape ic oc d h w ext)) *
  wp3_model_sum ic oc d h w b o (fun i j=>Rabs (fp32_word_real (wt i))*Rabs (fp32_word_real (x j))) +
  bpow radix2 (-60))%R.

Definition wp3_phase_word ic oc d h w b o ext wt x v :=
 let s:=wp3_stage_shape ic oc d h w ext in
 (ext=true -> wp3_t w=1) /\ 0<wp3_extent h /\ 0<wp3_extent w /\ 0<wp3_stored_width w ext /\
 wp3_q h<wp3_extent h+wp3_t h-1 /\ wp3_q w<wp3_extent w+wp3_stored_width w ext-1 /\
 wp3_q d<wp3_extent d+wp3_t d-1 /\ tg_terms s<=tg_term_limit /\
 exists wk xn, tc_words_valid wk /\ tc_words_valid xn /\ tc_words_small wk /\ tc_words_small xn /\
 wp3_views ic oc d h w b o ext wt x wk xn /\ wpc_rounded_stage s wk xn b o (wp3_stage_pos h w d ext) v.

Theorem wp3_phase_word_bound : forall ic oc d h w b o ext wt x v,
 wp3_phase_word ic oc d h w b o ext wt x v ->
 policy_finite v /\ (Rabs (fp32_word_real v-wp3_exact ic oc d h w b o wt x)<=wp3_error ic oc d h w b o ext wt x)%R.
Proof.
 intros ic oc d h w b o ext wt x v (Ext & H & W & Sw & Qh & Qw & Qd & K & wk & xn & WV & XV & WS & XS & Views & Stage).
 destruct (wpc_published_exact_at _ wpc_profile_wgmma _ _ _ _ _ _ _ K WV XV WS XS
   (wpc_unrounded_stage _ _ _ _ _ _ _ WV XV Stage)) as [Fin Close].
 pose proof (wp3_stage_terms ic oc d h w b o ext wt x wk xn) as Terms.
 destruct policy_zero_finite as [_ Z0].
 unfold tg_exact,tg_magnitude in Close.
 rewrite (Terms (fun a b=>(fp32_word_real a*fp32_word_real b)%R) ltac:(intro;cbv beta;rewrite Z0;ring) Ext H W Sw Qh Qw Views),
   (Terms (fun a b=>(Rabs (fp32_word_real a)*Rabs (fp32_word_real b))%R)
     ltac:(intro;cbv beta;rewrite Z0,Rabs_R0;ring) Ext H W Sw Qh Qw Views) in Close.
 exact (conj Fin Close).
Qed.
