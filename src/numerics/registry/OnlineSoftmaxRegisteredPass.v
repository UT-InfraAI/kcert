(** * [loop.online_softmax]: the three-pass row softmax rewritten as online partials (#1061).
    A numerical source pass on a pipeline. Its input is the plain three-pass reference
    [three-pass-softmax/v1] (ThreePass.v: [rowmax], [rowsum] with [1 / S], [normalize]) of [rows] rows of
    [width] FP32 words under a declared exponential ([fp32-exp-approx/v1] or [fp32-exp-software/v2]); its
    request is the packet and step split [steps, lanes, rows2] of the online form. The candidate is the
    six-stage online-partials source [online-partials-approx/v1] (OnlineSoftmax.v) at the tree
    [(steps, lanes, rows2, width2)], [width2 = width / (steps lanes rows2)], so [loop.warp_row_softmax]
    and the exact stage passes of the online package apply to it unchanged.

    The candidate is not bit-exact against the reference, so the pass is accepted under the numerical
    policy [fp32-online-softmax/v1]: both forms are bounded against the exact real softmax, the
    candidate's envelope lies inside the reference's, and the two outputs are within the sum of the
    envelopes ([online_softmax_pass_refines]).

    [online_log_pass_refines] covers the declared log of the computed sum, followed by addition of
    the maximum for logsumexp or a final subtraction for log-softmax. The latter can overflow
    in its initial subtraction on a finite row.

    [online_softmax_validate] checks the common shape and load conditions. The front end
    [bench/problems/kernelbench_softmax/online/online_pass.py] recognizes sources, stage bindings
    and contracts. [OnlineSoftmaxPassCases.v] checks its integer mirror on representative requests. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz Strings.String Lists.List Bool.Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding FloatingExpApproximation PolicySums
 PolicyOperations PolicyBracket.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail OnlineSoftmax ThreePass LogTail.
Import ListNotations.
Open Scope Z_scope.

Definition online_softmax_entry_name : string := "loop.online_softmax".
Definition online_softmax_entry_version : nat := 1.
Definition online_softmax_policy_name : string := "fp32-online-softmax/v1".
Definition online_softmax_source_algorithm : string := "three-pass-softmax/v1".
Definition online_softmax_candidate_algorithm : string := "online-partials-approx/v1".

Inductive online_softmax_kind := SoftmaxRows | LogSumExpRows | LogSoftmaxRows.
Inductive online_softmax_exp := DeclaredExpApprox | DeclaredExpSoftware.
Record online_softmax_request := {
  request_kind:online_softmax_kind; request_exp:online_softmax_exp;
  request_rows:Z; request_width:Z; request_steps:Z; request_lanes:Z; request_rows2:Z }.
Inductive online_softmax_refusal :=
  | RefusedRowLength | RefusedSteps | RefusedLanes | RefusedRows2 | RefusedPacketCount
  | RefusedCombineCount | RefusedWidthBound | RefusedLoad | RefusedReferenceLoad | RefusedEnvelope.
Definition online_softmax_refusal_name r : string := match r with
  | RefusedRowLength=>"row-length" | RefusedSteps=>"steps" | RefusedLanes=>"lanes"
  | RefusedRows2=>"rows2" | RefusedPacketCount=>"packet-count" | RefusedCombineCount=>"combine-count"
  | RefusedWidthBound=>"width-bound" | RefusedLoad=>"online-load" | RefusedReferenceLoad=>"reference-load"
  | RefusedEnvelope=>"envelope" end.
Record online_softmax_tree := { tree_steps:nat; tree_lanes:nat; tree_rows2:nat; tree_width2:nat; tree_kappa:nat }.
Inductive online_softmax_verdict := OnlineAccepted (tree:online_softmax_tree) | OnlineRefused (reason:online_softmax_refusal).

Definition online_softmax_exp_word e := match e with DeclaredExpApprox=>policy_exp | DeclaredExpSoftware=>software_exp end.
Definition online_softmax_exp_epsilon e := match e with
  | DeclaredExpApprox=>policy_exp_relative | DeclaredExpSoftware=>software_exp_relative end.
Theorem online_softmax_exp_contract : forall e,
 softmax_exp_contract (online_softmax_exp_word e) (online_softmax_exp_epsilon e).
Proof. intros [];[exact approx_exp_contract|exact software_exp_contract]. Qed.

(** The least [k <= 40] with [W <= 2.7182^k], so [W <= e^k]. *)
Fixpoint online_softmax_kappa_from fuel (k:nat) (W:Z) : option nat :=
  match fuel with O=>None
  | S f=>if W*10000^(Z.of_nat k) <=? 27182^(Z.of_nat k) then Some k else online_softmax_kappa_from f (S k) W end.
Definition online_softmax_kappa W := online_softmax_kappa_from 41 0 W.

(** Integer forms of the loads ([u = 2^-24], [2^-20 = 16 u], [2^-50 <= u / 4]). *)
Definition online_load_ok (K A kappa:Z) := 4*(16*K+A+kappa)+1 <=? 16777216.
Definition reference_load_ok e (n kappa:Z) := match e with
  | DeclaredExpApprox=>4*(16+n+kappa)+1 <=? 16777216
  | DeclaredExpSoftware=>4*(16777216+10000*(n+kappa))+10000 <=? 10000*16777216 end.
Definition envelope_ok e (K A n:Z) := match e with
  | DeclaredExpApprox=>16*K+A <=? 16+n
  | DeclaredExpSoftware=>10000*(16*K+A) <=? 16777216+10000*n end.

Definition online_softmax_validate (q:online_softmax_request) : online_softmax_verdict :=
  let width:=request_width q in let steps:=request_steps q in let lanes:=request_lanes q in
  let rows2:=request_rows2 q in
  if negb ((1 <=? request_rows q) && (1 <=? width) && (request_rows q*width <? 2147483648)) then OnlineRefused RefusedRowLength
  else if negb ((1 <=? steps) && (width mod steps =? 0)) then OnlineRefused RefusedSteps
  else let columns:=width/steps in
  if negb ((1 <=? lanes) && (columns mod lanes =? 0)) then OnlineRefused RefusedLanes
  else let packets:=columns/lanes in
  if negb ((1 <=? rows2) && (packets mod rows2 =? 0)) then OnlineRefused RefusedRows2
  else let width2:=packets/rows2 in
  if negb (lanes*steps <=? 1048576) then OnlineRefused RefusedPacketCount
  else if negb (rows2*width2 <=? 1048576) then OnlineRefused RefusedCombineCount
  else match online_softmax_kappa width with None=>OnlineRefused RefusedWidthBound | Some kappa=>
  let K:=steps+1 in let A:=(width2-1)+(rows2-1)+1+(steps-1)+lanes*steps in
  if negb (online_load_ok K A (Z.of_nat kappa)) then OnlineRefused RefusedLoad
  else if negb (reference_load_ok (request_exp q) (width-1) (Z.of_nat kappa)) then OnlineRefused RefusedReferenceLoad
  else if negb (envelope_ok (request_exp q) K A (width-1)) then OnlineRefused RefusedEnvelope
  else OnlineAccepted {|tree_steps:=Z.to_nat steps;tree_lanes:=Z.to_nat lanes;tree_rows2:=Z.to_nat rows2;
    tree_width2:=Z.to_nat width2;tree_kappa:=kappa|} end.

(** ** Soundness of the integer checks *)
Local Open Scope R_scope.
Lemma online_softmax_inr : forall n,INR n=IZR (Z.of_nat n).
Proof. exact INR_IZR_INZ. Qed.
Ltac online_softmax_izr H := repeat (rewrite plus_IZR in H || rewrite mult_IZR in H || rewrite minus_IZR in H).

Lemma online_softmax_kappa_sound : forall fuel k W kappa,(0<=W)%Z ->
 online_softmax_kappa_from fuel k W=Some kappa -> IZR W<=exp (INR kappa).
Proof.
 induction fuel as [|fuel IH];intros k W kappa W0 Found;cbn [online_softmax_kappa_from] in Found;[discriminate|].
 destruct (W*10000^(Z.of_nat k) <=? 27182^(Z.of_nat k))%Z eqn:Check;[|exact (IH (S k) W kappa W0 Found)].
 injection Found as <-;apply Z.leb_le,IZR_le in Check.
 rewrite mult_IZR,<-!pow_IZR in Check.
 replace (INR k) with (INR k*1) by ring;rewrite exp_natural_multiple.
 pose proof row_exp_one_lower as E.
 assert (P:0<10000^k) by (apply pow_lt;lra).
 assert (IZR W<=(27182/10000)^k).
 { replace ((27182/10000)^k) with (27182^k/10000^k) by (unfold Rdiv;rewrite Rpow_mult_distr,pow_inv;reflexivity).
   apply row_le_div;[exact P|exact Check]. }
 apply Rle_trans with ((27182/10000)^k);[exact H|apply pow_incr;lra].
Qed.

Lemma online_load_sound : forall K A kappa,online_load_ok (Z.of_nat K) (Z.of_nat A) (Z.of_nat kappa)=true ->
 INR K*policy_exp_relative+INR A*fp32_u+fp32_u*INR kappa+row_sum_tiny<=1/4.
Proof.
 intros K A kappa Check;apply Z.leb_le,IZR_le in Check.
 online_softmax_izr Check;rewrite !online_softmax_inr.
 unfold policy_exp_relative,row_sum_tiny;rewrite fp32_u_value.
 lra.
Qed.
Lemma reference_load_sound : forall e W kappa,(0<W)%nat ->
 reference_load_ok e (Z.of_nat W-1) (Z.of_nat kappa)=true ->
 three_load (online_softmax_exp_epsilon e) W kappa<=1/4.
Proof.
 intros e W kappa W0 Check;unfold three_load.
 replace (INR (Nat.pred W)) with (IZR (Z.of_nat W-1)) by (rewrite online_softmax_inr,Nat2Z.inj_pred by lia;
  f_equal;lia).
 rewrite online_softmax_inr.
 destruct e;cbn [reference_load_ok online_softmax_exp_epsilon] in *;apply Z.leb_le,IZR_le in Check;
  online_softmax_izr Check;
  unfold policy_exp_relative,software_exp_relative,row_sum_tiny;rewrite fp32_u_value;
  rewrite ?minus_IZR in *;lra.
Qed.

Lemma online_softmax_relative_monotone : forall e1 e2 c1 c2,0<=e1<=e2 -> c1<=c2<1 ->
 row_relative e1 c1<=row_relative e2 c2 /\ row_absolute e1 c1<=row_absolute e2 c2.
Proof.
 intros e1 e2 c1 c2 E C;pose proof rescaled_constants as [[U0 U1] _].
 assert (P:(1+fp32_u)^2*(1+e1)<=(1+fp32_u)^2*(1+e2)) by (apply Rmult_le_compat_l;[cbn;nra|lra]).
 assert (P0:0<=(1+fp32_u)^2*(1+e1)) by (cbn;nra).
 assert (I:/(1-c1)<=/(1-c2)) by (apply Rinv_le_contravar;lra).
 assert (I0:0<=/(1-c1)) by (left;apply Rinv_0_lt_compat;lra).
 assert (Q:(1+fp32_u)^2*(1+e1)/(1-c1)<=(1+fp32_u)^2*(1+e2)/(1-c2)) by (apply Rmult_le_compat;lra).
 assert (D:0<=fp32_u/((1-fp32_u)*(27182/10000))) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
 unfold row_relative,row_absolute;split;[lra|].
 apply Rplus_le_compat_r,Rmult_le_compat_r;lra.
Qed.

Lemma envelope_sound : forall e K A W kappa,(0<W)%nat ->
 envelope_ok e (Z.of_nat K) (Z.of_nat A) (Z.of_nat W-1)=true ->
 INR K*policy_exp_relative+INR A*fp32_u+fp32_u*INR kappa+row_sum_tiny<=three_load (online_softmax_exp_epsilon e) W kappa.
Proof.
 intros e K A W kappa W0 Check;unfold three_load.
 replace (INR (Nat.pred W)) with (IZR (Z.of_nat W-1)) by (rewrite online_softmax_inr,Nat2Z.inj_pred by lia;
  f_equal;lia).
 rewrite !online_softmax_inr.
 destruct e;cbn [envelope_ok online_softmax_exp_epsilon] in *;apply Z.leb_le,IZR_le in Check;
  online_softmax_izr Check;
  unfold policy_exp_relative,software_exp_relative;rewrite fp32_u_value;rewrite ?minus_IZR in *;lra.
Qed.

(** What acceptance establishes. *)
Definition online_softmax_accepted q t : Prop :=
 let T:=tree_steps t in let L:=tree_lanes t in let R:=tree_rows2 t in let W2:=tree_width2 t in
 let W:=online_width T L R W2 in let kappa:=tree_kappa t in
 Z.of_nat W=request_width q /\ (0<request_rows q)%Z /\
 (0<T)%nat /\ (0<L)%nat /\ (0<R)%nat /\ (0<W2)%nat /\
 (Z.of_nat (L*T)<=1048576)%Z /\ (Z.of_nat (R*W2)<=1048576)%Z /\
 INR W<=exp (INR kappa) /\ online_load T L R W2 kappa<=1/4 /\
 three_load (online_softmax_exp_epsilon (request_exp q)) W kappa<=1/4 /\
 online_load T L R W2 kappa<=three_load (online_softmax_exp_epsilon (request_exp q)) W kappa.

Theorem online_softmax_validate_sound : forall q t,online_softmax_validate q=OnlineAccepted t ->
 online_softmax_accepted q t.
Proof.
 intros [kind e rows width steps lanes rows2] t Valid;unfold online_softmax_validate in Valid;
  cbn [request_kind request_exp request_rows request_width request_steps request_lanes request_rows2] in Valid.
 destruct ((1 <=? rows)%Z && (1 <=? width)%Z && (rows*width <? 2147483648)%Z) eqn:Rows;cbn [negb] in Valid;[|discriminate].
 destruct ((1 <=? steps)%Z && (width mod steps =? 0)%Z) eqn:Steps;cbn [negb] in Valid;[|discriminate].
 destruct ((1 <=? lanes)%Z && ((width/steps) mod lanes =? 0)%Z) eqn:Lanes;cbn [negb] in Valid;[|discriminate].
 destruct ((1 <=? rows2)%Z && ((width/steps/lanes) mod rows2 =? 0)%Z) eqn:Rows2;cbn [negb] in Valid;[|discriminate].
 destruct (lanes*steps <=? 1048576)%Z eqn:Packet;cbn [negb] in Valid;[|discriminate].
 destruct (rows2*(width/steps/lanes/rows2) <=? 1048576)%Z eqn:Combine;cbn [negb] in Valid;[|discriminate].
 destruct (online_softmax_kappa width) as [kappa|] eqn:Kappa;[|discriminate].
 set (width2:=(width/steps/lanes/rows2)%Z) in *.
 set (K:=(steps+1)%Z) in *;set (A:=(width2-1+(rows2-1)+1+(steps-1)+lanes*steps)%Z) in *.
 destruct (online_load_ok K A (Z.of_nat kappa)) eqn:Load;cbn [negb] in Valid;[|discriminate].
 destruct (reference_load_ok e (width-1) (Z.of_nat kappa)) eqn:Reference;cbn [negb] in Valid;[|discriminate].
 destruct (envelope_ok e K A (width-1)) eqn:Envelope;cbn [negb] in Valid;[|discriminate].
 injection Valid as <-.
 apply andb_true_iff in Rows as [[R1 W1]%andb_true_iff RW];apply Z.leb_le in R1,W1;apply Z.ltb_lt in RW.
 apply andb_true_iff in Steps as [S1 SM];apply Z.leb_le in S1;apply Z.eqb_eq in SM.
 apply andb_true_iff in Lanes as [L1 LM];apply Z.leb_le in L1;apply Z.eqb_eq in LM.
 apply andb_true_iff in Rows2 as [Q1 QM];apply Z.leb_le in Q1;apply Z.eqb_eq in QM.
 apply Z.leb_le in Packet,Combine.
 pose proof (Z.div_mod width steps ltac:(lia)) as DS;rewrite SM,Z.add_0_r in DS.
 pose proof (Z.div_mod (width/steps) lanes ltac:(lia)) as DL;rewrite LM,Z.add_0_r in DL.
 pose proof (Z.div_mod (width/steps/lanes) rows2 ltac:(lia)) as DQ;rewrite QM,Z.add_0_r in DQ.
 fold width2 in DQ.
 set (columns:=(width/steps)%Z) in *;set (packets:=(columns/lanes)%Z) in *.
 assert (C1:(1<=columns)%Z) by nia.
 assert (P1:(1<=packets)%Z) by nia.
 assert (W21:(1<=width2)%Z) by nia.
 cbn [tree_steps tree_lanes tree_rows2 tree_width2 tree_kappa].
 set (T:=Z.to_nat steps);set (L:=Z.to_nat lanes);set (R:=Z.to_nat rows2);set (W2:=Z.to_nat width2).
 set (W:=online_width T L R W2).
 assert (Width:Z.of_nat W=width).
 { unfold W,T,L,R,W2,online_width,online_columns;rewrite !Nat2Z.inj_mul,!Z2Nat.id by lia;nia. }
 assert (W0:(0<W)%nat) by (apply Nat2Z.inj_lt;rewrite Width;cbn;lia).
 assert (KNat:K=Z.of_nat (online_exponentials T)) by (unfold K,T,online_exponentials;lia).
 assert (ANat:A=Z.of_nat (online_roundings T L R W2)).
 { unfold A,T,L,R,W2,online_roundings;rewrite !Nat2Z.inj_add,Nat2Z.inj_mul,!Nat2Z.inj_pred by lia;
   rewrite !Z2Nat.id by lia;cbn;lia. }
 rewrite KNat,ANat in Load,Envelope.
 rewrite <-Width in Reference,Envelope.
 unfold online_softmax_accepted;cbn [request_kind request_exp request_rows request_width tree_steps tree_lanes tree_rows2
  tree_width2 tree_kappa];cbv zeta;fold T L R W2;fold W.
 split;[exact Width|split;[lia|]].
 split;[unfold T;lia|split;[unfold L;lia|split;[unfold R;lia|split;[unfold W2;lia|]]]].
 split;[unfold L,T;rewrite Nat2Z.inj_mul,!Z2Nat.id by lia;lia|].
 split;[unfold R,W2;rewrite Nat2Z.inj_mul,!Z2Nat.id by lia;lia|].
 split;[rewrite online_softmax_inr,Width;exact (online_softmax_kappa_sound 41 0 width kappa ltac:(lia) Kappa)|].
 split;[exact (online_load_sound _ _ kappa Load)|].
 split;[exact (reference_load_sound e W kappa W0 Reference)|].
 exact (envelope_sound e _ _ W kappa W0 Envelope).
Qed.

(** ** The refinement under [fp32-online-softmax/v1] *)
Theorem online_softmax_pass_refines : forall q t,online_softmax_validate q=OnlineAccepted t ->
 request_kind q=SoftmaxRows ->
 let T:=tree_steps t in let L:=tree_lanes t in let R:=tree_rows2 t in let W2:=tree_width2 t in
 let W:=online_width T L R W2 in let kappa:=tree_kappa t in
 let E:=online_softmax_exp_word (request_exp q) in let eps:=online_softmax_exp_epsilon (request_exp q) in
 let rc:=row_relative policy_exp_relative (online_load T L R W2 kappa) in
 let ac:=row_absolute policy_exp_relative (online_load T L R W2 kappa) in
 let rr:=row_relative eps (three_load eps W kappa) in
 let ar:=row_absolute eps (three_load eps W kappa) in
 Z.of_nat W=request_width q /\ rc<=rr /\ ac<=ar /\
 forall x i,row_finite W x -> (i<W)%nat ->
  policy_finite (online_output T L R W2 x i) /\ policy_finite (three_output E W x i) /\
  Rabs (fp32_word_real (online_output T L R W2 x i)-row_exact W x i)<=rc*row_exact W x i+ac /\
  Rabs (fp32_word_real (three_output E W x i)-row_exact W x i)<=rr*row_exact W x i+ar /\
  Rabs (fp32_word_real (online_output T L R W2 x i)-fp32_word_real (three_output E W x i))<=
   (rc+rr)*row_exact W x i+(ac+ar).
Proof.
 intros q t Valid _ T L R W2 W kappa E eps rc ac rr ar.
 destruct (online_softmax_validate_sound q t Valid) as [Width [_ [T0 [L0 [R0 [W0 [LT [RW [Kappa [Load [Ref Env]]]]]]]]]]].
 fold T L R W2 W kappa eps in Width,T0,L0,R0,W0,LT,RW,Kappa,Load,Ref,Env.
 assert (Eps:0<=policy_exp_relative<=eps).
 { unfold eps;destruct (request_exp q);cbn;unfold policy_exp_relative,software_exp_relative;lra. }
 destruct (online_softmax_relative_monotone policy_exp_relative eps (online_load T L R W2 kappa) (three_load eps W kappa)
  Eps ltac:(lra)) as [RelOrder AbsOrder].
 split;[exact Width|split;[exact RelOrder|split;[exact AbsOrder|]]].
 intros x i Finite I.
 assert (WPos:(0<W)%nat) by lia.
 destruct (online_softmax_bound T L R W2 kappa x i T0 L0 R0 W0 LT RW Kappa Load Finite I) as [CF CB].
 destruct (three_softmax_bound E eps W kappa x i (online_softmax_exp_contract (request_exp q)) WPos Kappa Ref Finite I)
  as [RF RB].
 fold W in CF,CB;fold rc ac in CB;fold rr ar in RB.
 split;[exact CF|split;[exact RF|split;[exact CB|split;[exact RB|]]]].
 set (y:=row_exact W x i) in *.
 replace (fp32_word_real (online_output T L R W2 x i)-fp32_word_real (three_output E W x i)) with
  ((fp32_word_real (online_output T L R W2 x i)-y)-(fp32_word_real (three_output E W x i)-y)) by ring.
 set (dc:=fp32_word_real (online_output T L R W2 x i)-y) in *.
 set (dr:=fp32_word_real (three_output E W x i)-y) in *.
 assert (Tri:Rabs (dc-dr)<=Rabs dc+Rabs dr).
 { unfold Rminus at 1;eapply Rle_trans;[apply Rabs_triang|rewrite Rabs_Ropp;lra]. }
 rewrite Rmult_plus_distr_r.
 lra.
Qed.

(** The two logarithmic source forms share the reduction shape checks.
    [normalize = true] selects the log-softmax subtraction epilogue. *)
Theorem online_log_pass_refines : forall q t (normalize:bool),
 online_softmax_validate q=OnlineAccepted t ->
 request_kind q=(if normalize then LogSoftmaxRows else LogSumExpRows) ->
 let T:=tree_steps t in let L:=tree_lanes t in let R:=tree_rows2 t in let W2:=tree_width2 t in
 let W:=online_width T L R W2 in let k:=tree_kappa t in
 let E:=online_softmax_exp_word (request_exp q) in let eps:=online_softmax_exp_epsilon (request_exp q) in
 forall x i,row_finite W x -> (i<W)%nat ->
 row_log_comparison normalize W x i (online_maximum T L R W2 x) (online_total T L R W2 x)
  (three_maximum W x) (three_total E W x) (INR k) (online_load T L R W2 k) (three_load eps W k).
Proof.
 intros q t normalize Valid Kind T L R W2 W k E eps x i Finite I.
 destruct (online_softmax_validate_sound q t Valid) as
  [Width [_ [T0 [L0 [R0 [W0 [LT [RW [Kappa [Load [Ref Env]]]]]]]]]]].
 eapply row_log_refines;[exact Finite|exact I| | |exact Env].
 - apply online_sum_budget;assumption.
 - apply three_sum_budget;[apply online_softmax_exp_contract|lia|exact Kappa|exact Ref|exact Finite].
Qed.
