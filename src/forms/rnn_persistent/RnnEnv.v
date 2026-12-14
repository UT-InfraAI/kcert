(** * Dimensions, thread coordinates and the launch environment of the persistent RNN kernel (milestone 7)

    [rnn_dims_ok]: the LSTM form ([rd_lstm = true], four gates), the divisibility the layout relies on
    ([U | H], [S | H], [4 | KS], [BS | B]), enough threads for the dot and gate roles, [0 < T < 2^31 - 1],
    and every dimension and stride below [2^20] (so no index computation wraps). A thread has id
    [0 <= tid < NT] in block [0 <= blk < 2 * (H/U)] (at most two directions).

    [launch_fresh env0]: the launch environment binds nothing but the eight argument views (ids 0-7) and the
    three scratch views (120-122), so every id the kernel binds is fresh.

    The bounds lemmas give every closed-form value of [RnnIndex] a range: the small coordinates are below
    [2^21], the flat positions below [2^62]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex.
Import ListNotations.
Open Scope Z_scope.

Record rnn_geometry_ok (dims : rnn_dims) : Prop := {
  dk_units : (0 < rd_units dims)%nat;
  dk_units_div : (rd_hidden dims mod rd_units dims = 0)%nat;
  dk_slices : (0 < rd_slices dims)%nat;
  dk_slices_div : (rd_hidden dims mod rd_slices dims = 0)%nat;
  dk_ks : (0 < r_ks dims)%nat;
  dk_ks_div : (r_ks dims mod 4 = 0)%nat;
  dk_groups : (0 < rd_groups dims)%nat;
  dk_groups_div : (rd_batch dims mod rd_groups dims = 0)%nat;
  dk_batch : (0 < rd_batch dims)%nat;
  dk_dot_threads : (4 * rd_units dims * rd_slices dims * rd_groups dims <= rd_threads dims)%nat;
  dk_gate_threads : (4 * rd_units dims * rd_batch dims <= rd_threads dims)%nat;
  dk_steps : (0 < rd_steps dims)%nat;
  dk_steps_max : z (rd_steps dims) < 2^20;
  dk_hidden_max : z (rd_hidden dims) < 2^12;
  dk_batch_max : z (rd_batch dims) < 2^12;
  dk_threads_max : z (rd_threads dims) < 2^12;
  dk_gx_t : z (rd_gx_t dims) < 2^24;
  dk_gx_b : z (rd_gx_b dims) < 2^24;
  dk_out_t : z (rd_out_t dims) < 2^24;
  dk_out_b : z (rd_out_b dims) < 2^24;
}.

Record rnn_dims_ok (dims : rnn_dims) : Prop := {
  dk_lstm : rd_lstm dims = true;
  dk_geometry :> rnn_geometry_ok dims
}.

Definition launch_fresh (env0 : runtime_environment) : Prop :=
  forall id, ~ (id < 8 \/ 120 <= id <= 122)%nat -> env0 id = None.

(** Every id the kernel binds outside its bodies has tag 8 (singletons), 9 (constant operands) or a family
    tag [10 <= f < 120], so it is none of the launch ids. *)
Lemma tag_fresh : forall env0 id, launch_fresh env0 -> (8 <= id_tag id < 120)%nat -> env0 id = None.
Proof.
  intros env0 id Fresh Tag; apply Fresh; unfold id_tag in Tag.
  intros Small; assert (Low : (id < 128)%nat) by lia; rewrite Nat.mod_small in Tag by exact Low; lia.
Qed.
Lemma kid_fresh : forall env0 s, launch_fresh env0 -> env0 (kid s) = None.
Proof. intros env0 s Fresh; apply tag_fresh; [exact Fresh|rewrite kid_tag; lia]. Qed.
Lemma kc_fresh : forall env0 s, launch_fresh env0 -> env0 (kc s) = None.
Proof. intros env0 s Fresh; apply tag_fresh; [exact Fresh|rewrite kc_tag; lia]. Qed.
Lemma fam_fresh : forall env0 f i, launch_fresh env0 -> (10 <= f < 120)%nat -> env0 (fam f i) = None.
Proof. intros env0 f i Fresh Range; apply tag_fresh; [exact Fresh|rewrite fam_tag; lia]. Qed.

Section Lstm.
#[local] Set Default Proof Using "All".
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).

Lemma gates_four : r_gates dims = 4%nat.
Proof. unfold r_gates; rewrite (dk_lstm _ Ok); reflexivity. Qed.

End Lstm.

Section Bounds.
#[local] Set Default Proof Using "All".
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).

Lemma hu_pos : (0 < rd_hidden dims / rd_units dims)%nat.
Proof.
  pose proof (dk_units _ Ok); pose proof (dk_units_div _ Ok); pose proof (dk_ks _ Ok).
  assert (Hp : (0 < rd_hidden dims)%nat).
  { unfold r_ks in H1; destruct (Nat.eq_dec (rd_hidden dims) 0) as [E|E]; [rewrite E, Nat.Div0.div_0_l in H1; lia|lia]. }
  apply Nat.Div0.mod_divides in H0 as [c Hc]; rewrite Hc, Nat.mul_comm, Nat.div_mul by lia.
  destruct c; [rewrite Hc in Hp; lia|lia].
Qed.

Lemma zdiv_cap : forall a b A, 0 <= a < A -> 0 < b -> 0 <= a / b < A.
Proof. intros a b A Ra Rb; split; [apply Z.div_pos; lia|]; apply (Z.le_lt_trans _ a); [apply Z.div_le_upper_bound; nia|lia]. Qed.
Lemma zmod_cap : forall a b A, 0 <= a < A -> 0 < b -> 0 <= a mod b < A.
Proof. intros a b A Ra Rb; pose proof (Z.mod_pos_bound a b Rb); pose proof (Z.mod_le a b ltac:(lia) Rb); lia. Qed.
Lemma zmod_small_cap : forall a b A, 0 < b <= A -> 0 <= a mod b < A.
Proof. intros a b A Rb; pose proof (Z.mod_pos_bound a b ltac:(lia)); lia. Qed.

Local Notation zH := (z (rd_hidden dims)).
Lemma c_hidden : 0 <= zH < 2^12. Proof. pose proof (dk_hidden_max _ Ok); unfold z in *; lia. Qed.
Lemma c_batch : 0 < z (rd_batch dims) < 2^12. Proof. pose proof (dk_batch_max _ Ok); pose proof (dk_batch _ Ok); unfold z in *; lia. Qed.
Lemma c_threads : 0 <= z (rd_threads dims) < 2^12. Proof. pose proof (dk_threads_max _ Ok); unfold z in *; lia. Qed.
Lemma c_units : 0 < z (rd_units dims) <= zH.
Proof.
  pose proof (dk_units _ Ok); pose proof (dk_units_div _ Ok); pose proof hu_pos.
  apply Nat.Div0.mod_divides in H0 as [c Hc]; unfold z in *; split; [lia|].
  rewrite Hc in H1 |- *; rewrite Nat.mul_comm, Nat.div_mul in H1 by lia; nia.
Qed.
Lemma c_slices : 0 < z (rd_slices dims) < 2^12.
Proof. pose proof (dk_slices _ Ok); pose proof (dk_dot_threads _ Ok); pose proof (dk_threads_max _ Ok); pose proof (dk_units _ Ok);
  pose proof (dk_groups _ Ok); unfold z in *; nia. Qed.
Lemma c_groups : 0 < z (rd_groups dims) < 2^12.
Proof. pose proof (dk_dot_threads _ Ok); pose proof (dk_threads_max _ Ok); pose proof (dk_units _ Ok); pose proof (dk_slices _ Ok);
  pose proof (dk_groups _ Ok); unfold z in *; nia. Qed.
Lemma c_ks : 0 < z (r_ks dims) < 2^12.
Proof. pose proof (dk_ks _ Ok); pose proof (dk_hidden_max _ Ok); pose proof (dk_slices _ Ok); unfold z, r_ks in *.
  pose proof (Nat.Div0.div_le_upper_bound (rd_hidden dims) (rd_slices dims) (rd_hidden dims) ltac:(nia)); lia. Qed.
Lemma c_pitch : 0 < z (r_pitch dims) < 2^13. Proof. pose proof c_ks; unfold r_pitch, z in *; lia. Qed.
Lemma c_slab : 0 < z (r_slab dims) < 2^25. Proof. pose proof c_slices; pose proof c_pitch; unfold r_slab, z in *; nia. Qed.
Lemma c_br : 0 <= z (r_br dims) < 2^12.
Proof. pose proof c_batch; pose proof (dk_groups _ Ok); unfold r_br, z in *.
  pose proof (Nat.Div0.div_le_upper_bound (rd_batch dims) (rd_groups dims) (rd_batch dims) ltac:(nia)); lia. Qed.
Lemma c_hu : 0 < z (rd_hidden dims / rd_units dims) < 2^12.
Proof. pose proof hu_pos; pose proof c_hidden; pose proof (dk_units _ Ok); unfold z in *.
  pose proof (Nat.Div0.div_le_upper_bound (rd_hidden dims) (rd_units dims) (rd_hidden dims) ltac:(nia)); lia. Qed.
Lemma c_gus : 0 < z (r_gates dims * rd_units dims * rd_slices dims) < 2^12.
Proof. unfold r_gates; destruct (rd_lstm dims); pose proof (dk_dot_threads _ Ok); pose proof (dk_threads_max _ Ok); pose proof (dk_units _ Ok);
  pose proof (dk_slices _ Ok); pose proof (dk_groups _ Ok); unfold z in *; nia. Qed.
Lemma c_gusbs : 0 < z (r_gates dims * rd_units dims * rd_slices dims * rd_groups dims) < 2^12.
Proof. unfold r_gates; destruct (rd_lstm dims); pose proof (dk_dot_threads _ Ok); pose proof (dk_threads_max _ Ok); pose proof (dk_units _ Ok);
  pose proof (dk_slices _ Ok); pose proof (dk_groups _ Ok); unfold z in *; nia. Qed.
Lemma c_gub : 0 < z (r_gates dims * rd_units dims * rd_batch dims) < 2^12.
Proof. unfold r_gates; destruct (rd_lstm dims); pose proof (dk_gate_threads _ Ok); pose proof (dk_threads_max _ Ok); pose proof (dk_units _ Ok);
  pose proof (dk_batch _ Ok); unfold z in *; nia. Qed.
Lemma c_bu : 0 < z (rd_batch dims * rd_units dims) < 2^12.
Proof. pose proof (dk_gate_threads _ Ok); pose proof (dk_threads_max _ Ok); pose proof (dk_units _ Ok);
  pose proof (dk_batch _ Ok); unfold z in *; nia. Qed.
Lemma c_ub : 0 < z (rd_units dims * rd_batch dims) < 2^12.
Proof. pose proof c_bu; unfold z in *; rewrite Nat.mul_comm; exact H. Qed.
Lemma c_gh : 0 <= z (r_gates dims * rd_hidden dims) < 2^14.
Proof. unfold r_gates; destruct (rd_lstm dims); pose proof c_hidden; unfold z in *; lia. Qed.
Lemma c_ghh : 0 <= z (r_gates dims * rd_hidden dims * rd_hidden dims) < 2^26.
Proof. unfold r_gates; destruct (rd_lstm dims); pose proof c_hidden; unfold z in *; nia. Qed.
Lemma c_strides : 0 <= z (rd_gx_t dims) < 2^24 /\ 0 <= z (rd_gx_b dims) < 2^24 /\ 0 <= z (rd_out_t dims) < 2^24 /\ 0 <= z (rd_out_b dims) < 2^24.
Proof. pose proof (dk_gx_t _ Ok); pose proof (dk_gx_b _ Ok); pose proof (dk_out_t _ Ok); pose proof (dk_out_b _ Ok); unfold z in *; lia. Qed.
Lemma c_steps : 0 < z (rd_steps dims) < 2^20. Proof. pose proof (dk_steps _ Ok); pose proof (dk_steps_max _ Ok); unfold z in *; lia. Qed.
Lemma c_vec : 0 <= z (r_vec dims) < 2^24.
Proof. pose proof c_hidden; pose proof c_batch; unfold r_vec, z in *.
  pose proof (Nat.Div0.div_le_upper_bound (rd_batch dims * rd_hidden dims) 4 (rd_batch dims * rd_hidden dims) ltac:(nia)); nia. Qed.
Lemma c_h4 : 0 < z (rd_hidden dims / 4) < 2^12.
Proof. pose proof c_ks; pose proof (dk_ks_div _ Ok); pose proof c_hidden; pose proof (dk_slices _ Ok); unfold z, r_ks in *.
  apply Nat.Div0.mod_divides in H0 as [c Hc]. split.
  - assert (Le : (4 <= rd_hidden dims)%nat).
    { pose proof (Nat.Div0.div_le_upper_bound (rd_hidden dims) (rd_slices dims) (rd_hidden dims) ltac:(nia)). lia. }
    pose proof (Nat.div_str_pos (rd_hidden dims) 4 ltac:(lia)); lia.
  - pose proof (Nat.Div0.div_le_upper_bound (rd_hidden dims) 4 (rd_hidden dims) ltac:(nia)); lia. Qed.

(** ** Caps of the closed forms *)
Local Notation V := (fun f => f dims tid blk).
Ltac caps := pose proof c_hidden; pose proof c_batch; pose proof c_threads; pose proof c_units; pose proof c_slices;
  pose proof c_groups; pose proof c_ks; pose proof c_pitch; pose proof c_slab; pose proof c_br; pose proof c_hu; pose proof c_gus;
  pose proof c_gusbs; pose proof c_gub; pose proof c_bu; pose proof c_ub; pose proof c_gh; pose proof c_ghh; pose proof c_strides;
  pose proof c_steps; pose proof c_vec; pose proof c_h4.

Lemma b_d : 0 <= v_d dims blk <= 1.
Proof.
  pose proof c_hu; unfold v_d; split; [apply Z.div_pos; lia|].
  apply Z.lt_succ_r, Z.div_lt_upper_bound; lia.
Qed.
Lemma b_jb : 0 <= v_jb dims blk < 2^12. Proof. pose proof c_hu; unfold v_jb; apply zmod_small_cap; lia. Qed.
Lemma b_j0 : 0 <= v_j0 dims blk < 2^24. Proof. pose proof b_jb; caps; unfold v_j0; nia. Qed.
Lemma b_tmg : 0 <= v_tmg dims tid < 2^12. Proof. caps; unfold v_tmg; apply zmod_cap; lia. Qed.
Lemma b_lr : 0 <= v_lr dims tid < 2^12. Proof. pose proof b_tmg; caps; unfold v_lr; apply zdiv_cap; lia. Qed.
Lemma b_q : 0 <= v_q dims tid < 2^12. Proof. caps; unfold v_q; apply zmod_cap; lia. Qed.
Lemma b_tdg : 0 <= v_tdg dims tid < 2^12. Proof. caps; unfold v_tdg; apply zdiv_cap; lia. Qed.
Lemma b_b0 : 0 <= v_b0 dims tid < 2^24. Proof. pose proof b_tdg; caps; unfold v_b0; nia. Qed.
Lemma b_lrg : 0 <= v_lrg dims tid < 2^12. Proof. pose proof b_lr; caps; unfold v_lrg; apply zdiv_cap; lia. Qed.
Lemma b_lru : 0 <= v_lru dims tid < 2^12. Proof. pose proof b_lr; caps; unfold v_lru; apply zmod_cap; lia. Qed.
Lemma b_rowg : 0 <= v_rowg dims tid < 2^24. Proof. pose proof b_lrg; caps; unfold v_rowg; nia. Qed.
Lemma b_row1 : 0 <= v_row1 dims tid blk < 2^25. Proof. pose proof b_rowg; pose proof b_j0; unfold v_row1; lia. Qed.
Lemma b_row : 0 <= v_row dims tid blk < 2^26. Proof. pose proof b_row1; pose proof b_lru; unfold v_row; lia. Qed.
Lemma b_dghh : 0 <= v_dghh dims blk < 2^26. Proof. pose proof b_d; caps; unfold v_dghh; nia. Qed.
Lemma b_rowh : 0 <= v_rowh dims tid blk < 2^38. Proof. pose proof b_row; caps; unfold v_rowh; nia. Qed.
Lemma b_wb1 : 0 <= v_wb1 dims tid blk < 2^39. Proof. pose proof b_dghh; pose proof b_rowh; unfold v_wb1; lia. Qed.
Lemma b_qks : 0 <= v_qks dims tid < 2^24. Proof. pose proof b_q; caps; unfold v_qks; nia. Qed.
Lemma b_wbase : 0 <= v_wbase dims tid blk < 2^40. Proof. pose proof b_wb1; pose proof b_qks; unfold v_wbase; lia. Qed.
Lemma b_ab : 0 <= v_ab dims tid < 2^12. Proof. caps; unfold v_ab; apply zmod_cap; lia. Qed.
Lemma b_tdb : 0 <= v_tdb dims tid < 2^12. Proof. caps; unfold v_tdb; apply zdiv_cap; lia. Qed.
Lemma b_au : 0 <= v_au dims tid < 2^12. Proof. pose proof b_tdb; caps; unfold v_au; apply zmod_cap; lia. Qed.
Lemma b_ag : 0 <= v_ag dims tid < 2^12. Proof. caps; unfold v_ag; apply zdiv_cap; lia. Qed.
Lemma b_aj : 0 <= v_aj dims tid blk < 2^25. Proof. pose proof b_j0; pose proof b_au; unfold v_aj; lia. Qed.
Lemma b_dgh : 0 <= v_dgh dims blk < 2^14. Proof. pose proof b_d; caps; unfold v_dgh; nia. Qed.
Lemma b_agh : 0 <= v_agh dims tid < 2^24. Proof. pose proof b_ag; caps; unfold v_agh; nia. Qed.
Lemma b_bh1 : 0 <= v_bh1 dims tid blk < 2^25. Proof. pose proof b_dgh; pose proof b_agh; unfold v_bh1; lia. Qed.
Lemma b_bidx : 0 <= v_bidx dims tid blk < 2^26. Proof. pose proof b_bh1; pose proof b_aj; unfold v_bidx; lia. Qed.
Lemma b_abgx : 0 <= v_abgx dims tid < 2^36. Proof. pose proof b_ab; caps; unfold v_abgx; nia. Qed.
Lemma b_gxc1 : 0 <= v_gxc1 dims tid blk < 2^37. Proof. pose proof b_abgx; pose proof b_bh1; unfold v_gxc1; lia. Qed.
Lemma b_gxpart : 0 <= v_gxpart dims tid blk < 2^38. Proof. pose proof b_gxc1; pose proof b_aj; unfold v_gxpart; lia. Qed.
Lemma b_agu : 0 <= v_agu dims tid < 2^24. Proof. pose proof b_ag; caps; unfold v_agu; nia. Qed.
Lemma b_agua : 0 <= v_agua dims tid < 2^25. Proof. pose proof b_agu; pose proof b_au; unfold v_agua; lia. Qed.
Lemma b_pbb : 0 <= v_pbb dims tid < 2^37. Proof. pose proof b_agua; caps; unfold v_pbb; nia. Qed.
Lemma b_pbab : 0 <= v_pbab dims tid < 2^38. Proof. pose proof b_pbb; pose proof b_ab; unfold v_pbab; lia. Qed.
Lemma b_pbase : 0 <= v_pbase dims tid < 2^50. Proof. pose proof b_pbab; caps; unfold v_pbase; nia. Qed.
Lemma b_bb : 0 <= v_bb dims tid < 2^12. Proof. caps; unfold v_bb; apply zmod_cap; lia. Qed.
Lemma b_bu : 0 <= v_bu dims tid < 2^12. Proof. caps; unfold v_bu; apply zdiv_cap; lia. Qed.
Lemma b_bj : 0 <= v_bj dims tid blk < 2^25. Proof. pose proof b_j0; pose proof b_bu; unfold v_bj; lia. Qed.
Lemma b_bub : 0 <= v_bub dims tid < 2^24. Proof. pose proof b_bu; caps; unfold v_bub; nia. Qed.
Lemma b_abase : 0 <= v_abase dims tid < 2^25. Proof. pose proof b_bub; pose proof b_bb; unfold v_abase; lia. Qed.
Lemma b_db : 0 <= v_db dims blk < 2^12. Proof. pose proof b_d; caps; unfold v_db; nia. Qed.
Lemma b_dbbb : 0 <= v_dbbb dims tid blk < 2^13. Proof. pose proof b_db; pose proof b_bb; unfold v_dbbb; lia. Qed.
Lemma b_ch : 0 <= v_ch dims tid blk < 2^25. Proof. pose proof b_dbbb; caps; unfold v_ch; nia. Qed.
Lemma b_cidx : 0 <= v_cidx dims tid blk < 2^26. Proof. pose proof b_ch; pose proof b_bj; unfold v_cidx; lia. Qed.
Lemma b_bbob : 0 <= v_bbob dims tid < 2^36. Proof. pose proof b_bb; caps; unfold v_bbob; nia. Qed.
Lemma b_dh : 0 <= v_dh dims blk < 2^12. Proof. pose proof b_d; caps; unfold v_dh; nia. Qed.
Lemma b_oc1 : 0 <= v_oc1 dims tid blk < 2^37. Proof. pose proof b_bbob; pose proof b_dh; unfold v_oc1; lia. Qed.
Lemma b_ocol : 0 <= v_ocol dims tid blk < 2^38. Proof. pose proof b_oc1; pose proof b_bj; unfold v_ocol; lia. Qed.
Lemma b_bbgx : 0 <= v_bbgx dims tid < 2^36. Proof. pose proof b_bb; caps; unfold v_bbgx; nia. Qed.
Lemma b_bg1 : 0 <= v_bg1 dims tid blk < 2^37. Proof. pose proof b_bbgx; pose proof b_dgh; unfold v_bg1; lia. Qed.
Lemma b_bg2 : 0 <= v_bg2 dims tid blk < 2^38. Proof. pose proof b_bg1; caps; unfold v_bg2, z in *; lia. Qed.
Lemma b_bgxpart : 0 <= v_bgxpart dims tid blk < 2^39. Proof. pose proof b_bg2; pose proof b_bj; unfold v_bgxpart; lia. Qed.
Lemma b_bbsp : 0 <= v_bbsp dims tid < 2^37. Proof. pose proof b_bb; caps; unfold v_bbsp; nia. Qed.
Lemma b_bjks : 0 <= v_bjks dims tid blk < 2^25. Proof. pose proof b_bj; caps; unfold v_bjks; apply zdiv_cap; lia. Qed.
Lemma b_bjp : 0 <= v_bjp dims tid blk < 2^38. Proof. pose proof b_bjks; caps; unfold v_bjp; nia. Qed.
Lemma b_bjm : 0 <= v_bjm dims tid blk < 2^25. Proof. pose proof b_bj; caps; unfold v_bjm; apply zmod_cap; lia. Qed.
Lemma b_hp1 : 0 <= v_hp1 dims tid blk < 2^39. Proof. pose proof b_bbsp; pose proof b_bjp; unfold v_hp1; lia. Qed.
Lemma b_hpidx : 0 <= v_hpidx dims tid blk < 2^40. Proof. pose proof b_hp1; pose proof b_bjm; unfold v_hpidx; lia. Qed.
Lemma b_qp : 0 <= v_qp dims tid < 2^25. Proof. pose proof b_q; caps; unfold v_qp; nia. Qed.
Lemma b_lrb : 0 <= v_lrb dims tid < 2^24. Proof. pose proof b_lr; caps; unfold v_lrb; nia. Qed.
Section RowCaps.
Variable b : nat.
Hypothesis Hb : z b < 2^12.
Lemma f_b0b : 0 <= v_b0b dims tid b < 2^25. Proof. pose proof b_b0; unfold v_b0b, z in *; lia. Qed.
Lemma f_hb1 : 0 <= v_hb1 dims tid b < 2^50. Proof. pose proof f_b0b; caps; unfold v_hb1; nia. Qed.
Lemma f_hbase : 0 <= v_hbase dims tid b < 2^51. Proof. pose proof f_hb1; pose proof b_qp; unfold v_hbase; lia. Qed.
Lemma f_pl2 : 0 <= v_pl2 dims tid b < 2^26. Proof. pose proof f_b0b; pose proof b_lrb; unfold v_pl2; lia. Qed.
Lemma f_pl3 : 0 <= v_pl3 dims tid b < 2^38. Proof. pose proof f_pl2; caps; unfold v_pl3; nia. Qed.
Lemma f_pidx : 0 <= v_pidx dims tid b < 2^39. Proof. pose proof f_pl3; pose proof b_q; unfold v_pidx; lia. Qed.
End RowCaps.
Section RoundCaps.
Variable r : nat.
Hypothesis Hr : 0 <= z (r * rd_threads dims) < 2^25.
Lemma f_e : 0 <= v_e dims tid r < 2^26. Proof. caps; unfold v_e; lia. Qed.
Lemma f_hb : 0 <= v_hb dims tid r < 2^26. Proof. pose proof f_e; caps; unfold v_hb; apply zdiv_cap; lia. Qed.
Lemma f_hm : 0 <= v_hm dims tid r < 2^12. Proof. caps; unfold v_hm; apply zmod_small_cap; lia. Qed.
Lemma f_hk : 0 <= v_hk dims tid r < 2^14. Proof. pose proof f_hm; unfold v_hk; lia. Qed.
Lemma f_hbd : 0 <= v_hbd dims tid blk r < 2^27. Proof. pose proof f_hb; pose proof b_db; unfold v_hbd; lia. Qed.
Lemma f_h0r : 0 <= v_h0r dims tid blk r < 2^39. Proof. pose proof f_hbd; caps; unfold v_h0r; nia. Qed.
Lemma f_h0b : 0 <= v_h0b dims tid blk r < 2^40. Proof. pose proof f_h0r; pose proof f_hk; unfold v_h0b; lia. Qed.
Lemma f_ob : 0 <= v_ob dims tid r < 2^50. Proof. pose proof f_hb; caps; unfold v_ob; nia. Qed.
Lemma f_ob2 : 0 <= v_ob2 dims tid blk r < 2^51. Proof. pose proof f_ob; pose proof b_dh; unfold v_ob2; lia. Qed.
Lemma f_orb : 0 <= v_orb dims tid blk r < 2^52. Proof. pose proof f_ob2; pose proof f_hk; unfold v_orb; lia. Qed.
Lemma f_hsb : 0 <= v_hsb dims tid r < 2^51. Proof. pose proof f_hb; caps; unfold v_hsb; nia. Qed.
Lemma f_hkks : 0 <= v_hkks dims tid r < 2^14. Proof. pose proof f_hk; caps; unfold v_hkks; apply zdiv_cap; lia. Qed.
Lemma f_hkp : 0 <= v_hkp dims tid r < 2^27. Proof. pose proof f_hkks; caps; unfold v_hkp; nia. Qed.
Lemma f_hkm : 0 <= v_hkm dims tid r < 2^12. Proof. caps; unfold v_hkm; apply zmod_small_cap; lia. Qed.
Lemma f_hs1 : 0 <= v_hs1 dims tid r < 2^52. Proof. pose proof f_hsb; pose proof f_hkp; unfold v_hs1; lia. Qed.
Lemma f_hsbase : 0 <= v_hsbase dims tid r < 2^53. Proof. pose proof f_hs1; pose proof f_hkm; unfold v_hsbase; lia. Qed.
Variable l : nat.
Hypothesis Hl : (l < 4)%nat.
Lemma f_h0i : 0 <= v_h0i dims tid blk r l < 2^41. Proof. pose proof f_h0b; unfold v_h0i, z in *; lia. Qed.
Lemma f_ori : 0 <= v_ori dims tid blk r l < 2^53. Proof. pose proof f_orb; unfold v_ori, z in *; lia. Qed.
Lemma f_hsi : 0 <= v_hsi dims tid r l < 2^54. Proof. pose proof f_hsbase; unfold v_hsi, z in *; lia. Qed.
End RoundCaps.
End Bounds.
