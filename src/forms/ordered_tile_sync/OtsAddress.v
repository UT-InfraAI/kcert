(** * Address code of a staged word of [B] ([ots_s_b_address]).

    The code computes the linear index of a GEMM word, or the input address of
    a convolution word ([oc_position_offset_linear], [oc_term_offset_linear]).
    It has no memory event, and it runs for terms past the reduction count too,
    because it precedes the guard of the load. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AccessEvents ThreadStep OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvAddress.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsLayout OtsStructured OtsPhaseSteps OtsSetup.
Import ListNotations.
Open Scope Z_scope.

(** The operand layout of a launch with reduction count [kact]. *)
Definition ots_operands_ok (plan : ots_plan) (kact : nat) : Prop := ots_layout_ok plan /\ ots_count_ok plan kact.

Lemma mul_31 : forall a b : nat, Z.of_nat a < 2^31 -> Z.of_nat b < 2^31 -> Z.of_nat (a * b) < 2^62.
Proof. intros a b A B; rewrite Nat2Z.inj_mul; apply mul_lt_2_62; lia. Qed.
Lemma div_le_self : forall a b : nat, (0 < b)%nat -> (a / b <= a)%nat.
Proof. intros a b B; apply Nat.Div0.div_le_upper_bound; nia. Qed.
Lemma le_mul_pos : forall a b : nat, (0 < a)%nat -> (b <= a * b)%nat.
Proof. intros a b A; nia. Qed.
Lemma mul_30_31 : forall a b : nat, Z.of_nat a < 2^30 -> Z.of_nat b < 2^31 -> Z.of_nat (a * b) < 2^61.
Proof. intros a b A B; rewrite Nat2Z.inj_mul; nia. Qed.

(** A linear index of [B] plus the batch base of the staged rows stays below [2^62]. *)
Lemma ots_b_off_lin_bound : forall plan kact tile k col,
  ots_operands_ok plan kact -> gt_geometry (ots_shape plan) (ots_tile plan) ->
  Z.of_nat k < 2^31 -> Z.of_nat (gt_columns (ots_shape plan)) < 2^30 -> Z.of_nat col < 2^31 ->
  Z.of_nat (ots_b_off plan (gt_row_base (ots_shape plan) (ots_tile plan) tile) +
    ots_b_lin (ots_btr plan) (gt_columns (ots_shape plan)) (gt_b_pitch (gt_operands (ots_shape plan))) k col) < 2^62.
Proof.
  intros plan kact tile k col [Layout _] Geometry K N C.
  pose proof (gt_row_window _ _ Geometry tile) as [_ Rw]; pose proof (gg_bm0 _ _ Geometry) as Bm0.
  pose proof (ots_b_off_bound plan Layout (gt_row_base (ots_shape plan) (ots_tile plan) tile) ltac:(lia)) as Off.
  unfold ots_b_lin; destruct (Bool.bool_dec (ots_btr plan) true) as [Bt|Bt%Bool.not_true_is_false]; rewrite Bt;
    [|rewrite !Nat2Z.inj_add, Nat2Z.inj_mul; nia].
  destruct (ots_layout_bt plan Layout Bt) as (_ & _ & _ & _ & Q & _).
  rewrite !Nat2Z.inj_add, Nat2Z.inj_mul; nia.
Qed.

Section Address.
Variable plan : ots_plan.
Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Let s := ots_shape plan.
Hypothesis Layout : ots_layout_ok plan.

Definition ots_address_fuel : nat := 19%nat.

Lemma ots_b_address_run : forall expected types b base (goff coff column linear r k : nat) middle (middle_steps : list (option byte_access_event))
    (values : nat -> option runtime_binding) env memory,
  (100 <= b)%nat -> base <> b ->
  (forall id, (b <= id < b + 32)%nat -> env id = None) ->
  env base = index_val (Z.of_nat linear) -> Z.of_nat (linear + goff) < 2^62 ->
  (ots_conv plan = None -> linear + goff = ots_b_off plan r +
    ots_b_lin (ots_btr plan) (gt_columns s) (gt_b_pitch (gt_operands s)) k (column + coff))%nat ->
  env id_bcol = index_val (Z.of_nat column) -> (column + coff < gt_columns s)%nat -> Z.of_nat (gt_columns s) < 2^30 ->
  ots_conv_env plan r env -> Z.of_nat r < 2^30 -> Z.of_nat k < 2^31 ->
  (ots_conv plan <> None -> values 3%nat = index_val (Z.of_nat k)) ->
  run_events middle_steps = [] ->
  (forall e1, (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
    exists e2, code_run Index64 cfg context expected types middle e1 memory middle_steps e2 memory /\
      (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat = values o) /\
      (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id)) ->
  exists steps e3,
    code_run Index64 cfg context expected types
      (ots_s_b_address plan b base (Z.of_nat goff) middle (Z.of_nat coff)) env memory steps e3 memory /\
    run_events steps = [] /\
    (length steps <= length middle_steps + ots_address_fuel)%nat /\
    e3 (b + 1)%nat = index_val (Z.of_nat (ots_b_addr plan r k (column + coff))) /\
    (forall o, (2 <= o <= 8)%nat -> e3 (b + o)%nat = values o) /\
    (forall id, (id < b \/ b + 32 <= id)%nat -> e3 id = env id).
Proof.
  intros expected types b base goff coff column linear r k middle middle_steps values env memory
    Hb Hbase Hfresh Hlin Hlin_bd Hlin_eq Hcol Hcol_lt Hn Hconv Hr Hk Hterm Hev Hmiddle.
  unfold ots_s_b_address, ots_s_b_linear, ots_s_b_gather, ots_b_addr; fold s.
  pose proof Layout as Ok; unfold ots_layout_ok in Ok; unfold ots_conv_env in Hconv; fold s in Ok.
  destruct (ots_conv plan) as [cs|].
  - clear Hlin_eq Hlin Hlin_bd.
    destruct (Hmiddle env (fun _ _ _ => eq_refl)) as [e2 [R2 [V2 S2]]].
    assert (Low : forall id, (id < 100)%nat -> e2 id = env id) by (intros id Hid; apply S2; lia).
    assert (Hk2 : e2 (b + 3)%nat = index_val (Z.of_nat k)) by (rewrite V2 by lia; apply Hterm; discriminate).
    assert (New : forall o, (o = 1 \/ 9 <= o < 32)%nat -> e2 (b + o)%nat = None) by (intros o Ho; rewrite S2 by lia; apply Hfresh; lia).
    rewrite <- (Low id_bcol) in Hcol by (unfold id_bcol; lia).
    rewrite <- !Low in Hconv by (apply Nat.ltb_lt; reflexivity).
    destruct Hconv as [Ccxb [Cow [Cdw [Cowh [Cdh [Ckw [Ckdw [Ckwh [Ckdh [Ctaps Ckdd]]]]]]]]]].
    pose proof (oco_facts _ _ Ok) as Facts.
    destruct (ots_conv_sizes cs s Ok) as [K1 [K2 [K3 [K4 [K5 [K6 [K7 [K8 [K9 [K10 K11]]]]]]]]]].
    destruct (oc_out_positive cs Facts) as [_ [Oh0 Ow0]].
    pose proof (oc_taps_positive cs Facts) as Taps0; pose proof (ocs_oc _ Facts) as Oc0.
    destruct (ocs_kw _ Facts) as [Kw0 _]; destruct (ocs_kh _ Facts) as [Kh0 _].
    assert (Owh0 : (0 < oc_out_w cs * oc_out_h cs)%nat) by (apply Nat.mul_pos_pos; assumption).
    assert (Kwh0 : (0 < oc_kernel_w cs * oc_kernel_h cs)%nat) by (apply Nat.mul_pos_pos; assumption).
    set (p := (column + coff)%nat) in *.
    rewrite oc_input_index_split, oc_position_offset_linear, oc_term_offset_linear by exact Facts.
    assert (Hpos : (oc_position_offset cs p <= oc_plane cs)%nat).
    { assert (Pp : (p < oc_out_plane cs)%nat) by (rewrite (oco_shape _ _ Ok) in Hcol_lt; exact Hcol_lt).
      pose proof (oc_input_index_bound cs Facts p 0 Pp (oc_terms_positive cs Facts)) as Bound.
      rewrite oc_input_index_split in Bound.
      destruct (oc_pos_ranges cs Facts p Pp) as [Pd [Ph Pw]].
      destruct (ocs_kd _ Facts), (ocs_kh _ Facts), (ocs_kw _ Facts).
      unfold oc_position_offset, oc_plane, oc_out_d, oc_out_h, oc_out_w in *.
      assert (A1 : ((oc_pos_d cs p + 1) * (oc_height cs * oc_width cs) <= oc_depth cs * (oc_height cs * oc_width cs))%nat) by (apply Nat.mul_le_mono_r; lia).
      assert (A2 : ((oc_pos_h cs p + 1) * oc_width cs <= oc_height cs * oc_width cs)%nat) by (apply Nat.mul_le_mono_r; lia).
      rewrite <- Nat.mul_assoc; lia. }
    assert (Plane : (oc_plane cs <= oc_in_channels cs * oc_plane cs)%nat) by exact (le_mul_pos _ _ (ocs_ic _ Facts)).
    rewrite oc_position_offset_linear in Hpos by exact Facts.
    assert (B1 : Z.of_nat (r / oc_out_channels cs * (oc_in_channels cs * oc_plane cs)) < 2^61).
    { pose proof (div_le_self r (oc_out_channels cs) Oc0).
      apply mul_30_31; [lia | exact K1]. }
    pose proof (div_le_self p _ Ow0) as D4; pose proof (div_le_self p _ Owh0) as D5.
    pose proof (div_le_self k _ Kw0) as D1; pose proof (div_le_self k _ Kwh0) as D2; pose proof (div_le_self k _ Taps0) as D3.
    pose proof (mul_31 (k / oc_kernel_w cs) _ ltac:(lia) K7) as M1.
    pose proof (mul_31 (k / (oc_kernel_w cs * oc_kernel_h cs)) _ ltac:(lia) K9) as M2.
    pose proof (mul_31 (k / oc_taps cs) _ ltac:(lia) K11) as M3.
    set (cxb := (r / oc_out_channels cs * (oc_in_channels cs * oc_plane cs))%nat) in *.
    set (dw := (oc_width cs - oc_out_w cs)%nat) in *; set (owh := (oc_out_w cs * oc_out_h cs)%nat) in *.
    set (dh := (oc_height cs * oc_width cs - oc_out_h cs * oc_width cs)%nat) in *.
    set (kdw := (oc_width cs - oc_kernel_w cs)%nat) in *; set (kwh := (oc_kernel_w cs * oc_kernel_h cs)%nat) in *.
    set (kdh := (oc_height cs * oc_width cs - oc_kernel_h cs * oc_width cs)%nat) in *.
    set (kdd := (oc_plane cs - oc_kernel_d cs * (oc_height cs * oc_width cs))%nat) in *.
    assert (Pbd : Z.of_nat p < 2^30) by lia.
    Ltac ots_addr_look :=
      repeat first [apply extend_same | rewrite extend_other by (cbv [id_bcol id_cxb id_c_ow id_c_dw id_c_owh id_c_dh id_c_kw id_c_kdw id_c_kwh id_c_kdh id_c_taps id_c_kdd]; lia)];
      eassumption.
    Ltac ots_addr_new New := repeat rewrite extend_other by lia; apply New; lia.
    eexists; eexists; split; [|split; [|split; [|split; [|split]]]].
    + cbn [app]; eapply code_run_app; [exact R2|].
      eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | ots_addr_new New] |].
      eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | ots_addr_look | ots_addr_look | lia | lia | lia | ots_addr_new New] |].
      rewrite <- Nat2Z.inj_add; fold p.
      eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | ots_addr_look | ots_addr_look | lia | lia | ots_addr_new New] |].
      rewrite Z_of_nat_div by exact Ow0.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | ots_addr_look | ots_addr_look | lia | lia | rewrite <- Nat2Z.inj_mul; lia | ots_addr_new New] |].
      rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | ots_addr_look | ots_addr_look | lia | lia | ots_addr_new New] |].
      rewrite Z_of_nat_div by exact Owh0.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | ots_addr_look | ots_addr_look | lia | lia | rewrite <- Nat2Z.inj_mul; lia | ots_addr_new New] |].
      rewrite <- Nat2Z.inj_mul.
      do 3 (eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | ots_addr_look | ots_addr_look | lia | lia | lia | ots_addr_new New] |];
        rewrite <- Nat2Z.inj_add).
      eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | ots_addr_look | ots_addr_look | lia | lia | ots_addr_new New] |].
      rewrite Z_of_nat_div by exact Kw0.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | ots_addr_look | ots_addr_look | lia | lia | rewrite <- Nat2Z.inj_mul; lia | ots_addr_new New] |].
      rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | ots_addr_look | ots_addr_look | lia | lia | ots_addr_new New] |].
      rewrite Z_of_nat_div by exact Kwh0.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | ots_addr_look | ots_addr_look | lia | lia | rewrite <- Nat2Z.inj_mul; lia | ots_addr_new New] |].
      rewrite <- Nat2Z.inj_mul.
      eapply code_run_cons; [intros rest; eapply segment_divu; [exact checked | ots_addr_look | ots_addr_look | lia | lia | ots_addr_new New] |].
      rewrite Z_of_nat_div by exact Taps0.
      eapply code_run_cons; [intros rest; eapply segment_mul; [exact checked | ots_addr_look | ots_addr_look | lia | lia | rewrite <- Nat2Z.inj_mul; lia | ots_addr_new New] |].
      rewrite <- Nat2Z.inj_mul.
      do 4 (eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | ots_addr_look | ots_addr_look | lia | lia | lia | ots_addr_new New] |];
        rewrite <- Nat2Z.inj_add).
      apply code_run_nil.
    + rewrite run_events_app, Hev; reflexivity.
    + rewrite length_app; unfold ots_address_fuel; cbn [app length]; lia.
    + rewrite extend_same; unfold index_val; do 4 f_equal; lia.
    + intros o Ho; repeat rewrite extend_other by lia; apply V2; exact Ho.
    + intros id Hid; repeat rewrite extend_other by lia; apply S2; lia.
  - specialize (Hlin_eq eq_refl).
    set (e1 := extend (extend env b (ScalarBinding (Bits Index (Z.of_nat goff)))) (b + 1)%nat
      (ScalarBinding (Bits Index (Z.of_nat linear + Z.of_nat goff)))).
    destruct (Hmiddle e1) as [e2 [R2 [V2 S2]]].
    { intros id H0 H1; unfold e1; rewrite !extend_other by assumption; reflexivity. }
    exists ([None] ++ [None] ++ middle_steps), e2; split; [|split; [|split; [|split; [|split]]]].
    + rewrite app_nil_r; cbn [app].
      change (None :: None :: middle_steps) with ([@None byte_access_event] ++ [None] ++ middle_steps).
      eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | apply Hfresh; lia] |].
      eapply code_run_cons; [intros rest; eapply segment_add;
        [exact checked | rewrite extend_other by exact Hbase; exact Hlin | apply extend_same | lia | lia | lia | rewrite extend_other by lia; apply Hfresh; lia] |].
      exact R2.
    + cbn [app run_events]; exact Hev.
    + cbn [app length]; unfold ots_address_fuel; lia.
    + rewrite S2 by lia; unfold e1; rewrite extend_same, <- Nat2Z.inj_add, Hlin_eq; reflexivity.
    + exact V2.
    + intros id Hid; rewrite S2 by lia; unfold e1; rewrite !extend_other by lia; reflexivity.
Qed.

(** The term and guard code of the prologue. *)
Definition ots_guard_values (koff k : nat) (flag : bool) (o : nat) : option runtime_binding :=
  match o with
  | 2%nat => index_val (Z.of_nat koff)
  | 3%nat => index_val (Z.of_nat k)
  | 4%nat => flag_val flag
  | _ => None
  end.
Lemma ots_guard_run : forall expected types b kid (kbase koff count : nat) env e1 memory,
  (100 <= b)%nat -> (kid < b)%nat -> (forall id, (b <= id < b + 32)%nat -> env id = None) ->
  env kid = index_val (Z.of_nat kbase) -> env id_count = index_val (Z.of_nat count) ->
  Z.of_nat (kbase + koff) < 2^31 -> Z.of_nat count < 2^31 ->
  (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
  exists e2, code_run Index64 cfg context expected types
      [ots_s_const_idx (b + 2)%nat (Z.of_nat koff); ots_s_binop (b + 3)%nat Add kid (b + 2)%nat; ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count]
      e1 memory [None; None; None] e2 memory /\
    (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat = ots_guard_values koff (kbase + koff) (Nat.ltb (kbase + koff) count) o) /\
    (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id).
Proof.
  intros expected types b kid kbase koff count env e1 memory Hb Hkid Hfresh Hk Hcount Kbd Cbd Same.
  assert (New : forall o, (2 <= o < 32)%nat -> e1 (b + o)%nat = None) by (intros o Ho; rewrite Same by lia; apply Hfresh; lia).
  eexists; split; [|split].
  - change [@None byte_access_event; None; None] with ([@None byte_access_event] ++ [None] ++ [None]).
    eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | apply New; lia] |].
    eapply code_run_cons; [intros rest; eapply segment_add; [exact checked | rewrite extend_other by lia; rewrite Same by lia; exact Hk | apply extend_same | lia | lia | lia | rewrite extend_other by lia; apply New; lia] |].
    apply code_run_single; intros rest; eapply segment_ult; [exact checked | apply extend_same | rewrite !extend_other by (unfold id_count; lia); rewrite Same by (unfold id_count; lia); exact Hcount | lia | lia | rewrite !extend_other by lia; apply New; lia].
  - intros o Ho; assert (Cases : (o = 2 \/ o = 3 \/ o = 4 \/ 5 <= o)%nat) by lia.
    destruct Cases as [-> | [-> | [-> | Hge]]]; cbn [ots_guard_values].
    + rewrite !extend_other by lia; apply extend_same.
    + rewrite extend_other by lia; rewrite extend_same, <- Nat2Z.inj_add; reflexivity.
    + rewrite extend_same; unfold flag_val; do 4 f_equal.
      rewrite <- Nat2Z.inj_add; destruct (Z.ltb_spec (Z.of_nat (kbase + koff)) (Z.of_nat count)), (Nat.ltb_spec (kbase + koff) count); reflexivity || lia.
    + rewrite !extend_other by lia; rewrite New by lia; destruct o as [|[|[|[|[|o]]]]]; [lia .. | reflexivity].
  - intros id Hid; rewrite !extend_other by lia; reflexivity.
Qed.

(** The term and guard code of the guarded loop: it also tests that a further K window exists. *)
Definition ots_next_values (koff k : nat) (first both : bool) (o : nat) : option runtime_binding :=
  match o with 5%nat => flag_val both | _ => ots_guard_values koff k first o end.
Lemma ots_next_run : forall expected types b kid (kbase koff count : nat) (next : bool) env e1 memory,
  (200 <= b)%nat -> (kid < b)%nat -> (forall id, (b <= id < b + 32)%nat -> env id = None) ->
  env kid = index_val (Z.of_nat kbase) -> env id_count = index_val (Z.of_nat count) -> env id_m_next_ok = flag_val next ->
  Z.of_nat (kbase + koff) < 2^31 -> Z.of_nat count < 2^31 ->
  (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
  exists e2, code_run Index64 cfg context expected types
      [ots_s_const_idx (b + 2)%nat (Z.of_nat koff); ots_s_binop (b + 3)%nat Add kid (b + 2)%nat; ots_s_cmpi (b + 4)%nat ULt (b + 3)%nat id_count;
       ots_s_andi (b + 5)%nat id_m_next_ok (b + 4)%nat]
      e1 memory [None; None; None; None] e2 memory /\
    (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat =
      ots_next_values koff (kbase + koff) (Nat.ltb (kbase + koff) count) (next && Nat.ltb (kbase + koff) count) o) /\
    (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id).
Proof.
  intros expected types b kid kbase koff count next env e1 memory Hb Hkid Hfresh Hk Hcount Hnext Kbd Cbd Same.
  destruct (ots_guard_run expected types b kid kbase koff count env e1 memory ltac:(lia) Hkid Hfresh Hk Hcount Kbd Cbd Same) as [e2 [R2 [V2 S2]]].
  eexists; split; [|split].
  - change [@None byte_access_event; None; None; None] with ([@None byte_access_event; None; None] ++ [None]).
    refine (code_run_app _ _ _ _ _ [_; _; _] [_] _ _ _ _ _ _ _ _ R2 _).
    apply code_run_single; intros rest; eapply segment_andi;
      [exact checked | rewrite S2 by (unfold id_m_next_ok; lia); rewrite Same by (unfold id_m_next_ok; lia); exact Hnext
      | rewrite V2 by lia; reflexivity | rewrite V2 by lia; reflexivity].
  - intros o Ho; destruct (Nat.eq_dec o 5) as [-> | Ne]; [apply extend_same|].
    rewrite extend_other by lia; rewrite V2 by exact Ho; unfold ots_next_values; destruct o as [|[|[|[|[|[|o]]]]]]; try reflexivity; lia.
  - intros id Hid; rewrite extend_other by lia; apply S2; exact Hid.
Qed.

(** The term code of the unguarded loop. *)
Definition ots_term_steps : list (option byte_access_event) := match ots_conv plan with None => [] | Some _ => [None; None] end.
Definition ots_term_values (koff k o : nat) : option runtime_binding :=
  match ots_conv plan with
  | None => None
  | Some _ => match o with 2%nat => index_val (Z.of_nat koff) | 3%nat => index_val (Z.of_nat k) | _ => None end
  end.
Lemma ots_term_run : forall expected types b (kbase koff : nat) env e1 memory,
  (200 <= b)%nat -> (forall id, (b <= id < b + 32)%nat -> env id = None) ->
  env id_m_next_bk = index_val (Z.of_nat kbase) -> Z.of_nat (kbase + koff) < 2^31 ->
  (forall id, id <> b -> id <> (b + 1)%nat -> e1 id = env id) ->
  exists e2, code_run Index64 cfg context expected types (ots_s_b_term plan b (Z.of_nat koff)) e1 memory ots_term_steps e2 memory /\
    (forall o, (2 <= o <= 8)%nat -> e2 (b + o)%nat = ots_term_values koff (kbase + koff) o) /\
    (forall id, (id < b + 2 \/ b + 9 <= id)%nat -> e2 id = e1 id).
Proof.
  intros expected types b kbase koff env e1 memory Hb Hfresh Hk Kbd Same.
  assert (New : forall o, (2 <= o < 32)%nat -> e1 (b + o)%nat = None) by (intros o Ho; rewrite Same by lia; apply Hfresh; lia).
  unfold ots_s_b_term, ots_term_steps, ots_term_values; destruct (ots_conv plan) as [cs|].
  - eexists; split; [|split].
    + change [@None byte_access_event; None] with ([@None byte_access_event] ++ [None]).
      eapply code_run_cons; [intros rest; eapply segment_const_idx; [exact checked | lia | apply New; lia] |].
      apply code_run_single; intros rest; eapply segment_add;
        [exact checked | rewrite extend_other by (unfold id_m_next_bk; lia); rewrite Same by (unfold id_m_next_bk; lia); exact Hk | apply extend_same | lia | lia | lia | rewrite extend_other by lia; apply New; lia].
    + intros o Ho; assert (Cases : (o = 2 \/ o = 3 \/ 4 <= o)%nat) by lia.
      destruct Cases as [-> | [-> | Hge]].
      * rewrite !extend_other by lia; apply extend_same.
      * rewrite extend_same, <- Nat2Z.inj_add; reflexivity.
      * rewrite !extend_other by lia; rewrite New by lia; destruct o as [|[|[|[|o]]]]; [lia .. | reflexivity].
    + intros id Hid; rewrite !extend_other by lia; reflexivity.
  - exists e1; split; [apply code_run_nil | split; [intros o Ho; apply New; lia | intros; reflexivity]].
Qed.
End Address.
