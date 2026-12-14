From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace OrderedTileGemm MemoryEquivalence Ordering.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnSeg1 RnnSeg2
  RnnSeg3 RnnSeg4 RnnCheck RnnPhaseLayout RnnPhaseThread RnnPhaseCells RnnFootSlots RnnFootPairs RnnPhasePlan
  RnnLinkBody RnnLinkCell RnnValue RnnValueIndex RnnOkStep RnnFinalCells RnnFinalWords.
Import ListNotations.
Open Scope Z_scope.

Section Step.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
Hypothesis Bodies : rnn_bodies_ok dims = true.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (4 * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.
Variable threads : list barrier_thread.
Variable M : byte_memory.
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).
Local Notation owner th := (execution_access_context (PhysicalContext limits (launch th))).
Local Notation bN th := (block_of_thread th).
Variables (env : barrier_thread -> runtime_environment) (desc : barrier_thread -> nat -> memref_descriptor).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z) (valloc : Z -> nat -> nat).
Hypothesis ExtW : D * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh.
Hypothesis ExtB : D * z (r_gates dims * rd_hidden dims) <= ext id_bhh.
Hypothesis ExtGX : T * z (rd_gx_t dims) <= ext id_gx.
Hypothesis ExtH0 : D * B * H <= ext id_h0.
Hypothesis ExtC0 : D * B * H <= ext id_c0.
Hypothesis ExtOUT : T * z (rd_out_t dims) <= ext id_out.
Hypothesis ExtCN : D * B * H <= ext id_cn.
Hypothesis ExtHN : D * B * H <= ext id_hn.
Hypothesis ExtHS : B * z (r_slab dims) <= ext id_hs.
Hypothesis ExtPART : ext id_part = 4 * U * B * SL.
Hypothesis ExtACT : ext id_act = 4 * U * B.
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) cell_ins [rd_cell_h dims; rd_cell_c dims].
Local Notation thr := (rnn_thread dims dirs G settings M env desc ext dom base valloc).
Hypothesis Pool : forall i th, nth_error threads i = Some th -> thr th.
Hypothesis Cover : forall b t, 0 <= b < D * HU -> 0 <= t < NT ->
  exists i th, nth_error threads i = Some th /\ blk_of th = b /\ tid_of th = t.
Hypothesis Unique : forall i j th th', nth_error threads i = Some th -> nth_error threads j = Some th' ->
  blk_of th = blk_of th' -> tid_of th = tid_of th' -> i = j.
Hypothesis ExtPos : forall k, In k view_ids -> 0 < ext k.
Hypothesis Apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
  0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
  base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1.

(** M10's side: the layout, the cell record, the caller words, and the invariant at [M]. *)
Variable sd : RnnStep.rnn_dims.
Hypothesis Lay : rnn_layout dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Hypothesis Link : rnn_link dims cell.
Hypothesis Checks : rnn_body_checks dims = true.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Variable ga : nat -> nat.
Hypothesis GA : forall i th k, nth_error threads i = Some th -> In k global_ids -> view_allocation (desc th k) = ga k.
Variable M0 : byte_memory.
Hypothesis OkM : rnn_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_c0) (ga id_out)
  (ga id_cn) M0 G M.

Local Notation tf p b := (tf dims G settings threads M desc dom base p b).
Local Notation tev th p := (thread_events dims G settings threads M desc dom base th p (tf p (bN th))).
Local Notation houtF := (hout_f hw dims sd cell w bias gx h0w c0w G).
Local Notation coutF := (cout_f hw dims sd cell w bias gx h0w c0w G).

Local Notation ok := (rnn_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_c0)
  (ga id_out) (ga id_cn) M0).
Local Notation NH := (rn_hidden sd).
Local Notation NB := (rn_batch sd).
Local Notation ND := (rn_dirs sd).

(** The planned sequence of the phase launch: its events are the threads' block-phase events. *)
Variables (c0 : barrier_state) (plan : phase_plan).
Hypothesis Threads : collective_threads c0 = threads.
Hypothesis Phases : forall b, plan_phases plan b = 3%nat.
Hypothesis Ev : forall i th p, nth_error threads i = Some th -> (p <= 3)%nat -> run_events (plan_steps plan i p) = tev th p.
Local Notation evs := (plan_sequence c0 plan).

Ltac ids := unfold view_ids, global_ids, shared_ids, written_ids in *; cbn [In] in *; unfold_names; lia.
Ltac kill := repeat match goal with
  | X : _ /\ _ |- _ => destruct X
  | X : _ \/ _ |- _ => destruct X
  | X : exists _, _ |- _ => destruct X
  end; unfold id_whh, id_bhh, id_gx, id_h0, id_c0, id_out, id_cn, id_hn, id_hs, id_part, id_act in *; lia.
Lemma global_view : forall k, In k global_ids -> In k view_ids.
Proof. intros k Hk; unfold global_ids in Hk; cbn [In] in Hk; unfold view_ids; cbn [In]; tauto. Qed.

Lemma ev_member : forall e, In e evs -> exists i th p, nth_error threads i = Some th /\ (p <= 3)%nat /\ In e (tev th p).
Proof.
  intros e Inside; destruct (plan_sequence_member c0 plan e Inside) as [i [th [p [Found [Le In_e]]]]].
  rewrite Threads in Found; rewrite Phases in Le; exists i, th, p; split; [exact Found|split; [exact Le|]].
  rewrite <- (Ev i th p Found Le); exact In_e.
Qed.
Lemma ev_in : forall i th p e, nth_error threads i = Some th -> (p <= 3)%nat -> In e (tev th p) -> In e evs.
Proof.
  intros i th p e Found Le In_e; apply (member_plan_sequence c0 plan i th p); [rewrite Threads; exact Found|rewrite Phases; exact Le|].
  rewrite (Ev i th p Found Le); exact In_e.
Qed.

Lemma slot_of : forall i th p e, nth_error threads i = Some th -> (p <= 3)%nat -> In e (tev th p) ->
  slot dims G cfg limits (launch th) (desc th) ext (dom (blk_of th)) (base (blk_of th)) p e.
Proof.
  intros i th p e Found Le In_e.
  exact (slots_of dims Ok dirs Dirs GXB GXT OUTB OUTT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtC0 ExtOUT ExtCN ExtHN ExtHS ExtPART ExtACT Pool i th Found p _ e Le In_e).
Qed.

(** The allocation a write goes to. *)
Lemma write_alloc : forall e a off, In e evs -> writes_cell e a off = true ->
  exists i th p k pos value bytes, nth_error threads i = Some th /\ (p <= 3)%nat /\ In e (tev th p) /\ In k view_ids /\
    e = word_event (owner th) WriteAccess (view_allocation (desc th k)) (dom (blk_of th) k) (base (blk_of th) k) pos value bytes /\
    view_allocation (desc th k) = a /\ wslot dims G (launch th) p k pos /\ (exists raw, bytes = flat_store_bytes cfg raw).
Proof.
  intros e a off Inside W; destruct (ev_member e Inside) as [i [th [p [Found [Le In_e]]]]].
  destruct (slot_of i th p e Found Le In_e) as [k [pos [mode [value [bytes [Ee [Hk [_ [Wr _]]]]]]]]].
  assert (Mode : mode = WriteAccess).
  { subst e; unfold writes_cell, access_writes in W; cbn [word_event event_mode] in W; destruct mode; [discriminate|reflexivity]. }
  subst mode; destruct (Wr eq_refl) as [[raw Eb] Ws].
  assert (Ea : view_allocation (desc th k) = a).
  { subst e; unfold writes_cell, covers_cell in W; cbn [word_event event_allocation] in W.
    apply andb_true_iff in W as [_ W]; apply andb_true_iff in W as [W _]; apply andb_true_iff in W as [W _]; apply Nat.eqb_eq, W. }
  exists i, th, p, k, pos, value, bytes; repeat split; try assumption; exists raw; exact Eb.
Qed.

Lemma global_alloc : forall i th th' k k', nth_error threads i = Some th -> thr th' -> In k global_ids -> In k' view_ids ->
  view_allocation (desc th' k') = ga k -> k' = k.
Proof.
  intros i th th' k k' Found R' Hk Hk' E.
  rewrite <- (GA i th k Found Hk) in E.
  destruct (alloc_distinct dims dirs G settings M env desc ext dom base valloc ExtPos Apart th' th k' k R' (Pool i th Found) Hk'
    (global_view k Hk) E) as [Eq _]; exact Eq.
Qed.

(** No write goes to an input. *)
Lemma no_input_write : forall e a off, In e evs -> writes_cell e a off = true ->
  ~ In a [ga id_whh; ga id_bhh; ga id_gx; ga id_h0; ga id_c0].
Proof.
  intros e a off Inside W Ia.
  destruct (write_alloc e a off Inside W) as [i [th [p [k [pos [value [bytes [Found [Le [_ [Hk [_ [Ea [Ws _]]]]]]]]]]]]]].
  assert (Inp : exists k0, In k0 [id_whh; id_bhh; id_gx; id_h0; id_c0] /\ a = ga k0).
  { destruct Ia as [<-|[<-|[<-|[<-|[<-|[]]]]]]; eexists; (split; [|reflexivity]); cbn; tauto. }
  destruct Inp as [k0 [Hk0 Ea0]]; rewrite Ea0 in Ea.
  pose proof (global_alloc i th th k0 k Found (Pool i th Found) ltac:(destruct Hk0 as [<-|[<-|[<-|[<-|[<-|[]]]]]]; ids) Hk Ea) as Ek.
  subst k; destruct p as [|[|[|[|p]]]]; cbn [wslot] in Ws; try lia;
    destruct Hk0 as [<-|[<-|[<-|[<-|[<-|[]]]]]]; kill.
Qed.

(** The coordinates of a cell lane. *)
Lemma cell_bounds : forall i th, nth_error threads i = Some th -> v_pb dims (tid_of th) = true ->
  v_d dims (blk_of th) = z (Z.to_nat (v_d dims (blk_of th))) /\ (Z.to_nat (v_d dims (blk_of th)) < ND)%nat /\
  v_bb dims (tid_of th) = z (Z.to_nat (v_bb dims (tid_of th))) /\ (Z.to_nat (v_bb dims (tid_of th)) < NB)%nat /\
  v_bj dims (tid_of th) (blk_of th) = z (Z.to_nat (v_bj dims (tid_of th) (blk_of th))) /\
  (Z.to_nat (v_bj dims (tid_of th) (blk_of th)) < NH)%nat.
Proof.
  intros i th Found Pb; pose proof (Pool i th Found) as Rt.
  pose proof (rt_tid _ _ _ _ _ _ _ _ _ _ _ th Rt) as Tid; pose proof (rt_blk _ _ _ _ _ _ _ _ _ _ _ th Rt) as Blk.
  destruct (blk_split dims Ok dirs Dirs _ _ Tid Blk) as [_ [Dd _]].
  destruct (pb_split dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as [_ [Bu Bb]].
  destruct (j0_range dims Ok dirs Dirs _ _ Tid Blk) as [J0 J1].
  rewrite SdDirs, (ly_batch _ _ Lay), (ly_hidden _ _ Lay); unfold v_bj; unfold z in *.
  repeat split; try (rewrite Z2Nat.id; lia); lia.
Qed.

Lemma out_writer : forall e off, In e evs -> writes_cell e (ga id_out) off = true ->
  exists d b j, (d < ND)%nat /\ (b < NB)%nat /\ (j < NH)%nat /\
    event_offset e = 4 * Z.of_nat (rn_out_index sd (rn_time sd d G) b d j) /\ event_bytes e = flat_store_bytes cfg (houtF d b j).
Proof.
  intros e off Inside W.
  destruct (write_alloc e _ off Inside W) as [i [th [p [k [pos [value [bytes [Found [Le [In_e [Hk [Ee [Ea [Ws _]]]]]]]]]]]]]].
  pose proof (global_alloc i th th id_out k Found (Pool i th Found) ltac:(ids) Hk Ea) as Ek; subst k.
  destruct p as [|[|[|[|p]]]]; cbn [wslot] in Ws; try lia; try kill.
  destruct (phase3_writes dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtC0 Pool Cover
    sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th e Found In_e ltac:(rewrite Ee; reflexivity))
    as [Pb [k' [pos' [raw [Ee' Cases]]]]].
  assert (Ek' : view_allocation (desc th k') = ga id_out) by (clear Ee; rewrite Ee' in W; unfold writes_cell, covers_cell in W; cbn [word_event event_allocation] in W;
    apply andb_true_iff in W as [_ W]; apply andb_true_iff in W as [W _]; apply andb_true_iff in W as [W _]; apply Nat.eqb_eq, W).
  assert (Hk' : In k' view_ids) by (destruct Cases as [[->_]|[[->_]|[->_]]]; ids).
  pose proof (global_alloc i th th id_out k' Found (Pool i th Found) ltac:(ids) Hk' Ek') as E'; subst k'.
  destruct Cases as [[_ [Ep Er]]|[[C _]|[C _]]]; [|discriminate C|discriminate C].
  destruct (cell_bounds i th Found Pb) as [Dz [Dl [Bz [Bl [Jz Jl]]]]].
  exists (Z.to_nat (v_d dims (blk_of th))), (Z.to_nat (v_bb dims (tid_of th))), (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
  repeat split; try assumption; rewrite Ee'; cbn [word_event event_offset event_bytes]; [|rewrite Er; reflexivity].
  rewrite Ep; erewrite (idx_out dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); reflexivity.
Qed.

Lemma cn_writer : forall e off, In e evs -> writes_cell e (ga id_cn) off = true ->
  exists d b j, (d < ND)%nat /\ (b < NB)%nat /\ (j < NH)%nat /\
    event_offset e = 4 * Z.of_nat (rn_state_index sd d b j) /\ event_bytes e = flat_store_bytes cfg (coutF d b j).
Proof.
  intros e off Inside W.
  destruct (write_alloc e _ off Inside W) as [i [th [p [k [pos [value [bytes [Found [Le [In_e [Hk [Ee [Ea [Ws _]]]]]]]]]]]]]].
  pose proof (global_alloc i th th id_cn k Found (Pool i th Found) ltac:(ids) Hk Ea) as Ek; subst k.
  destruct p as [|[|[|[|p]]]]; cbn [wslot] in Ws; try lia; try kill.
  destruct (phase3_writes dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtC0 Pool Cover
    sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th e Found In_e ltac:(rewrite Ee; reflexivity))
    as [Pb [k' [pos' [raw [Ee' Cases]]]]].
  assert (Ek' : view_allocation (desc th k') = ga id_cn) by (clear Ee; rewrite Ee' in W; unfold writes_cell, covers_cell in W;
    cbn [word_event event_allocation] in W;
    apply andb_true_iff in W as [_ W]; apply andb_true_iff in W as [W _]; apply andb_true_iff in W as [W _]; apply Nat.eqb_eq, W).
  assert (Hk' : In k' view_ids) by (destruct Cases as [[->_]|[[->_]|[->_]]]; ids).
  pose proof (global_alloc i th th id_cn k' Found (Pool i th Found) ltac:(ids) Hk' Ek') as E'; subst k'.
  destruct Cases as [[C _]|[[_ [Ep Er]]|[C _]]]; [discriminate C| |discriminate C].
  destruct (cell_bounds i th Found Pb) as [Dz [Dl [Bz [Bl [Jz Jl]]]]].
  exists (Z.to_nat (v_d dims (blk_of th))), (Z.to_nat (v_bb dims (tid_of th))), (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
  repeat split; try assumption; rewrite Ee'; cbn [word_event event_offset event_bytes]; [|rewrite Er; reflexivity].
  rewrite Ep; erewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); reflexivity.
Qed.

Lemma radix : forall a b a' b' n, (b < n)%nat -> (b' < n)%nat -> (a * n + b = a' * n + b')%nat -> a = a' /\ b = b'.
Proof.
  intros a b a' b' n Lb Lb' E; destruct (Nat.lt_total a a') as [Lt|[Eq|Gt]].
  - assert ((a + 1) * n <= a' * n)%nat by (apply Nat.mul_le_mono_r; lia); nia.
  - subst; lia.
  - assert ((a' + 1) * n <= a * n)%nat by (apply Nat.mul_le_mono_r; lia); nia.
Qed.
Lemma state_index_inj : forall d b j d' b' j', (d < ND)%nat -> (b < NB)%nat -> (j < NH)%nat -> (d' < ND)%nat -> (b' < NB)%nat ->
  (j' < NH)%nat -> rn_state_index sd d b j = rn_state_index sd d' b' j' -> d = d' /\ b = b' /\ j = j'.
Proof.
  intros d b j d' b' j' Ld Lb Lj Ld' Lb' Lj' E; unfold rn_state_index in E.
  apply radix in E as [E ->]; [|lia|lia]; apply radix in E as [-> ->]; [|lia|lia]; auto.
Qed.

Lemma writes_range : forall e a off, writes_cell e a off = true ->
  event_allocation e = a /\ event_offset e <= off < event_offset e + Z.of_nat (length (event_bytes e)).
Proof.
  intros e a off W; unfold writes_cell, covers_cell in W; apply andb_true_iff in W as [_ W].
  rewrite !andb_true_iff, Nat.eqb_eq, Z.leb_le, Z.ltb_lt in W; destruct W as [[A Lo] Hi]; split; [exact A|lia].
Qed.

Lemma divmod_pair : forall a b n, 0 <= b < n -> (a * n + b) / n = a /\ (a * n + b) mod n = b.
Proof.
  intros a b n Lb; split; [symmetry; apply Z.div_unique_pos with b; lia|symmetry; apply Z.mod_unique_pos with a; lia].
Qed.
(** The cell lane of each (direction, batch row, unit). *)
Lemma cell_thread : forall d b j, (d < ND)%nat -> (b < NB)%nat -> (j < NH)%nat ->
  exists i th, nth_error threads i = Some th /\ v_pb dims (tid_of th) = true /\
    Z.to_nat (v_d dims (blk_of th)) = d /\ Z.to_nat (v_bb dims (tid_of th)) = b /\ Z.to_nat (v_bj dims (tid_of th) (blk_of th)) = j.
Proof.
  intros d b j Ld Lb Lj.
  rewrite SdDirs in Ld; rewrite (ly_batch _ _ Lay) in Lb; rewrite (ly_hidden _ _ Lay) in Lj.
  pose proof (dk_units _ Ok) as Up; pose proof (dk_units_div _ Ok) as Ud; pose proof (dk_gate_threads _ Ok) as GT.
  pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_units dims)) as HE.
  pose proof (Nat.div_mod_eq j (rd_units dims)) as JE; pose proof (Nat.mod_upper_bound j (rd_units dims) ltac:(lia)) as JM.
  set (u := rd_units dims) in *; set (hu := (rd_hidden dims / u)%nat) in *; set (bb := rd_batch dims) in *.
  assert (JU : (j / u < hu)%nat) by (apply Nat.div_lt_upper_bound; lia).
  set (q := (j / u)%nat) in *; set (m := (j mod u)%nat) in *; clearbody q m.
  assert (BlkN : (d * hu + q < dirs * hu)%nat).
  { assert ((d + 1) * hu <= dirs * hu)%nat by (apply Nat.mul_le_mono_r; lia); lia. }
  assert (TidN : (m * bb + b < rd_threads dims)%nat).
  { assert ((m + 1) * bb <= u * bb)%nat by (apply Nat.mul_le_mono_r; lia); lia. }
  assert (Eu : rd_units dims = u) by reflexivity; assert (Ehu : (rd_hidden dims / rd_units dims)%nat = hu) by reflexivity.
  assert (Ebb : rd_batch dims = bb) by reflexivity.
  clearbody hu u bb.
  assert (Blk : 0 <= z d * z hu + z q < z dirs * z hu) by (unfold z; lia).
  assert (Tid : 0 <= z m * z bb + z b < z (rd_threads dims)) by (unfold z; lia).
  destruct (Cover _ _ Blk Tid) as [i [th [Found [Eb Et]]]].
  exists i, th; split; [exact Found|]; rewrite Eb, Et.
  assert (Dv : v_d dims (z d * z hu + z q) = z d) by (unfold v_d; rewrite Ehu; apply divmod_pair; unfold z in *; lia).
  assert (Jb : v_jb dims (z d * z hu + z q) = z q) by (unfold v_jb; rewrite Ehu; apply divmod_pair; unfold z in *; lia).
  assert (Bb : v_bb dims (z m * z bb + z b) = z b) by (unfold v_bb; rewrite Ebb; apply divmod_pair; unfold z in *; lia).
  assert (Bu : v_bu dims (z m * z bb + z b) = z m) by (unfold v_bu; rewrite Ebb; apply divmod_pair; unfold z in *; lia).
  rewrite Dv, Bb; split; [unfold v_pb; apply Z.ltb_lt; rewrite Nat2Z.inj_mul; fold z; rewrite Eu, Ebb; unfold z in *; nia|].
  unfold v_bj, v_j0; rewrite Jb, Bu, ?Eu; unfold z; split; [lia|split; [lia|]].
  rewrite <- Nat2Z.inj_mul, <- Nat2Z.inj_add, Nat2Z.id; lia.
Qed.

Lemma present_global : forall k d b j, In k global_ids -> (d < ND)%nat -> (b < NB)%nat -> (j < NH)%nat -> M (ga k) <> None.
Proof.
  intros k d b j Hk Ld Lb Lj; destruct (cell_thread d b j Ld Lb Lj) as [i [th [Found _]]].
  rewrite <- (GA i th k Found Hk); exact (present_of dims dirs G settings M env desc ext dom base valloc th k (Pool i th Found) (global_view k Hk)).
Qed.


(** The out / cn word of (d, b, j) after the phase. *)
Lemma cell_word_writes : forall d b j, (d < ND)%nat -> (b < NB)%nat -> (j < NH)%nat -> forall index, (index < 4)%nat ->
  (exists e, In e evs /\ writes_cell e (ga id_out) (4 * Z.of_nat (rn_out_index sd (rn_time sd d G) b d j) + Z.of_nat index) = true) /\
  (exists e, In e evs /\ writes_cell e (ga id_cn) (4 * Z.of_nat (rn_state_index sd d b j) + Z.of_nat index) = true).
Proof.
  intros d b j Ld Lb Lj index Li.
  destruct (cell_thread d b j Ld Lb Lj) as [i [th [Found [Pb [Ed [Eb Ej]]]]]].
  destruct (cell_bounds i th Found Pb) as [Dz [_ [Bz [_ [Jz _]]]]]; rewrite Ed in Dz; rewrite Eb in Bz; rewrite Ej in Jz.
  destruct (phase3_writers dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtC0 Pool Cover
    sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th Found Pb) as [Wo Wc].
  cbv zeta in Wo, Wc.
  split; [eexists; split; [exact (ev_in i th 3 _ Found ltac:(lia) Wo)|]|eexists; split; [exact (ev_in i th 3 _ Found ltac:(lia) Wc)|]];
    rewrite word_writes_cell by apply (proj1 (store_bytes_shape cfg _)); rewrite (GA i th _ Found) by ids;
    rewrite ?Nat.eqb_refl; cbn [andb]; apply andb_true_iff; (split; [apply Z.leb_le|apply Z.ltb_lt]).
  - erewrite (idx_out dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); unfold z; lia.
  - erewrite (idx_out dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); unfold z; lia.
  - erewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); unfold z; lia.
  - erewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); unfold z; lia.
Qed.

Theorem phase_step_ok : forall F, byte_memory_equiv F (apply_writes M evs) -> ok (S G) F.
Proof.
  intros F Equiv.
  pose proof (ly_gates _ _ Lay) as Gates.
  assert (Slices : (rn_slices sd * rn_ks sd = rn_hidden sd)%nat).
  { unfold rn_ks; rewrite (ly_slices _ _ Lay), (ly_hidden _ _ Lay); pose proof (dk_slices_div _ Ok) as Sd.
    pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_slices dims)); lia. }
  unshelve epose proof (phase_chain hw dims Checks sd Gates cell Link w bias gx h0w c0w Valid G
    (h_f hw sd cell w bias gx h0w c0w G) (part_f hw sd cell w bias gx h0w c0w G) (act_f hw dims sd cell w bias gx h0w c0w G)
    houtF coutF Slices _ _ _ _ _) as Chain; try (intros; reflexivity).
  apply (rnn_ok_step hw sd Gates cell w bias gx h0w c0w cfg _ _ _ _ _ _ _ M0 G M F houtF coutF ltac:(rewrite (ly_steps _ _ Lay); exact HG) OkM Chain).
  - intros d b j Ld Lb Lj; split; apply (word_at_equiv _ F _ _ _ Equiv); apply word_agreed;
      try exact (present_global id_out d b j ltac:(ids) Ld Lb Lj); try exact (present_global id_cn d b j ltac:(ids) Ld Lb Lj); try apply (proj1 (store_bytes_shape cfg _));
      try apply (proj2 (store_bytes_shape cfg _)); try (intros index Li; first [exact (proj1 (cell_word_writes d b j Ld Lb Lj index Li))|exact (proj2 (cell_word_writes d b j Ld Lb Lj index Li))]).
    + intros e index Li In_e W; destruct (out_writer e _ In_e W) as [d' [b' [j' [Ld' [Lb' [Lj' [Off Bytes]]]]]]].
      apply writes_range in W as [_ W]; rewrite Bytes, (proj1 (store_bytes_shape cfg _)), Off in W.
      assert (Ep : rn_out_index sd (rn_time sd d' G) b' d' j' = rn_out_index sd (rn_time sd d G) b d j) by lia.
      apply (out_index_inj sd Gates) in Ep as [Et [<- [<- <-]]]; try assumption.
      rewrite Off, Bytes; split; reflexivity.
    + intros e index Li In_e W; destruct (cn_writer e _ In_e W) as [d' [b' [j' [Ld' [Lb' [Lj' [Off Bytes]]]]]]].
      apply writes_range in W as [_ W]; rewrite Bytes, (proj1 (store_bytes_shape cfg _)), Off in W.
      assert (Ep : rn_state_index sd d' b' j' = rn_state_index sd d b j) by lia.
      apply state_index_inj in Ep as [<- [<- <-]]; try assumption.
      rewrite Off, Bytes; split; reflexivity.
  - intros p bs NotPhase Word; apply (word_at_equiv _ F _ _ _ Equiv); apply word_untouched; [|exact Word].
    intros index Li; apply filter_none; intros e In_e.
    destruct (writes_cell e (ga id_out) (4 * Z.of_nat p + Z.of_nat index)) eqn:W; [exfalso|reflexivity].
    destruct (out_writer e _ In_e W) as [d' [b' [j' [Ld' [Lb' [Lj' [Off Bytes]]]]]]].
    apply writes_range in W as [_ W]; rewrite Bytes, (proj1 (store_bytes_shape cfg _)), Off in W.
    apply (NotPhase d' b' j' Ld' Lb' Lj'); lia.
  - intros a p bs Input Word; apply (word_at_equiv _ F _ _ _ Equiv); apply word_untouched; [|exact Word].
    intros index Li; apply filter_none; intros e In_e.
    destruct (writes_cell e a (4 * p + Z.of_nat index)) eqn:W; [exfalso|reflexivity].
    exact (no_input_write e a _ In_e W Input).
  - exact (memory_headers_equal_trans' _ _ _ (apply_writes_headers evs M) (headers_equiv _ _ Equiv)).
Qed.

(** ** The h_n words at the last step (M11, B3) *)
Lemma hn_writer : forall e off, In e evs -> writes_cell e (ga id_hn) off = true ->
  exists d b j, (d < ND)%nat /\ (b < NB)%nat /\ (j < NH)%nat /\
    event_offset e = 4 * Z.of_nat (rn_state_index sd d b j) /\ event_bytes e = flat_store_bytes cfg (houtF d b j).
Proof.
  intros e off Inside W.
  destruct (write_alloc e _ off Inside W) as [i [th [p [k [pos [value [bytes [Found [Le [In_e [Hk [Ee [Ea [Ws _]]]]]]]]]]]]]].
  pose proof (global_alloc i th th id_hn k Found (Pool i th Found) ltac:(ids) Hk Ea) as Ek; subst k.
  destruct p as [|[|[|[|p]]]]; cbn [wslot] in Ws; try lia; try kill.
  destruct (phase3_writes dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtC0 Pool Cover
    sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th e Found In_e ltac:(rewrite Ee; reflexivity))
    as [Pb [k' [pos' [raw [Ee' Cases]]]]].
  assert (Ek' : view_allocation (desc th k') = ga id_hn) by (clear Ee; rewrite Ee' in W; unfold writes_cell, covers_cell in W;
    cbn [word_event event_allocation] in W;
    apply andb_true_iff in W as [_ W]; apply andb_true_iff in W as [W _]; apply andb_true_iff in W as [W _]; apply Nat.eqb_eq, W).
  assert (Hk' : In k' view_ids) by (destruct Cases as [[->_]|[[->_]|[->_]]]; ids).
  pose proof (global_alloc i th th id_hn k' Found (Pool i th Found) ltac:(ids) Hk' Ek') as E'; subst k'.
  destruct Cases as [[C _]|[[C _]|[_ [Ep Er]]]]; [discriminate C|discriminate C|].
  destruct (cell_bounds i th Found Pb) as [Dz [Dl [Bz [Bl [Jz Jl]]]]].
  exists (Z.to_nat (v_d dims (blk_of th))), (Z.to_nat (v_bb dims (tid_of th))), (Z.to_nat (v_bj dims (tid_of th) (blk_of th))).
  repeat split; try assumption; rewrite Ee'; cbn [word_event event_offset event_bytes]; [|rewrite Er; reflexivity].
  rewrite Ep; erewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); reflexivity.
Qed.

Lemma cell_word_writes_hn : v_last dims G = true -> forall d b j, (d < ND)%nat -> (b < NB)%nat -> (j < NH)%nat ->
  forall index, (index < 4)%nat ->
  exists e, In e evs /\ writes_cell e (ga id_hn) (4 * Z.of_nat (rn_state_index sd d b j) + Z.of_nat index) = true.
Proof.
  intros Last d b j Ld Lb Lj index Li.
  destruct (cell_thread d b j Ld Lb Lj) as [i [th [Found [Pb [Ed [Eb Ej]]]]]].
  destruct (cell_bounds i th Found Pb) as [Dz [_ [Bz [_ [Jz _]]]]]; rewrite Ed in Dz; rewrite Eb in Bz; rewrite Ej in Jz.
  pose proof (phase3_writer_hn dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtC0 Pool Cover
    sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th Found Pb Last) as Wh.
  cbv zeta in Wh.
  eexists; split; [exact (ev_in i th 3 _ Found ltac:(lia) Wh)|].
  rewrite word_writes_cell by apply (proj1 (store_bytes_shape cfg _)); rewrite (GA i th _ Found) by ids;
    rewrite ?Nat.eqb_refl; cbn [andb]; apply andb_true_iff; (split; [apply Z.leb_le|apply Z.ltb_lt]).
  - erewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); unfold z; lia.
  - erewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG _ Dz ltac:(lia) _ _ Bz Jz); unfold z; lia.
Qed.

Theorem phase_step_hn : v_last dims G = true -> forall F, byte_memory_equiv F (apply_writes M evs) ->
  forall d b j, (d < ND)%nat -> (b < NB)%nat -> (j < NH)%nat ->
  word_at F (ga id_hn) (Z.of_nat (rn_state_index sd d b j))
    (flat_store_bytes cfg (fst (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w)) d b j)).
Proof.
  intros Last F Equiv d b j Ld Lb Lj.
  pose proof (ly_gates _ _ Lay) as Gates.
  assert (Slices : (rn_slices sd * rn_ks sd = rn_hidden sd)%nat).
  { unfold rn_ks; rewrite (ly_slices _ _ Lay), (ly_hidden _ _ Lay); pose proof (dk_slices_div _ Ok) as Sd.
    pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_slices dims)); lia. }
  unshelve epose proof (phase_chain hw dims Checks sd Gates cell Link w bias gx h0w c0w Valid G
    (h_f hw sd cell w bias gx h0w c0w G) (part_f hw sd cell w bias gx h0w c0w G) (act_f hw dims sd cell w bias gx h0w c0w G)
    houtF coutF Slices _ _ _ _ _) as Chain; try (intros; reflexivity).
  rewrite <- (proj1 (Chain d b j Ld Lb Lj)).
  apply (word_at_equiv _ F _ _ _ Equiv); apply word_agreed.
  - exact (present_global id_hn d b j ltac:(ids) Ld Lb Lj).
  - apply (proj1 (store_bytes_shape cfg _)).
  - apply (proj2 (store_bytes_shape cfg _)).
  - intros index Li; exact (cell_word_writes_hn Last d b j Ld Lb Lj index Li).
  - intros e index Li In_e W; destruct (hn_writer e _ In_e W) as [d' [b' [j' [Ld' [Lb' [Lj' [Off Bytes]]]]]]].
    apply writes_range in W as [_ W]; rewrite Bytes, (proj1 (store_bytes_shape cfg _)), Off in W.
    assert (Ep : rn_state_index sd d' b' j' = rn_state_index sd d b j) by lia.
    apply state_index_inj in Ep as [<- [<- <-]]; try assumption.
    rewrite Off, Bytes; split; reflexivity.
Qed.
(** At every caller address outside the three output views, the phase leaves the
    cell intact, including uninitialized bytes and out-of-allocation addresses.
    Workgroup reservations are distinct from the caller allocation. *)
Theorem phase_step_caller_frame : forall a off,
 (forall i th k, nth_error threads i=Some th -> In k shared_ids -> view_allocation (desc th k)<>a) ->
 (a=ga id_out -> forall d b j, (d<ND)%nat -> (b<NB)%nat -> (j<NH)%nat ->
   let pos:=Z.of_nat (rn_out_index sd (rn_time sd d G) b d j) in off<4*pos \/ 4*pos+4<=off) ->
 (a=ga id_cn \/ a=ga id_hn -> forall d b j, (d<ND)%nat -> (b<NB)%nat -> (j<NH)%nat ->
   let pos:=Z.of_nat (rn_state_index sd d b j) in off<4*pos \/ 4*pos+4<=off) ->
 phase_cell (apply_writes M evs) a off = phase_cell M a off.
Proof.
 intros a off Scratch Out States. apply apply_writes_untouched,filter_none;intros e In_e.
 destruct (writes_cell e a off) eqn:W;[exfalso|reflexivity].
 pose proof (proj2 (writes_range _ _ _ W)) as Address.
 destruct (Nat.eq_dec a (ga id_out)) as [->|NotOut].
 - destruct (out_writer e _ In_e W) as [d[b[j[D'[B'[H'[Offset Bytes]]]]]]].
   specialize (Out eq_refl d b j D' B' H'). cbv zeta in Out.
   rewrite Offset,Bytes,(proj1 (store_bytes_shape cfg _)) in Address;lia.
 - destruct (Nat.eq_dec a (ga id_cn)) as [->|NotCn].
   + destruct (cn_writer e _ In_e W) as [d[b[j[D'[B'[H'[Offset Bytes]]]]]]].
     specialize (States (or_introl eq_refl) d b j D' B' H'). cbv zeta in States.
     rewrite Offset,Bytes,(proj1 (store_bytes_shape cfg _)) in Address;lia.
   + destruct (Nat.eq_dec a (ga id_hn)) as [->|NotHn].
     * destruct (hn_writer e _ In_e W) as [d[b[j[D'[B'[H'[Offset Bytes]]]]]]].
       specialize (States (or_intror eq_refl) d b j D' B' H'). cbv zeta in States.
       rewrite Offset,Bytes,(proj1 (store_bytes_shape cfg _)) in Address;lia.
     * destruct (write_alloc _ _ _ In_e W) as [i[th[p[k[pos[value[bytes[Found[Le[_[Hk[_[Ea[Ws _]]]]]]]]]]]]]].
       destruct p as [|[|[|[|p]]]];cbn[wslot] in Ws;[| | | |lia].
       -- destruct Ws as [-> _];exact (Scratch i th id_hs Found ltac:(ids) Ea).
       -- destruct Ws as [-> _];exact (Scratch i th id_part Found ltac:(ids) Ea).
       -- destruct Ws as [-> _];exact (Scratch i th id_act Found ltac:(ids) Ea).
       -- destruct Ws as [_ [[-> _]|[[->| ->] _]]];
            [rewrite (GA i th id_out Found ltac:(ids)) in Ea|rewrite (GA i th id_cn Found ltac:(ids)) in Ea|rewrite (GA i th id_hn Found ltac:(ids)) in Ea];congruence.
Qed.
End Step.
