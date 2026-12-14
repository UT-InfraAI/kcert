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
From Kcert.Forms.rnn_persistent Require Import RnnFinalWords1 RnnGruLink RnnGruSeg4 RnnGruPhaseThread RnnGruPhasePlan RnnGruFinalWords RnnGruFinalRows.
Import ListNotations.
Open Scope Z_scope.

Section Distinct.
Variables (dims : rnn_dims) (dirs G : nat) (settings : interleaving_settings) (M : byte_memory).
Variables (env : barrier_thread -> runtime_environment) (desc : barrier_thread -> nat -> memref_descriptor).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z) (valloc : Z -> nat -> nat).
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).
Local Notation D := (z dirs).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Hypothesis ExtPos : forall k, In k view_ids -> 0 < ext k.
Hypothesis Apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
  0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
  base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1.
Local Notation thr := (rnn_thread dims dirs G settings M env desc ext dom base valloc).

Lemma ready_place : forall th k, thr th -> In k view_ids -> exists a, M (view_allocation (desc th k)) = Some a /\
  allocation_domain a = dom (blk_of th) k /\ allocation_base a = base (blk_of th) k.
Proof.
  intros th k R Hk; destruct (rt_placement _ _ _ _ _ _ _ _ _ _ _ th R k Hk) as [a [Found [Dm [Bs _]]]].
  exists a; auto.
Qed.

Theorem alloc_distinct : forall th th' k k', thr th -> thr th' -> In k view_ids -> In k' view_ids ->
  view_allocation (desc th k) = view_allocation (desc th' k') -> k = k' /\ (~ In k shared_ids \/ blk_of th = blk_of th').
Proof.
  intros th th' k k' R R' Hk Hk' E.
  destruct (ready_place th k R Hk) as [a [Fa [Da Ba]]]; destruct (ready_place th' k' R' Hk') as [a' [Fa' [Da' Ba']]].
  rewrite E, Fa' in Fa; injection Fa as <-.
  pose proof (rt_blk _ _ _ _ _ _ _ _ _ _ _ th R) as B1; pose proof (rt_blk _ _ _ _ _ _ _ _ _ _ _ th' R') as B2.
  pose proof (ExtPos k Hk); pose proof (ExtPos k' Hk').
  destruct (Nat.eq_dec k k') as [<-|Ne].
  - split; [reflexivity|].
    destruct (in_dec Nat.eq_dec k shared_ids) as [Sh|NSh]; [right|left; exact NSh].
    destruct (Z.eq_dec (blk_of th) (blk_of th')) as [Eb|Nb]; [exact Eb|exfalso].
    pose proof (Apart _ _ k k 0 0 B1 B2 Hk Hk ltac:(lia) ltac:(lia) (or_intror (conj Sh Nb)) ltac:(congruence)); lia.
  - exfalso; pose proof (Apart _ _ k k' 0 0 B1 B2 Hk Hk' ltac:(lia) ltac:(lia) (or_introl Ne) ltac:(congruence)); lia.
Qed.
End Distinct.
Section Step.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Gru : rd_lstm dims=false.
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
Hypothesis GXB : z (rd_gx_b dims) = D * (z (r_gates dims) * H).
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
Hypothesis ExtOUT : T * z (rd_out_t dims) <= ext id_out.
Hypothesis ExtHN : D * B * H <= ext id_hn.
Hypothesis ExtHS : B * z (r_slab dims) <= ext id_hs.
Hypothesis ExtPART : ext id_part = z (r_gates dims) * U * B * SL.
Hypothesis ExtACT : ext id_act = z (r_gates dims) * U * B.
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) RnnGruSeg4.cell_ins [rd_cell_h dims].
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
Hypothesis Lay : rnn_layout_for 3 dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Hypothesis Link : gru_linkb dims cell=true.
Hypothesis Checks : gru_body_checks dims = true.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Variable ga : nat -> nat.
Hypothesis GA : forall i th k, nth_error threads i = Some th -> In k global_ids -> view_allocation (desc th k) = ga k.
Variable M0 : byte_memory.
Local Notation ok := (gru_memory_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_out) M0).
Hypothesis OkM : ok G M.
Local Notation tf p b := (tf dims G settings threads M desc dom base p b).
Local Notation tev th p := (thread_events dims G settings threads M desc dom base th p (tf p (bN th))).
Local Notation next := (fst (rn_run hw sd cell w bias gx (S G) (rn_initial sd h0w) (rn_initial sd c0w))).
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
  exact (slots_of dims Ok Gru dirs Dirs GXB GXT OUTB OUTT G HG settings threads M env desc ext dom base valloc
    ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT Pool i th Found p _ e Le In_e).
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


Lemma scratch_distinct : forall b, 0<=b<D*HU -> forall k,(k=id_part \/ k=id_act) ->
 valloc b k<>valloc b id_hs.
Proof.
 intros b Bound k K Eq;clear SdDirs;destruct (Cover b 0 Bound ltac:(unfold z;pose proof (dk_units _ Ok);pose proof (dk_batch _ Ok);pose proof (dk_gate_threads _ Ok);nia)) as (i & th & At & Bk & _).
 pose proof (Pool _ _ At) as R.
 assert (Vk:In k view_ids) by (destruct K as [-> | ->];ids).
 rewrite <-Bk, <-(rt_alloc _ _ _ _ _ _ _ _ _ _ _ th R k Vk),
   <-(rt_alloc _ _ _ _ _ _ _ _ _ _ _ th R id_hs ltac:(ids)) in Eq.
 destruct (alloc_distinct dims dirs G settings M env desc ext dom base valloc ExtPos Apart th th k id_hs R R Vk ltac:(ids) Eq) as [Same _].
 destruct K as [-> | ->];discriminate.
Qed.

Local Notation Outputs := (phase3_output_writes dims Ok Gru dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
 ExtB ExtW ExtGX ExtH0 Pool Cover sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM
 OUTB OUTT ExtOUT ExtHN ExtHS ExtPART ExtACT scratch_distinct).
Local Notation Writers := (phase3_output_writers dims Ok Gru dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc
 ExtB ExtW ExtGX ExtH0 Pool Cover sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM
 OUTB OUTT ExtOUT ExtHN ExtHS ExtPART ExtACT scratch_distinct).

(** Every write of the complete collection either targets scratch or is the
    serial out/hn word for its exact direction, batch, column and time. *)
Theorem planned_write : forall e a off,In e evs -> writes_cell e a off=true ->
 (exists i th k,nth_error threads i=Some th /\ In k shared_ids /\ a=view_allocation (desc th k)) \/
 exists d b j,(d<ND)%nat /\ (b<NB)%nat /\ (j<NH)%nat /\
 event_bytes e=flat_store_bytes cfg (next d b j) /\
 ((a=ga id_out /\ event_offset e=4*Z.of_nat (rn_out_index sd (rn_time sd d G) b d j)) \/
  (a=ga id_hn /\ v_last dims G=true /\ event_offset e=4*Z.of_nat (rn_state_index sd d b j))).
Proof.
 intros e a off Inside W. destruct (write_alloc e a off Inside W) as
   (i & th & p & k & pos & value & bytes & At & Bound & E & Vk & EventEq & Alloc & Slot & _).
 destruct p as [|[|[|[|p]]]];try lia.
 - left;cbn [wslot] in Slot;destruct Slot as [-> _];exists i,th,id_hs;repeat split;try assumption;try symmetry;try assumption;ids.
 - left;cbn [wslot] in Slot;destruct Slot as [-> _];exists i,th,id_part;repeat split;try assumption;try symmetry;try assumption;ids.
 - left;cbn [wslot] in Slot;destruct Slot as [-> _];exists i,th,id_act;repeat split;try assumption;try symmetry;try assumption;ids.
 - right;destruct (Outputs i th e At E (writes_mode _ _ _ W)) as [Pb Cases].
   destruct (cell_bounds i th At Pb) as [_ [D' [_ [B' [_ H']]]]].
   do 3 eexists;split;[exact D'|split;[exact B'|split;[exact H'|]]].
   destruct Cases as [-> | [Last ->]];unfold output_event,seg4_write in *;
    cbn [word_event event_bytes event_offset] in *;split;[reflexivity| |reflexivity|].
   + left;split;[|reflexivity]. rewrite word_writes_cell in W by apply (proj1 (store_bytes_shape cfg _)).
     repeat rewrite andb_true_iff in W;destruct W as [[[_ A] _] _];apply Nat.eqb_eq in A;rewrite (GA _ _ id_out At ltac:(ids)) in A;exact (eq_sym A).
   + right;repeat split;try assumption. rewrite word_writes_cell in W by apply (proj1 (store_bytes_shape cfg _)).
     repeat rewrite andb_true_iff in W;destruct W as [[[_ A] _] _];apply Nat.eqb_eq in A;rewrite (GA _ _ id_hn At ltac:(ids)) in A;exact (eq_sym A).
Qed.
Lemma caller_write : forall e k off,In k global_ids -> In e evs -> writes_cell e (ga k) off=true ->
 exists d b j,(d<ND)%nat /\ (b<NB)%nat /\ (j<NH)%nat /\
 event_bytes e=flat_store_bytes cfg (next d b j) /\
 ((k=id_out /\ event_offset e=4*Z.of_nat (rn_out_index sd (rn_time sd d G) b d j)) \/
  (k=id_hn /\ v_last dims G=true /\ event_offset e=4*Z.of_nat (rn_state_index sd d b j))).
Proof.
 intros e k off Glob Inside W;destruct (planned_write _ _ _ Inside W) as
 [(i & th & scratch & Found & Shared & Eq)|(d & b & j & D' & B' & J & Bytes & Case)].
 - assert (View:In scratch view_ids) by (destruct Shared as [<-|[<-|[<-|[]]]];ids).
   pose proof (global_alloc i th th k scratch Found (Pool _ _ Found) Glob View (eq_sym Eq)) as E;subst k.
   exfalso;destruct Shared as [<-|[<-|[<-|[]]]];cbv [global_ids In id_whh id_bhh id_gx id_h0 id_c0 id_out id_cn id_hn id_hs id_part id_act] in Glob;intuition discriminate.
 - exists d,b,j;repeat (split;[assumption|]).
   destruct (cell_thread d b j D' B' J) as (i & th & At & _).
   destruct Case as [[Eq Off]|[Eq [Last Off]]].
   + left;split;[|exact Off];symmetry;apply (global_alloc i th th k id_out At (Pool _ _ At) Glob ltac:(ids)).
     rewrite (GA i th id_out At ltac:(ids));exact (eq_sym Eq).
   + right;split;[|split;assumption];symmetry;apply (global_alloc i th th k id_hn At (Pool _ _ At) Glob ltac:(ids)).
     rewrite (GA i th id_hn At ltac:(ids));exact (eq_sym Eq).
Qed.

Theorem phase_step_caller_frame : forall a off,
 (forall i th k,nth_error threads i=Some th -> In k shared_ids -> view_allocation (desc th k)<>a) ->
 (a=ga id_out -> forall d b j,(d<ND)%nat -> (b<NB)%nat -> (j<NH)%nat ->
   let pos:=Z.of_nat (rn_out_index sd (rn_time sd d G) b d j) in off<4*pos \/ 4*pos+4<=off) ->
 (a=ga id_hn -> v_last dims G=true -> forall d b j,(d<ND)%nat -> (b<NB)%nat -> (j<NH)%nat ->
   let pos:=Z.of_nat (rn_state_index sd d b j) in off<4*pos \/ 4*pos+4<=off) ->
 phase_cell (apply_writes M evs) a off=phase_cell M a off.
Proof.
 intros a off Scratch Out Hn;apply apply_writes_untouched,filter_none;intros e Inside.
 destruct (writes_cell e a off) eqn:W;[exfalso|reflexivity].
 pose proof (proj2 (writes_range _ _ _ W)) as Rng.
 destruct (planned_write _ _ _ Inside W) as
 [(i & th & k & At & K & ->)|(d & b & j & D' & B' & J & Bytes & [[A Offset]|[A [L Offset]]])].
 - exact (Scratch i th k At K eq_refl).
 - specialize (Out A d b j D' B' J);cbv zeta in Out;rewrite Bytes,Offset,(proj1 (store_bytes_shape cfg _)) in Rng;lia.
 - specialize (Hn A L d b j D' B' J);cbv zeta in Hn;rewrite Bytes,Offset,(proj1 (store_bytes_shape cfg _)) in Rng;lia.
Qed.

Theorem phase_word_out : forall d b j,(d<ND)%nat -> (b<NB)%nat -> (j<NH)%nat ->
 word_at (apply_writes M evs) (ga id_out) (Z.of_nat (rn_out_index sd (rn_time sd d G) b d j)) (flat_store_bytes cfg (next d b j)).
Proof.
 intros d b j D' B' H';apply pool_word.
 - apply (present_global id_out d b j ltac:(ids) D' B' H').
 - destruct (cell_thread d b j D' B' H') as (i & th & At & Pb & Ed & Eb & Ej).
   pose proof (proj1 (Writers i th At Pb)) as Hit.
   pose proof (ev_in i th 3 _ At ltac:(lia) Hit) as Member.
   unfold output_event,seg4_write in Member;rewrite Ed,Eb,Ej,(GA i th id_out At ltac:(ids)) in Member.
   do 4 eexists;exact Member.
 - intros e index Li Inside W;destruct (caller_write e id_out _ ltac:(ids) Inside W) as
    (d' & b' & j' & D2 & B2 & H2 & Bytes & [[_ Offset]|[Bad _]]);try discriminate.
   pose proof (proj2 (writes_range e _ _ W)) as Addr;rewrite Offset,Bytes,(proj1 (store_bytes_shape cfg _)) in Addr.
   assert (I:rn_out_index sd (rn_time sd d' G) b' d' j'=rn_out_index sd (rn_time sd d G) b d j) by lia.
   unfold rn_out_index in I;apply radix in I as [I Ej];[|exact H2|exact H'];apply radix in I as [I Ed];[|exact D2|exact D'];
   apply radix in I as [_ Eb];[|exact B2|exact B'];subst d' b' j';auto.
Qed.

Theorem phase_word_hn : v_last dims G=true -> forall d b j,(d<ND)%nat -> (b<NB)%nat -> (j<NH)%nat ->
 word_at (apply_writes M evs) (ga id_hn) (Z.of_nat (rn_state_index sd d b j)) (flat_store_bytes cfg (next d b j)).
Proof.
 intros Last d b j D' B' H';apply pool_word.
 - apply (present_global id_hn d b j ltac:(ids) D' B' H').
 - destruct (cell_thread d b j D' B' H') as (i & th & At & Pb & Ed & Eb & Ej).
   pose proof (proj2 (Writers i th At Pb) Last) as Hit.
   pose proof (ev_in i th 3 _ At ltac:(lia) Hit) as Member.
   unfold output_event,seg4_write in Member;rewrite Ed,Eb,Ej,(GA i th id_hn At ltac:(ids)) in Member.
   do 4 eexists;exact Member.
 - intros e index Li Inside W;destruct (caller_write e id_hn _ ltac:(ids) Inside W) as
    (d' & b' & j' & D2 & B2 & H2 & Bytes & [[Bad _]|[_ [_ Offset]]]);try discriminate.
   pose proof (proj2 (writes_range e _ _ W)) as Addr;rewrite Offset,Bytes,(proj1 (store_bytes_shape cfg _)) in Addr.
   assert (I:rn_state_index sd d' b' j'=rn_state_index sd d b j) by lia.
   apply state_index_inj in I as [Ed [Eb Ej]];try assumption;subst d' b' j';auto.
Qed.
Lemma input_preserved : forall k pos bytes,In k [id_whh;id_bhh;id_gx;id_h0] ->
 word_at M (ga k) pos bytes -> word_at (apply_writes M evs) (ga k) pos bytes.
Proof.
 intros k pos bytes K Word;apply word_untouched;[|exact Word];intros index Li;apply filter_none;intros e InE.
 destruct (writes_cell e (ga k) (4*pos+Z.of_nat index)) eqn:W;[exfalso|reflexivity].
 apply (no_input_write _ _ _ InE W);destruct K as [<-|[<-|[<-|[<-|[]]]]];cbn;tauto.
Qed.

Theorem phase_step_ok : forall F,byte_memory_equiv F (apply_writes M evs) -> ok (S G) F.
Proof.
 intros F Equiv;destruct OkM as [Prior [W [Bv [X [H0 Head]]]]].
 split.
 - intros g d b j Earlier D1 B1 J1;apply (word_at_equiv _ F _ _ _ Equiv).
   destruct (Nat.eq_dec g G) as [->|Prev];[exact (phase_word_out d b j D1 B1 J1)|].
   apply word_untouched;[|exact (Prior g d b j ltac:(lia) D1 B1 J1)].
   intros index Li;apply filter_none;intros e InE.
   destruct (writes_cell e _ _) eqn:Hit;[exfalso|reflexivity].
   destruct (caller_write _ id_out _ ltac:(ids) InE Hit) as (d' & b' & j' & D2 & B2 & J2 & Bytes & [[_ Offset]|[Bad _]]);try discriminate.
   pose proof (proj2 (writes_range _ _ _ Hit)) as Rng;rewrite Offset,Bytes,(proj1 (store_bytes_shape cfg _)) in Rng.
   assert (Ix:rn_out_index sd (rn_time sd d' G) b' d' j'=rn_out_index sd (rn_time sd d g) b d j) by lia.
   unfold rn_out_index in Ix;apply radix in Ix as [Ix _];[|exact J2|exact J1];apply radix in Ix as [Ix Ed];[|exact D2|exact D1].
   apply radix in Ix as [Times _];[|exact B2|exact B1];subst d';unfold rn_time in Times.
   pose proof (ly_steps _ _ Lay);destruct (Nat.eqb d 0);lia.
 - repeat (split;[intros i Bound;apply (word_at_equiv _ F _ _ _ Equiv),input_preserved;
      [cbn;tauto|first [exact (W i Bound)|exact (Bv i Bound)|exact (X i Bound)|exact (H0 i Bound)]]|]).
   intros id;etransitivity;[exact (Head id)|exact (memory_headers_equal_trans' _ _ _ (apply_writes_headers evs M) (headers_equiv _ _ Equiv) id)].
Qed.
End Step.
