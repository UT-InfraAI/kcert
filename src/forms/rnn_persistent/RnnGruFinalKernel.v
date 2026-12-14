From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace MemoryEquivalence AddressBinding Progress PhaseAdmission GridRelease.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel grid.GridPhasePlan grid.GridCountedLoop
  grid.GridInit grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnIndex RnnEnv RnnCheck RnnPrologue4
  RnnPhaseThread RnnFootPairs RnnPhasePlan RnnPhaseFields RnnLinkCell RnnValue RnnValueIndex RnnValuePrelude RnnLaunchInit
  RnnFinalPrelude RnnFinalCells RnnFinalWords RnnFinalStep RnnFinalLaunch.
From Kcert.Forms.rnn_persistent Require Import RnnFinalKernel RnnGruLink RnnGruPhaseThread RnnGruPhasePlan RnnGruPhaseFields RnnGruFinalPrelude RnnGruFinalWords RnnGruFinalStep RnnGruFinalLaunch.
Import ListNotations.
Open Scope Z_scope.

Section Kernel.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Gru:rd_lstm dims=false.
Hypothesis Checks : gru_body_checks dims = true.
Variable dirs : nat.
Hypothesis Dirs : (1 <= dirs <= 2)%nat.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Local Notation hw := (config_hardware cfg).
Local Notation ext := (rnn_ext dims dirs).
Variables (M0 : byte_memory) (vd : Z -> nat -> memref_descriptor) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z).
Hypothesis L : rnn_launch_ok dims dirs settings capabilities participants M0 vd dom base.
Hypothesis Full : forall b, 0 <= b < z dirs * z (rd_hidden dims / rd_units dims) -> In (Z.to_N b) (map participant_block participants).
Variable sd : RnnStep.rnn_dims.
Hypothesis Lay : rnn_layout_for 3 dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Hypothesis Link : gru_linkb dims cell=true.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Local Notation ga := (ga vd).
Local Notation N := (rn_rows sd).
Hypothesis Words : words_at cfg M0 (ga id_whh) (rn_dirs sd * N * rn_hidden sd) w /\ words_at cfg M0 (ga id_bhh) (rn_dirs sd * N) bias /\
  words_at cfg M0 (ga id_gx) (rn_steps sd * rn_batch sd * rn_dirs sd * N) gx /\
  words_at cfg M0 (ga id_h0) (rn_dirs sd * rn_batch sd * rn_hidden sd) h0w.
Local Notation Inv := (gru_memory_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_out) M0).

Let G3:r_gates dims=3%nat. Proof. unfold r_gates;rewrite Gru;reflexivity. Qed.
Let BodyChecks : body_checkb (rd_act dims false) [id_gh;id_agx] [rd_act_out dims false]=true /\
 body_checkb (rd_cell dims) gru_cell_ins [rd_cell_h dims]=true.
Proof. apply andb_true_iff;exact Checks. Qed.
Let Pass : rd_act dims true=[] /\ rd_act_out dims true=id_gh.
Proof. destruct (gru_link_fields _ _ Link) as (r & u & n & _ & _ & _ & _ & _ & A & O & _);auto. Qed.
Let Bodies : rnn_bodies_ok dims=true.
Proof. unfold rnn_bodies_ok;rewrite (proj1 Pass),(body_checkb_pure _ _ _ (proj1 BodyChecks)),(body_checkb_pure _ _ _ (proj2 BodyChecks));reflexivity. Qed.
Let Dirs2 : (dirs <= 2)%nat := proj2 Dirs.
Let width : launch_index_width limits = Index64 := lo_width _ _ _ _ _ _ _ _ _ L.
Ltac lay := unfold z; rewrite ?(ly_gx_t _ _ Lay), ?(ly_out_t _ _ Lay), ?(ly_gx_b _ _ Lay), ?(ly_out_b _ _ Lay), ?SdDirs, ?Nat2Z.inj_mul; lia.
Let GXB : z (rd_gx_b dims) = z dirs * (z (r_gates dims) * z (rd_hidden dims)). Proof. rewrite G3;lay. Qed.
Let GXT : z (rd_gx_t dims) = z (rd_batch dims) * z (rd_gx_b dims). Proof. lay. Qed.
Let OUTB : z (rd_out_b dims) = z dirs * z (rd_hidden dims). Proof. lay. Qed.
Let OUTT : z (rd_out_t dims) = z (rd_batch dims) * z (rd_out_b dims). Proof. lay. Qed.
Ltac ex := unfold rnn_ext, id_whh, id_bhh, id_gx, id_h0, id_c0, id_out, id_cn, id_hn, id_hs, id_part, id_act; cbn [Nat.eqb]; lia.
Let ExtW : z dirs * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh. Proof. ex. Qed.
Let ExtB : z dirs * z (r_gates dims * rd_hidden dims) <= ext id_bhh. Proof. ex. Qed.
Let ExtGX : z (rd_steps dims) * z (rd_gx_t dims) <= ext id_gx. Proof. ex. Qed.
Let ExtH0 : z dirs * z (rd_batch dims) * z (rd_hidden dims) <= ext id_h0. Proof. ex. Qed.
Let ExtC0 : z dirs * z (rd_batch dims) * z (rd_hidden dims) <= ext id_c0. Proof. ex. Qed.
Let ExtOUT : z (rd_steps dims) * z (rd_out_t dims) <= ext id_out. Proof. ex. Qed.
Let ExtCN : z dirs * z (rd_batch dims) * z (rd_hidden dims) <= ext id_cn. Proof. ex. Qed.
Let ExtHN : z dirs * z (rd_batch dims) * z (rd_hidden dims) <= ext id_hn. Proof. ex. Qed.
Let ExtHS : z (rd_batch dims) * z (r_slab dims) <= ext id_hs. Proof. ex. Qed.
Let ExtPART : ext id_part = z (r_gates dims) * z (rd_units dims) * z (rd_batch dims) * z (rd_slices dims). Proof. reflexivity. Qed.
Let ExtACT : ext id_act = z (r_gates dims) * z (rd_units dims) * z (rd_batch dims). Proof. reflexivity. Qed.
Let BodyT:body_ok hw (rd_act dims true) [id_gh;id_agx] [rd_act_out dims true].
Proof.
 rewrite (proj1 Pass),(proj2 Pass);apply body_checkb_ok.
 assert (D:NoDup [id_gh;id_agx]) by (repeat constructor;cbn [In];unfold id_gh,id_agx,kid;lia).
 unfold body_checkb,word_scope,nodupb;cbn [bd_results tot_bodyb tot_scope kind_of forallb map fst snd].
 rewrite Nat.eqb_refl;destruct (ListDec.NoDup_dec Nat.eq_dec [id_gh;id_agx]);[|contradiction].
 destruct (ListDec.NoDup_dec Nat.eq_dec []);[reflexivity|exfalso;apply n0;constructor].
Qed.
Let BodyF:=body_checkb_ok hw _ _ _ (proj1 BodyChecks).
Let BodyC:=body_checkb_ok hw _ _ _ (proj2 BodyChecks).
Let ExtPos : forall k, In k view_ids -> 0 < ext k.
Proof.
  pose proof (dk_units _ Ok); pose proof (dk_slices _ Ok); pose proof (dk_batch _ Ok); pose proof (dk_steps _ Ok);
    pose proof (dk_ks _ Ok); pose proof (dk_units_div _ Ok) as Ud; pose proof (dk_slices_div _ Ok) as Sd.
  assert (Hp : (0 < rd_hidden dims)%nat).
  { pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_slices dims)); unfold r_ks in *; nia. }
  assert (Gx : (0 < rd_gx_t dims)%nat) by (rewrite (ly_gx_t _ _ Lay), (ly_gx_b _ _ Lay), SdDirs; nia).
  assert (Ot : (0 < rd_out_t dims)%nat) by (rewrite (ly_out_t _ _ Lay), (ly_out_b _ _ Lay), SdDirs; nia).
  assert (G4 : r_gates dims = 3%nat) by (unfold r_gates; rewrite Gru; reflexivity).
  intros k Hk; unfold view_ids in Hk; cbn [In] in Hk.
  destruct Hk as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; unfold rnn_ext, r_slab, r_pitch;
    unfold id_whh, id_bhh, id_gx, id_h0, id_c0, id_out, id_cn, id_hn, id_hs, id_part, id_act; cbn [Nat.eqb]; rewrite ?G4;
    unfold z; rewrite ?Nat2Z.inj_mul, ?Nat2Z.inj_add; nia.
Qed.
Let Ready := lo_ready _ _ _ _ _ _ _ _ _ L.
Let BX := proj1 (lo_block _ _ _ _ _ _ _ _ _ L).
Let BY := proj1 (proj2 (lo_block _ _ _ _ _ _ _ _ _ L)).
Let BZ := proj2 (proj2 (lo_block _ _ _ _ _ _ _ _ _ L)).
Let GX := proj1 (lo_grid _ _ _ _ _ _ _ _ _ L).
Let GY := proj1 (proj2 (lo_grid _ _ _ _ _ _ _ _ _ L)).
Let GZ := proj2 (proj2 (lo_grid _ _ _ _ _ _ _ _ _ L)).
Let Apart := lo_apart _ _ _ _ _ _ _ _ _ L.
Let Place := lo_place _ _ _ _ _ _ _ _ _ L.

(** ** The phase-0 prelude *)
Definition ld0 : nat -> nat -> Z -> runtime_binding :=
  fun _ id pos => flat_load_binding Index64 cfg (mem_bytes M0 (view_allocation (vd 0 id)) pos).
Local Notation Ep := (rnn_Ep dims participants ld0).
Let HG0 : (0 < rd_steps dims)%nat := dk_steps _ Ok.
Let Start:Inv 0 M0.
Proof. destruct Words as [W [B [X H]]];exact (gru_memory_start hw sd cell w bias gx h0w c0w cfg _ _ _ _ _ M0 W B X H). Qed.
Theorem rnn_kernel_prelude : forall c0 c,
  initialize_barriers settings capabilities (phase_body (rnn_spec dims) (counted_phase_op Index64) 0) participants M0 = Returned c0 ->
  reachable_collective c0 c -> preludes_ok (rnn_spec dims) (counted_phase_op Index64) Ep 0 c.
Proof.
  intros c0 c Init Reach.
  pose proof (launch_thread dims Ok Gru dirs Dirs2 settings capabilities participants M0 vd dom base L sd Lay SdDirs cell
    w bias gx h0w c0w 0 M0 c0 HG0 Start Init) as Pool.
  pose proof (fun b t Hb Ht => threads_cover settings capabilities participants Ready BY BZ GY GZ _ M0 c0 Init
    (fun b' Hb' => Full b' ltac:(rewrite GX in Hb'; exact Hb')) b t ltac:(rewrite GX; exact Hb) ltac:(rewrite BX; exact Ht)) as Cover.
  pose proof (threads_unique settings capabilities participants Ready BY BZ GY GZ _ M0 c0 Init) as Unique.
  pose proof (threads_contexts settings capabilities participants Ready _ M0 c0 Init) as Contexts.
  destruct (fuel_exists dims Ok Gru dirs Dirs2 GXB GXT OUTB OUTT 0 HG0 settings width (collective_threads c0) M0 tenv (tdesc vd) ext
    dom base (valloc vd) ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT BodyT BodyF BodyC Pool Cover
    (scratch_distinct dims Ok dirs Dirs2 0 HG0 settings (collective_threads c0) M0 tenv (tdesc vd) ext dom base (valloc vd) Pool Cover ExtPos Apart))
    as [fuel Fuel].
  pose proof (rnn_plan_valid dims Ok Gru Bodies dirs Dirs2 GXB GXT OUTB OUTT 0 HG0 settings width (collective_threads c0) M0 tenv
    (tdesc vd) ext dom base (valloc vd) ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT Pool Unique Contexts
    fuel Fuel Apart (fun b1 b2 k _ _ Hk => Place b1 b2 k Hk)) as PValid.
  destruct (init_settings _ _ _ _ _ _ Init) as [ES EM].
  apply (preludes_of_plan (rnn_spec dims) settings capabilities participants (counted_phase_op Index64) Ep M0 c0
    (rnn_plan settings (collective_threads c0) M0 fuel) Init); [rewrite ES, EM; exact PValid| |exact Reach].
  intros i th phase steps rest env' m Found Split Run; rewrite ES, EM, width in Run.
  assert (Ag : forall k pos, In k global_ids -> ld0 0 k pos = ld_of cfg (tdesc vd th) M0 (tf1 dims 0 settings (collective_threads c0) M0
      (tdesc vd) dom base (block_of_thread th)) 0 k pos).
  { intros k pos Hk; unfold ld0, ld_of, tdesc; rewrite (lo_global _ _ _ _ _ _ _ _ _ L (gpu_identity_value (thread_context (collective_thread th)) GpuBlockId AxisX) 0 k Hk); reflexivity. }
  rewrite (rnn_plan_prelude_ld dims Ok Bodies dirs Dirs2 0 HG0 settings width (collective_threads c0) M0 tenv (tdesc vd) ext dom
    base (valloc vd) ExtW ExtB Pool fuel Fuel ld0 i th phase steps rest env' m Found
    (fun pos => Ag id_whh pos ltac:(unfold global_ids; cbn [In]; tauto))
    (fun pos => Ag id_bhh pos ltac:(unfold global_ids; cbn [In]; tauto)) Split Run).
  destruct (thread_part dims settings capabilities participants 0 M0 c0 Init i th Found) as [p [Fp [Ec [Ee _]]]].
  unfold rnn_Ep; rewrite Fp, Ec, Ee; reflexivity.
Qed.

(** ** All obligations *)
Lemma words_mem : forall M a extent x pos, words_at cfg M0 a extent x -> words_at cfg M a extent x -> 0 <= pos ->
  (Z.to_nat pos < extent)%nat -> word_at M a pos (mem_bytes M0 a pos).
Proof.
  intros M a extent x pos W0 W P Lt.
  pose proof (W0 _ Lt) as A; pose proof (W _ Lt) as B; rewrite Z2Nat.id in A, B by exact P.
  rewrite (word_at_functional _ _ _ _ _ (readable_word M0 a pos (ex_intro _ _ A)) A); exact B.
Qed.

Let Ne : participants <> [].
Proof.
  intros E; pose proof (dk_units _ Ok) as U; pose proof (dk_units_div _ Ok) as Ud; pose proof (dk_slices _ Ok);
    pose proof (dk_ks _ Ok); pose proof (dk_slices_div _ Ok) as Sd.
  assert (Hp : (0 < rd_hidden dims / rd_units dims)%nat).
  { apply Nat.div_str_pos; split; [lia|]; pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_units dims));
    pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_slices dims)); unfold r_ks in *; destruct (Nat.le_gt_cases (rd_units dims) (rd_hidden dims)); [lia|].
    rewrite Nat.div_small in * by lia; nia. }
  pose proof (Full 0 ltac:(unfold z; nia)) as F; rewrite E in F; destruct F.
Qed.

(** ** The h_n words (M11, B3): the invariant with hn at the last phase *)
Definition rnn_caller_frame (M:byte_memory) : Prop :=
  forall a off,
  (forall block k, 0<=block<z dirs*z (rd_hidden dims / rd_units dims) ->
    In k shared_ids -> view_allocation (vd block k)<>a) ->
  (a=ga id_out -> forall t d b j, (t<rn_steps sd)%nat -> (d<rn_dirs sd)%nat ->
    (b<rn_batch sd)%nat -> (j<rn_hidden sd)%nat ->
    let pos:=Z.of_nat (rn_out_index sd t b d j) in off<4*pos \/ 4*pos+4<=off) ->
  (a=ga id_hn -> forall d b j, (d<rn_dirs sd)%nat -> (b<rn_batch sd)%nat -> (j<rn_hidden sd)%nat ->
    let pos:=Z.of_nat (rn_state_index sd d b j) in off<4*pos \/ 4*pos+4<=off) ->
  phase_cell M a off=phase_cell M0 a off.

Definition rnn_okh (G : nat) (M : byte_memory) : Prop :=
  Inv G M /\ rnn_caller_frame M /\ ((G = rd_steps dims)%nat -> forall d b j, (d < rn_dirs sd)%nat -> (b < rn_batch sd)%nat -> (j < rn_hidden sd)%nat ->
    word_at M (ga id_hn) (Z.of_nat (rn_state_index sd d b j))
      (flat_store_bytes cfg (fst (rn_run hw sd cell w bias gx (rd_steps dims) (rn_initial sd h0w) (rn_initial sd c0w)) d b j))).

Theorem rnn_launch_h : forall G M c0, (G < rd_steps dims)%nat -> rnn_okh G M ->
  initialize_barriers settings capabilities (phase_body (rnn_spec dims) (counted_phase_op Index64) G) participants M = Returned c0 ->
  exists env desc dom base valloc,
    (forall i th, nth_error (collective_threads c0) i = Some th ->
       rnn_thread dims dirs G settings M env desc ext dom base valloc th) /\
    (forall b t, 0 <= b < z dirs * z (rd_hidden dims / rd_units dims) -> 0 <= t < z (rd_threads dims) ->
       exists i th, nth_error (collective_threads c0) i = Some th /\
         gpu_identity_value (thread_context (collective_thread th)) GpuBlockId AxisX = b /\
         gpu_identity_value (thread_context (collective_thread th)) GpuThreadId AxisX = t) /\
    (forall i j th th', nth_error (collective_threads c0) i = Some th -> nth_error (collective_threads c0) j = Some th' ->
       gpu_identity_value (thread_context (collective_thread th)) GpuBlockId AxisX =
         gpu_identity_value (thread_context (collective_thread th')) GpuBlockId AxisX ->
       gpu_identity_value (thread_context (collective_thread th)) GpuThreadId AxisX =
         gpu_identity_value (thread_context (collective_thread th')) GpuThreadId AxisX -> i = j) /\
    (forall th, In th (collective_threads c0) ->
       check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread th)) = Returned tt) /\
    (forall b1 b2 k1 k2 p1 p2, 0 <= b1 < z dirs * z (rd_hidden dims / rd_units dims) ->
       0 <= b2 < z dirs * z (rd_hidden dims / rd_units dims) -> In k1 view_ids -> In k2 view_ids ->
       0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
       base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1) /\
    (forall b1 b2 k, 0 <= b1 < z dirs * z (rd_hidden dims / rd_units dims) ->
       0 <= b2 < z dirs * z (rd_hidden dims / rd_units dims) -> In k global_ids -> dom b1 k = dom b2 k /\ base b1 k = base b2 k) /\
    (forall fuel, (forall i th p, nth_error (collective_threads c0) i = Some th -> (p <= 3)%nat ->
        run_events (plan_steps (rnn_plan settings (collective_threads c0) M fuel) i p) =
        thread_events dims G settings (collective_threads c0) M desc dom base th p
          (tf dims G settings (collective_threads c0) M desc dom base p (block_of_thread th))) ->
      forall final, byte_memory_equiv final (apply_writes M (plan_sequence c0 (rnn_plan settings (collective_threads c0) M fuel))) ->
        rnn_okh (S G) final).
Proof.
  intros G M c0 HG [OkM [Frame _]] Init.
  pose proof (launch_thread dims Ok Gru dirs Dirs2 settings capabilities participants M0 vd dom base L sd Lay SdDirs cell
    w bias gx h0w c0w G M c0 HG OkM Init) as Pool.
  pose proof (fun b t Hb Ht => threads_cover settings capabilities participants Ready BY BZ GY GZ _ M c0 Init
    (fun b' Hb' => Full b' ltac:(rewrite GX in Hb'; exact Hb')) b t ltac:(rewrite GX; exact Hb) ltac:(rewrite BX; exact Ht)) as Cover.
  pose proof (threads_unique settings capabilities participants Ready BY BZ GY GZ _ M c0 Init) as Unique.
  exists tenv, (tdesc vd), dom, base, (valloc vd).
  split; [exact Pool|split; [exact Cover|split; [exact Unique|split; [exact (threads_contexts settings capabilities participants Ready _ M c0 Init)|]]]].
  split; [exact Apart|split; [intros b1 b2 k _ _ Hk; exact (Place b1 b2 k Hk)|]].
  intros fuel Ev final Equiv; split.
  - exact (phase_step_ok dims Ok Gru dirs Dirs2 GXB GXT OUTB OUTT G HG settings (collective_threads c0) M
      tenv (tdesc vd) ext dom base (valloc vd) ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT
      Pool Cover Unique ExtPos Apart sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga
      (fun i th k _ Hk => global_desc _ _ _ _ _ _ vd _ _ L th k Hk) M0 OkM c0 (rnn_plan settings (collective_threads c0) M fuel) eq_refl (fun _ => eq_refl) Ev final Equiv).
  - split.
    + intros a off Scratch Out States.
      rewrite (byte_memory_equiv_cells _ _ a off Equiv).
      transitivity (phase_cell M a off);[|exact (Frame a off Scratch Out States)].
      eapply (phase_step_caller_frame dims Ok Gru dirs Dirs2 GXB GXT OUTB OUTT G HG settings (collective_threads c0) M
        tenv (tdesc vd) ext dom base (valloc vd) ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT
        Pool Cover ExtPos Apart sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga
        (fun i th k _ Hk => global_desc _ _ _ _ _ _ vd _ _ L th k Hk) M0 OkM c0
        (rnn_plan settings (collective_threads c0) M fuel) eq_refl (fun _=>eq_refl) Ev).
      * intros i th k Found Shared. apply Scratch;[|exact Shared].
        exact (rt_blk _ _ _ _ _ _ _ _ _ _ _ th (Pool i th Found)).
      * intros A d b j D B H. apply (Out A);try assumption.
        unfold rn_time. rewrite (ly_steps _ _ Lay). destruct (Nat.eqb d 0);lia.
      * intros E _;exact (States E).
    + intros Last d b j Ld Lb Lj; rewrite <- Last.
    apply (word_at_equiv _ final _ _ _ Equiv);apply (phase_word_hn dims Ok Gru dirs Dirs2 GXB GXT OUTB OUTT G HG settings (collective_threads c0) M
      tenv (tdesc vd) ext dom base (valloc vd) ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT
      Pool Cover Unique ExtPos Apart sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga
      (fun i th k _ Hk => global_desc _ _ _ _ _ _ vd _ _ L th k Hk) M0 OkM c0 (rnn_plan settings (collective_threads c0) M fuel) eq_refl (fun _ => eq_refl) Ev);
      [unfold v_last, v_ph; apply Z.eqb_eq; unfold z; lia|exact Ld|exact Lb|exact Lj].
Qed.

Theorem rnn_kernel_plans_h : phase_plans_ok (rnn_spec dims) settings capabilities participants (counted_phase_op Index64)
  (rd_steps dims) rnn_okh.
Proof.
  exact (rnn_plans_ok dims Ok Gru Bodies dirs Dirs2 GXB GXT OUTB OUTT settings capabilities participants width ext
    ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT BodyT BodyF BodyC ExtPos rnn_okh rnn_launch_h).
Qed.

Theorem rnn_kernel_obligations_h : phase_obligations (rnn_spec dims) settings capabilities participants M0 0 (z (rd_steps dims)) 1
  (rd_steps dims) (counted_phase_op (launch_index_width limits)) Ep rnn_okh.
Proof.
  assert (Glob : forall k b, In k global_ids -> vd b k = vd 0 k) by (intros k b Hk; exact (lo_global _ _ _ _ _ _ _ _ _ L b 0 k Hk)).
  assert (Gw : In id_whh global_ids) by (unfold global_ids; cbn [In]; tauto).
  assert (Gb : In id_bhh global_ids) by (unfold global_ids; cbn [In]; tauto).
  pose proof (ly_gates _ _ Lay) as Gt; pose proof (ly_hidden _ _ Lay) as Hh.
  assert (G4 : r_gates dims = 3%nat) by (unfold r_gates; rewrite Gru; reflexivity).
  apply (rnn_obligations_lstm dims Ok settings capabilities participants Ready width dirs Dirs2 BX GX ld0
    (fun pos => mem_bytes M0 (ga id_whh) pos) (fun pos => mem_bytes M0 (ga id_bhh) pos) (fun _ => eq_refl) (fun _ => eq_refl)
    (fun _ => vd 0 id_whh) (fun _ => vd 0 id_bhh) (fun _ => dom 0 id_whh) (fun _ => dom 0 id_bhh)
    (fun _ => base 0 id_whh) (fun _ => base 0 id_bhh) (ext id_whh) (ext id_bhh) ExtW ExtB).
  - intros i p Fp; destruct (lo_env _ _ _ _ _ _ _ _ _ L p (nth_error_In _ _ Fp)) as [Fr Env].
    split; [exact Fr|]; rewrite (Env id_whh ltac:(unfold view_ids; cbn [In]; tauto)), (Env id_bhh ltac:(unfold view_ids; cbn [In]; tauto)),
      (Glob id_whh _ Gw), (Glob id_bhh _ Gb); split; reflexivity.
  - intros G M [InvM _] i p Fp; pose proof (nth_error_In _ _ Fp) as Pin.
    pose proof InvM as [_ [Ww [Wb [_ [_ Hdr]]]]].
    destruct Words as [Ww0 [Wb0 _]].
    pose proof (lo_readyR _ _ _ _ _ _ _ _ _ L p Pin id_whh ltac:(unfold view_ids; cbn [In]; tauto) eq_refl) as RW.
    pose proof (lo_readyR _ _ _ _ _ _ _ _ _ L p Pin id_bhh ltac:(unfold view_ids; cbn [In]; tauto) eq_refl) as RB.
    rewrite (Glob id_whh _ Gw), (proj1 (Place _ 0 _ Gw)), (proj2 (Place _ 0 _ Gw)) in RW.
    rewrite (Glob id_bhh _ Gb), (proj1 (Place _ 0 _ Gb)), (proj2 (Place _ 0 _ Gb)) in RB.
    unfold rn_rows in *; rewrite Gt, Hh, SdDirs in *.
    split; [exact (view_at_headers _ _ _ _ _ _ _ _ _ _ RW Hdr)|split; [|split; [exact (view_at_headers _ _ _ _ _ _ _ _ _ _ RB Hdr)|]]];
      intros pos Pos; unfold rnn_ext in Pos; cbn [Nat.eqb id_whh id_bhh] in Pos; rewrite G4 in Pos.
    + apply (words_mem M _ _ w pos Ww0 Ww ltac:(lia)); unfold z in Pos; rewrite !Nat2Z.inj_mul in Pos; lia.
    + apply (words_mem M _ _ bias pos Wb0 Wb ltac:(lia)); unfold z in Pos; rewrite !Nat2Z.inj_mul in Pos; lia.
  - pose proof (dk_steps _ Ok); pose proof (dk_steps_max _ Ok); unfold z in *; lia.
  - exact Bodies.
  - exact Ne.
  - split;[exact Start|]. split;[unfold rnn_caller_frame;intros;reflexivity|intros E; exfalso; pose proof (dk_steps _ Ok); lia].
  - rewrite width; exact rnn_kernel_plans_h.
  - rewrite width; exact rnn_kernel_prelude.
Qed.

End Kernel.


(** An actual P1-conforming run supplies all output rows, the final hidden
    words, and the caller frame on the same canonical global memory. *)
Theorem gru_device_result : forall device,grid_barrier_conformance device ->
  forall (dims:rnn_dims) dirs sd cell (l:grid_launch) init final vd dom base w bias gx h0w c0w,
  let cfg:=settings_memory (grid_launch_settings l) in let a:=ga vd in
  rnn_geometry_ok dims -> rd_lstm dims=false -> gru_body_checks dims=true -> (1<=dirs<=2)%nat ->
  rnn_layout_for 3 dims sd -> rn_dirs sd=dirs -> gru_linkb dims cell=true ->
  grid_launch_body l=persistent_body (rnn_spec dims) -> grid_runtime_contract l init ->
  rnn_launch_ok dims dirs (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_participants l)
    init vd dom base ->
  (forall i,word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i)) ->
  words_at cfg init (a id_whh) (rn_dirs sd*rn_rows sd*rn_hidden sd) w ->
  words_at cfg init (a id_bhh) (rn_dirs sd*rn_rows sd) bias ->
  words_at cfg init (a id_gx) (rn_steps sd*rn_batch sd*rn_dirs sd*rn_rows sd) gx ->
  words_at cfg init (a id_h0) (rn_dirs sd*rn_batch sd*rn_hidden sd) h0w ->
  device l init final -> exists canonical, global_memory_equiv canonical final /\
  memory_headers_equal init canonical /\ rnn_caller_frame dims dirs init vd sd canonical /\
  (forall t d b j,(t<rn_steps sd)%nat -> (d<rn_dirs sd)%nat -> (b<rn_batch sd)%nat -> (j<rn_hidden sd)%nat ->
    word_at canonical (a id_out) (Z.of_nat (rn_out_index sd (rn_time sd d t) b d j))
      (flat_store_bytes cfg (fst (rn_run (config_hardware cfg) sd cell w bias gx (S t)
        (rn_initial sd h0w) (rn_initial sd c0w)) d b j))) /\
  forall d b j,(d<rn_dirs sd)%nat -> (b<rn_batch sd)%nat -> (j<rn_hidden sd)%nat ->
    word_at canonical (a id_hn) (Z.of_nat (rn_state_index sd d b j))
      (flat_store_bytes cfg (fst (rn_run (config_hardware cfg) sd cell w bias gx (rn_steps sd)
        (rn_initial sd h0w) (rn_initial sd c0w)) d b j)).
Proof.
 intros device P1 dims dirs sd cell l init final vd dom base w bias gx h0w c0w cfg a Ok Gru Checks Dirs Lay SdDirs Link Body Contract L Valid W B X H Dev.
 assert (Full:forall b,0<=b<z dirs*z (rd_hidden dims/rd_units dims) -> In (Z.to_N b) (map participant_block (grid_launch_participants l))).
 { intros b Bound;apply (contract_full_grid _ _ Contract);unfold grid_launch_blocks;rewrite (proj1 (lo_grid _ _ _ _ _ _ _ _ _ L));exact Bound. }
 pose proof (rnn_kernel_obligations_h dims Ok Gru Checks dirs Dirs _ _ _ init vd dom base L Full sd Lay SdDirs cell Link
   w bias gx h0w c0w Valid (conj W (conj B (conj X H)))) as Ob.
 assert (Bodies:rnn_bodies_ok dims=true).
 { destruct (gru_link_fields _ _ Link) as (r & u & n & _ & _ & _ & _ & _ & A & _).
   unfold gru_body_checks in Checks;apply andb_true_iff in Checks as [Fa Ce];unfold rnn_bodies_ok;rewrite A,
     (body_checkb_pure _ _ _ Fa),(body_checkb_pure _ _ _ Ce);reflexivity. }
 destruct (grid_device_phases device P1 (rnn_spec dims) l init _ _ _ _ _ _ _ final
    (rnn_spec_check dims Bodies) Body Contract Ob Dev) as [canonical [[Inv [Frame Hn]] Eq]].
 destruct Inv as [Out [_ [_ [_ [_ Head]]]]];exists canonical;split;[exact Eq|split;[exact Head|split;[exact Frame|]]].
 split;[intros t d b j T D B' J;exact (Out t d b j ltac:(rewrite <-(ly_steps _ _ Lay);exact T) D B' J)|
   intros d b j D B' J;rewrite (ly_steps _ _ Lay);exact (Hn eq_refl d b j D B' J)].
Qed.
