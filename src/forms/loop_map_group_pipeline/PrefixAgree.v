(** * Source agreement of the kernel prefix environment (#1639 step 3b, item (2); STATUS "Prefix agreement agent").
    The kernel's [gp_prefix_code] runs the source's prefix, row setup and column setup ([gkf_prefix], [gkf_setup],
    [gkf_X]) on the thread's entry environment [env0], which binds every source argument as the source's argument
    environment [E0] does ([gp_src_env]; Thread.gp_thread_entry + PassCheck.gpf_ids, [gp_src_env_entry]). These
    instructions are scalar instructions and non-hardware zero-operand floating constants ([gp_srcb], implied by
    [Total.gp_totalb]); each one's result depends only on its operands. So the source evaluation of group [b]
    (PlanSrc.gp_src_local: prefix from [E0], [r := b / D], setup, [d := b mod D], [X]) and the kernel's run
    bind every source-bound identifier alike ([gp_src_run]); since P1's run and that run take the same number of
    silent steps, they reach the same environment ([phase_run_deterministic]): [gp_prefix_run_agree] (P1 +
    PlanSrc.gp_src_agree) and [gp_phase0_run_agree] (P2 + gp_src_agree). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace KernelArguments Memref.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold WordMemory.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun RunSpec PrefixRun Fresh PlanSrc.
Import ListNotations.
Open Scope Z_scope.

(** ** Agreement of environments. *)
Definition gp_agree (Es Ek:runtime_environment) : Prop := forall id, Es id <> None -> Ek id = Es id.
Definition gp_src_env (E0 env0:runtime_environment) : Prop := forall id, E0 id <> None -> env0 id = E0 id.

Lemma gp_src_env_entry : forall params plan values arguments env0,
  attach_arguments params values = Returned arguments ->
  (forall id, ~ In id (map ge_wview (gpp_entriesB plan)) -> env0 id = argument_environment arguments id) ->
  NoDup (gp_all_ids params plan) -> gp_src_env (argument_environment arguments) env0.
Proof.
  intros params plan values arguments env0 Attach Frame Ids id Bound.
  assert (Ip : In id (map fst params)).
  { destruct (in_dec Nat.eq_dec id (map fst params)) as [I|I]; [exact I|].
    exfalso; exact (Bound (gp_args_none params values arguments id Attach I)). }
  apply Frame; intro Iw; unfold gp_all_ids in Ids.
  exact (gp_nodup_disj _ _ id Ids Ip (in_or_app _ _ _ (or_introl Iw))).
Qed.

Lemma gp_events_none : forall steps : list (option byte_access_event),
  run_events steps = [] -> steps = repeat None (length steps).
Proof.
  induction steps as [|[e|] steps IH]; intros H; [reflexivity|cbn in H; discriminate|].
  cbn [length repeat]; f_equal; apply IH; exact H.
Qed.

Lemma gp_bind_fresh_inv : forall env id value env', bind_fresh env id value = Returned env' ->
  env id = None /\ env' = gp_extend env id value.
Proof.
  intros env id value env' H; destruct (env id) eqn:E.
  - unfold bind_fresh in H; rewrite E in H; discriminate.
  - rewrite (gp_bind_fresh env id value E) in H; injection H as <-; split; reflexivity.
Qed.

Lemma gp_make_index : forall v, 0 <= v < 2^64 -> make_bits Index64 Index v = Bits Index v.
Proof.
  intros v R; unfold make_bits, normalize_bits; rewrite Z.mod_small; [reflexivity|].
  change (scalar_modulus Index64 Index) with (2^64); lia.
Qed.

(** ** The source's total instructions. *)
Definition gp_srcb (i:structured_instruction) : bool :=
  match i with
  | ScalarInstruction _ _ _ => true
  | FloatingInstruction _ op [] => negb (gp_hardware op)
  | _ => false
  end.

Lemma gp_totalb_srcb : forall iw code s s', gp_totalb iw s code = Some s' -> forallb gp_srcb code = true.
Proof.
  intros iw code; induction code as [|i code IH]; intros s s' H; [reflexivity|].
  cbn [gp_totalb] in H.
  destruct (gp_result i) as [|x [|? ?]] eqn:R; try discriminate.
  destruct (gp_total_step iw s i) as [k|] eqn:Ts; [|discriminate].
  destruct (gp_slookup s x); [discriminate|].
  cbn [forallb]; rewrite (IH _ _ H), andb_true_r.
  destruct i as [y op operands| | | | | | | | | |y op operands|]; cbn [gp_total_step] in Ts; try discriminate;
    [reflexivity|].
  destruct operands as [|o os]; cbn in Ts; [|discriminate].
  cbn [gp_srcb]; destruct (gp_hardware op); [discriminate|reflexivity].
Qed.

Lemma gp_lookup_scalars_agree : forall Es Ek ids args, gp_agree Es Ek ->
  lookup_scalars Es ids = Returned args -> lookup_scalars Ek ids = Returned args.
Proof.
  intros Es Ek ids; induction ids as [|id ids IH]; intros args A L; [exact L|].
  cbn [lookup_scalars] in L |- *.
  destruct (Es id) as [b|] eqn:E; [|discriminate].
  rewrite (A id ltac:(rewrite E; discriminate)), E.
  destruct b; try discriminate.
  destruct (lookup_scalars Es ids) as [vs| | | |] eqn:L'; cbn [bind_execution] in L |- *; try discriminate.
  rewrite (IH vs A eq_refl); exact L.
Qed.

Section Agree.
Variables (kcfg:byte_memory_config) (kctx:thread_execution_context).
Hypothesis kchecked : check_execution_context Index64 kctx = Returned tt.
Variables (scfg:byte_memory_config) (sctx:thread_execution_context).

(** One source instruction: the kernel takes one silent step binding the same value. *)
Lemma gp_src_step : forall i fuel run Es m Es1 m1 Ek mk expected types,
  gp_srcb i = true ->
  eval_instruction_in_context Index64 scfg sctx fuel run i Es m = Returned (Es1, m1) ->
  gp_agree Es Ek -> (forall id, In id (gp_result i) -> Ek id = None) ->
  exists id b, gp_result i = [id] /\ Es id = None /\ Es1 = gp_extend Es id b /\
    (forall rest, segment_run Index64 kcfg kctx expected types (RegionDo i rest) Ek mk [None] rest (gp_extend Ek id b) mk).
Proof.
  intros i fuel run Es m Es1 m1 Ek mk expected types Si Ev A Fr.
  unfold eval_instruction_in_context in Ev.
  destruct (check_execution_context Index64 sctx) as [[]| | | |]; cbn [bind_execution] in Ev; try discriminate.
  destruct i as [x op operands| | | | | | | | | |x op operands|]; cbn [gp_srcb] in Si; try discriminate.
  - destruct (lookup_scalars Es operands) as [args| | | |] eqn:L; cbn [bind_execution] in Ev; try discriminate.
    destruct (eval_scalar Index64 op args) as [v| | | |] eqn:Ev'; cbn [bind_execution] in Ev; try discriminate.
    destruct (bind_fresh Es x (ScalarBinding v)) as [Ex1| | | |] eqn:B; cbn [bind_execution] in Ev; try discriminate.
    injection Ev as <- <-.
    destruct (gp_bind_fresh_inv _ _ _ _ B) as [Ex ->].
    assert (Fx : Ek x = None) by (apply Fr; left; reflexivity).
    exists x, (ScalarBinding v); split; [reflexivity|split; [exact Ex|split; [reflexivity|]]].
    intros rest; apply segment_primitive; [reflexivity|exact kchecked| |intros; reflexivity].
    unfold eval_instruction_in_context; rewrite kchecked; cbn [bind_execution].
    rewrite (gp_lookup_scalars_agree Es Ek operands args A L); cbn [bind_execution]; rewrite Ev'; cbn [bind_execution].
    rewrite (gp_bind_fresh Ek x _ Fx); reflexivity.
  - destruct operands as [|o os]; cbn [gp_srcb] in Si; [|discriminate].
    cbn [lookup_bindings bind_execution] in Ev.
    destruct (eval_floating_in (config_hardware scfg) Index64 op []) as [b| | | |] eqn:Ef; cbn [bind_execution] in Ev;
      try discriminate.
    assert (Ef' : eval_floating_in (config_hardware kcfg) Index64 op [] = Returned b).
    { unfold eval_floating_in in Ef |- *; destruct op; cbn [gp_hardware negb] in Si; try discriminate; exact Ef. }
    destruct (bind_fresh Es x b) as [Ex1| | | |] eqn:B; cbn [bind_execution] in Ev; try discriminate.
    injection Ev as <- <-.
    destruct (gp_bind_fresh_inv _ _ _ _ B) as [Ex ->].
    assert (Fx : Ek x = None) by (apply Fr; left; reflexivity).
    exists x, b; split; [reflexivity|split; [exact Ex|split; [reflexivity|]]].
    intros rest; apply segment_primitive; [reflexivity|exact kchecked| |intros; reflexivity].
    unfold eval_instruction_in_context; rewrite kchecked; cbn [bind_execution lookup_bindings].
    rewrite Ef'; cbn [bind_execution]; rewrite (gp_bind_fresh Ek x _ Fx); reflexivity.
Qed.

(** A source code prefix: the kernel runs it silently and keeps agreement. *)
Lemma gp_src_code : forall code fuel rem Es m Es' m' Ek mk expected types,
  forallb gp_srcb code = true ->
  eval_instruction_prefix fuel Index64 scfg sctx code Es m = Returned (rem, (Es', m')) ->
  gp_agree Es Ek -> NoDup (gp_results code) -> (forall id, In id (gp_results code) -> Ek id = None) ->
  exists steps Ek', code_run Index64 kcfg kctx expected types code Ek mk steps Ek' mk /\
    run_events steps = [] /\ length steps = length code /\ gp_agree Es' Ek' /\
    (forall id, ~ In id (gp_results code) -> Ek' id = Ek id) /\
    (forall id, ~ In id (gp_results code) -> Es' id = Es id).
Proof.
  induction code as [|i code IH]; intros fuel rem Es m Es' m' Ek mk expected types S Ev A ND Fr.
  - cbn [eval_instruction_prefix] in Ev; injection Ev as _ <- _.
    exists [], Ek; split; [apply code_run_nil|].
    split; [reflexivity|split; [reflexivity|split; [exact A|split; intros; reflexivity]]].
  - cbn [forallb] in S; apply andb_true_iff in S as [Si Sc].
    cbn [eval_instruction_prefix] in Ev.
    destruct (check_execution_context Index64 sctx) as [[]| | | |]; cbn [bind_execution] in Ev; try discriminate.
    destruct fuel as [|fuel]; [discriminate|].
    destruct (eval_instruction_in_context Index64 scfg sctx fuel (eval_region_in_context fuel Index64 scfg sctx) i Es m)
      as [[Es1 m1]| | | |] eqn:Ei; cbn [bind_execution] in Ev; try discriminate.
    assert (Rs0 : forall id, In id (gp_result i) -> In id (gp_results (i :: code)))
      by (intros id I; unfold gp_results; cbn [flat_map]; apply in_or_app; left; exact I).
    destruct (gp_src_step i _ _ Es m Es1 m1 Ek mk expected types Si Ei A (fun id I => Fr id (Rs0 id I)))
      as [x [b [R [Ex [-> Seg]]]]].
    assert (Rs : gp_results (i :: code) = x :: gp_results code)
      by (unfold gp_results; cbn [flat_map]; rewrite R; reflexivity).
    rewrite Rs in ND, Fr; apply NoDup_cons_iff in ND as [Nx ND].
    assert (A1 : gp_agree (gp_extend Es x b) (gp_extend Ek x b)).
    { intros id Hid; unfold gp_extend in *; destruct (Nat.eqb id x); [reflexivity|exact (A id Hid)]. }
    assert (Fr1 : forall id, In id (gp_results code) -> gp_extend Ek x b id = None).
    { intros id I; unfold gp_extend; destruct (Nat.eqb id x) eqn:E;
        [apply Nat.eqb_eq in E; subst; contradiction|apply Fr; right; exact I]. }
    destruct (IH _ _ _ _ _ _ _ mk expected types Sc Ev A1 ND Fr1) as [steps [Ek' [Run [Evs [Len [A' [Fk Fs]]]]]]].
    exists (None :: steps), Ek'.
    split; [change (None :: steps) with ([None] ++ steps);
      apply code_run_cons with (middle := gp_extend Ek x b) (middle_memory := mk); [exact Seg|exact Run]|].
    split; [change (run_events (None :: steps)) with (run_events steps); exact Evs|].
    split; [cbn [length]; rewrite Len; reflexivity|].
    split; [exact A'|split].
    + intros id Nid; rewrite Rs in Nid; rewrite Fk by (intro I; apply Nid; right; exact I).
      unfold gp_extend; destruct (Nat.eqb id x) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply Nid; left; reflexivity|reflexivity].
    + intros id Nid; rewrite Rs in Nid; rewrite Fs by (intro I; apply Nid; right; exact I).
      unfold gp_extend; destruct (Nat.eqb id x) eqn:E; [apply Nat.eqb_eq in E; subst; exfalso; apply Nid; left; reflexivity|reflexivity].
Qed.
End Agree.

Local Ltac inapp := repeat match goal with H : In _ (_ ++ _) |- _ => apply in_app_or in H; destruct H as [H|H] end;
  repeat rewrite in_app_iff; tauto.
Local Ltac in_any := repeat (first [left; reflexivity | right]).

(** ** P1 and P2 with source agreement. Section variables: PrefixRun's Section Run, plus the source's
    memory configuration, context and argument environment. *)
Section Run.
Variables (plan:group_pipeline_plan) (T:Z).
Variables (cfg:byte_memory_config) (limits:launch_limits) (launch:launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Variables (params:list (nat * runtime_type)) (block lane rows Rm:Z).
Hypothesis lane_value : gpu_identity_value launch GpuThreadId AxisX = lane.
Hypothesis block_value : gpu_identity_value launch GpuBlockId AxisX = block.
Hypothesis lane_range : 0 <= lane < T.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis block_range : 0 <= block < Rm * D.
Hypothesis grid_range : Rm * D < 2^62.
Hypothesis rows_range : 0 <= rows < 2^64.
Hypothesis total : gp_totalsb Index64 params plan = true.
Hypothesis entries_range : Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
  ge_cr e * Rm + ge_cd e * D + ge_sz e <= 2^63) (gpp_entriesB plan).
Variable env0 : runtime_environment.
Hypothesis holds0 : gp_holds Index64 env0 (map gp_param_static params).
Hypothesis rows_bound : env0 (gkf_upper F) = Some (ScalarBinding (Bits Index rows)).
Hypothesis fresh0 : forall id, In id (gp_prefix_ids plan Index64) -> env0 id = None.
Hypothesis distinct : NoDup (gp_prefix_ids plan Index64).
Variables (scfg:byte_memory_config) (sctx:thread_execution_context) (E0:runtime_environment).
Hypothesis src_env : gp_src_env E0 env0.

Local Notation sb v := (ScalarBinding (Bits Index v)).

(** The kernel's prefix code agrees with any source evaluation of the block's group. *)
Lemma gp_src_run : forall m local, gp_src_local Index64 scfg sctx plan E0 block local ->
  exists steps envQ, code_run Index64 cfg context ReturnExit [] (gp_prefix_code plan T Index64) env0 m steps envQ m /\
    run_events steps = [] /\ length steps = length (gp_prefix_code plan T Index64) /\ gp_agree local envQ.
Proof.
  intros m local [fP [rP [E [m1 [Er0 [fs [rs [ER [m2 [Ec [fc [rx [m3 [EvP [BR [EvU [BD EvX]]]]]]]]]]]]]]]]].
  pose proof (r_range plan block Rm D_pos block_range) as Rr; pose proof (dd_range plan block D_pos) as Rd.
  pose proof (Rm_pos plan block Rm D_pos block_range) as Rm0; pose proof (Rm_small plan Rm D_pos grid_range) as RmS.
  assert (DS : D < 2^62) by (clear - Rm0 D_pos grid_range; nia).
  (* the static checks: every source instruction is total *)
  pose proof total as Tot0; unfold gp_totalsb in Tot0; apply andb_true_iff in Tot0 as [_ Tot].
  destruct (gp_prefix_senv Index64 params plan) as [s1|] eqn:S1; [|discriminate].
  apply andb_true_iff in Tot as [_ Tot].
  destruct (gp_slookup s1 (gkf_row F)); [discriminate|].
  destruct (gp_slookup s1 (gkf_d F)); [discriminate|].
  destruct (gp_totalb Index64 (gp_inner_senv plan s1) (gp_setup_code plan)) as [s2|] eqn:S2; [|discriminate].
  unfold gp_prefix_senv in S1.
  pose proof (gp_totalb_srcb _ _ _ _ S1) as SrcP.
  pose proof (gp_totalb_srcb _ _ _ _ S2) as SrcSX; unfold gp_setup_code in SrcSX; rewrite forallb_app in SrcSX.
  apply andb_true_iff in SrcSX as [SrcU SrcX].
  (* the identifier segments *)
  set (items := gk_number 0 (gpp_entriesB plan)).
  assert (Ids : gp_prefix_ids plan Index64 = gp_results (gkf_prefix F) ++ gp_k1_ids plan ++
    (gp_results (gkf_setup F) ++ gp_results (gkf_X F)) ++ gp_results (gp_bases plan Index64) ++ [gk_cSZ N; gk_zhi N])
    by (unfold gp_prefix_ids, gp_setup_code, gp_results; rewrite flat_map_app; reflexivity).
  set (P := gp_results (gkf_prefix F)) in Ids.
  set (K1 := gp_k1_ids plan) in Ids.
  set (U := gp_results (gkf_setup F)) in Ids.
  set (X := gp_results (gkf_X F)) in Ids.
  set (B := gp_results (gp_bases plan Index64)) in Ids.
  set (K2 := [gk_cSZ N; gk_zhi N]) in Ids.
  assert (Bids : B = map fst (flat_map (gp_base_binds plan block) items)) by exact (gp_bases_ids plan block items).
  pose proof distinct as D1; rewrite Ids in D1.
  pose proof (NoDup_app_remove_l _ _ D1) as D2; pose proof (NoDup_app_remove_l _ _ D2) as D3.
  rewrite <- app_assoc in D3.
  pose proof (NoDup_app_remove_l _ _ D3) as D4; pose proof (NoDup_app_remove_l _ _ D4) as D5.
  pose proof (NoDup_app_remove_l _ _ D5) as D6.
  assert (Fr0 : forall x, In x (P ++ K1 ++ (U ++ X) ++ B ++ K2) -> env0 x = None)
    by (intros x I; apply fresh0; rewrite Ids; exact I).
  assert (E0n : forall x, In x (P ++ K1 ++ (U ++ X) ++ B ++ K2) -> E0 x = None).
  { intros x I; destruct (E0 x) eqn:Ex; [|reflexivity].
    rewrite <- (src_env x ltac:(rewrite Ex; discriminate)), Fr0 in Ex by exact I; discriminate. }
  assert (notP : forall x, In x (K1 ++ (U ++ X) ++ B ++ K2) -> ~ In x P) by (intros x I; exact (gp_nodup_apart _ _ x D1 I)).
  assert (notK1 : forall x, In x ((U ++ X) ++ B ++ K2) -> ~ In x K1) by (intros x I; exact (gp_nodup_apart _ _ x D2 I)).
  assert (notU : forall x, In x (X ++ B ++ K2) -> ~ In x U) by (intros x I; exact (gp_nodup_apart _ _ x D3 I)).
  assert (notX : forall x, In x (B ++ K2) -> ~ In x X) by (intros x I; exact (gp_nodup_apart _ _ x D4 I)).
  assert (notB : forall x, In x K2 -> ~ In x B) by (intros x I; exact (gp_nodup_apart _ _ x D5 I)).
  assert (RowK1 : In (gkf_row F) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (DK1 : In (gkf_d F) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (AK1 : In (gk_active N) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (ZK1 : In (gk_zero N) K1) by (unfold K1, gp_k1_ids; in_any).
  (* P: the source prefix *)
  destruct (gp_src_code cfg context checked scfg sctx (gkf_prefix F) fP rP E0 m1 E m1 env0 m ReturnExit [] SrcP EvP src_env
    (NoDup_app_remove_r _ _ D1) (fun x I => Fr0 x ltac:(inapp)))
    as [st1 [e1 [Run1 [Ev1 [Len1 [A1 [Fk1 Fs1]]]]]]].
  fold P in Fk1, Fs1.
  (* K1 *)
  assert (NDK1 : NoDup K1) by exact (NoDup_app_remove_r _ _ D2).
  assert (FK1 : forall x, In x K1 -> e1 x = None)
    by (intros x I; rewrite Fk1 by (apply notP; inapp); apply Fr0; inapp).
  assert (UpP : ~ In (gkf_upper F) (P ++ K1 ++ (U ++ X) ++ B ++ K2))
    by (intro I; rewrite (Fr0 _ I) in rows_bound; discriminate).
  assert (Up1 : e1 (gkf_upper F) = Some (sb rows)) by (rewrite Fk1 by (intro I; apply UpP; inapp); exact rows_bound).
  pose proof (gp_k1_run plan T cfg limits launch checked width block lane rows Rm lane_value block_value lane_range T_range
    D_pos block_range grid_range rows_range e1 m NDK1 FK1 Up1) as RunK1.
  set (e9 := gp_binds e1 (gp_k1_binds plan T block lane rows)) in RunK1.
  assert (V9 : forall x v, In (x, v) (gp_k1_binds plan T block lane rows) -> e9 x = Some v)
    by (intros x v I; apply (gp_binds_in (gp_k1_binds plan T block lane rows) e1 x v); [exact NDK1|exact I]).
  assert (E9 : forall x, ~ In x K1 -> e9 x = e1 x) by (intros x I; apply (gp_binds_out (gp_k1_binds plan T block lane rows) e1 x); exact I).
  (* the row binding *)
  destruct (gp_bind_fresh_inv _ _ _ _ BR) as [_ ->].
  change (gp_row_of plan block) with (block / D) in EvU; rewrite (gp_make_index (block / D)) in EvU by lia.
  assert (A9 : gp_agree (gp_extend E (gkf_row F) (sb (block / D))) e9).
  { intros id Hid; unfold gp_extend in Hid |- *; destruct (Nat.eqb id (gkf_row F)) eqn:Er.
    - apply Nat.eqb_eq in Er; subst id; apply V9; unfold gp_k1_binds; in_any.
    - assert (Nk : ~ In id K1).
      { intro I; apply Hid; rewrite Fs1 by (apply notP; inapp); apply E0n; inapp. }
      rewrite E9 by exact Nk; exact (A1 id Hid). }
  (* U: the source setup *)
  assert (FU : forall x, In x U -> e9 x = None).
  { intros x I; rewrite E9 by (apply notK1; inapp); rewrite Fk1 by (apply notP; inapp); apply Fr0; inapp. }
  destruct (gp_src_code cfg context checked scfg sctx (gkf_setup F) fs rs _ m2 ER m2 e9 m ReturnExit [] SrcU EvU A9
    (NoDup_app_remove_r _ _ D3) FU) as [stU [eU [RunU [EvsU [LenU [AU [FkU FsU]]]]]]].
  fold U in FkU, FsU.
  (* the column binding *)
  destruct (gp_bind_fresh_inv _ _ _ _ BD) as [_ ->].
  change (gp_col_of plan block) with (block mod D) in EvX; rewrite (gp_make_index (block mod D)) in EvX by lia.
  assert (AC : gp_agree (gp_extend ER (gkf_d F) (sb (block mod D))) eU).
  { intros id Hid; unfold gp_extend in Hid |- *; destruct (Nat.eqb id (gkf_d F)) eqn:Ed.
    - apply Nat.eqb_eq in Ed; subst id.
      rewrite FkU by (intro I; exact (notK1 (gkf_d F) ltac:(inapp) DK1)); apply V9; unfold gp_k1_binds; in_any.
    - exact (AU id Hid). }
  (* X: the column setup *)
  assert (FX : forall x, In x X -> eU x = None).
  { intros x I; rewrite FkU by (apply notU; inapp); rewrite E9 by (apply notK1; inapp);
    rewrite Fk1 by (apply notP; inapp); apply Fr0; inapp. }
  destruct (gp_src_code cfg context checked scfg sctx (gkf_X F) fc rx _ m3 local m3 eU m ReturnExit [] SrcX EvX AC
    (NoDup_app_remove_r _ _ D4) FX) as [stX [eX [RunX [EvsX [LenX [AX [FkX FsX]]]]]]].
  fold X in FkX, FsX.
  (* B: the slice bases *)
  assert (EX9 : forall x, In x K1 -> eX x = e9 x).
  { intros x I; rewrite FkX by (intro J; exact (notK1 x ltac:(inapp) I)).
    rewrite FkU by (intro J; exact (notK1 x ltac:(inapp) I)); reflexivity. }
  assert (NDB : NoDup (map fst (flat_map (gp_base_binds plan block) items)))
    by (rewrite <- Bids; exact (NoDup_app_remove_r _ _ D5)).
  assert (FB : forall x, In x (map fst (flat_map (gp_base_binds plan block) items)) -> eX x = None).
  { intros x I; rewrite <- Bids in I.
    rewrite FkX by (apply notX; inapp); rewrite FkU by (apply notU; inapp); rewrite E9 by (apply notK1; inapp).
    rewrite Fk1 by (apply notP; inapp); apply Fr0; inapp. }
  assert (Erow : eX (gkf_row F) = Some (sb (block / D))) by (rewrite EX9 by exact RowK1; apply V9; unfold gp_k1_binds; in_any).
  assert (Ecol : eX (gkf_d F) = Some (sb (block mod D))) by (rewrite EX9 by exact DK1; apply V9; unfold gp_k1_binds; in_any).
  assert (Ins : forall p, In p items -> In (snd p) (gpp_entriesB plan)) by (intros [i e] I; exact (gk_number_in _ _ i e I)).
  assert (NR : ~ In (gkf_row F) (map fst (flat_map (gp_base_binds plan block) items)))
    by (rewrite <- Bids; intro J; exact (notK1 (gkf_row F) ltac:(inapp) RowK1)).
  assert (NC : ~ In (gkf_d F) (map fst (flat_map (gp_base_binds plan block) items)))
    by (rewrite <- Bids; intro J; exact (notK1 (gkf_d F) ltac:(inapp) DK1)).
  pose proof (gp_bases_run plan T cfg limits launch checked block lane rows Rm lane_range T_range D_pos block_range grid_range
    rows_range entries_range items eX m Ins NDB FB Erow Ecol NR NC) as RunB.
  set (eB := gp_binds eX (flat_map (gp_base_binds plan block) items)) in RunB.
  assert (EB : forall x, ~ In x B -> eB x = eX x)
    by (intros x I; rewrite Bids in I; exact (gp_binds_out _ eX x I)).
  (* K2: the copy bound *)
  assert (FK2 : forall x, In x K2 -> eB x = None).
  { intros x I; rewrite EB by (apply notB; exact I); rewrite FkX by (apply notX; inapp); rewrite FkU by (apply notU; inapp).
    rewrite E9 by (apply notK1; inapp); rewrite Fk1 by (apply notP; inapp); apply Fr0; inapp. }
  assert (EBK1 : forall x, In x K1 -> eB x = e9 x).
  { intros x I; rewrite EB by (intro J; exact (notK1 x ltac:(inapp) I)); exact (EX9 x I). }
  assert (Ea : eB (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (ScalarSteps.flag_value (block / D <? rows)))))
    by (rewrite EBK1 by exact AK1; apply V9; unfold gp_k1_binds; in_any).
  assert (Ez : eB (gk_zero N) = Some (sb 0)) by (rewrite EBK1 by exact ZK1; apply V9; unfold gp_k1_binds; in_any).
  pose proof (gp_k2_run plan T cfg limits launch checked block lane rows Rm lane_range T_range D_pos block_range rows_range
    entries_range eB m D6 (FK2 (gk_cSZ N) ltac:(unfold K2; in_any)) (FK2 (gk_zhi N) ltac:(unfold K2; in_any)) Ea Ez
    (fun J => notK1 (gk_active N) ltac:(apply in_or_app; right; apply in_or_app; right; exact J) AK1)
    (fun J => notK1 (gk_zero N) ltac:(apply in_or_app; right; apply in_or_app; right; exact J) ZK1)) as RunK2.
  set (envQ := gp_binds eB (gp_k2_binds plan block rows)) in RunK2.
  assert (EQ : forall x, ~ In x K2 -> envQ x = eB x)
    by (intros x I; apply (gp_binds_out (gp_k2_binds plan block rows) eB x); exact I).
  (* assembly *)
  exists (st1 ++ repeat None 8 ++ (stU ++ stX) ++ repeat None (length (flat_map (gp_base_binds plan block) items)) ++
    repeat None 2), envQ.
  split; [|split; [|split]].
  - unfold gp_prefix_code, gp_setup_code.
    apply code_run_app with (middle := e1) (middle_memory := m); [exact Run1|].
    apply code_run_app with (middle := e9) (middle_memory := m); [exact RunK1|].
    apply code_run_app with (middle := eX) (middle_memory := m).
    { apply code_run_app with (middle := eU) (middle_memory := m); [exact RunU|exact RunX]. }
    apply code_run_app with (middle := eB) (middle_memory := m); [exact RunB|exact RunK2].
  - rewrite !run_events_app, Ev1, EvsU, EvsX, !gp_run_events_none; reflexivity.
  - unfold gp_prefix_code, gp_setup_code; rewrite !length_app, !repeat_length, Len1, LenU, LenX.
    unfold gp_bases; rewrite (gp_bases_length plan block); reflexivity.
  - intros id Hid.
    assert (NB : ~ In id (B ++ K2)).
    { intro I; apply Hid.
      rewrite FsX by (apply notX; exact I).
      unfold gp_extend; destruct (Nat.eqb id (gkf_d F)) eqn:Ed'.
      { apply Nat.eqb_eq in Ed'; subst id; exfalso; exact (notK1 (gkf_d F) ltac:(inapp) DK1). }
      rewrite FsU by (apply notU; inapp).
      unfold gp_extend; destruct (Nat.eqb id (gkf_row F)) eqn:Er'.
      { apply Nat.eqb_eq in Er'; subst id; exfalso; exact (notK1 (gkf_row F) ltac:(inapp) RowK1). }
      rewrite Fs1 by (apply notP; inapp); apply E0n; inapp. }
    rewrite EQ by (intro I; apply NB; inapp).
    rewrite EB by (intro I; apply NB; inapp).
    exact (AX id Hid).
Qed.

(** P1 with source agreement. *)
Theorem gp_prefix_run_agree : forall m, exists steps envP,
  code_run Index64 cfg context ReturnExit [] (gp_prefix_code plan T Index64) env0 m steps envP m /\
  run_events steps = [] /\ gp_prefix_env plan T params block lane rows env0 envP /\
  length steps = length (gp_prefix_code plan T Index64) /\
  gp_src_agree Index64 scfg sctx plan E0 block envP.
Proof.
  intros m.
  destruct (gp_prefix_run_len plan T cfg limits launch checked width params block lane rows Rm lane_value block_value
    lane_range T_range D_pos block_range grid_range rows_range total entries_range env0 holds0 rows_bound fresh0 distinct m)
    as [steps [envP [Run [Ev [Env Len]]]]].
  exists steps, envP; split; [exact Run|split; [exact Ev|split; [exact Env|split; [exact Len|]]]].
  intros local Src id _ Hid.
  destruct (gp_src_run m local Src) as [steps' [envQ [Run' [Ev' [Len' A]]]]].
  assert (St : steps' = steps) by (rewrite (gp_events_none steps' Ev'), (gp_events_none steps Ev), Len, Len'; reflexivity).
  subst steps'.
  pose proof (Run (RegionEnd ReturnExit []) FinishThread) as R1.
  pose proof (Run' (RegionEnd ReturnExit []) FinishThread) as R2.
  destruct (phase_run_deterministic _ _ _ _ _ _ _ _ _ _ R1 R2) as [Eq _].
  injection Eq as Eq; rewrite Eq; exact (A id Hid).
Qed.

(** *** P2 with source agreement. *)
Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head : gpp_entriesB plan = ez :: erest.
Variables (dz dW:memref_descriptor) (Ez:Z) (zdom wdom:memory_domain) (zbase wbase:Z) (zw:Z -> list Z).
Hypothesis z_bind : env0 (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz).
Hypothesis w_bind : env0 (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW).
Hypothesis copy_fresh : forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 x = None /\ ~ In x (gp_prefix_ids plan Index64).
Hypothesis copy_distinct : gk_e N <> gk_g N /\ gk_e N <> gk_v N /\ gk_g N <> gk_v N /\
  gpp_z plan <> gk_g N /\ gpp_z plan <> gk_v N /\ gpp_z plan <> gk_e N /\
  ge_wview ez <> gk_g N /\ ge_wview ez <> gk_v N /\ ge_wview ez <> gk_e N /\
  ge_base ez <> gk_e N /\ ge_base ez <> gk_g N /\ ge_base ez <> gk_v N.
Hypothesis z_extent : gp_base_of plan block ez + ge_sz ez <= Ez.
Hypothesis copy_small : Ez + T < 2^62 /\ ge_sz ez + T < 2^62.
Hypothesis copy_apart : view_allocation dz <> view_allocation dW.

Local Notation bz := (gp_base_of plan block ez).
Local Notation hz := (gp_zhi_of plan block rows).

Theorem gp_phase0_run_agree : forall m,
  view_at Index64 cfg (execution_access_context context) ReadAccess m dz Ez zdom zbase ->
  view_at Index64 cfg (execution_access_context context) WriteAccess m dW (ge_sz ez) wdom wbase ->
  (forall i, bz <= i < bz + hz -> word_at m (view_allocation dz) i (zw i)) ->
  exists steps envP,
    phase_run Index64 cfg context (initial_thread_control (gp_expected plan T Index64) env0) m steps
      (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread)
      (copy_memory cfg hz T bz dW zw (Z.to_nat (ge_sz ez)) m lane) /\
    run_events steps = copy_events cfg context hz T bz dz dW zdom wdom zbase wbase zw (Z.to_nat (ge_sz ez)) lane /\
    gp_prefix_env plan T params block lane rows env0 envP /\ (length steps <= gp_phase0_len plan T)%nat /\
    gp_src_agree Index64 scfg sctx plan E0 block envP.
Proof.
  intros m Vz Vw Wz.
  assert (Ez0 : gp_ez plan = ez) by (unfold gp_ez; rewrite ez_head; reflexivity).
  assert (Iez : In ez (gpp_entriesB plan)) by (rewrite ez_head; left; reflexivity).
  pose proof (proj1 (Forall_forall _ _) entries_range ez Iez) as [Cr [Cd [Sz Bd]]].
  pose proof (r_range plan block Rm D_pos block_range) as Rr; pose proof (dd_range plan block D_pos) as Rd.
  destruct (gp_prefix_run_agree m) as [steps1 [envP [Run [Ev [Env [Len1 Agr]]]]]].
  pose proof Env as Env'.
  destruct Env' as [_ [_ [Etid [_ [ECT [_ [_ [_ [_ [_ [Ezhi [Ebase Frame]]]]]]]]]]]].
  assert (Nz : ~ In (gpp_z plan) (gp_prefix_ids plan Index64)) by (intro I; rewrite (fresh0 _ I) in z_bind; discriminate).
  assert (Nw : ~ In (ge_wview ez) (gp_prefix_ids plan Index64)) by (intro I; rewrite (fresh0 _ I) in w_bind; discriminate).
  assert (Hb : 0 <= bz) by (unfold gp_base_of, gp_row_of, gp_col_of; clear - Cr Cd Rr Rd; nia).
  assert (Hh : 0 <= hz <= ge_sz ez) by (unfold gp_zhi_of; rewrite Ez0; destruct gp_active_of; lia).
  destruct (copy_fresh (gk_e N) ltac:(in_any)) as [Fe Ne].
  destruct (copy_fresh (gk_g N) ltac:(in_any)) as [Fg Ng].
  destruct (copy_fresh (gk_v N) ltac:(in_any)) as [Fv Nv].
  destruct (copy_segment cfg context checked (gk_tid N) (gk_zhi N) (gk_cT N) (gk_e N) (gk_g N) (gk_v N) (ge_base ez)
    (gpp_z plan) (ge_wview ez) envP lane hz T bz dz dW Ez (ge_sz ez) zdom wdom zbase wbase zw
    Etid Ezhi ECT (Ebase ez Iez) ltac:(rewrite Frame by exact Nz; exact z_bind) ltac:(rewrite Frame by exact Nw; exact w_bind)
    ltac:(rewrite Frame by exact Ne; exact Fe) ltac:(rewrite Frame by exact Ng; exact Fg) ltac:(rewrite Frame by exact Nv; exact Fv)
    copy_distinct ltac:(lia) ltac:(lia) Hh Hb z_extent copy_small copy_apart
    (Z.to_nat (ge_sz ez)) m ReturnExit [] (gp_after_region plan) ltac:(lia) (conj Vz (conj Vw Wz)))
    as [steps2 [Seg [Ev2 [_ Len2]]]].
  exists (steps1 ++ steps2), envP; split; [|split; [rewrite run_events_app, Ev, Ev2; reflexivity|split; [exact Env|split]]].
  2: { unfold gp_phase0_len; rewrite Ez0, length_app, Len1; lia. }
  2: exact Agr.
  unfold initial_thread_control; rewrite gp_expected_split; unfold gp_rest_region; rewrite fold_right_app.
  cbn [fold_right].
  specialize (Run (RegionDo (sk_copy plan) (gp_after_region plan))).
  rewrite (sk_copy_loop plan ez erest ez_head) in Run |- *.
  exact (segment_trans Index64 cfg context _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seg FinishThread).
Qed.
End Run.
