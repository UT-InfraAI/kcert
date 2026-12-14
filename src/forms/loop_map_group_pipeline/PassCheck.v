(** * The pass-level side check of [loop.map_group_pipeline] (#1639, STATUS "Interface for the pass agent").
    [gp_pass_checkb schema params plan Rm threads grid] is the conjunction of every decidable fact the kernel
    proof (Stage.v) needs beyond [group_pipeline_check]; the pass calls it as one opaque boolean.
    [gp_row_limit schema] is the row bound [Rm]: the contract's only scalar requirement must have a
    nonnegative lower bound, and its upper bound is [Rm]. [gp_row_slotb] ties that requirement to the row
    loop: the source's row upper bound [gkf_upper] is the stage parameter at the requirement's position.
    [gp_staged_inputb]: the staged input [z] is declared as a flat global FP32 buffer of static extent [E]
    ([rank_one_constraints Store32 E]), readable, fully initialized ([full_initialization_clause]) and
    4-byte aligned by its contract entry, with [4*E] below the index half range, so every word of the
    staging copy loads (ViewAccess.flat_traced_load). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments ContractAlignment.
From Kcert.Analyses.admission Require Import ArgumentAdmission.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect GroupContext.
From Kcert.Analyses.phases Require Import PhaseViews.
From Kcert.Analyses.mapping Require Import RectangularAccessPlan.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Contract Layout Inject Create Extent Total Candidate.
Import ListNotations.
Open Scope Z_scope.

(** ** The row bound. *)
Definition gp_row_requirement (schema:input_contract_schema) : option scalar_requirement :=
  match contract_scalars schema with
  | [req] => if 0 <=? scalar_lower req then Some req else None
  | _ => None end.

Definition gp_row_limit (schema:input_contract_schema) : option Z :=
  option_map scalar_upper (gp_row_requirement schema).

Definition gp_row_slotb (schema:input_contract_schema) params (plan:group_pipeline_plan) : bool :=
  match gp_row_requirement schema, gp_position params (gkf_upper (gpp_F plan)) with
  | Some req, Some p =>
      Nat.eqb p (scalar_argument req) &&
      match nth_error params p with
      | Some (_, ty) => runtime_type_eqb ty (ScalarType Index)
      | None => false end
  | _, _ => false end.

(** ** The staged input. *)
Definition gp_staged_inputb iw (schema:input_contract_schema) params (plan:group_pipeline_plan) : bool :=
  match gp_position params (gpp_z plan) with
  | Some p =>
      match nth_error params p, gp_param_flat params (gpp_z plan),
            find_buffer_requirement (contract_buffers schema) p with
      | Some (_, ty), Some E, Some req =>
          runtime_type_eqb ty (FloatingMemrefType Binary32 (rank_one_constraints Store32 E)) &&
          buffer_readable req && storage_alignment_compatibleb (buffer_alignment req) Store32 &&
          existsb (full_initialization_clause Store32 E p) (buffer_initialized req) &&
          (4 * E <? scalar_half iw Index)
      | _, _, _ => false end
  | None => false end.

(** ** Duplicate-free identifier lists. *)
Fixpoint gp_nodupb (l:list nat) : bool :=
  match l with [] => true | x :: rest => negb (memb x rest) && gp_nodupb rest end.

Lemma gp_nodupb_sound : forall l, gp_nodupb l = true -> NoDup l.
Proof.
  induction l as [|x rest IH]; intros H; [constructor|].
  cbn [gp_nodupb] in H; apply andb_true_iff in H as [M R].
  constructor; [|exact (IH R)].
  intro In; rewrite (memb_complete _ _ In) in M; discriminate.
Qed.

(** ** Total prefix, row setup and column setup ([Total.gp_totalb]).
    The static environment of the prefix holds every parameter (index scalars typed); the row setup and
    column setup ([setup ++ X]) also see the row and column inductions, which the kernel binds before them. *)
Definition gp_param_static (p:nat * runtime_type) : nat * gp_static :=
  (fst p, if runtime_type_eqb (snd p) (ScalarType Index) then GpScalar Index else GpOther).
Definition gp_prefix_senv iw params (plan:group_pipeline_plan) : option gp_senv :=
  gp_totalb iw (map gp_param_static params) (gkf_prefix (gpp_F plan)).
Definition gp_inner_senv (plan:group_pipeline_plan) (s1:gp_senv) : gp_senv :=
  (gkf_d (gpp_F plan), GpScalar Index) :: (gkf_row (gpp_F plan), GpScalar Index) :: s1.
Definition gp_setup_code (plan:group_pipeline_plan) := gkf_setup (gpp_F plan) ++ gkf_X (gpp_F plan).
Definition gp_totalsb iw params (plan:group_pipeline_plan) : bool :=
  gp_nodupb (map fst params) &&
  match gp_prefix_senv iw params plan with
  | Some s1 =>
      negb (Nat.eqb (gkf_row (gpp_F plan)) (gkf_d (gpp_F plan))) &&
      match gp_slookup s1 (gkf_row (gpp_F plan)), gp_slookup s1 (gkf_d (gpp_F plan)) with
      | None, None => match gp_totalb iw (gp_inner_senv plan s1) (gp_setup_code plan) with Some _ => true | None => false end
      | _, _ => false end
  | None => false end.

(** ** The workgroup copies: distinct identifiers, word sizes inside the index half range. *)
Definition gp_workgroupb (plan:group_pipeline_plan) : bool :=
  gp_nodupb (map ge_wview (gpp_entriesB plan)) && forallb (fun e => 4 * ge_sz e <? 2^63) (gpp_entriesB plan).

(** ** Identifier freshness: the parameters, the workgroup copies and every identifier the kernel binds outside the
    redirected bodies are pairwise distinct ([RunSpec.gp_prefix_ids] restated: RunSpec imports this file). *)
Definition gp_kernel_ids (plan:group_pipeline_plan) : list nat :=
  let F := gpp_F plan in let N := gpp_next plan in
  gp_results (gkf_prefix F) ++
  [gk_bid N; gk_tid N; gk_cD N; gk_cT N; gkf_row F; gkf_d F; gk_active N; gk_zero N] ++
  gp_results (gp_setup_code plan) ++
  gp_results (flat_map (sk_base plan Index64) (gk_number 0 (gpp_entriesB plan))) ++
  [gk_cSZ N; gk_zhi N] ++ [gk_e N; gk_g N; gk_v N] ++ [gk_lo1 N; gk_hi1 N; gk_lo2 N; gk_hi2 N].
Definition gp_all_ids (params:list (nat*runtime_type)) (plan:group_pipeline_plan) : list nat :=
  map fst params ++ map ge_wview (gpp_entriesB plan) ++ gp_kernel_ids plan.
Definition gp_idsb params plan : bool := gp_nodupb (gp_all_ids params plan).

(** ** Source and kernel bodies store through the same affine indices ([gp_affine_of] is
    [PlanKernel.gp_store_affine]); the source bodies are injective on the stored views too. *)
Definition gp_affine_of (facts:affine_facts) (body:structured_region) (v:nat) : option affine_index :=
  match gp_split_store v body with
  | Some (pre, (_, idx, _)) => affine_lookup (affine_prefix_facts facts pre) idx
  | None => None end.
Definition gp_opt_affine_eqb (a b:option affine_index) : bool :=
  match a, b with Some x, Some y => affine_index_eqb x y | None, None => true | _, _ => false end.
Definition gp_store_affine_eqb facts body1 bodyK v : bool := gp_opt_affine_eqb (gp_affine_of facts body1 v) (gp_affine_of facts bodyK v).
Definition gp_sourceb (plan:group_pipeline_plan) : bool :=
  let F := gpp_F plan in
  forallb (fun v => gp_store_affine_eqb (gp_col_facts F) (gkf_body1 F) (gpp_bodyA plan) v &&
                    gp_injb (gp_col_facts F) (gpp_KA plan * gpp_D plan) (gkf_body1 F) v) (gpp_ts plan) &&
  forallb (fun v => gp_store_affine_eqb (gp_colB_facts F) (gkf_body2 F) (gpp_bodyB plan) v &&
                    gp_injb (gp_colB_facts F) (gpp_KB plan * gpp_D plan) (gkf_body2 F) v) (gpp_outs plan).
Definition gp_source_facts (plan:group_pipeline_plan) : Prop :=
  let F := gpp_F plan in
  (forall v, In v (gpp_ts plan) -> gp_affine_of (gp_col_facts F) (gkf_body1 F) v = gp_affine_of (gp_col_facts F) (gpp_bodyA plan) v /\
     gp_injb (gp_col_facts F) (gpp_KA plan * gpp_D plan) (gkf_body1 F) v = true) /\
  (forall v, In v (gpp_outs plan) -> gp_affine_of (gp_colB_facts F) (gkf_body2 F) v = gp_affine_of (gp_colB_facts F) (gpp_bodyB plan) v /\
     gp_injb (gp_colB_facts F) (gpp_KB plan * gpp_D plan) (gkf_body2 F) v = true).
Lemma gp_opt_affine_eqb_sound : forall a b, gp_opt_affine_eqb a b = true -> a = b.
Proof. intros [x|] [y|] H; cbn in H; try discriminate; [f_equal; apply affine_index_eqb_sound; exact H|reflexivity]. Qed.
Lemma gp_sourceb_sound : forall plan, gp_sourceb plan = true -> gp_source_facts plan.
Proof.
  intros plan C; unfold gp_sourceb in C; apply andb_true_iff in C as [A B]; rewrite forallb_forall in A, B.
  split; intros v I; [specialize (A v I)|specialize (B v I)]; apply andb_true_iff in A as [E J] || apply andb_true_iff in B as [E J];
    (split; [apply gp_opt_affine_eqb_sound; exact E|exact J]).
Qed.

(** ** Every stage parameter is a scalar or a dense rank-one FP32 view (extent [Some E], stride [Some 1]). *)
Definition gp_flat_typeb (ty:runtime_type) : bool :=
  match ty with
  | ScalarType _ => true
  | FloatingMemrefType Binary32 c =>
      storage_eqb (constraint_element c) Store32 &&
      match constraint_extents c, constraint_strides c with
      | [Some _], [Some s] => s =? 1
      | _, _ => false end
  | _ => false end.
Definition gp_flatb (params:list (nat*runtime_type)) : bool := forallb (fun p => gp_flat_typeb (snd p)) params.

(** ** Exact store indices. Every phase-[K] store index of a group of row [r < Rm] at column [j < K*D]
    ([gp_injb]: column coefficient 1) is [affine_row*r + j + affine_constant], between 0 and [2^63]: so the
    wrapped 64-bit index the body computes is the exact [affine_value]. Phase A: [ts], [K = KA], body1;
    phase B: [outs], [K = KB], body2 (the kernel bodies store at the same indices, [gpf_source]). *)
Definition gp_range_okb (Rm K:Z) (a:affine_index) : bool :=
  (0 <=? affine_constant a) && (0 <=? affine_row a) && (affine_row a * (Rm - 1) + K - 1 + affine_constant a <? 2^63).
Definition gp_range_ok (Rm K:Z) (a:affine_index) : Prop :=
  0 <= affine_constant a /\ 0 <= affine_row a /\ affine_row a * (Rm - 1) + K - 1 + affine_constant a < 2^63.
Definition gp_rangesb (facts:affine_facts) (body:structured_region) (views:list nat) (Rm K:Z) : bool :=
  forallb (fun v => match gp_affine_of facts body v with Some a => gp_range_okb Rm K a | None => false end) views.
Definition gp_rangeb (plan:group_pipeline_plan) (Rm:Z) : bool :=
  let F := gpp_F plan in
  gp_rangesb (gp_col_facts F) (gkf_body1 F) (gpp_ts plan) Rm (gpp_KA plan * gpp_D plan) &&
  gp_rangesb (gp_colB_facts F) (gkf_body2 F) (gpp_outs plan) Rm (gpp_KB plan * gpp_D plan).
Definition gp_range_facts (plan:group_pipeline_plan) (Rm:Z) : Prop :=
  let F := gpp_F plan in
  (forall v, In v (gpp_ts plan) -> exists a, gp_affine_of (gp_col_facts F) (gkf_body1 F) v = Some a /\
     gp_range_ok Rm (gpp_KA plan * gpp_D plan) a) /\
  (forall v, In v (gpp_outs plan) -> exists a, gp_affine_of (gp_colB_facts F) (gkf_body2 F) v = Some a /\
     gp_range_ok Rm (gpp_KB plan * gpp_D plan) a).
Lemma gp_rangesb_sound : forall facts body views Rm K, gp_rangesb facts body views Rm K = true ->
  forall v, In v views -> exists a, gp_affine_of facts body v = Some a /\ gp_range_ok Rm K a.
Proof.
  intros facts body views Rm K C v I; unfold gp_rangesb in C; rewrite forallb_forall in C; specialize (C v I).
  destruct (gp_affine_of facts body v) as [a|]; [|discriminate].
  exists a; split; [reflexivity|]; unfold gp_range_okb in C; repeat rewrite andb_true_iff in C.
  destruct C as [[C0 R0] B]; apply Z.leb_le in C0, R0; apply Z.ltb_lt in B; split; [exact C0|split; [exact R0|exact B]].
Qed.
Lemma gp_rangeb_sound : forall plan Rm, gp_rangeb plan Rm = true -> gp_range_facts plan Rm.
Proof.
  intros plan Rm C; unfold gp_rangeb in C; apply andb_true_iff in C as [A B].
  split; [exact (gp_rangesb_sound _ _ _ _ _ A)|exact (gp_rangesb_sound _ _ _ _ _ B)].
Qed.
(** The consequence used by the frames and the kernel events: an in-range point has an exact, nonnegative index
    below [2^63] (column coefficient 1, as [gp_injb] checks). *)
Lemma gp_range_value : forall Rm K a r j, gp_range_ok Rm K a -> affine_column a = 1 ->
  0 <= r < Rm -> 0 <= j < K -> 0 <= affine_value a r j < 2^63.
Proof.
  intros Rm K a r j [C0 [R0 B]] Col Hr Hj; unfold affine_value; rewrite Col.
  assert (M : affine_row a * r <= affine_row a * (Rm - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (P : 0 <= affine_row a * r) by (apply Z.mul_nonneg_nonneg; lia).
  clear - M P C0 B Hj; lia.
Qed.
Lemma gp_injb_column : forall facts width body v a, gp_injb facts width body v = true ->
  gp_affine_of facts body v = Some a -> affine_column a = 1.
Proof.
  intros facts width body v a J E; unfold gp_injb in J; unfold gp_affine_of in E.
  destruct (gp_split_store v body) as [[pre [[x idx] rest]]|]; [|discriminate].
  rewrite E in J; repeat rewrite andb_true_iff in J; destruct J as [_ [Cl _]]; apply Z.eqb_eq; exact Cl.
Qed.

(** ** Every view a source body loads or stores is a flat FP32 parameter ([Extent.gp_param_flat]). *)
Definition gp_body_views (plan:group_pipeline_plan) : list nat :=
  let F := gpp_F plan in
  gp_load_views (gkf_body1 F) ++ gp_store_views (gkf_body1 F) ++ gp_load_views (gkf_body2 F) ++ gp_store_views (gkf_body2 F).
Definition gp_body_viewsb params (plan:group_pipeline_plan) : bool :=
  forallb (fun w => match gp_param_flat params w with Some _ => true | None => false end) (gp_body_views plan).
Definition gp_body_views_facts params (plan:group_pipeline_plan) : Prop :=
  forall w, In w (gp_body_views plan) -> exists E, gp_param_flat params w = Some E.
Lemma gp_body_viewsb_sound : forall params plan, gp_body_viewsb params plan = true -> gp_body_views_facts params plan.
Proof.
  intros params plan C w I; unfold gp_body_viewsb in C; rewrite forallb_forall in C; specialize (C w I).
  destruct (gp_param_flat params w) as [E|]; [exists E; reflexivity|discriminate].
Qed.

(** ** The kernel bodies' definitions are fresh: no identifier a body binds ([gr_defs]) is a parameter, a
    workgroup copy, an identifier the kernel binds outside the bodies ([gp_all_ids]) or the phase's loop
    induction. So [GroupRedirect.gr_dfree] holds in every iteration environment of the phase loops. *)
Definition gp_defsb params (plan:group_pipeline_plan) : bool :=
  gp_nodupb (gp_all_ids params plan ++ gkf_i1 (gpp_F plan) :: gr_defs (gpp_bodyA plan)) &&
  gp_nodupb (gp_all_ids params plan ++ gkf_i2 (gpp_F plan) :: gr_defs (gpp_bodyB plan)).
Definition gp_defs_facts params (plan:group_pipeline_plan) : Prop :=
  (forall x, In x (gr_defs (gpp_bodyA plan)) -> ~ In x (gp_all_ids params plan) /\ x <> gkf_i1 (gpp_F plan)) /\
  (forall x, In x (gr_defs (gpp_bodyB plan)) -> ~ In x (gp_all_ids params plan) /\ x <> gkf_i2 (gpp_F plan)).

Lemma gp_defs_fresh_sound : forall (A:list nat) i B x, NoDup (A ++ i :: B) -> In x B -> ~ In x A /\ x <> i.
Proof.
  intros A i B x N I; split.
  - intro J; revert N; clear - I J; induction A as [|a A IH]; [destruct J|].
    intros N; cbn [app] in N; apply NoDup_cons_iff in N as [Na N]; destruct J as [<-|J].
    + apply Na; apply in_or_app; right; right; exact I.
    + exact (IH J N).
  - intros ->; apply NoDup_app_remove_l in N; apply NoDup_cons_iff in N as [Ni _]; exact (Ni I).
Qed.

Lemma gp_defsb_sound : forall params plan, gp_defsb params plan = true -> gp_defs_facts params plan.
Proof.
  intros params plan C; unfold gp_defsb in C; apply andb_true_iff in C as [A B].
  split; intros x I; eapply gp_defs_fresh_sound; [exact (gp_nodupb_sound _ A)|exact I|exact (gp_nodupb_sound _ B)|exact I].
Qed.

(** The phase loops' inductions are not kernel identifiers ([gp_all_ids]), from the same check. *)
Definition gp_inds_facts params (plan:group_pipeline_plan) : Prop :=
  ~ In (gkf_i1 (gpp_F plan)) (gp_all_ids params plan) /\ ~ In (gkf_i2 (gpp_F plan)) (gp_all_ids params plan).

Lemma gp_ind_fresh_sound : forall (A:list nat) i B, NoDup (A ++ i :: B) -> ~ In i A.
Proof.
  intros A i B N J; revert N; clear - J; induction A as [|a A IH]; [destruct J|].
  intros N; cbn [app] in N; apply NoDup_cons_iff in N as [Na N]; destruct J as [<-|J].
  - apply Na; apply in_or_app; right; left; reflexivity.
  - exact (IH J N).
Qed.

Lemma gp_defsb_inds : forall params plan, gp_defsb params plan = true -> gp_inds_facts params plan.
Proof.
  intros params plan C; unfold gp_defsb in C; apply andb_true_iff in C as [A B].
  split; eapply gp_ind_fresh_sound; [exact (gp_nodupb_sound _ A)|exact (gp_nodupb_sound _ B)].
Qed.

(** ** Phase column bounds: the phase loops' column values [K*d + o] (with [o] below [K + 2T] in the per-thread
    strided iteration) stay well inside the signed 64-bit range. *)
Definition gp_colsb (plan:group_pipeline_plan) (threads:Z) : bool :=
  (0 <=? gpp_KA plan) && (0 <=? gpp_KB plan) &&
  (gpp_KA plan * gpp_D plan + 2 * threads <? 2^62) && (gpp_KB plan * gpp_D plan + 2 * threads <? 2^62).
Definition gp_cols_facts (plan:group_pipeline_plan) (threads:Z) : Prop :=
  0 <= gpp_KA plan /\ 0 <= gpp_KB plan /\
  gpp_KA plan * gpp_D plan + 2 * threads < 2^62 /\ gpp_KB plan * gpp_D plan + 2 * threads < 2^62.

Lemma gp_colsb_sound : forall plan threads, gp_colsb plan threads = true -> gp_cols_facts plan threads.
Proof.
  intros plan threads C; unfold gp_colsb in C; repeat rewrite andb_true_iff in C.
  destruct C as [[[A B] C] E]; apply Z.leb_le in A; apply Z.leb_le in B; apply Z.ltb_lt in C; apply Z.ltb_lt in E.
  split; [exact A|split; [exact B|split; [exact C|exact E]]].
Qed.

(** ** The conjunction. *)
(** ** The phase-A duplicate source views (kept intermediates read in phase B), as for the staged input:
    a readable contract entry with Store32-compatible alignment, [4*E] below the index half range, and every
    block's slice [CR*r + CD*d + [0,SZ)] (r < Rm, d < D) inside the flat extent [E]. *)
Definition gp_dupb iw (schema:input_contract_schema) params (plan:group_pipeline_plan) (Rm:Z) (e:gr_entry) : bool :=
  match gp_position params (ge_view e) with
  | Some p =>
      match gp_param_flat params (ge_view e), find_buffer_requirement (contract_buffers schema) p with
      | Some E, Some req =>
          buffer_readable req && storage_alignment_compatibleb (buffer_alignment req) Store32 &&
          (4 * E <? scalar_half iw Index) && (0 <=? ge_cr e) && (0 <=? ge_cd e) &&
          (ge_cr e * (Rm - 1) + ge_cd e * (gpp_D plan - 1) + ge_sz e <=? E)
      | _, _ => false end
  | None => false end.
Definition gp_dupsb iw schema params plan Rm : bool := forallb (gp_dupb iw schema params plan Rm) (gpp_dupsA plan).
Definition gp_dup_facts iw (schema:input_contract_schema) params (plan:group_pipeline_plan) (Rm:Z) : Prop :=
  forall e, In e (gpp_dupsA plan) -> exists p E req, gp_position params (ge_view e) = Some p /\
    gp_param_flat params (ge_view e) = Some E /\ find_buffer_requirement (contract_buffers schema) p = Some req /\
    buffer_readable req = true /\ storage_alignment_compatibleb (buffer_alignment req) Store32 = true /\
    4 * E < scalar_half iw Index /\ 0 <= ge_cr e /\ 0 <= ge_cd e /\
    ge_cr e * (Rm - 1) + ge_cd e * (gpp_D plan - 1) + ge_sz e <= E.
Lemma gp_dupsb_sound : forall iw schema params plan Rm, gp_dupsb iw schema params plan Rm = true ->
  gp_dup_facts iw schema params plan Rm.
Proof.
  intros iw schema params plan Rm C e Ie; unfold gp_dupsb in C; rewrite forallb_forall in C; specialize (C e Ie).
  unfold gp_dupb in C.
  destruct (gp_position params (ge_view e)) as [p|]; [|discriminate].
  destruct (gp_param_flat params (ge_view e)) as [E|]; [|discriminate].
  destruct (find_buffer_requirement (contract_buffers schema) p) as [req|] eqn:Fq; [|discriminate].
  repeat rewrite andb_true_iff in C; destruct C as [[[[[R A] H] Cr] Cd] B].
  apply Z.ltb_lt in H; apply Z.leb_le in Cr, Cd, B.
  exists p, E, req; exact (conj eq_refl (conj eq_refl (conj Fq (conj R (conj A (conj H (conj Cr (conj Cd B)))))))).
Qed.

Definition gp_pass_checkb (schema:input_contract_schema) (params:list (nat*runtime_type)) (plan:group_pipeline_plan)
    (Rm threads grid:Z) : bool :=
  gp_contract_checkb schema params plan &&
  match gp_row_limit schema with Some r => Z.eqb r Rm | None => false end &&
  gp_row_slotb schema params plan &&
  gp_staged_inputb Index64 schema params plan &&
  gp_injectiveb plan &&
  forallb (gp_createb plan) (gpp_dupsA plan) &&
  gp_identity_freeb (gkf_body1 (gpp_F plan)) && gp_identity_freeb (gkf_body2 (gpp_F plan)) &&
  forallb (gp_unit_strideb params) (map ge_view (gpp_dupsA plan)) &&
  gp_copy_extentb params plan Rm &&
  gp_nodupb (gr_defs (gpp_bodyA plan)) && gp_nodupb (gr_defs (gpp_bodyB plan)) &&
  gp_totalsb Index64 params plan && gp_workgroupb plan &&
  phase_fixed_views_region (gp_expected plan threads Index64) && gp_idsb params plan && gp_sourceb plan && gp_flatb params &&
  gp_rangeb plan Rm && gp_body_viewsb params plan && gp_defsb params plan && gp_colsb plan threads &&
  (32 <=? threads) && (threads <=? 1024) && (threads mod 32 =? 0) &&
  (grid =? Rm * gpp_D plan) && (grid <? 2^31) &&
  gp_dupsb Index64 schema params plan Rm.

Record gp_pass_facts (schema:input_contract_schema) params plan (Rm threads grid:Z) : Prop := {
  gpf_contract : gp_contract_checkb schema params plan = true;
  gpf_row : exists req, gp_row_requirement schema = Some req /\ scalar_upper req = Rm /\ 0 <= scalar_lower req /\
    gp_position params (gkf_upper (gpp_F plan)) = Some (scalar_argument req) /\
    nth_error (map snd params) (scalar_argument req) = Some (ScalarType Index);
  gpf_staged : gp_staged_inputb Index64 schema params plan = true;
  gpf_injective : gp_injectiveb plan = true;
  gpf_create : forall e, In e (gpp_dupsA plan) -> gp_createb plan e = true;
  gpf_freeA : gp_identity_freeb (gkf_body1 (gpp_F plan)) = true;
  gpf_freeB : gp_identity_freeb (gkf_body2 (gpp_F plan)) = true;
  gpf_unit : forall e, In e (gpp_dupsA plan) -> gp_unit_strideb params (ge_view e) = true;
  gpf_extent : gp_copy_extentb params plan Rm = true;
  gpf_defsA : NoDup (gr_defs (gpp_bodyA plan));
  gpf_defsB : NoDup (gr_defs (gpp_bodyB plan));
  gpf_total : gp_totalsb Index64 params plan = true;
  gpf_wviews : NoDup (map ge_wview (gpp_entriesB plan));
  gpf_sizes : forall e, In e (gpp_entriesB plan) -> 4 * ge_sz e < 2^63;
  gpf_fixed : phase_fixed_views_region (gp_expected plan threads Index64) = true;
  gpf_ids : NoDup (gp_all_ids params plan);
  gpf_source : gp_source_facts plan;
  gpf_flat : forall p, In p params -> gp_flat_typeb (snd p) = true;
  gpf_range : gp_range_facts plan Rm;
  gpf_views : gp_body_views_facts params plan;
  gpf_defs : gp_defs_facts params plan;
  gpf_inds : gp_inds_facts params plan;
  gpf_cols : gp_cols_facts plan threads;
  gpf_threads : 32 <= threads <= 1024 /\ threads mod 32 = 0;
  gpf_grid : grid = Rm * gpp_D plan /\ grid < 2^31;
  gpf_dups : gp_dup_facts Index64 schema params plan Rm;
}.

Theorem gp_pass_check_sound : forall schema params plan Rm threads grid,
  gp_pass_checkb schema params plan Rm threads grid = true -> gp_pass_facts schema params plan Rm threads grid.
Proof.
  intros schema params plan Rm threads grid C; unfold gp_pass_checkb in C.
  repeat rewrite andb_true_iff in C.
  destruct C as [[[[[[[[[[[[[[[[[[[[[[[[[[[Ct Rl] Rs] St] Inj] Cr] FA] FB] Un] Ex] DA] DB] To] Wg] Fx] Id] Sr] Fl] Rg] Bv] Df] Cs] T1] T2] T3] G1] G2] Dp].
  apply Z.leb_le in T1, T2; apply Z.eqb_eq in T3, G1; apply Z.ltb_lt in G2.
  assert (Row : exists req, gp_row_requirement schema = Some req /\ scalar_upper req = Rm /\ 0 <= scalar_lower req /\
    gp_position params (gkf_upper (gpp_F plan)) = Some (scalar_argument req) /\
    nth_error (map snd params) (scalar_argument req) = Some (ScalarType Index)).
  { unfold gp_row_limit in Rl; unfold gp_row_slotb in Rs.
    destruct (gp_row_requirement schema) as [req|] eqn:Rq; [|discriminate].
    cbn [option_map] in Rl; apply Z.eqb_eq in Rl.
    destruct (gp_position params (gkf_upper (gpp_F plan))) as [p|] eqn:Pp; [|discriminate].
    apply andb_true_iff in Rs as [Pe Ty]; apply Nat.eqb_eq in Pe; subst p.
    destruct (nth_error params (scalar_argument req)) as [[x ty]|] eqn:Np; [|discriminate].
    apply runtime_type_eqb_spec in Ty; subst ty.
    exists req; split; [reflexivity|split; [exact Rl|split; [|split; [reflexivity|]]]].
    + unfold gp_row_requirement in Rq; destruct (contract_scalars schema) as [|r [|? ?]]; try discriminate.
      destruct (0 <=? scalar_lower r) eqn:L; [|discriminate]; injection Rq as <-; apply Z.leb_le; exact L.
    + rewrite nth_error_map, Np; reflexivity. }
  unfold gp_workgroupb in Wg; apply andb_true_iff in Wg as [Wd Ws].
  refine {| gpf_contract := Ct; gpf_row := Row; gpf_staged := St; gpf_injective := Inj;
            gpf_freeA := FA; gpf_freeB := FB; gpf_extent := Ex;
            gpf_defsA := gp_nodupb_sound _ DA; gpf_defsB := gp_nodupb_sound _ DB; gpf_total := To;
            gpf_wviews := gp_nodupb_sound _ Wd; gpf_fixed := Fx; gpf_ids := gp_nodupb_sound _ Id; gpf_source := gp_sourceb_sound _ Sr;
            gpf_flat := proj1 (forallb_forall _ _) Fl; gpf_range := gp_rangeb_sound _ _ Rg;
            gpf_views := gp_body_viewsb_sound _ _ Bv; gpf_defs := gp_defsb_sound _ _ Df; gpf_inds := gp_defsb_inds _ _ Df;
            gpf_cols := gp_colsb_sound _ _ Cs; gpf_dups := gp_dupsb_sound _ _ _ _ _ Dp |}.
  - intros e In; rewrite forallb_forall in Cr; exact (Cr e In).
  - intros e In; rewrite forallb_forall in Un; apply Un; apply in_map; exact In.
  - intros e In; rewrite forallb_forall in Ws; apply Z.ltb_lt; exact (Ws e In).
  - split; [lia|exact T3].
  - split; [exact G1|exact G2].
Qed.
