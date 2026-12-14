(** * Injectivity of the global stores of [loop.map_group_pipeline] (#1639 part B, step 3b).
    Different threads and blocks of the kernel must never write the same global cell. Each global view
    stored by a phase (phase A: the kept intermediates [T_i]; phase B: the outputs) is stored exactly once per
    column, at the top level of the KERNEL phase body, at an index with the exact affine fact
    [a*row + column + c] over the kernel prefix, where the column ranges over [[0, K*D)] and [K*D <= a].
    Then distinct (row, column) pairs store distinct cells ([gp_inj_value]); the column of a thread's
    iteration is [K*d + o], so distinct (group, offset) pairs, hence distinct threads or blocks, never write
    the same cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form.
Import ListNotations.
Open Scope Z_scope.

(** Column facts of phase B: the column is the phase B induction. *)
Definition gp_colB_facts (F:group_keep_fused) : affine_facts :=
  (gkf_i2 F, affine_column_index) ::
  affine_prefix_facts ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) (gkf_setup F).

Definition gp_injb (facts:affine_facts) (width:Z) (body:structured_region) (v:nat) : bool :=
  match gp_split_store v body with
  | Some (pre, (_, idx, rest)) =>
      negb (memb v (gp_store_views rest)) &&
      negb (memb v (gp_store_views (gp_prepend pre (RegionEnd YieldExit [])))) &&
      match affine_lookup (affine_prefix_facts facts pre) idx with
      | Some a => (affine_column a =? 1) && (width <=? affine_row a)
      | None => false end
  | None => false end.

Definition gp_inj (facts:affine_facts) (width:Z) (body:structured_region) (v:nat) : Prop :=
  exists pre x idx rest a,
    body = gp_prepend pre (RegionDo (StoreInstruction v x [idx]) rest) /\
    ~ In v (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\ ~ In v (gp_store_views rest) /\
    affine_lookup (affine_prefix_facts facts pre) idx = Some a /\ affine_column a = 1 /\ width <= affine_row a.

Lemma gp_injb_sound : forall facts width body v, gp_injb facts width body v = true -> gp_inj facts width body v.
Proof.
  intros facts width body v C; unfold gp_injb in C.
  destruct (gp_split_store v body) as [[pre [[x idx] rest]]|] eqn:Sp; [|discriminate].
  repeat rewrite andb_true_iff in C; destruct C as [[NR NP] A].
  apply negb_true_iff in NR, NP.
  destruct (affine_lookup _ idx) as [a|] eqn:La; [|discriminate].
  apply andb_true_iff in A as [Ac Ar]; apply Z.eqb_eq in Ac; apply Z.leb_le in Ar.
  exists pre, x, idx, rest, a; split; [exact (gp_split_store_sound _ _ _ _ _ _ Sp)|].
  split; [intro I; apply memb_complete in I; congruence|].
  split; [intro I; apply memb_complete in I; congruence|].
  auto.
Qed.

(** Distinct (row, column) pairs store distinct cells. *)
Theorem gp_inj_value : forall a width r r' j j',
  affine_column a = 1 -> width <= affine_row a -> 0 <= r -> 0 <= r' -> 0 <= j < width -> 0 <= j' < width ->
  affine_value a r j = affine_value a r' j' -> r = r' /\ j = j'.
Proof.
  intros [ar ac ak] width r r' j j' Ac Ar Hr Hr' Hj Hj' E; cbn [affine_column affine_row] in Ac, Ar; subst ac.
  unfold affine_value in E; cbn [affine_row affine_column affine_constant] in E.
  assert (Er : r = r').
  { destruct (Z.lt_trichotomy r r') as [L|[Q|L]]; [exfalso|exact Q|exfalso].
    - assert (ar * r + ar <= ar * r') by (clear - L Ar Hj; nia). clear - E H Hj Hj' Ar; nia.
    - assert (ar * r' + ar <= ar * r) by (clear - L Ar Hj; nia). clear - E H Hj Hj' Ar; nia. }
  subst r'; split; [reflexivity|clear - E; lia].
Qed.

(** The plan check: every kept intermediate is stored injectively in phase A (columns [[0, KA*D)]) and every
    output in phase B (columns [[0, KB*D)]), on the kernel bodies. *)
Definition gp_injectiveb (plan:group_pipeline_plan) : bool :=
  let F := gpp_F plan in
  forallb (gp_injb (gp_col_facts F) (gpp_KA plan * gpp_D plan) (gpp_bodyA plan)) (gpp_ts plan) &&
  forallb (gp_injb (gp_colB_facts F) (gpp_KB plan * gpp_D plan) (gpp_bodyB plan)) (gpp_outs plan).

Theorem gp_injectiveb_sound : forall plan, gp_injectiveb plan = true ->
  (forall v, In v (gpp_ts plan) -> gp_inj (gp_col_facts (gpp_F plan)) (gpp_KA plan * gpp_D plan) (gpp_bodyA plan) v) /\
  (forall v, In v (gpp_outs plan) -> gp_inj (gp_colB_facts (gpp_F plan)) (gpp_KB plan * gpp_D plan) (gpp_bodyB plan) v).
Proof.
  intros plan C; unfold gp_injectiveb in C; apply andb_true_iff in C as [A B]; rewrite forallb_forall in A, B.
  split; intros v I; apply gp_injb_sound; [exact (A v I)|exact (B v I)].
Qed.
