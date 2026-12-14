(** * The argument-environment hypotheses of [SourceFrames] (#1639 part B, step 3b, frames).
    [SourceFrames.gp_source_frameA/B] take, on the source argument environment [E0 = argument_environment arguments]:
    - [views1]/[views2]: every view body 1 / body 2 loads or stores is bound to a view
      ([PassCheck.gpf_views]: each is a flat FP32 parameter, so a well-typed invocation binds it to a view);
    - [alloc]: each kept intermediate / output is bound to a dense FP32 view whose allocation and element offset are
      [galloc w] / [goff w], for any [galloc]/[goff] that agree on [ts ++ outs] with [gp_galloc E0] / [gp_goff E0]
      (the allocation and offset of [w]'s descriptor in [E0]; [Dense.gp_args_dense]);
    - [distinct]: [galloc] is injective on [ts ++ outs] (the contract separates every written view from every
      other accessed view: [Contract.gp_contract_check_sound]);
    - [rangeA]/[rangeB]: in-range store indices are exact 64-bit indices ([PassCheck.gpf_range], column
      coefficient 1 from [gpf_source], rows [zR <= Rm]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Inject Contract Extent PassCheck StoreEvents Dense SourceFrames.
Import ListNotations.
Open Scope Z_scope.

(** The allocation and element offset of [w]'s view in an environment (0 when [w] is not a view). *)
Definition gp_arg_layout (E0:runtime_environment) (w:nat) : option memref_descriptor :=
  match E0 w with Some b => runtime_view_layout b | None => None end.
Definition gp_galloc (E0:runtime_environment) (w:nat) : nat :=
  match gp_arg_layout E0 w with Some d => view_allocation d | None => 0%nat end.
Definition gp_goff (E0:runtime_environment) (w:nat) : Z :=
  match gp_arg_layout E0 w with Some d => view_offset d | None => 0 end.

Lemma gp_dedup_sound : forall l x, In x (gp_dedup l) -> In x l.
Proof.
  induction l as [|a l IH]; intros x I; cbn [gp_dedup] in I; [destruct I|].
  destruct (memb a l); [right; apply IH; exact I|].
  destruct I as [<-|I]; [left; reflexivity|right; apply IH; exact I].
Qed.

Lemma gp_forall2_some : forall {A B} (R:A -> B -> Prop) l1 l2 n a,
  Forall2 R l1 l2 -> nth_error l1 n = Some a -> exists b, nth_error l2 n = Some b.
Proof.
  intros A B R l1 l2 n a H; revert n; induction H as [|x y l1 l2 Rxy H IH]; intros [|n] N1; try discriminate.
  - exists y; reflexivity.
  - exact (IH n N1).
Qed.

Section Env.
Variables (params:list (nat * runtime_type)) (values:list runtime_binding) (arguments:list kernel_argument).
Hypothesis valid : runtime_arguments_valid Index64 (map snd params) values.
Hypothesis attach : attach_arguments params values = Returned arguments.
Local Notation E0 := (argument_environment arguments).

(** A flat FP32 parameter is bound to a view. *)
Lemma gp_param_bound : forall w E, gp_param_flat params w = Some E ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Proof.
  intros w E Fl; pose proof Fl as Fl'; unfold gp_param_flat in Fl'.
  destruct (gp_position params w) as [p|] eqn:Pos; [|discriminate].
  destruct (nth_error params p) as [[id ty]|] eqn:Np; [|discriminate].
  assert (Nt : nth_error (map snd params) p = Some ty) by (rewrite nth_error_map, Np; reflexivity).
  destruct (gp_forall2_some _ _ _ _ _ valid Nt) as [b Nb].
  assert (Eb : E0 w = Some b) by (rewrite (gp_argument_lookup _ _ _ _ _ attach Pos); exact Nb).
  destruct (gp_flat_environment Index64 params values arguments w b E valid attach Fl Eb) as [d [Ld _]].
  exists b, d; split; [exact Eb|exact Ld].
Qed.

Variables (schema:input_contract_schema) (plan:group_pipeline_plan) (Rm threads grid:Z).
Hypothesis facts : gp_pass_facts schema params plan Rm threads grid.
Variables (sbody:structured_region) (zpos:nat) (padw:Z).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Local Notation F := (gpp_F plan).
Local Notation W := (gpp_ts plan ++ gpp_outs plan).

Lemma gp_body_bound : forall w, In w (gp_body_views plan) -> exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Proof. intros w I; destruct (gpf_views _ _ _ _ _ _ facts w I) as [E Fl]; exact (gp_param_bound w E Fl). Qed.

Theorem gp_views1_holds : forall w, In w (gp_load_views (gkf_body1 F)) \/ In w (gp_store_views (gkf_body1 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Proof. intros w I; apply gp_body_bound; unfold gp_body_views; rewrite !in_app_iff; tauto. Qed.

Theorem gp_views2_holds : forall w, In w (gp_load_views (gkf_body2 F)) \/ In w (gp_store_views (gkf_body2 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Proof. intros w I; apply gp_body_bound; unfold gp_body_views; rewrite !in_app_iff; tauto. Qed.

Lemma gp_written_body : forall w, In w W -> In w (gp_body_views plan).
Proof.
  intros w I; pose proof (gp_phase_static _ _ _ _ _ _ _ check) as P; cbv zeta in P.
  destruct P as [_ [_ [_ [_ [_ [_ [_ [_ [Ts Outs]]]]]]]]].
  unfold gp_body_views; rewrite !in_app_iff; apply in_app_iff in I as [I|I];
    [rewrite Ts in I|rewrite Outs in I]; apply gp_dedup_sound in I; tauto.
Qed.

(** [galloc]/[goff] that agree with [E0]'s descriptors on the written views. *)
Definition gp_env_agrees (galloc:nat -> nat) (goff:nat -> Z) : Prop :=
  forall w, In w W -> galloc w = gp_galloc E0 w /\ goff w = gp_goff E0 w.

Theorem gp_alloc_holds : forall galloc goff, gp_env_agrees galloc goff ->
  forall w, In w W -> exists b d E, E0 w = Some b /\ runtime_view_layout b = Some d /\ gp_dense32 d E /\
    galloc w = view_allocation d /\ goff w = view_offset d.
Proof.
  intros galloc goff Agree w I.
  destruct (gp_body_bound w (gp_written_body w I)) as [b [d [Eb Ld]]].
  destruct (gp_args_dense params values arguments w b d valid attach (gpf_flat _ _ _ _ _ _ facts) Eb Ld) as [E De].
  destruct (Agree w I) as [Ga Go].
  exists b, d, E; split; [exact Eb|split; [exact Ld|split; [exact De|split]]].
  - rewrite Ga; unfold gp_galloc, gp_arg_layout; rewrite Eb, Ld; reflexivity.
  - rewrite Go; unfold gp_goff, gp_arg_layout; rewrite Eb, Ld; reflexivity.
Qed.

Variables (ciw:index_width) (cfg:ByteMemory.byte_memory_config) (entries:list FiniteMemory.allocation_entry).
Hypothesis contract : input_contract_valid ciw cfg (map snd params) schema values entries.

Theorem gp_distinct_holds : forall galloc goff, gp_env_agrees galloc goff ->
  forall w w', In w W -> In w' W -> galloc w = galloc w' -> w = w'.
Proof.
  intros galloc goff Agree w w' I I' Eq.
  destruct (Nat.eq_dec w' w) as [<-|Ne]; [reflexivity|exfalso].
  destruct (gp_contract_check_sound _ _ _ _ _ _ _ _ contract (gpf_contract _ _ _ _ _ _ facts)) as [_ Sep].
  assert (Acc : In w' (gp_accessed plan)).
  { unfold gp_accessed; apply gp_dedup_in; right; apply in_or_app; left; exact I'. }
  destruct (Sep w w' I Acc Ne) as [p [q [lv [rv [Pw [Pv [Lw [Lv Diff]]]]]]]].
  destruct (gp_separated_environment params values arguments w w' p q lv rv attach Pw Pv Lw Lv Diff)
    as [bw [bv [dw [dv [Ew [Ev [Lw' [Lv' Dd]]]]]]]].
  apply Dd; rewrite (proj1 (Agree w I)), (proj1 (Agree w' I')) in Eq.
  unfold gp_galloc, gp_arg_layout in Eq; rewrite Ew, Lw', Ev, Lv' in Eq; exact Eq.
Qed.

Lemma gp_modulus64 : scalar_modulus Index64 Index = 2^64.
Proof. reflexivity. Qed.

Theorem gp_rangeA_holds : forall zR, zR <= Rm ->
  forall w a r j, In w (gpp_ts plan) -> gp_affine_of (gp_col_facts F) (gkf_body1 F) w = Some a ->
    0 <= r < zR -> 0 <= j < gpp_KA plan * gpp_D plan -> 0 <= affine_value a r j < scalar_modulus Index64 Index.
Proof.
  intros zR RR w a r j I Aff Hr Hj.
  destruct (proj1 (gpf_range _ _ _ _ _ _ facts) w I) as [a' [Aff' Ok]]; rewrite Aff in Aff'; injection Aff' as <-.
  pose proof (gp_injb_column _ _ _ _ _ (proj2 (proj1 (gpf_source _ _ _ _ _ _ facts) w I)) Aff) as Col.
  assert (Hr' : 0 <= r < Rm) by (clear - Hr RR; lia).
  pose proof (gp_range_value Rm _ a r j Ok Col Hr' Hj) as V.
  rewrite gp_modulus64; clear - V; lia.
Qed.

Theorem gp_rangeB_holds : forall zR, zR <= Rm ->
  forall w a r j, In w (gpp_outs plan) -> gp_affine_of (gp_colB_facts F) (gkf_body2 F) w = Some a ->
    0 <= r < zR -> 0 <= j < gpp_KB plan * gpp_D plan -> 0 <= affine_value a r j < scalar_modulus Index64 Index.
Proof.
  intros zR RR w a r j I Aff Hr Hj.
  destruct (proj2 (gpf_range _ _ _ _ _ _ facts) w I) as [a' [Aff' Ok]]; rewrite Aff in Aff'; injection Aff' as <-.
  pose proof (gp_injb_column _ _ _ _ _ (proj2 (proj2 (gpf_source _ _ _ _ _ _ facts) w I)) Aff) as Col.
  assert (Hr' : 0 <= r < Rm) by (clear - Hr RR; lia).
  pose proof (gp_range_value Rm _ a r j Ok Col Hr' Hj) as V.
  rewrite gp_modulus64; clear - V; lia.
Qed.
End Env.
