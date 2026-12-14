(** * The subgroup body with its exchanges filled
    The filled body is [wsx_body]. It creates no views, and its exchanges are
    the five placeholders in order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR WarpProgram.
From Kcert.Spec.machine Require Import I32Subgroup.
From Kcert.Analyses Require Import phases.PhaseViews integer.SubgroupSourceExecution integer.SubgroupNativeRecipe integer.NormalizedI32Subgroup
  integer.I32SubgroupEpilogue warpexchange.CodeTransport warpexchange.WarpFill warpexchange.WarpPending.
From Kcert.Forms.warp_exchange Require Import SubgroupBody SubgroupSteps SubgroupFold SubgroupHead SubgroupTail SubgroupThread.
Import ListNotations.
Open Scope nat_scope.

Definition wsp_exchange base k := {|wpx_result:=wsb_peer base k;wpx_word:=wsb_sum base k;wpx_delta:=nth k subgroup_offsets 0|}.
Definition wsp_exchanges base := map (wsp_exchange base) (seq 0 5).
Definition wsp_stage base exchange := wpx_result exchange-(base+15).

Lemma wsp_member : forall base exchange,In exchange (wsp_exchanges base) -> exists k,k<5 /\ exchange=wsp_exchange base k /\ wsp_stage base exchange=k.
Proof.
  intros base exchange Member;apply in_map_iff in Member as [k [<- Member]];apply in_seq in Member;exists k.
  split;[lia|split;[reflexivity|unfold wsp_stage,wsp_exchange,wsb_peer;cbn [wpx_result];lia]].
Qed.
Lemma wsp_find_peer : forall base k,k<5 -> wf_find (wsp_exchanges base) (wsb_peer base k)=Some (wsp_exchange base k).
Proof.
  intros base k Small;unfold wf_find,wsp_exchanges,wsb_peer;do 5 (destruct k as [|k];[cbn [map seq find wsp_exchange wpx_result wsb_peer];
    repeat (match goal with |- context [Nat.eqb ?x ?y]=>destruct (Nat.eqb_spec x y);[try reflexivity;unfold wsb_peer in *;lia|try (unfold wsb_peer in *;lia)] end)|]);lia.
Qed.
Lemma wsp_find_other : forall base id,id<base+15 \/ base+20<=id -> wf_find (wsp_exchanges base) id=None.
Proof.
  intros base id Far;unfold wf_find;destruct (find _ _) as [exchange|] eqn:Found;[|reflexivity].
  apply find_some in Found as [Member Same];apply Nat.eqb_eq in Same;destruct (wsp_member _ _ Member) as [k [Small [-> _]]].
  unfold wsp_exchange,wsb_peer in Same;cbn [wpx_result] in Same;lia.
Qed.

Section Filled.
Variable base:nat.
Local Notation exchanges:=(wsp_exchanges base).
Definition wsp_far instruction := forall id,In id (ct_defines instruction) -> id<base+15 \/ base+20<=id.
Lemma wsp_fill_far : forall answer instruction,wsp_far instruction -> wf_instruction exchanges answer instruction=instruction.
Proof. intros answer instruction Far;destruct instruction;try reflexivity;cbn [wf_instruction];rewrite wsp_find_other;[reflexivity|apply Far;left;reflexivity]. Qed.
Lemma wsp_fill_code : forall answer kind ids code,
  wf_region exchanges answer (fold_right RegionDo (RegionEnd kind ids) code)=fold_right RegionDo (RegionEnd kind ids) (map (wf_instruction exchanges answer) code).
Proof. intros answer kind ids;induction code as [|instruction code IH];[reflexivity|cbn [fold_right wf_region map];rewrite IH;reflexivity]. Qed.
Lemma wsp_fill_all_far : forall answer code,Forall wsp_far code -> map (wf_instruction exchanges answer) code=code.
Proof. intros answer code Far;induction Far as [|instruction code Far _ IH];[reflexivity|cbn [map];rewrite (wsp_fill_far _ _ Far),IH;reflexivity]. Qed.

Definition wsp_pending instruction := match instruction with
  | ScalarInstruction result _ _=>match wf_find exchanges result with Some exchange=>[exchange] | None=>[] end | _=>[] end.
Lemma wsp_pending_code : forall kind ids code,wf_region_pending exchanges (fold_right RegionDo (RegionEnd kind ids) code)=flat_map wsp_pending code.
Proof.
  intros kind ids;induction code as [|instruction code IH];[reflexivity|].
  cbn [fold_right wf_region_pending flat_map];rewrite <-IH;destruct instruction;try reflexivity;cbn [wsp_pending];destruct (wf_find exchanges result);reflexivity.
Qed.
Lemma wsp_pending_far : forall code,Forall wsp_far code -> flat_map wsp_pending code=[].
Proof.
  intros code Far;induction Far as [|instruction code Far _ IH];[reflexivity|cbn [flat_map];rewrite IH,app_nil_r].
  destruct instruction;try reflexivity;cbn [wsp_pending];rewrite wsp_find_other;[reflexivity|apply Far;left;reflexivity].
Qed.

Variable recipe:subgroup_native_recipe.
Local Notation syntax:=(subgroup_recipe_source recipe).
Hypothesis checked:wsb_syntaxb base recipe=true.

Lemma wsp_far_code : forall code,(forall id,In id (flat_map ct_defines code) -> id<base+15 \/ base+20<=id) -> Forall wsp_far code.
Proof. intros code Far;apply Forall_forall;intros instruction Member id Defined;apply Far,in_flat_map;exists instruction;auto. Qed.
Lemma wsp_head_far : Forall wsp_far (wsb_head base syntax).
Proof.
  destruct (wsx_ids_checked _ _ checked) as [code [next [later Ids]]].
  apply wsp_far_code;unfold wsb_head;intros id Member;rewrite !flat_map_app,!in_app_iff in Member.
  assert (Outer:In id (wsb_outer syntax) \/ In id (flat_map ct_defines (wsb_setup base syntax)))
    by (unfold wsb_outer;rewrite !flat_map_app,!in_app_iff;tauto).
  destruct Outer as [Outer|Setup];[destruct (ids_outer_far _ _ _ _ _ Ids _ Outer) as [_ [_ [_ Far]]];lia|].
  destruct (ids_group _ _ _ _ _ Ids) as [_ [_ Group]],(ids_column _ _ _ _ _ Ids) as [_ Column].
  cbn [flat_map ct_defines wsb_setup app In] in Setup.
  unfold wsb_c32,wsb_c4,wsb_zero,wsb_bid,wsb_tid,wsb_warp,wsb_lane,wsb_blockbase,wsb_output,wsb_active,wsb_inbounds in Setup;lia.
Qed.
Lemma wsp_tail_far : Forall wsp_far (wsb_tail base syntax).
Proof. apply wsp_far_code;cbn [flat_map ct_defines wsb_tail app In];unfold wsb_writer,wsb_go;lia. Qed.
Lemma wsp_fold_far : Forall wsp_far [wsb_fold base syntax].
Proof. apply wsp_far_code;intros id []. Qed.

Theorem wsp_filled : forall answer a,(forall k,k<5 -> answer (wsp_exchange base k)=a k) ->
  wf_region exchanges answer (wsb_body base syntax)=wsx_body recipe base a.
Proof.
  intros answer a Same;unfold wsb_body,wsx_body,wsx_code;rewrite wsp_fill_code,!map_app.
  rewrite (wsp_fill_all_far _ _ wsp_head_far),(wsp_fill_all_far _ _ wsp_fold_far),(wsp_fill_all_far _ _ wsp_tail_far).
  f_equal;do 3 f_equal;unfold wsb_rounds;assert (Small:forall k,In k (seq 0 5) -> k<5) by (intros k Member;apply in_seq in Member;lia).
  revert Small;induction (seq 0 5) as [|k rounds IH];intros Small;[reflexivity|].
  cbn [flat_map];rewrite map_app,IH by (intros other Member;apply Small;right;exact Member);f_equal.
  assert (K:k<5) by (apply Small;left;reflexivity).
  cbn [map];unfold wsx_round;f_equal;[|f_equal].
  - unfold wsb_exchange;cbn [wf_instruction];rewrite (wsp_find_peer _ _ K),(Same _ K);reflexivity.
  - apply wsp_fill_far;intros id [<-|[]];unfold wsb_sum;lia.
Qed.
Theorem wsp_body_pending : wf_region_pending exchanges (wsb_body base syntax)=exchanges.
Proof.
  unfold wsb_body;rewrite wsp_pending_code,!flat_map_app,(wsp_pending_far _ wsp_head_far),(wsp_pending_far _ wsp_fold_far),(wsp_pending_far _ wsp_tail_far).
  rewrite app_nil_r;cbn [app];unfold wsb_rounds,wsp_exchanges.
  assert (Small:forall k,In k (seq 0 5) -> k<5) by (intros k Member;apply in_seq in Member;lia).
  revert Small;induction (seq 0 5) as [|k rounds IH];intros Small;[reflexivity|].
  cbn [flat_map map];rewrite flat_map_app,IH by (intros other Member;apply Small;right;exact Member).
  cbn [flat_map];unfold wsb_exchange at 1;cbn [wsp_pending];rewrite (wsp_find_peer _ _ (Small _ (or_introl eq_refl))).
  unfold wsb_add;cbn [wsp_pending];rewrite wsp_find_other by (unfold wsb_sum;lia);reflexivity.
Qed.

(** ** Views *)
Lemma wsp_flow_views : forall views code shifted later,ct_flow views shifted code=Some later -> forallb phase_fixed_views_instruction code=true.
Proof.
  intros views;induction code as [|instruction code IH];intros shifted later Flow;[reflexivity|cbn [ct_flow forallb] in Flow |- *].
  destruct (ct_flow_instruction views shifted instruction) as [next|] eqn:Step;[|discriminate];rewrite (IH _ _ Flow),Bool.andb_true_r.
  destruct instruction;try discriminate;reflexivity.
Qed.
Lemma wsp_region_views : forall kind ids code,forallb phase_fixed_views_instruction code=true ->
  phase_fixed_views_region (fold_right RegionDo (RegionEnd kind ids) code)=true.
Proof.
  intros kind ids;induction code as [|instruction code IH];intros All;[reflexivity|].
  cbn [forallb fold_right phase_fixed_views_region] in All |- *;apply Bool.andb_true_iff in All as [Head Tail];rewrite Head,(IH Tail);reflexivity.
Qed.
Theorem wsp_body_views : forall a,phase_fixed_views_region (wsx_body recipe base a)=true.
Proof.
  intros a;destruct (wsx_ids_checked _ _ checked) as [code [next [later Ids]]].
  apply wsp_region_views;unfold wsx_code,wsb_head;rewrite !forallb_app,!Bool.andb_true_iff;split;[|split;[|split]].
  - destruct (ids_root_flow _ _ _ _ _ Ids) as [l Root];pose proof (wsh_chain_flow (wsb_views recipe) _ _ (ids_chain _ _ _ _ _ Ids)) as Chain.
    apply wsp_flow_views in Root,Chain;rewrite forallb_app,Bool.andb_true_iff in Chain;destruct Chain as [Row Column].
    split;[exact Root|split;[reflexivity|split;[exact Row|exact Column]]].
  - pose proof (ids_word _ _ _ _ _ Ids) as Word;unfold wsb_word_code in Word.
    destruct (wsb_flat (source_word_region syntax)) as [[found ids]|] eqn:Flat;[|discriminate];destruct ids as [|id [|]];try discriminate.
    injection Word as -> ->;apply wsf_flat in Flat;cbn [forallb wsb_fold wsb_for phase_fixed_views_instruction phase_fixed_views_region];rewrite Flat.
    rewrite (wsp_region_views _ _ _ (wsp_flow_views _ _ _ _ (ids_word_flow _ _ _ _ _ Ids)));reflexivity.
  - apply forallb_forall;intros instruction Member;apply in_flat_map in Member as [k [_ [<-|[<-|[]]]]];reflexivity.
  - reflexivity.
Qed.
End Filled.
