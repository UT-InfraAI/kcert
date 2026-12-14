(** * The serial group chain of a [loop.map_group_pipeline] source (#1639 part B, step 3b, stage item (3a)).
    A checked source body ([group_pipeline_check]) is a row/column nest whose group body is a primitive block [X]
    followed by phase A's loop and phase B's loop ([two_loop_region]). [gp_chain_of_eval]: every complete
    big-step run of the body from a caller environment that binds the row count [zR] unrolls into
    [Z.to_nat zR * D] group runs ([SameGroupUnroll.nest_unroll]); group [o] (row [o / D], column [o mod D])
    runs from [s o] through phase A to [mid o] and through phase B to [s (S o)], with [s 0] the initial memory
    and [s (zR*D)] the final one. [mid] is the [serial_mid] of [PlanReady.gp_kready]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexTransport SameIndexLoop SameIndexNest SameIndexNestForm SameGroupSlice
  SameGroupKeepForm SameGroupUnroll.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total PassCheck.
Import ListNotations.
Open Scope Z_scope.

(** ** Static facts. *)
Lemma gp_totalb_primitive : forall iw code s s', gp_totalb iw s code = Some s' -> forallb fusion_primitiveb code = true.
Proof.
  intros iw code; induction code as [|i code IH]; intros s s' H; [reflexivity|].
  destruct i; cbn [gp_totalb gp_result] in H; try discriminate; cbn [forallb fusion_primitiveb andb];
    (destruct (gp_total_step iw s _); [|discriminate]); (destruct (gp_slookup s _); [discriminate|]); eapply IH; exact H.
Qed.

Lemma gp_totalsb_primitive : forall iw params plan, gp_totalsb iw params plan = true ->
  forallb fusion_primitiveb (gkf_prefix (gpp_F plan)) = true /\ forallb fusion_primitiveb (gkf_setup (gpp_F plan)) = true /\
  forallb fusion_primitiveb (gkf_X (gpp_F plan)) = true.
Proof.
  intros iw params plan H; unfold gp_totalsb in H; apply andb_true_iff in H as [_ H].
  unfold gp_prefix_senv in H; destruct (gp_totalb iw _ (gkf_prefix (gpp_F plan))) as [s1|] eqn:P; [|discriminate].
  apply andb_true_iff in H as [_ H].
  destruct (gp_slookup s1 (gkf_row (gpp_F plan))), (gp_slookup s1 (gkf_d (gpp_F plan))); try discriminate.
  destruct (gp_totalb iw _ (gp_setup_code plan)) as [s2|] eqn:S; [|discriminate].
  apply gp_totalb_primitive in P, S; unfold gp_setup_code in S; rewrite forallb_app in S; apply andb_true_iff in S as [S X].
  auto.
Qed.

Lemma gp_check_static : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan ->
  let F := gpp_F plan in let factsP := affine_prefix_facts [] (gkf_prefix F) in
  affine_lookup factsP (gkf_lower F) = Some (affine_literal 0) /\ affine_lookup factsP (gkf_step F) = Some (affine_literal 1) /\
  affine_lookup factsP (gkf_dlower F) = Some (affine_literal 0) /\ affine_lookup factsP (gkf_dstep F) = Some (affine_literal 1) /\
  affine_lookup factsP (gkf_dupper F) = Some (affine_literal (gpp_D plan)) /\ gpp_D plan < scalar_half iw Index.
Proof.
  intros iw params body zpos Rm padw plan C; unfold group_pipeline_check in C.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p) eqn:Cb; [|discriminate]; injection C as <-.
  assert (Dlit : affine_lookup (affine_prefix_facts [] (gkf_prefix (gpp_F p))) (gkf_dupper (gpp_F p)) =
    Some (affine_literal (gpp_D p))).
  { unfold group_pipeline_extract in Ex.
    destruct (describe_group_keep_fused body) as [F|]; [|discriminate].
    destruct (nth_error (map fst params) zpos) as [z|]; [|discriminate].
    destruct (literal_of _ (gkf_dupper F)) as [zD|] eqn:Lit; [|discriminate].
    destruct (affine_lookup _ (gkf_lo1 F)) as [e1|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo2 F)) as [e2|]; [|discriminate].
    destruct (gr_infer _) as [zs|]; [|discriminate].
    destruct (gp_infer_all _ _ _ _ _ _) as [ts|]; [|discriminate].
    destruct (gr_redirect _ _ _ (gkf_body1 F)) as [bA n1].
    destruct (gr_redirect _ _ n1 (gkf_body2 F)) as [bB n2].
    injection Ex as <-; cbn; exact (literal_of_sound _ _ _ Lit). }
  unfold group_pipeline_checkb in Cb; repeat rewrite andb_true_iff in Cb.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  match goal with H : sk_wfb _ _ _ {| sk_r := 0; sk_d := gpp_KA p; sk_lo := 0; sk_hi := gpp_KA p - 1 |} = true |- _ =>
    unfold sk_wfb in H; cbn [sk_r sk_d sk_lo sk_hi] in H; repeat rewrite andb_true_iff in H end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H | H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  cbv zeta; split; [apply literal_isb_sound; assumption|].
  split; [apply literal_isb_sound; assumption|].
  split; [apply literal_isb_sound; assumption|].
  split; [apply literal_isb_sound; assumption|].
  split; [exact Dlit|].
  nia.
Qed.

(** ** The chain. *)
Section Chain.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context = Returned tt.
Variable plan:group_pipeline_plan.
Local Notation F := (gpp_F plan).
Local Notation P := (Z.to_nat (gpp_D plan)).

(** Group [o] of the chain: column setup [X] (memory unchanged), phase A's loop to [mid], phase B's loop to [m']. *)
Definition gp_group_run (ER:nat -> runtime_environment) (o:nat) (m mid m':byte_memory) : Prop :=
  exists Ec fc local rest l1 h1 s1 rest2 l2 h2 s2,
    bind_fresh (ER (o / P)%nat) (gkf_d F) (ScalarBinding (make_bits iw Index (Z.of_nat (o mod P)))) = Returned Ec /\
    eval_instruction_prefix fc iw cfg context (gkf_X F) Ec m = Returned (S rest, (local, m)) /\
    lookup_scalar local (gkf_lo1 F) = Returned l1 /\ lookup_scalar local (gkf_hi1 F) = Returned h1 /\
    lookup_scalar local (gkf_one1 F) = Returned s1 /\
    eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local (gkf_i1 F) (gkf_body1 F))
      l1 h1 s1 [] m = Returned ([], mid) /\
    lookup_scalar local (gkf_lo2 F) = Returned l2 /\ lookup_scalar local (gkf_hi2 F) = Returned h2 /\
    lookup_scalar local (gkf_one2 F) = Returned s2 /\
    eval_runtime_for rest2 iw [] (flat_loop_body iw (eval_region_in_context rest2 iw cfg context) local (gkf_i2 F) (gkf_body2 F))
      l2 h2 s2 [] mid = Returned ([], m').

(** The whole chain from [M0] to [final]: prefix, row setups, and [zR * D] group runs. *)
Definition gp_chain (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory) : Prop :=
  exists E fP rP (ER:nat -> runtime_environment),
    eval_instruction_prefix fP iw cfg context (gkf_prefix F) E0 M0 = Returned (rP, (E, M0)) /\
    s 0%nat = M0 /\ s (Z.to_nat zR * P)%nat = final /\
    (forall r, (r < Z.to_nat zR)%nat -> exists Er0 fs rs m,
       bind_fresh E (gkf_row F) (ScalarBinding (make_bits iw Index (Z.of_nat r))) = Returned Er0 /\
       eval_instruction_prefix fs iw cfg context (gkf_setup F) Er0 m = Returned (rs, (ER r, m))) /\
    (forall o, (o < Z.to_nat zR * P)%nat -> gp_group_run ER o (s o) (mid o) (s (S o))).

Theorem gp_chain_of_eval : forall params body zpos Rm padw E0 M0 fuel values final zR,
  group_pipeline_check iw params body zpos Rm padw = Some plan -> gp_totalsb iw params plan = true ->
  0 <= zR < scalar_half iw Index -> E0 (gkf_upper F) = Some (ScalarBinding (Bits Index zR)) ->
  eval_region_in_context fuel iw cfg context ReturnExit [] body E0 M0 = Returned (values, final) ->
  exists s mid, gp_chain E0 M0 final zR s mid.
Proof.
  intros params body zpos Rm padw E0 M0 fuel values final zR Check Tot RR Row Run.
  destruct (gp_totalsb_primitive _ _ _ Tot) as [PrimP [PrimS PrimX]].
  destruct (gp_check_static _ _ _ _ _ _ _ Check) as [Lo [St [Dlo [Dst [Dup DH]]]]].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [Shape [_ [_ [_ [_ [D0 _]]]]]].
  rewrite Shape in Run.
  destruct (nest_unroll iw cfg context Context _ _ _ _ _ _ _ _ _ _ _ fuel E0 M0 values final zR (gpp_D plan)
    PrimP PrimS RR ltac:(lia) Lo St Dlo Dst Dup (or_intror Row) Run)
    as [E [fP [rP [Pref [ER [s [S0 [SN [Rows Cols]]]]]]]]].
  assert (Mid : forall o, (o < Z.to_nat zR * P)%nat -> exists mid, gp_group_run ER o (s o) mid (s (S o))).
  { intros o Ho; destruct (Cols o Ho) as [Ec [fc [Bind Body]]].
    destruct (two_loop_region_returned iw cfg context Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body)
      as [rest [local [middle [l1 [h1 [s1 [mid [rest2 [l2 [h2 [s2 [Pre [L1 [H1 [S1 [Loop1 [L2 [H2 [S2 Loop2]]]]]]]]]]]]]]]]]]].
    pose proof (primitive_prefix_memory _ _ _ _ _ _ _ _ _ _ PrimX Pre) as ->.
    exists mid, Ec, fc, local, rest, l1, h1, s1, rest2, l2, h2, s2; repeat split; assumption. }
  destruct (finite_choice byte_memory M0 (fun o mid => gp_group_run ER o (s o) mid (s (S o))) _ Mid) as [mid Hmid].
  exists s, mid, E, fP, rP, ER; repeat split; assumption.
Qed.
End Chain.
