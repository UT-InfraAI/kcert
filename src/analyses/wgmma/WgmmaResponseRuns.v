(** Construct a finished pre-split machine run by applying the explicit
    scalar response hypothesis to each instruction. The finite witnesses
    below do not use an axiom of choice. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction WgmmaWideContraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaPresplitContraction.
From Kcert.Spec.machine Require Import PresplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaPresplitWords WgmmaGemmPlan WgmmaLayout WgmmaTileCover
  WgmmaFinishedCover WgmmaPresplitPlan WgmmaPresplitSchedule.
Import ListNotations.
Open Scope nat_scope.

Lemma wg_finite_choices {A:Type} (default:A) (P:nat->A->Prop) n :
  (forall i,i<n -> exists x,P i x) -> exists values,forall i,i<n -> P i (values i).
Proof.
  induction n as [|n IH];intros Has.
  - exists (fun _ : nat=>default);intros;lia.
  - destruct (IH ltac:(intros;apply Has;lia)) as [prev Earlier].
    destruct (Has n ltac:(lia)) as [x Last].
    exists (fun i=>if Nat.eqb i n then x else prev i);intros i Bound.
    destruct (Nat.eqb_spec i n) as [->|Ne];[exact Last|apply Earlier;lia].
Qed.

Lemma wg_finite_table (P:nat->nat->Z->Prop) rows cols :
  (forall i j,i<rows -> j<cols -> exists word,P i j word) ->
  exists values,forall i j,i<rows -> j<cols -> P i j (values i j).
Proof.
  intros Has. assert (Row:forall i,i<rows -> exists v,forall j,j<cols -> P i j (v j)).
  { intros i I;apply (wg_finite_choices 0%Z);intros j J;apply Has;assumption. }
  destruct (wg_finite_choices (fun _:nat=>0%Z) _ _ Row) as [v OK].
  exists v;intros i j I J;apply OK;assumption.
Qed.

Definition wg_step_words_valid plan tile ia ib m n st :=
  forall k,k<8 ->
    floating_raw_valid Binary32 (ia st (wg_k_address (wg_plan_a plan tile st) m k)) /\
    floating_raw_valid Binary32 (ib st (wg_k_address (wg_plan_b plan tile st) n k)).

Lemma wg_chain_responds native plan tile ia ib m n steps :
  wgmma_tf32_native_responds native ->
  (forall st,In st steps -> wg_step_words_valid plan tile ia ib m n st) ->
  forall seed,floating_raw_valid Binary32 seed ->
    exists word,wg_native_chain native plan tile ia ib m n steps seed word /\ floating_raw_valid Binary32 word.
Proof.
  intros Responds. induction steps as [|st rest IH];intros Valid seed Seed.
  - exists seed;split;[constructor|exact Seed].
  - pose proof (Valid st (or_introl eq_refl)) as V.
    destruct (Responds (wg_step_input plan tile ia ib st seed m n)) as [mid [Step Mid]].
    1,2:cbn [wg_step_input mma_tf32_left mma_tf32_right];rewrite map_length,seq_length;reflexivity.
    1,2:apply Forall_forall;intros raw Member;apply in_map_iff in Member as [k [<- K]];
       apply in_seq in K;apply V;lia.
    + exact Seed.
    + destruct (IH ltac:(intros;apply Valid;right;assumption) mid Mid) as [word [Chain Word]].
      exists word;split;[econstructor;eassumption|exact Word].
Qed.

Lemma wg_staged_step_valid s plan a b tile ia ib m n st :
  (forall i,floating_raw_valid Binary32 (a i)) -> (forall i,floating_raw_valid Binary32 (b i)) ->
  wg_staged s plan a b tile ia ib -> m<64 -> n<wg_tile_n s -> st<wg_steps s ->
  wg_step_words_valid plan tile ia ib m n st.
Proof.
  intros A B Staged M N St k K;destruct (Staged st St) as [Left Right].
  rewrite (Left m k M K),(Right n k N K);unfold wg_a_word,wg_b_word.
  split;destruct (Nat.ltb _ _);first [apply tf32_rna_word_valid;apply A|apply tf32_rna_word_valid;apply B|change (0<=0<4294967296)%Z;lia].
Qed.

Theorem wpm_responsive_tile native fast s plan xa xb tile ia ib :
  wgmma_tf32_native_responds native -> wg_tile_n_validb (wg_tile_n s)=true ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) ->
  (forall p c k,floating_raw_valid Binary32 (xb p c k)) ->
  wg_staged (wsp_shape s) plan (wx_a s xa) (wx_b s xb) tile ia ib ->
  exists value,wpm_tile_values native fast s plan xa xb tile ia ib value.
Proof.
  intros Responds Width A B Images. unfold wpm_tile_values.
  destruct (wpm_guardb fast s xa xb tile).
  2:{ exists (fun t i=>wx_source_value s xa xb (wg_tile_row s tile+wg_d_row t i)
         (wg_tile_col s tile+wg_d_col t i));auto. }
  set (P:=fun t i word=>exists partial:nat->Z,
    (forall g,g<wsp_groups s -> wg_native_chain native plan tile ia ib (wg_d_row t i) (wg_d_col t i)
      (wsp_group_steps s g) 0%Z (partial g)) /\ word=wsp_promoted partial (wsp_groups s)).
  assert (All:forall t i,t<128 -> i<wg_d_registers (wg_tile_n s) -> exists word,P t i word).
  { intros t i T I.
  destruct (wg_d_fragment_in_tile _ Width _ _ T I) as [M N].
  assert (Group:forall g,g<wsp_groups s -> exists word,
    wg_native_chain native plan tile ia ib (wg_d_row t i) (wg_d_col t i) (wsp_group_steps s g) 0%Z word).
  { intros g G. assert (Raw:forall st,In st (wsp_group_steps s g) ->
        wg_step_words_valid plan tile ia ib (wg_d_row t i) (wg_d_col t i) st).
    { intros st InGroup. assert (St:st<wg_steps (wsp_shape s)).
      { assert (In st (flat_map (wsp_group_steps s) (seq 0 (wsp_groups s)))) as Member.
        { apply in_flat_map;exists g;split;[apply in_seq;lia|exact InGroup]. }
        rewrite wpi_group_partition in Member;apply in_seq in Member;lia. }
      eapply wg_staged_step_valid;[intro;apply A|intro;apply B|exact Images|exact M|exact N|exact St]. }
    destruct (wg_chain_responds _ _ _ _ _ _ _ _ Responds Raw 0%Z ltac:(change (0<=0<4294967296)%Z;lia)) as [word [Chain _]].
    exists word;exact Chain. }
  destruct (wg_finite_choices 0%Z _ _ Group) as [partial Groups].
  exists (wsp_promoted partial (wsp_groups s));exists partial;auto. }
  destruct (wg_finite_table _ _ _ All) as [v OK]. exists v;intros t i T I R C;apply OK;assumption.
Qed.

Theorem wp_complete_run native fast gs rows kact base grid xa xb :
  wgmma_tf32_native_responds native -> 0<grid -> wpl_base_validb base=true ->
  (forall p r k,floating_raw_valid Binary32 (xa p r k)) ->
  (forall r p c k,floating_raw_valid Binary32 (xb r p c k)) ->
  let s:=wpl_shape gs rows kact in exists acts final,
    wpm_brun native fast s (wpl_plan s grid base) grid xa xb acts wg_initial final /\
    wp_schedule_exhausted s grid final /\ forall r c,r<rows -> c<wg_cols s ->
      exists word,In (wg_output_index s r c,word) (wg_log final).
Proof.
  intros Responds G Base A B s.
  destruct (wp_schedule_from_tiles native fast s (wpl_plan s grid base) grid xa xb G) as [acts [final [Run Done]]].
  - intros tile Live bt. destruct (wpl_staging_exists gs rows kact grid base xa bt tile Base) as [ia [ib Images]].
    destruct (wpm_responsive_tile native fast s (wpl_plan s grid base) xa bt tile ia ib Responds eq_refl
      A (B _) Images) as [value Values]. exists ia,ib,value;auto.
  - exists acts,final;split;[exact Run|];split;[exact Done|].
    exact (wp_presplit_finished_covers native fast gs rows kact base grid xa xb acts final G Run Done).
Qed.

Theorem wp_caller_complete_run native fast gs rows kact grid a b :
  wgmma_tf32_native_responds native -> 0<grid -> tc_words_valid a -> tc_words_valid b ->
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  exists acts final,
    wpm_brun native fast s (wpl_plan s grid 0) grid (wps_xa gs a pad)
      (fun r=>wps_xb gs (gps_b_at gs b r) pad) acts wg_initial final /\
    wp_schedule_exhausted s grid final /\ forall r c,r<rows -> c<gps_columns gs ->
      exists word,In (r*gps_columns gs+c,word) (wg_log final).
Proof.
  intros Responds G A B s pad.
  exact (wp_complete_run native fast gs rows kact 0%Z grid _ _ Responds G eq_refl
    (wps_xa_valid _ _ _ A) (fun r=>wps_xb_valid gs (gps_b_at gs b r) pad (fun i=>B _))).
Qed.
