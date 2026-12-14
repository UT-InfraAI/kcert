(** Connect the strict lane-order reductions and both packet stores to the row model. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingResult
 FloatingConversions FloatingCompute FloatingSoftware FloatingOps ExecutionOutcome RuntimeTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection PolicyBracket.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceWords SourceRules
 SourceNormalize SourceCombine SourcePartial.
Import ListNotations.
Open Scope Z_scope.

Definition packet_lane cfg initial r c i (l:nat) :=
 row_input cfg initial r (Z.to_nat i * 24576 + Z.to_nat c * 16 + l)%nat.
Lemma lane_address : forall cfg initial r c i l, 0<=c -> 0<=i ->
  packet_lane cfg initial r c i l = flat_word cfg initial 0 (r*393216+i*24576+c*16+Z.of_nat l).
Proof.
  intros; unfold packet_lane,row_input; rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z2Nat.id by lia.
  change (Z.of_nat 24576) with 24576; change (Z.of_nat 16) with 16. f_equal; ring.
Qed.
Lemma packet_next : forall cfg m r c i, 0<=i ->
  packet_state cfg m r c (Z.to_nat (i+1)) =
  softmax_step 16 (packet_lane cfg m r c i) (packet_state cfg m r c (Z.to_nat i)).
Proof.
  intros; replace (i+1) with (Z.succ i) by lia; rewrite Z2Nat.inj_succ by lia; reflexivity.
Qed.
Lemma packet_lane_valid : forall cfg m r c i l, floating_raw_valid Binary32 (packet_lane cfg m r c i l).
Proof. intros; apply flat_word_valid. Qed.
Lemma max_fold_valid : forall n m f, floating_raw_valid Binary32 m ->
  (forall l, floating_raw_valid Binary32 (f l)) -> floating_raw_valid Binary32 (policy_max_fold m n f).
Proof. induction n; intros; [assumption|apply max_step_raw_valid; auto]. Qed.
Lemma sum_fold_valid : forall n a f, floating_raw_valid Binary32 a ->
  floating_raw_valid Binary32 (policy_fold_add a n f).
Proof. destruct n; intros; [assumption|apply expr_binary_valid]. Qed.
Lemma packet_valid : forall cfg m r c n,
 floating_raw_valid Binary32 (fst (packet_state cfg m r c n)) /\
 floating_raw_valid Binary32 (snd (packet_state cfg m r c n)).
Proof.
  intros cfg m r c n; induction n as [|n [M S]].
  - split; [apply policy_negative_infinity_valid|change (0<=0<4294967296);lia].
  - split; [apply max_fold_valid; [exact M|intros;apply flat_word_valid]|
            apply sum_fold_valid;apply expr_binary_valid].
Qed.

Lemma select_max_source : forall a v, floating_raw_valid Binary32 a -> floating_raw_valid Binary32 v ->
  eval_floating Index64 (FloatSelect Binary32)
    [ScalarBinding (make_bits Index64 (Integer W1) (if policy_compare FloatUnordered v v then 1 else 0));
     softmax_word v;softmax_word (if policy_compare FloatOrderedGreater v a then v else a)] =
  Returned (softmax_word (policy_max_step a v)).
Proof.
  intros. apply select_bool_source; [assumption|destruct (policy_compare _ _ _); assumption].
Qed.
Lemma select_rescale_source : forall a m, floating_raw_valid Binary32 a -> floating_raw_valid Binary32 m ->
  eval_floating Index64 (FloatSelect Binary32)
    [ScalarBinding (make_bits Index64 (Integer W1) (if policy_compare FloatOrderedLessEqual m a then 1 else 0));
     softmax_word policy_one;softmax_word (policy_exp (policy_subtract a m))] =
  Returned (softmax_word (softmax_rescale a m)).
Proof. intros; apply select_bool_source; [change (0<=1065353216<4294967296);lia|apply expr_exp_valid]. Qed.
Lemma select_term_source : forall v m,
  eval_floating Index64 (FloatSelect Binary32)
    [ScalarBinding (make_bits Index64 (Integer W1) (if policy_compare FloatOrderedLessEqual v policy_negative_infinity then 1 else 0));
     softmax_word 0;softmax_word (policy_exp (policy_subtract v m))] =
  Returned (softmax_word (softmax_term v m)).
Proof. intros; apply select_bool_source; [change (0<=0<4294967296);lia|apply expr_exp_valid]. Qed.

Local Opaque flat_word policy_exp policy_binary policy_compare policy_max_step packet_state packet_lane.
Ltac packet_word :=
 first [assumption | apply packet_lane_valid | apply expr_binary_valid | apply expr_exp_valid
       | apply max_step_raw_valid; packet_word | exact policy_negative_infinity_valid
       | lazymatch goal with
         | |- floating_raw_valid _ (softmax_term _ _) => unfold softmax_term; destruct (policy_compare _ _ _);
             [change (0<=0<4294967296);lia|apply expr_exp_valid]
         | |- floating_raw_valid _ (softmax_rescale _ _) => unfold softmax_rescale; destruct (policy_compare _ _ _);
             [change (0<=1065353216<4294967296);lia|apply expr_exp_valid]
         end].
Ltac packet_float lemma :=
 eapply floating_cons; [reflexivity|apply lemma; packet_word|].
Ltac packet_arithmetic :=
 eapply scalar_cons; [reflexivity|first [apply flagged_add|apply flagged_mul]; index_range|].
Ltac lane_load cfg initial row col i Prefix :=
 lazymatch goal with |- region_post _ _ _ _ (RegionDo (LoadInstruction ?dst _ _) _) _ _ _ =>
 let lane := eval vm_compute in (dst-55)%nat in
 eapply load_cons; [reflexivity|reflexivity|];
 let v := fresh "v" in let H := fresh "Read" in intros v H; apply flat_load in H;
 rewrite (partial_read _ _ _ _ _ Prefix) in H;
 lazymatch type of H with _ = FloatingBinding (FloatBits _ ?w) =>
 replace w with (packet_lane cfg initial row col i lane) in H by
   (rewrite lane_address by lia; f_equal; change (Z.of_nat lane) with (Z.of_nat lane); ring)
 end; subst v
 end.

Theorem partial_execution : forall cfg ctx initial rows, 0<=rows<=4096 ->
 region_post cfg ctx ReturnExit [] partial_body (partial_input rows) initial
  (fun vs m => vs=[] /\ partial_prefix cfg initial (rows*1536) m).
Proof.
 intros cfg ctx initial rows Rows.
 unfold partial_body; cbn [fold_right map seq List.app yielding].
 do 22 source_constant.
 do 3 (eapply floating_cons; [reflexivity|reflexivity|]).
 eapply unit_for_cons with (inv:=fun r vs m => vs=[] /\ partial_prefix cfg initial (r*1536) m);
   [reflexivity|reflexivity|reflexivity|reflexivity|lia|split;[reflexivity|apply partial_empty]| |].
 - intros row vs outer Range [-> Outer]; cbn [assigned_list]. do 2 packet_arithmetic.
   eapply unit_for_cons with (inv:=fun c vs m => vs=[] /\ partial_prefix cfg initial (row*1536+c) m);
     [reflexivity|reflexivity|reflexivity|reflexivity|lia|rewrite Z.add_0_r;auto| |].
   + intros col vs before Column [-> Prefix]; cbn [assigned_list]; packet_arithmetic.
     eapply unit_for_cons with (inv:=fun i vs m =>
       vs=[softmax_word (fst (packet_state cfg initial row col (Z.to_nat i)));
           softmax_word (snd (packet_state cfg initial row col (Z.to_nat i)))] /\ m=before);
       [reflexivity|reflexivity|reflexivity|reflexivity|lia|split;reflexivity| |].
     * intros i vs m Step [-> ->]; cbn [assigned_list].
       pose proof (packet_valid cfg initial row col (Z.to_nat i)) as [High Sum].
       cbn [step_instructions seq map flat_map List.app fold_right yielding max_instructions lane_max_ops lane_sum_ops].
       do 18 packet_arithmetic.
       do 16 (lane_load cfg initial row col i Prefix).
       do 16 (packet_float softmax_compare_source; packet_float softmax_compare_source;
         packet_float select_bool_source; packet_float select_max_source).
       packet_float softmax_compare_source. packet_float softmax_binary_source. packet_float softmax_exp_source.
       packet_float select_rescale_source. packet_float softmax_binary_source.
       do 16 (packet_float softmax_compare_source; packet_float softmax_binary_source; packet_float softmax_exp_source;
         packet_float select_term_source; packet_float softmax_binary_source).
       eapply region_end; [reflexivity|]. rewrite packet_next by lia; split; reflexivity.
     * intros vs m [-> ->]; cbn [assigned_list]; packet_arithmetic.
       eapply store_cons; [reflexivity|reflexivity|reflexivity|]; intros mid First.
       eapply store_cons; [reflexivity|reflexivity|reflexivity|]; intros next Second.
       eapply region_end; [reflexivity|]; split; [reflexivity|].
       replace (row*1536+(col+1)) with (row*1536+col+1) by ring.
       pose proof (packet_valid cfg initial row col 16) as [High Sum].
       eapply partial_written with (m:=before) (mid:=mid) (w:=fst (packet_state cfg initial row col 16)) (s:=snd (packet_state cfg initial row col 16)); [lia|exact Prefix| | |].
       -- rewrite packet_coordinate by lia. apply surjective_pairing.
       -- intros other j. eapply flat_store; [exact High|exact First].
       -- intros other j. eapply flat_store; [exact Sum|exact Second].
   + intros vs m [-> Prefix]; eapply region_end; [reflexivity|]. split; [reflexivity|].
     replace ((row+1)*1536) with (row*1536+1536) by ring; exact Prefix.
 - intros vs m [-> Prefix]; eapply region_end; [reflexivity|auto].
Qed.
