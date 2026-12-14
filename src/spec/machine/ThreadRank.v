(** * Structural termination measure for the selected finite SCF language *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
Import ListNotations.
Open Scope Z_scope.
Definition index_span iw := 2*scalar_half iw Index.
Lemma index_span_positive : forall iw, 0<index_span iw.
Proof. intros [];vm_compute;reflexivity. Qed.
Lemma signed_index_bounds : forall iw value, -scalar_half iw Index<=signed_bits iw Index value<scalar_half iw Index.
Proof.
  intros. pose proof (normalize_bits_range iw Index value) as H.
  assert (Em : scalar_modulus iw Index=2*scalar_half iw Index) by (destruct iw;reflexivity).
  unfold signed_bits. destruct (normalize_bits iw Index value >=? scalar_half iw Index) eqn:E.
  - apply Z.geb_le in E. rewrite Em in H. rewrite Em. lia.
  - assert (Hu : normalize_bits iw Index value<scalar_half iw Index).
    { destruct (Z_le_gt_dec (scalar_half iw Index) (normalize_bits iw Index value)) as [Hle|Hlt];[|lia].
      assert (Et : (normalize_bits iw Index value >=? scalar_half iw Index)=true) by (apply Z.geb_le;exact Hle). congruence. } assert (0<scalar_half iw Index) by (destruct iw;vm_compute;reflexivity). lia.
Qed.
Fixpoint region_weight iw region : Z := match region with
  | RegionEnd _ _=>1 | RegionDo instruction next=>instruction_weight iw instruction+region_weight iw next end
with instruction_weight iw instruction : Z := match instruction with
  | IfInstruction _ _ _ yes no=>1+Z.max (region_weight iw yes) (region_weight iw no)
  | ForInstruction _ _ _ _ _ _ _ _ body=>1+index_span iw*(1+region_weight iw body)
  | BarrierInstruction _ _=>2 | _=>1 end.
Theorem region_weight_positive : forall iw region, 0<region_weight iw region.
Proof.
  intros iw. fix IH 1. intros [kind ids|instruction next];cbn -[Z.add Z.mul Z.sub Z.max];[lia|].
  pose proof (IH next) as Hnext. destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes steps ty|id op operands|op operands|condition results nested_types yes no|lower upper step induction arguments initial results nested_types body|id op operands|name];cbn -[Z.add Z.mul Z.sub Z.max];try lia.
  - pose proof (IH yes). pose proof (IH no). pose proof (Z.le_max_l (region_weight iw yes) (region_weight iw no)). lia.
  - pose proof (IH body). pose proof (index_span_positive iw). nia.
Qed.
Definition remaining_indices upper next := Z.max 0 (upper-next).
Fixpoint continuation_weight iw continuation : Z := match continuation with
  | FinishThread=>0
  | ResumeBranch parent rest=>region_weight iw (resume_region parent)+continuation_weight iw rest
  | ResumeLoop loop rest=>region_weight iw (resume_region (loop_parent loop))+continuation_weight iw rest+
    remaining_indices (loop_upper loop) (loop_next_index loop)*(1+region_weight iw (loop_region loop)) end.
Definition control_weight iw control := match control with
  | ThreadFinished=>0 | ThreadRunning _ _ region _ continuation=>region_weight iw region+continuation_weight iw continuation end.
Fixpoint continuation_positive continuation : Prop := match continuation with
  | FinishThread=>True | ResumeBranch _ rest=>continuation_positive rest
  | ResumeLoop loop rest=>0<loop_step loop /\ continuation_positive rest end.
Definition control_positive control : Prop := match control with
  | ThreadFinished=>True | ThreadRunning _ _ _ _ continuation=>continuation_positive continuation end.
Theorem continuation_weight_nonnegative : forall iw continuation, 0<=continuation_weight iw continuation.
Proof.
  intros iw continuation. induction continuation;cbn -[Z.add Z.mul Z.sub Z.max];[lia|pose proof (region_weight_positive iw (resume_region parent));lia|].
  pose proof (region_weight_positive iw (resume_region (loop_parent loop))).
  pose proof (region_weight_positive iw (loop_region loop)).
  unfold remaining_indices. pose proof (Z.le_max_l 0 (loop_upper loop-loop_next_index loop)). nia.
Qed.
Theorem control_weight_nonnegative : forall iw control, 0<=control_weight iw control.
Proof. intros iw [expected types region env continuation|];cbn -[Z.add Z.mul Z.sub Z.max];[pose proof (region_weight_positive iw region);pose proof (continuation_weight_nonnegative iw continuation);lia|lia]. Qed.
Theorem resume_parent_weight : forall iw parent continuation values next,
  resume_parent parent continuation values=Returned next ->
  control_weight iw next=region_weight iw (resume_region parent)+continuation_weight iw continuation.
Proof.
  intros. unfold resume_parent in H. destruct (bind_runtime_values _ _ _) as [env|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
  inversion H;reflexivity.
Qed.
Theorem enter_loop_weight : forall iw parent induction arguments types body iv upper step values continuation next,
  0<step -> enter_loop iw parent induction arguments types body iv upper step values continuation=Returned next ->
  control_weight iw next<=region_weight iw (resume_region parent)+continuation_weight iw continuation+
    remaining_indices upper iv*(1+region_weight iw body).
Proof.
  intros iw parent induction arguments types body iv upper step values continuation next Hp H.
  unfold enter_loop in H. destruct (runtime_arguments_check iw types values);[|discriminate].
  destruct (iv <? upper) eqn:E.
  - destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    destruct (bind_runtime_values _ _ _) as [env|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate. inversion H;subst next.
    cbn [control_weight continuation_weight loop_parent loop_region loop_upper loop_next_index].
    pose proof (region_weight_positive iw body) as Hw. apply Z.ltb_lt in E. unfold remaining_indices.
    rewrite (Z.max_r 0 (upper-iv)) by lia. destruct (Z_le_dec 0 (upper-(iv+step))) as [Hnonnegative|Hnegative].
    + rewrite Z.max_r by lia. nia.
    + rewrite Z.max_l by lia. nia.
  - apply Z.ltb_ge in E. pose proof (resume_parent_weight iw parent continuation values next H) as Ew.
    rewrite Ew. unfold remaining_indices. rewrite Z.max_l by lia. lia.
Qed.
Theorem resume_continuation_weight : forall iw continuation values next,
  continuation_positive continuation -> resume_continuation iw continuation values=Returned next ->
  control_weight iw next<=continuation_weight iw continuation.
Proof.
  intros iw [|parent rest|loop rest] values next Hp H;cbn -[Z.add Z.mul Z.sub Z.max] in H;cbn -[Z.add Z.mul Z.sub Z.max] in Hp.
  - destruct values;[inversion H;cbn -[Z.add Z.mul Z.sub Z.max];lia|discriminate].
  - pose proof (resume_parent_weight iw parent rest values next H). cbn -[Z.add Z.mul Z.sub Z.max];lia.
  - destruct Hp as [Hs Hr]. pose proof (enter_loop_weight iw (loop_parent loop) (loop_induction loop) (loop_arguments loop)
      (loop_types loop) (loop_region loop) (loop_next_index loop) (loop_upper loop) (loop_step loop) values rest next Hs H).
    cbn -[Z.add Z.mul Z.sub Z.max]. exact H0.
Qed.
Theorem resume_parent_positive : forall parent continuation values next,
  continuation_positive continuation -> resume_parent parent continuation values=Returned next -> control_positive next.
Proof.
  intros. unfold resume_parent in H0. destruct (bind_runtime_values _ _ _) as [env|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H0;try discriminate.
  inversion H0;subst;exact H.
Qed.
Theorem enter_loop_positive : forall iw parent induction arguments types body iv upper step values continuation next,
  0<step -> continuation_positive continuation ->
  enter_loop iw parent induction arguments types body iv upper step values continuation=Returned next -> control_positive next.
Proof.
  intros iw parent induction arguments types body iv upper step values continuation next Hp Hk H.
  unfold enter_loop in H. destruct (runtime_arguments_check iw types values);[|discriminate].
  destruct (iv <? upper).
  - destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    destruct (bind_runtime_values _ _ _) as [env|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate. inversion H;subst next. cbn -[Z.add Z.mul Z.sub Z.max]. auto.
  - eapply resume_parent_positive;eassumption.
Qed.
Theorem resume_continuation_positive : forall iw continuation values next,
  continuation_positive continuation -> resume_continuation iw continuation values=Returned next -> control_positive next.
Proof.
  intros iw [|parent rest|loop rest] values next Hp H;cbn -[Z.add Z.mul Z.sub Z.max] in H;cbn -[Z.add Z.mul Z.sub Z.max] in Hp.
  - destruct values;[inversion H;exact I|discriminate].
  - eapply resume_parent_positive;eassumption.
  - eapply enter_loop_positive;[exact (proj1 Hp)|exact (proj2 Hp)|exact H].
Qed.
Theorem begin_branch_positive : forall iw parent types yes no condition env continuation next,
  continuation_positive continuation -> begin_branch iw parent types yes no condition env continuation=Returned next -> control_positive next.
Proof.
  intros. unfold begin_branch in H0. destruct (scalar_arguments_check _ _ _);[|discriminate].
  destruct condition;[|discriminate]. inversion H0;subst;exact H.
Qed.
Theorem begin_loop_positive : forall iw parent induction arguments types body lower upper step values continuation next,
  continuation_positive continuation -> begin_loop iw parent induction arguments types body lower upper step values continuation=Returned next -> control_positive next.
Proof.
  intros. unfold begin_loop in H0. destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length (resume_results parent)) (length types));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,step;try discriminate.
  destruct (0 <? signed_bits iw Index bits1) eqn:E;[|discriminate].
  eapply enter_loop_positive;[apply Z.ltb_lt;exact E|exact H|exact H0].
Qed.
Theorem step_thread_positive : forall iw cfg context control memory next next_memory,
  control_positive control -> step_thread iw cfg context control memory=Returned (next,next_memory) -> control_positive next.
Proof.
  intros iw cfg context [expected types region env continuation|] memory next next_memory Hp H;[|].
  2:{ unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r];discriminate. }
  cbn -[Z.add Z.mul Z.sub Z.max] in Hp. destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec.
  2-5: unfold step_thread in H;rewrite Ec in H;discriminate.
  destruct region as [kind ids|instruction following].
  - unfold step_thread in H;rewrite Ec in H;cbn -[Z.add Z.mul Z.sub Z.max lookup_bindings runtime_arguments_check resume_continuation] in H.
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_bindings env ids) as [values|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
    destruct (runtime_arguments_check iw types values);[|discriminate].
    destruct (resume_continuation iw continuation values) as [active|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
    inversion H;subst next. eapply resume_continuation_positive;eassumption.
  - destruct (primitive_instruction instruction) eqn:Ep.
    + rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation memory 0 no_nested_runner Ep Ec) in H.
      destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local m]|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate. inversion H;subst;exact Hp.
    + unfold step_thread in H;rewrite Ec in H;cbn -[Z.add Z.mul Z.sub Z.max lookup_scalar lookup_bindings begin_branch begin_loop] in H.
      destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes steps ty|id op operands|op operands|condition results nested_types yes no|lower upper step induction arguments initial results nested_types body|id op operands|name];cbn -[Z.add Z.mul Z.sub Z.max] in Ep;try discriminate.
      * destruct (lookup_scalar env condition) as [value|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        inversion H;subst. eapply begin_branch_positive;eassumption.
      * destruct (lookup_scalar env lower) as [lo|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (lookup_scalar env upper) as [hi|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (lookup_scalar env step) as [delta|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (lookup_bindings env initial) as [values|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        inversion H;subst. eapply begin_loop_positive;eassumption.
Qed.
Theorem instruction_weight_positive : forall iw instruction, 0<instruction_weight iw instruction.
Proof.
  intros iw instruction. destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes steps ty|id op operands|op operands|condition results nested_types yes no|lower upper step induction arguments initial results nested_types body|id op operands|name];cbn -[Z.add Z.mul Z.sub Z.max];try lia.
  - pose proof (region_weight_positive iw yes). pose proof (Z.le_max_l (region_weight iw yes) (region_weight iw no)). lia.
  - pose proof (region_weight_positive iw body). pose proof (index_span_positive iw). nia.
Qed.
Theorem begin_branch_weight : forall iw parent types yes no condition env continuation next,
  begin_branch iw parent types yes no condition env continuation=Returned next ->
  control_weight iw next<=Z.max (region_weight iw yes) (region_weight iw no)+
    region_weight iw (resume_region parent)+continuation_weight iw continuation.
Proof.
  intros. unfold begin_branch in H. destruct (scalar_arguments_check _ _ _);[|discriminate].
  destruct condition;[|discriminate]. inversion H;subst next. cbn -[Z.add Z.mul Z.sub Z.max].
  destruct (bits =? 0);cbn -[Z.add Z.mul Z.sub Z.max];[pose proof (Z.le_max_r (region_weight iw yes) (region_weight iw no))|pose proof (Z.le_max_l (region_weight iw yes) (region_weight iw no))];lia.
Qed.
Theorem begin_loop_weight : forall iw parent induction arguments types body lower upper step values continuation next,
  begin_loop iw parent induction arguments types body lower upper step values continuation=Returned next ->
  control_weight iw next<=region_weight iw (resume_region parent)+continuation_weight iw continuation+index_span iw*(1+region_weight iw body).
Proof.
  intros. unfold begin_loop in H. destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length (resume_results parent)) (length types));[|discriminate].
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower,upper,step;try discriminate.
  destruct (0 <? signed_bits iw Index bits1) eqn:E;[|discriminate]. apply Z.ltb_lt in E.
  pose proof (enter_loop_weight iw parent induction arguments types body (signed_bits iw Index bits) (signed_bits iw Index bits0)
    (signed_bits iw Index bits1) values continuation next E H) as Hbound.
  pose proof (signed_index_bounds iw bits) as Hlo. pose proof (signed_index_bounds iw bits0) as Hhi.
  pose proof (index_span_positive iw) as Hspan. pose proof (region_weight_positive iw body) as Hw.
  unfold remaining_indices in Hbound. unfold index_span in *. destruct (Z_le_dec 0 (signed_bits iw Index bits0-signed_bits iw Index bits)).
  - rewrite Z.max_r in Hbound by lia. nia.
  - rewrite Z.max_l in Hbound by lia. nia.
Qed.
Theorem step_thread_weight_decreases : forall iw cfg context control memory next next_memory,
  control_positive control -> step_thread iw cfg context control memory=Returned (next,next_memory) ->
  control_weight iw next<control_weight iw control.
Proof.
  intros iw cfg context [expected types region env continuation|] memory next next_memory Hp H;[|].
  2:{ unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r];discriminate. }
  cbn -[Z.add Z.mul Z.sub Z.max] in Hp. destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec.
  2-5: unfold step_thread in H;rewrite Ec in H;discriminate.
  destruct region as [kind ids|instruction following].
  - unfold step_thread in H;rewrite Ec in H;cbn -[Z.add Z.mul Z.sub Z.max lookup_bindings runtime_arguments_check resume_continuation] in H.
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_bindings env ids) as [values|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
    destruct (runtime_arguments_check iw types values);[|discriminate].
    destruct (resume_continuation iw continuation values) as [active|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
    inversion H;subst next. pose proof (resume_continuation_weight iw continuation values active Hp E). cbn -[Z.add Z.mul Z.sub Z.max]. lia.
  - destruct (primitive_instruction instruction) eqn:Ep.
    + rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation memory 0 no_nested_runner Ep Ec) in H.
      destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local m]|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
      inversion H;subst next. pose proof (instruction_weight_positive iw instruction). cbn -[Z.add Z.mul Z.sub Z.max]. lia.
    + unfold step_thread in H;rewrite Ec in H;cbn -[Z.add Z.mul Z.sub Z.max lookup_scalar lookup_bindings begin_branch begin_loop] in H.
      destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes steps ty|id op operands|op operands|condition results nested_types yes no|lower upper step induction arguments initial results nested_types body|id op operands|name];cbn -[Z.add Z.mul Z.sub Z.max] in Ep;try discriminate.
      * destruct (lookup_scalar env condition) as [value|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (begin_branch _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        inversion H;subst next. pose proof (begin_branch_weight iw _ _ _ _ _ _ _ _ E) as Hweight. cbn -[Z.add Z.mul Z.sub Z.max] in Hweight. cbn -[Z.add Z.mul Z.sub Z.max]. lia.
      * destruct (lookup_scalar env lower) as [lo|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (lookup_scalar env upper) as [hi|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (lookup_scalar env step) as [delta|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (lookup_bindings env initial) as [values|r| |r|r];cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [active|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
        inversion H;subst next. pose proof (begin_loop_weight iw _ _ _ _ _ _ _ _ _ _ _ E) as Hweight. cbn -[Z.add Z.mul Z.sub Z.max] in Hweight. cbn -[Z.add Z.mul Z.sub Z.max]. lia.
Qed.
Definition thread_variant iw control := Z.to_nat (control_weight iw control).
Theorem step_thread_variant_decreases : forall iw cfg context control memory next next_memory,
  control_positive control -> step_thread iw cfg context control memory=Returned (next,next_memory) ->
  (thread_variant iw next<thread_variant iw control)%nat.
Proof.
  intros. unfold thread_variant. rewrite <- Z2Nat.inj_lt by apply control_weight_nonnegative.
  eapply step_thread_weight_decreases;eassumption.
Qed.
From Kcert.Spec.machine Require Import ThreadCorrespondence.
Theorem run_thread_steps_variant_bound : forall steps iw cfg context control memory next next_memory,
  control_positive control -> run_thread_steps steps iw cfg context control memory=Returned (next,next_memory) ->
  (steps+thread_variant iw next<=thread_variant iw control)%nat.
Proof.
  induction steps as [|steps IH];intros iw cfg context control memory next next_memory Hp H;cbn -[Z.add Z.mul Z.sub Z.max] in H.
  - inversion H;subst;cbn -[Z.add Z.mul Z.sub Z.max];lia.
  - destruct (step_thread iw cfg context control memory) as [[middle middle_memory]|r| |r|r] eqn:E;cbn -[Z.add Z.mul Z.sub Z.max] in H;try discriminate.
    pose proof (step_thread_positive _ _ _ _ _ _ _ Hp E) as Hpositive.
    pose proof (step_thread_variant_decreases _ _ _ _ _ _ _ Hp E) as Hdrop.
    pose proof (IH iw cfg context middle middle_memory next next_memory Hpositive H) as Htail. cbn -[Z.add Z.mul Z.sub Z.max]. lia.
Qed.
Theorem finite_thread_steps_bound : forall steps iw cfg context control memory next next_memory,
  control_positive control -> run_thread_steps steps iw cfg context control memory=Returned (next,next_memory) ->
  (steps<=thread_variant iw control)%nat.
Proof. intros. pose proof (run_thread_steps_variant_bound _ _ _ _ _ _ _ _ H H0). lia. Qed.
Theorem thread_execution_preserves_positive : forall iw cfg context control memory next next_memory,
  thread_execution iw cfg context control memory next next_memory -> control_positive control -> control_positive next.
Proof. intros iw cfg context control memory next next_memory H. induction H;intros Hp;[exact Hp|apply IHthread_execution;eapply step_thread_positive;eassumption]. Qed.
Theorem no_infinite_thread_execution : forall iw cfg context (states : nat->thread_control*byte_memory),
  control_positive (fst (states 0%nat)) ->
  (forall n,step_thread iw cfg context (fst (states n)) (snd (states n))=Returned (states (S n))) -> False.
Proof.
  intros iw cfg context states Hp Hsteps.
  assert (Hpositive : forall n, control_positive (fst (states n))).
  { induction n;[exact Hp|]. eapply step_thread_positive;[exact IHn|].
    rewrite <- surjective_pairing. apply Hsteps. }
  assert (Hbound : forall n, (n+thread_variant iw (fst (states n))<=thread_variant iw (fst (states 0%nat)))%nat).
  { induction n;[cbn -[Z.add Z.mul Z.sub Z.max];lia|].
    pose proof (Hsteps n) as E. rewrite (surjective_pairing (states (S n))) in E.
    pose proof (step_thread_variant_decreases _ _ _ _ _ _ _ (Hpositive n) E) as Hdrop. lia. }
  specialize (Hbound (S (thread_variant iw (fst (states 0%nat))))). lia.
Qed.
Theorem control_weight_zero : forall iw control, control_weight iw control=0 <-> control=ThreadFinished.
Proof.
  intros iw [expected types region env continuation|];cbn -[Z.add Z.mul Z.sub Z.max].
  - pose proof (region_weight_positive iw region). pose proof (continuation_weight_nonnegative iw continuation).
    split;[intros;lia|discriminate].
  - split;reflexivity.
Qed.
Theorem initial_thread_positive : forall body env, control_positive (initial_thread_control body env).
Proof. intros;exact I. Qed.
