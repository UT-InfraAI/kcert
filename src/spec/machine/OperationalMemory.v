(** * Actual structured transitions preserve pointwise memory equivalence *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeTypes StructuredIR RuntimeMemory.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier AccessEvents Trace Progress CollectiveRank
  MemoryEquivalence AddressBinding ReferenceVisibility.
Import ListNotations.
Lemma byte_memory_equiv_headers : forall m n, byte_memory_equiv m n -> memory_headers_equal m n.
Proof.
  intros m n H id. specialize (H id). unfold memory_headers_equal in *. destruct (m id),(n id);try contradiction;[|reflexivity].
  destruct H as [Hheader Hcells]. cbn. f_equal. exact Hheader.
Qed.
Lemma descriptor_allocation_header_check : forall iw a b d,
  allocation_header a=allocation_header b -> descriptor_allocation_check iw a d=descriptor_allocation_check iw b d.
Proof.
  intros iw [ad ab asz al ar aw ac] [bd bb bsz bl br bw bc] d H.
  unfold allocation_header in H;cbn in H. inversion H;subst. reflexivity.
Qed.
Theorem admit_descriptor_headers : forall iw cfg m n d,
  memory_headers_equal m n -> admit_descriptor iw cfg m d=admit_descriptor iw cfg n d.
Proof.
  intros iw cfg m n d H. specialize (H (view_allocation d)). unfold admit_descriptor.
  destruct (descriptor_shape_check iw d);[|reflexivity].
  destruct (m (view_allocation d)) as [a|],(n (view_allocation d)) as [b|];cbn in H;try discriminate;[|reflexivity].
  assert (E : allocation_header a=allocation_header b) by congruence. destruct (allocation_header_checks cfg {|context_block:=0;context_thread:=0|} ReadAccess 0 Store8 a b E) as [Ev _].
  rewrite Ev,(descriptor_allocation_header_check iw a b d E). reflexivity.
Qed.
Theorem eval_memref_load_equiv : forall iw cfg ctx m n d args,
  byte_memory_equiv m n -> eval_memref_load iw cfg ctx m d args=eval_memref_load iw cfg ctx n d args.
Proof.
  intros. unfold eval_memref_load. rewrite (admit_descriptor_headers iw cfg m n d (byte_memory_equiv_headers m n H)).
  destruct (admit_descriptor iw cfg n d) as [[]|r| |r|r];cbn;try reflexivity.
  destruct (resolve_memref_access iw d args) as [offset|r| |r|r];cbn;try reflexivity.
  apply eval_byte_load_equiv. exact H.
Qed.
Theorem eval_memref_store_equiv : forall iw cfg ctx m n d args value,
  byte_memory_equiv m n -> memory_outcome_equiv (eval_memref_store iw cfg ctx m d args value) (eval_memref_store iw cfg ctx n d args value).
Proof.
  intros. unfold eval_memref_store. rewrite (admit_descriptor_headers iw cfg m n d (byte_memory_equiv_headers m n H)).
  destruct (admit_descriptor iw cfg n d) as [[]|r| |r|r];cbn;try reflexivity.
  destruct (resolve_memref_access iw d args) as [offset|r| |r|r];cbn;try reflexivity.
  apply eval_byte_store_equiv. exact H.
Qed.
Theorem eval_runtime_memref_load_equiv : forall iw cfg ctx m n source args,
  byte_memory_equiv m n -> eval_runtime_memref_load iw cfg ctx m source args=eval_runtime_memref_load iw cfg ctx n source args.
Proof.
  intros;rewrite !runtime_load_erasure_equation.
  destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  rewrite (eval_memref_load_equiv iw cfg ctx m n view args H);reflexivity.
Qed.
Theorem eval_runtime_memref_store_equiv : forall iw cfg ctx m n source args value,
  byte_memory_equiv m n -> memory_outcome_equiv
    (eval_runtime_memref_store iw cfg ctx m source args value) (eval_runtime_memref_store iw cfg ctx n source args value).
Proof.
  intros;rewrite !runtime_store_erasure_equation.
  destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  destruct (runtime_store_value _ _) as [container|r| |r|r];cbn [bind_execution];try reflexivity.
  apply eval_memref_store_equiv;exact H.
Qed.
Lemma bind_view_result_transport : forall env identity outcome m n local after,
  bind_view_result env identity outcome m=Returned (local,after) ->
  after=m /\ bind_view_result env identity outcome n=Returned (local,n).
Proof.
  intros. unfold bind_view_result in *. destruct outcome as [descriptor|r| |r|r];cbn in *;try discriminate.
  destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in *;try discriminate. inversion H;subst;auto.
Qed.
Theorem primitive_instruction_equiv : forall iw cfg context fuel run instruction env m n local after,
  primitive_instruction instruction=true -> byte_memory_equiv m n ->
  eval_instruction_in_context iw cfg context fuel run instruction env m=Returned (local,after) ->
  exists final,eval_instruction_in_context iw cfg context fuel run instruction env n=Returned (local,final) /\ byte_memory_equiv after final.
Proof.
  intros iw cfg context fuel run instruction env m n local after Hi He H.
  unfold eval_instruction_in_context in H|-*.
  destruct (check_execution_context _ _) as [[]|r| |r|r] eqn:E;cbn -[lookup_scalars lookup_bindings eval_floating eval_floating_in lookup_runtime_view lookup_scalar lookup_binding bind_binding_result eval_runtime_memref_load eval_runtime_memref_store] in H|-*;try discriminate.
  destruct instruction;cbn in Hi;try discriminate;
  cbn -[lookup_scalars lookup_bindings eval_floating eval_floating_in lookup_runtime_view lookup_scalar lookup_binding bind_binding_result eval_runtime_memref_load eval_runtime_memref_store] in H|-*;try discriminate.
  - destruct (lookup_scalars _ _) as [args|r| |r|r];cbn in H|-*;try discriminate.
    destruct (eval_scalar _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate.
    inversion H;subst. exists n. auto.
  - destruct (lookup_runtime_view _ _) as [descriptor|r| |r|r];cbn -[eval_runtime_memref_load] in H|-*;try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r];cbn -[eval_runtime_memref_load] in H|-*;try discriminate.
    rewrite <- (eval_runtime_memref_load_equiv iw cfg (execution_access_context context) m n descriptor args He).
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate.
    inversion H;subst. exists n. auto.
  - destruct (lookup_runtime_view _ _) as [descriptor|r| |r|r];cbn -[eval_runtime_memref_store] in H|-*;try discriminate.
    destruct (lookup_binding _ _) as [datum|r| |r|r];cbn -[eval_runtime_memref_store] in H|-*;try discriminate.
    destruct (lookup_scalars _ _) as [args|r| |r|r];cbn -[eval_runtime_memref_store] in H|-*;try discriminate.
    pose proof (eval_runtime_memref_store_equiv iw cfg (execution_access_context context) m n descriptor args datum He) as Es.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m descriptor args datum) as [written|r| |r|r] eqn:Em;cbn in H;try discriminate.
    destruct (eval_runtime_memref_store iw cfg (execution_access_context context) n descriptor args datum) as [other|r| |r|r] eqn:En;cbn -[resolve_memref_access record_store] in Es|-*;try contradiction.
    inversion H;subst. exists other. auto.
  - destruct (lookup_runtime_view _ _) as [descriptor|r| |r|r];cbn in H|-*;try discriminate.
    destruct (lookup_scalar _ _) as [dimension_value|r| |r|r];cbn in H|-*;try discriminate.
    destruct (eval_runtime_memref_dim _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate.
    inversion H;subst. exists n. auto.
  - destruct (bind_binding_result_transport _ _ _ _ n _ _ H) as [Eafter Enew]. subst after. exists n. auto.
  - destruct (bind_binding_result_transport _ _ _ _ n _ _ H) as [Eafter Enew]. subst after. exists n. auto.
  - destruct context as [owner|limits physical];[discriminate|].
    destruct (lookup_scalars _ _) as [args|r| |r|r];cbn in H|-*;try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate.
    inversion H;subst. exists n. auto.
  - destruct (lookup_bindings _ _) as [args|r| |r|r];cbn -[eval_floating eval_floating_in] in H|-*;try discriminate.
    destruct (eval_floating_in _ _ _ _) as [datum|r| |r|r];cbn in H|-*;try discriminate.
    destruct (bind_fresh _ _ _) as [environment|r| |r|r];cbn in H|-*;try discriminate.
    inversion H;subst;exists n;auto.
Qed.
Theorem control_step_transport : forall iw cfg context expected types region env continuation m n next after,
  (match region with RegionEnd _ _=>True | RegionDo instruction _=>primitive_instruction instruction=false end) ->
  step_thread iw cfg context (ThreadRunning expected types region env continuation) m=Returned (next,after) ->
  after=m /\ step_thread iw cfg context (ThreadRunning expected types region env continuation) n=Returned (next,n).
Proof.
  intros iw cfg context expected types region env continuation m n next after Hi H.
  unfold step_thread in H|-*. destruct (check_execution_context _ _) as [[]|r| |r|r];
  cbn -[lookup_bindings lookup_scalar begin_branch begin_loop resume_continuation runtime_arguments_check] in H|-*;try discriminate.
  destruct region as [kind ids|instruction following].
  - cbn -[lookup_bindings resume_continuation runtime_arguments_check] in H|-*.
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_bindings _ _) as [values|r| |r|r];cbn -[resume_continuation runtime_arguments_check] in H|-*;try discriminate.
    destruct (runtime_arguments_check _ _ _);[|discriminate].
    destruct (resume_continuation _ _ _) as [control|r| |r|r];cbn in H|-*;try discriminate. inversion H;subst;auto.
  - destruct instruction;cbn in Hi;try discriminate;cbn -[lookup_bindings lookup_scalar begin_branch begin_loop] in H|-*.
    + destruct (lookup_scalar _ _) as [datum|r| |r|r];cbn -[begin_branch] in H|-*;try discriminate.
      destruct (begin_branch _ _ _ _ _ _ _ _) as [control|r| |r|r];cbn in H|-*;try discriminate. inversion H;subst;auto.
    + destruct (lookup_scalar _ _) as [lower_value|r| |r|r];cbn -[lookup_scalar lookup_bindings begin_loop] in H|-*;try discriminate.
      destruct (lookup_scalar _ _) as [upper_value|r| |r|r];cbn -[lookup_scalar lookup_bindings begin_loop] in H|-*;try discriminate.
      destruct (lookup_scalar _ _) as [step_value|r| |r|r];cbn -[lookup_bindings begin_loop] in H|-*;try discriminate.
      destruct (lookup_bindings _ _) as [values|r| |r|r];cbn -[begin_loop] in H|-*;try discriminate.
      destruct (begin_loop _ _ _ _ _ _ _ _ _ _ _) as [control|r| |r|r];cbn in H|-*;try discriminate. inversion H;subst;auto.
Qed.
Theorem step_thread_equiv : forall iw cfg context control m n next after,
  byte_memory_equiv m n -> step_thread iw cfg context control m=Returned (next,after) ->
  exists final,step_thread iw cfg context control n=Returned (next,final) /\ byte_memory_equiv after final.
Proof.
  intros iw cfg context [expected types region env continuation|] m n next after He H.
  - destruct region as [kind ids|instruction following].
    + destruct (control_step_transport iw cfg context expected types (RegionEnd kind ids) env continuation m n next after I H) as [Eafter Enew].
      subst after. exists n. auto.
    + destruct (primitive_instruction instruction) eqn:Hi.
      * assert (Ec : check_execution_context iw context=Returned tt).
        { unfold step_thread in H. destruct (check_execution_context iw context) as [[]|r| |r|r] eqn:Ec;[reflexivity| | | |];cbn in H;discriminate. }
        rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation m 0 no_nested_runner Hi Ec) in H.
        destruct (eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env m) as [[local written]|r| |r|r] eqn:E;cbn in H;try discriminate.
        inversion H;subst next after.
        destruct (primitive_instruction_equiv iw cfg context 0 no_nested_runner instruction env m n local written Hi He E) as [final [Enew Hfinal]].
        exists final. split.
        -- rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env continuation n 0 no_nested_runner Hi Ec),Enew. reflexivity.
        -- exact Hfinal.
      * destruct (control_step_transport iw cfg context expected types (RegionDo instruction following) env continuation m n next after Hi H) as [Eafter Enew].
        subst after. exists n. auto.
  - unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r];cbn in H;discriminate.
Qed.
Theorem run_thread_steps_equiv : forall steps iw cfg context control m next after n,
  run_thread_steps steps iw cfg context control m=Returned (next,after) -> byte_memory_equiv m n ->
  exists final,run_thread_steps steps iw cfg context control n=Returned (next,final) /\ byte_memory_equiv after final.
Proof.
  intros steps. induction steps as [|steps IH];intros iw cfg context control m next after n H He;cbn in H|-*.
  - inversion H;subst. exists n. auto.
  - destruct (step_thread _ _ _ _ _) as [[middle written]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (step_thread_equiv _ _ _ _ _ _ _ _ He E) as [other [Eother Hother]].
    rewrite Eother. cbn. apply (IH iw cfg context middle written next after other H Hother).
Qed.
Theorem thread_execution_equiv : forall iw cfg context control m next after n,
  thread_execution iw cfg context control m next after -> byte_memory_equiv m n ->
  exists final,thread_execution iw cfg context control n next final /\ byte_memory_equiv after final.
Proof.
  intros. destruct (thread_execution_finite_steps _ _ _ _ _ _ _ H) as [steps E].
  destruct (run_thread_steps_equiv _ _ _ _ _ _ _ _ _ E H0) as [final [Efinal Hfinal]].
  exists final. split;[eapply run_thread_steps_execution;exact Efinal|exact Hfinal].
Qed.
Theorem record_load_equiv : forall cfg ctx m n id offset width value,
  byte_memory_equiv m n -> record_load cfg ctx m id offset width value=record_load cfg ctx n id offset width value.
Proof.
  intros cfg ctx m n id offset width value He. specialize (He id). unfold record_load.
  destruct (m id) as [a|],(n id) as [b|];try contradiction;[|reflexivity].
  destruct He as [Hheader Hcells].
  rewrite (read_bytes_extensional (storage_bytes width) (allocation_cells a) (allocation_cells b) offset (fun address _=>Hcells address)).
  destruct a as [ad ab asz al ar aw ac],b as [bd bb bsz bl br bw bc].
  unfold allocation_header in Hheader;cbn in Hheader. inversion Hheader;subst. reflexivity.
Qed.
Theorem record_store_headers : forall cfg ctx m n id offset width value,
  memory_headers_equal m n -> record_store cfg ctx m id offset width value=record_store cfg ctx n id offset width value.
Proof.
  intros cfg ctx m n id offset width value Hh. specialize (Hh id). unfold record_store.
  destruct (m id) as [a|],(n id) as [b|];cbn in Hh;try discriminate;[|reflexivity].
  assert (E : allocation_header a=allocation_header b) by congruence.
  destruct a as [ad ab asz al ar aw ac],b as [bd bb bsz bl br bw bc].
  unfold allocation_header in E;cbn in E. inversion E;subst. reflexivity.
Qed.
Theorem traced_memref_load_equiv : forall iw cfg ctx m n descriptor args,
  byte_memory_equiv m n -> traced_memref_load iw cfg ctx m descriptor args=traced_memref_load iw cfg ctx n descriptor args.
Proof.
  intros. unfold traced_memref_load. rewrite (eval_memref_load_equiv iw cfg ctx m n descriptor args H).
  destruct (eval_memref_load _ _ _ _ _ _) as [datum|r| |r|r];cbn;try reflexivity.
  destruct (resolve_memref_access _ _ _) as [offset|r| |r|r];cbn;try reflexivity.
  rewrite (record_load_equiv cfg ctx m n _ _ _ _ H). reflexivity.
Qed.
Definition store_access_only iw cfg ctx memory descriptor args value :=
  bind_execution (traced_memref_store iw cfg ctx memory descriptor args value) (fun '(_,event)=>Returned (Some event)).
Theorem store_access_only_equiv : forall iw cfg ctx m n descriptor args value,
  byte_memory_equiv m n -> store_access_only iw cfg ctx m descriptor args value=store_access_only iw cfg ctx n descriptor args value.
Proof.
  intros. unfold store_access_only,traced_memref_store.
  pose proof (eval_memref_store_equiv iw cfg ctx m n descriptor args value H) as Es.
  destruct (eval_memref_store iw cfg ctx m descriptor args value) as [written|r| |r|r];
  destruct (eval_memref_store iw cfg ctx n descriptor args value) as [other|s| |s|s];cbn -[resolve_memref_access record_store] in Es|-*;try contradiction;try (subst;reflexivity).
  destruct (resolve_memref_access _ _ _) as [offset|r| |r|r];cbn -[record_store];try reflexivity.
  rewrite (record_store_headers cfg ctx m n (view_allocation descriptor) offset (view_element descriptor) value (byte_memory_equiv_headers m n H)).
  destruct (record_store _ _ _ _ _ _ _) as [event|r| |r|r];cbn;reflexivity.
Qed.
Theorem traced_runtime_memref_load_equiv : forall iw cfg ctx m n source args,
  byte_memory_equiv m n -> traced_runtime_memref_load iw cfg ctx m source args=traced_runtime_memref_load iw cfg ctx n source args.
Proof.
  intros;unfold traced_runtime_memref_load.
  destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  rewrite (traced_memref_load_equiv iw cfg ctx m n view args H);reflexivity.
Qed.
Definition runtime_store_access_only iw cfg ctx memory source args value :=
  bind_execution (traced_runtime_memref_store iw cfg ctx memory source args value) (fun '(_,event)=>Returned (Some event)).
Theorem runtime_store_access_only_equiv : forall iw cfg ctx m n source args value,
  byte_memory_equiv m n -> runtime_store_access_only iw cfg ctx m source args value=runtime_store_access_only iw cfg ctx n source args value.
Proof.
  intros;unfold runtime_store_access_only,traced_runtime_memref_store.
  destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  destruct (runtime_store_value _ _) as [container|r| |r|r];cbn [bind_execution];try reflexivity.
  apply store_access_only_equiv;exact H.
Qed.
Theorem thread_access_equiv : forall iw cfg context control m n,
  byte_memory_equiv m n -> thread_access iw cfg context control m=thread_access iw cfg context control n.
Proof.
  intros iw cfg context [expected types region env continuation|] m n He;[|reflexivity].
  destruct region as [kind ids|instruction following];[reflexivity|]. destruct instruction;try reflexivity.
  - cbn [thread_access]. destruct (lookup_runtime_view _ _) as [descriptor|r| |r|r];cbn;try reflexivity.
    destruct (lookup_scalars _ _) as [args|r| |r|r];cbn;try reflexivity.
    rewrite (traced_runtime_memref_load_equiv iw cfg (execution_access_context context) m n descriptor args He). reflexivity.
  - cbn [thread_access]. destruct (lookup_runtime_view _ _) as [descriptor|r| |r|r];cbn;try reflexivity.
    destruct (lookup_binding _ _) as [datum|r| |r|r];cbn;try reflexivity.
    destruct (lookup_scalars _ _) as [args|r| |r|r];cbn;try reflexivity.
    apply runtime_store_access_only_equiv. exact He.
Qed.
Theorem step_collective_thread_equiv : forall settings capabilities thread m n next after,
  byte_memory_equiv m n -> step_collective_thread settings capabilities thread m=Returned (next,after) ->
  exists final,step_collective_thread settings capabilities thread n=Returned (next,final) /\ byte_memory_equiv after final.
Proof.
  intros settings capabilities [[context control] generation wait] m n next after He H.
  unfold step_collective_thread in H|-*;cbn -[check_bound_launch_context step_thread] in H|-*.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r];cbn -[step_thread] in H|-*;try discriminate.
  destruct wait as [wait|];[discriminate|].
  destruct control as [expected types region env continuation|].
  - destruct region as [kind ids|instruction following];cbn -[step_thread] in H|-*.
    + destruct (step_thread _ _ _ _ m) as [[active written]|r| |r|r] eqn:E;cbn -[step_thread] in H;try discriminate.
      inversion H;subst next after. destruct (step_thread_equiv _ _ _ _ _ n _ _ He E) as [final [Enew Hfinal]].
      rewrite Enew. exists final. auto.
    + destruct instruction;cbn -[step_thread] in H|-*.
      all: try (destruct (step_thread _ _ _ _ m) as [[active written]|r| |r|r] eqn:E;cbn -[step_thread] in H;try discriminate;
        inversion H;subst next after;destruct (step_thread_equiv _ _ _ _ _ n _ _ He E) as [final [Enew Hfinal]];
        rewrite Enew;exists final;auto).
      destruct (barrier_capabilities_check _ && barrier_declaration_check _);[|discriminate].
      destruct operands;[|discriminate]. inversion H;subst next after. exists n. auto.
  - destruct (step_thread _ _ _ _ m) as [[active written]|r| |r|r] eqn:E;cbn -[step_thread] in H;try discriminate.
    inversion H;subst next after. destruct (step_thread_equiv _ _ _ _ _ n _ _ He E) as [final [Enew Hfinal]].
    rewrite Enew. exists final. auto.
Qed.
Definition collective_state_equiv s t : Prop := collective_settings s=collective_settings t /\
  collective_capabilities s=collective_capabilities t /\ collective_threads s=collective_threads t /\
  byte_memory_equiv (collective_memory s) (collective_memory t) /\ collective_publications s=collective_publications t.
Theorem collective_state_equiv_refl : forall s,collective_state_equiv s s.
Proof. intros. repeat split;try reflexivity. apply byte_memory_equiv_refl. Qed.
Theorem collective_state_equiv_sym : forall s t,collective_state_equiv s t -> collective_state_equiv t s.
Proof. intros s t [Es [Ec [Et [Em Ep]]]]. repeat split;try congruence. apply byte_memory_equiv_sym. exact Em. Qed.
Theorem collective_state_equiv_trans : forall s t u,
  collective_state_equiv s t -> collective_state_equiv t u -> collective_state_equiv s u.
Proof.
  intros s t u [Es [Ec [Et [Em Ep]]]] [Fs [Fc [Ft [Fm Fp]]]]. repeat split;try congruence.
  eapply byte_memory_equiv_trans;eassumption.
Qed.
Theorem collective_action_equiv : forall action s t next,
  collective_state_equiv s t -> collective_action action s=Returned next ->
  exists final,collective_action action t=Returned final /\ collective_state_equiv next final.
Proof.
  intros [index|index] [settings capabilities threads m publications] [other_settings other_capabilities other_threads n other_publications] next
    [Es [Ec [Et [Em Ep]]]] H;cbn in Es,Ec,Et,Em,Ep;subst other_settings other_capabilities other_threads other_publications.
  - cbn [collective_action] in H|-*. unfold advance_collective in H|-*;cbn -[step_collective_thread] in H|-*.
    destruct (nth_error threads index) as [thread|] eqn:E;[|discriminate].
    destruct (step_collective_thread settings capabilities thread m) as [[after written]|r| |r|r] eqn:Eold;cbn in H;try discriminate.
    inversion H;subst next. destruct (step_collective_thread_equiv _ _ _ _ _ _ _ Em Eold) as [final [Enew Hfinal]].
    rewrite Enew. cbn. eexists. split;[reflexivity|]. unfold collective_state_equiv;cbn. repeat split;reflexivity || exact Hfinal.
  - cbn [collective_action] in H|-*. unfold release_block in H|-*;cbn in H|-*.
    destruct (nth_error threads index) as [thread|];[|discriminate]. destruct (collective_wait thread) as [wait|];[|discriminate].
    destruct (_ && _);[|discriminate]. destruct (forallb _ _);[|discriminate].
    inversion H;subst next. eexists. split;[reflexivity|]. unfold collective_state_equiv;cbn. repeat split;reflexivity || exact Em.
Qed.
Theorem action_events_equiv : forall action s t next final,
  collective_state_equiv s t -> collective_state_equiv next final -> action_events action s next=action_events action t final.
Proof.
  intros [index|index] s t next final [Es [Ec [Et [Em Ep]]]] [Fs [Fc [Ft [Fm Fp]]]].
  - cbn [action_events]. rewrite <- Es,<- Et.
    destruct (nth_error _ _) as [thread|];[|reflexivity]. rewrite (thread_access_equiv _ _ _ _ _ _ Em). reflexivity.
  - cbn [action_events]. rewrite Fp. reflexivity.
Qed.
Theorem traced_action_equiv : forall action s t next events,
  collective_state_equiv s t -> traced_action action s=Returned (next,events) ->
  exists final,traced_action action t=Returned (final,events) /\ collective_state_equiv next final.
Proof.
  intros action s t next events He H. unfold traced_action in H|-*.
  destruct (collective_action action s) as [after|r| |r|r] eqn:E;cbn in H;try discriminate.
  destruct (action_events action s after) as [recorded|r| |r|r] eqn:Er;cbn in H;try discriminate. inversion H;subst after recorded.
  destruct (collective_action_equiv _ _ _ _ He E) as [final [Efinal Hfinal]].
  rewrite Efinal. cbn. rewrite <- (action_events_equiv _ _ _ _ _ He Hfinal),Er. exists final. auto.
Qed.
Theorem run_trace_equiv : forall schedule s t next events,
  collective_state_equiv s t -> run_trace schedule s=Returned (next,events) ->
  exists final,run_trace schedule t=Returned (final,events) /\ collective_state_equiv next final.
Proof.
  intros schedule. induction schedule as [|action rest IH];intros s t next events He H;cbn in H|-*.
  - inversion H;subst. exists t. auto.
  - destruct (traced_action action s) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (traced_action_equiv _ _ _ _ _ He E) as [other [Eother Hother]]. rewrite Eother. cbn.
    destruct (run_trace rest middle) as [[after later]|r| |r|r] eqn:Et;cbn in H;try discriminate. inversion H;subst after events.
    destruct (IH middle other next later Hother Et) as [final [Efinal Hfinal]]. rewrite Efinal. exists final. auto.
Qed.
Theorem collective_finished_equiv : forall s t,collective_state_equiv s t -> (collective_finished s<->collective_finished t).
Proof. intros s t [Es [Ec [Et _]]]. unfold collective_finished. rewrite Et. reflexivity. Qed.
Theorem enabled_action_equiv : forall s t,collective_state_equiv s t -> (enabled_action s<->enabled_action t).
Proof.
  intros s t He. split;intros [action [next [events H]]].
  - destruct (traced_action_equiv _ _ _ _ _ He H) as [final [Efinal Hfinal]]. exists action,final,events. exact Efinal.
  - destruct (traced_action_equiv _ _ _ _ _ (collective_state_equiv_sym s t He) H) as [final [Efinal Hfinal]]. exists action,final,events. exact Efinal.
Qed.
Theorem maximal_finite_execution_equiv : forall initial other schedule next events,
  collective_state_equiv initial other -> maximal_finite_execution initial schedule next events ->
  exists final,maximal_finite_execution other schedule final events /\ collective_state_equiv next final.
Proof.
  intros initial other schedule next events He [Hrun Hmax]. destruct (run_trace_equiv _ _ _ _ _ He Hrun) as [final [Efinal Hfinal]].
  exists final. split;[split;[exact Efinal|]|exact Hfinal]. intros Henabled. apply Hmax. apply (proj2 (enabled_action_equiv next final Hfinal)). exact Henabled.
Qed.
Theorem reachable_collective_equiv : forall initial s other,
  reachable_collective initial s -> collective_state_equiv initial other ->
  exists final,reachable_collective other final /\ collective_state_equiv s final.
Proof.
  intros initial s other Hr. induction Hr;intros He.
  - exists other. split;[constructor|exact He].
  - destruct (IHHr He) as [middle [Hreachable Hmiddle]].
    destruct (traced_action_equiv _ _ _ _ _ Hmiddle H) as [final [Efinal Hfinal]].
    exists final. split;[eapply ReachAction;eassumption|exact Hfinal].
Qed.
Theorem collective_valid_equiv : forall s t,collective_state_equiv s t -> (collective_valid s<->collective_valid t).
Proof.
  intros s t [Es [Ec [Et [Em Ep]]]]. unfold collective_valid,interleaved_valid,project_collective;cbn -[pool_bound pool_owners].
  rewrite Es,Ec,Et. reflexivity.
Qed.
Theorem collective_local_safety_transport : forall s t,
  collective_state_equiv s t -> collective_local_safety s -> collective_local_safety t.
Proof.
  intros s t [Es [Ec [Et [Em Ep]]]] Hsafe index thread E Hw Hf. rewrite <- Et in E.
  destruct (Hsafe index thread E Hw Hf) as [after [written Estep]].
  destruct (step_collective_thread_equiv _ _ _ _ _ _ _ Em Estep) as [final [Efinal Hfinal]].
  exists after,final. rewrite <- Es,<- Ec. exact Efinal.
Qed.
Theorem collective_uniform_equiv : forall s t,
  collective_state_equiv s t -> (collective_uniform s<->collective_uniform t).
Proof. intros s t [Es [Ec [Et _]]]. unfold collective_uniform. rewrite Et. reflexivity. Qed.
Theorem collective_variant_equiv : forall s t,
  collective_state_equiv s t -> collective_variant s=collective_variant t.
Proof. intros s t [Es [Ec [Et _]]]. unfold collective_variant,collective_weight. rewrite Es,Et. reflexivity. Qed.
