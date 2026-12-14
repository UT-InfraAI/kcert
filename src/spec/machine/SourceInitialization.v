(** * Source initialization before inspected binary resources are available.
    This uses the existing decoder and invocation initializer. A proved bridge
    connects its successful results to resource-bound preparation. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import Interleaving Barrier AttributedInvocation LaunchCoverage CollectiveRank NormalizedInvocation.

Definition prepare_source_invocation target source selector input : execution_outcome prepared_invocation :=
  let iw:=launch_index_width (baseline_launch (selected_contract target)) in
  match decode_normalized_module iw source with Some module=>match select_decoded_kernel module selector with Some kernel=>
    if check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel)
      (decoded_function_attributions kernel) && function_launch_check kernel (input_shape input) then
      bind_execution (initialize_attributed_invocation (baseline_settings target (input_shape input))
        (baseline_barriers (selected_contract target)) (decoded_body (decoded_function_region kernel))
        (input_contexts input) (decoded_function_parameters kernel) (input_values input) (input_caller input)
        (decoded_function_attributions kernel) (input_instances input))
        (fun initial=>if initial_bindings_check iw kernel initial then
          Returned {|prepared_module:=module;prepared_kernel:=kernel;prepared_initial:=initial|}
          else Unsupported "runtime entry signature")
    else Unsupported "normalized target or launch assertions"
  | None=>Unsupported "normalized kernel symbol" end | None=>Unsupported "normalized module declaration" end.

Theorem prepare_source_invocation_origin : forall target source selector input prepared,
  prepare_source_invocation target source selector input=Returned prepared ->
  decode_normalized_module (launch_index_width (baseline_launch (selected_contract target))) source=Some (prepared_module prepared) /\
  select_decoded_kernel (prepared_module prepared) selector=Some (prepared_kernel prepared) /\
  check_target_program target (decoded_body (decoded_function_region (prepared_kernel prepared)))
    (decoded_function_parameters (prepared_kernel prepared)) (decoded_function_attributions (prepared_kernel prepared))=true /\
  function_launch_check (prepared_kernel prepared) (input_shape input)=true /\
  initialize_attributed_invocation (baseline_settings target (input_shape input)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (prepared_kernel prepared))) (input_contexts input)
    (decoded_function_parameters (prepared_kernel prepared)) (input_values input) (input_caller input)
    (decoded_function_attributions (prepared_kernel prepared)) (input_instances input)=Returned (prepared_initial prepared) /\
  initial_bindings_check (launch_index_width (baseline_launch (selected_contract target)))
    (prepared_kernel prepared) (prepared_initial prepared)=true.
Proof.
  intros target source selector input prepared H;unfold prepare_source_invocation in H.
  destruct (decode_normalized_module _ _) as [module|] eqn:Em;[|discriminate].
  destruct (select_decoded_kernel _ _) as [kernel|] eqn:Ek;[|discriminate].
  destruct (check_target_program _ _ _ _ && function_launch_check _ _) eqn:Eg;[|discriminate].
  destruct (initialize_attributed_invocation _ _ _ _ _ _ _ _ _) as [initial|r| |r|r] eqn:Ei;
    cbn -[initial_bindings_check] in H;try discriminate.
  destruct (initial_bindings_check _ _ _) eqn:Eb;[|discriminate].
  inversion H;subst;apply Bool.andb_true_iff in Eg as [Ht Hl];repeat split;assumption.
Qed.

Theorem prepare_source_bind : forall target source selector input dynamic digest receipt prepared,
  prepare_source_invocation target source selector input=Returned prepared ->
  check_target_request target (input_shape input) (decoded_function_attributions (prepared_kernel prepared)) dynamic
    (decoded_function_symbol (prepared_kernel prepared)) digest receipt=true ->
  prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared.
Proof.
  intros target source selector input dynamic digest receipt prepared Hp Hr.
  destruct (prepare_source_invocation_origin _ _ _ _ _ Hp) as [Em [Ek [Ht [Hl [Ei Eb]]]]].
  unfold prepare_normalized_invocation;rewrite Em,Ek,Ht,Hl,Hr;cbn [andb];rewrite Ei;cbn [bind_execution];rewrite Eb.
  destruct prepared;reflexivity.
Qed.
Theorem prepare_source_unbind : forall target source selector input dynamic digest receipt prepared,
  prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  prepare_source_invocation target source selector input=Returned prepared.
Proof.
  intros target source selector input dynamic digest receipt prepared H.
  unfold prepare_normalized_invocation in H;unfold prepare_source_invocation.
  destruct (decode_normalized_module _ _) as [module|];[|discriminate].
  destruct (select_decoded_kernel _ _) as [kernel|];[|discriminate].
  destruct (check_target_program _ _ _ _ && function_launch_check _ _) eqn:Eg;cbn [andb] in H;[|discriminate].
  destruct (check_target_request _ _ _ _ _ _ _);[exact H|discriminate].
Qed.
Theorem prepared_source_initial_valid : forall target source selector input prepared,
  prepare_source_invocation target source selector input=Returned prepared ->
  launch_pool_complete (prepared_initial prepared) /\ collective_positive (prepared_initial prepared).
Proof.
  intros target source selector input prepared Hp.
  destruct (prepare_source_invocation_origin _ _ _ _ _ Hp) as [_ [_ [_ [_ [Hi _]]]]].
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Hi) as [Hv _].
  split;[exact Hv|].
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Hi)
    as [_ [_ [_ [_ [arguments [participants [_ [_ [_ Hlaunch]]]]]]]]].
  destruct (initialize_full_launch_origin _ _ _ _ _ _ Hlaunch) as [Hb _].
  apply initialize_barriers_positive in Hb;exact Hb.
Qed.
