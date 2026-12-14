(** Readonly global input observations agree across physical lanes and
    blocks. Shuffles need no memory-fence effect for these observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR NormalizedTernaryDot ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport
 readonly.ReadonlyGlobalPrefixContext prefix.PurePrefix execution.IterationControl integer.SubgroupCapturedAddress integer.SubgroupSourceExecution integer.SubgroupInputSnapshot integer.SourceI32Fold integer.SourceI32Form
 integer.SourceTernaryFold integer.SourceTernaryIteration integer.SubgroupInputPositions.
Import ListNotations.
Theorem subgroup_prefix_global_context:forall instructions fuel cfg first second env memory,
 readonly_prefix_checkb instructions=true ->check_execution_context Index64 first=Returned tt ->
 check_execution_context Index64 second=Returned tt ->readonly_prefix_global_views instructions env ->
 subgroup_prefix_environment instructions fuel cfg first env memory=subgroup_prefix_environment instructions fuel cfg second env memory.
Proof.
 intros instructions fuel cfg first second env memory Checked First Second Global;unfold subgroup_prefix_environment.
 destruct(eval_instruction_prefix fuel Index64 cfg first instructions env memory)
 as[[remaining[local state]]| | | |]eqn:Run.
 { rewrite(checked_readonly_prefix_context_transport _ _ _ _ _ _ _ _ _ _ _ Checked First Second Global Run);reflexivity. }
 all:destruct(eval_instruction_prefix fuel Index64 cfg second instructions env memory)
  as[[remaining[local state]]| | | |]eqn:Other;try reflexivity;
  pose proof(checked_readonly_prefix_context_transport _ _ _ _ _ _ _ _ _ _ _ Checked Second First Global Other)as Replay;
  rewrite Run in Replay;discriminate.
Qed.
Theorem subgroup_source_bytes_global_context:forall count cfg first second memory descriptor base offset,
 view_space descriptor=GlobalSpace ->
 source_dot_read_bytes count cfg first memory descriptor base offset=source_dot_read_bytes count cfg second memory descriptor base offset.
Proof.
 induction count;intros;[reflexivity|cbn[source_dot_read_bytes]].
 rewrite(global_view_runtime_load_context Index64 cfg(execution_access_context first)(execution_access_context second)memory
  (MemrefBinding descriptor)[Bits Index(base+Z.of_nat offset)]ltac:(intros view Layout;injection Layout as <-;assumption)).
 rewrite(IHcount cfg first second memory descriptor base(S offset)H);reflexivity.
Qed.
Theorem subgroup_i32_observer_global_context:forall form fuel cfg first second parent induction index memory,
 readonly_prefix_checkb(source_i32_prefix form)=true ->check_execution_context Index64 first=Returned tt ->
 check_execution_context Index64 second=Returned tt ->
 (forall env,bind_runtime_values parent[induction;source_i32_carry form]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0]=Returned env ->
  readonly_prefix_global_views(source_i32_prefix form)env) ->
 observe_source_i32_term form fuel cfg first parent induction index memory=observe_source_i32_term form fuel cfg second parent induction index memory.
Proof.
 intros form fuel cfg first second parent induction index memory Checked First Second Global;unfold observe_source_i32_term.
 destruct(bind_runtime_values _ _ _)as[env| | | |];try reflexivity.
 pose proof(subgroup_prefix_global_context(source_i32_prefix form)fuel cfg first second env memory Checked First Second(Global _ eq_refl))as Same.
 unfold subgroup_prefix_environment in Same.
 destruct(eval_instruction_prefix fuel Index64 cfg first(source_i32_prefix form)env memory)as[[r[e m]]| | | |];
 destruct(eval_instruction_prefix fuel Index64 cfg second(source_i32_prefix form)env memory)as[[r'[e' m']]| | | |];
 try discriminate;try reflexivity;injection Same as <-;reflexivity.
Qed.
Theorem subgroup_ternary_observer_global_context:forall inputs prefix fuel cfg first second parent induction activation index memory,
 readonly_prefix_checkb prefix=true ->check_execution_context Index64 first=Returned tt ->
 check_execution_context Index64 second=Returned tt ->view_space activation=GlobalSpace ->
 (forall env,bind_runtime_values parent[induction;dot_accumulator inputs]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0]=Returned env ->readonly_prefix_global_views prefix env) ->
 observe_source_ternary_term inputs prefix fuel cfg first parent induction activation index memory=
 observe_source_ternary_term inputs prefix fuel cfg second parent induction activation index memory.
Proof.
 intros inputs prefix fuel cfg first second parent induction activation index memory Checked First Second Activation Global.
 unfold observe_source_ternary_term;destruct(bind_runtime_values _ _ _)as[env| | | |];try reflexivity.
 pose proof(subgroup_prefix_global_context prefix fuel cfg first second env memory Checked First Second(Global _ eq_refl))as Same.
 unfold subgroup_prefix_environment in Same.
 destruct(eval_instruction_prefix fuel Index64 cfg first prefix env memory)as[[r[e m]]| | | |];
 destruct(eval_instruction_prefix fuel Index64 cfg second prefix env memory)as[[r'[e' m']]| | | |];try discriminate;try reflexivity.
 injection Same as <-.
 destruct(e(dot_word inputs))as[[[ty word|]| | |]|];try reflexivity;destruct ty as[width|];try reflexivity;destruct width;try reflexivity.
 destruct(e(dot_index inputs))as[[[ty base|]| | |]|];try reflexivity;destruct ty;try reflexivity.
 rewrite(subgroup_source_bytes_global_context 16 cfg first second memory activation base 0 Activation);reflexivity.
Qed.
Theorem subgroup_epilogue_observer_global_context:forall ids fuel cfg first second env memory,
 readonly_prefix_checkb(I32SubgroupEpilogue.subgroup_epilogue_prefix ids)=true ->
 check_execution_context Index64 first=Returned tt ->check_execution_context Index64 second=Returned tt ->
 readonly_prefix_global_views(I32SubgroupEpilogue.subgroup_epilogue_prefix ids)env ->
 I32SubgroupEpilogue.observe_subgroup_epilogue ids fuel cfg first env memory=
 I32SubgroupEpilogue.observe_subgroup_epilogue ids fuel cfg second env memory.
Proof.
 intros ids fuel cfg first second env memory Checked First Second Global.
 pose proof(subgroup_prefix_global_context(I32SubgroupEpilogue.subgroup_epilogue_prefix ids)fuel cfg first second env memory Checked First Second Global)as Same.
 unfold subgroup_prefix_environment in Same;unfold I32SubgroupEpilogue.observe_subgroup_epilogue.
 destruct(eval_instruction_prefix fuel Index64 cfg first(I32SubgroupEpilogue.subgroup_epilogue_prefix ids)env memory)as[[r[e m]]| | | |];
 destruct(eval_instruction_prefix fuel Index64 cfg second(I32SubgroupEpilogue.subgroup_epilogue_prefix ids)env memory)as[[r'[e' m']]| | | |];
 try discriminate;try reflexivity;injection Same as <-;reflexivity.
Qed.

Theorem subgroup_checked_parameter_global_views:forall iw cfg signature schema values entries parameters env output instructions,
 InputContract.input_contract_valid iw cfg signature schema values entries ->IterationControl.parameter_environment parameters values env ->
 subgroup_parameter_read_views_checkb parameters output(readonly_prefix_views instructions)=true ->readonly_prefix_global_views instructions env.
Proof.
 intros iw cfg signature schema values entries parameters env output instructions Contract Parameters Checked.
 eapply checked_direct_parameter_global_views;[exact Contract|exact Parameters|].
 unfold direct_parameter_loadsb;apply forallb_forall;intros id Member.
 destruct(subgroup_parameter_read_views_checked _ _ _ Checked id Member)as[position[width[extent[Found Different]]]].
 rewrite Found;reflexivity.
Qed.
Theorem subgroup_pure_prefix_context:forall instructions first second env,
 check_execution_context Index64 first=Returned tt ->check_execution_context Index64 second=Returned tt ->
 forallb PurePrefix.pure_prefix_instruction instructions=true ->forallb readonly_prefix_primitiveb instructions=true ->
 PurePrefix.eval_pure_prefix Index64 first instructions env=PurePrefix.eval_pure_prefix Index64 second instructions env.
Proof.
 induction instructions as[|instruction following IH];intros first second env First Second Pure Readonly;[reflexivity|].
 cbn[forallb]in Pure,Readonly;apply Bool.andb_true_iff in Pure as[HeadPure TailPure];apply Bool.andb_true_iff in Readonly as[HeadReadonly TailReadonly].
 assert(Head:PurePrefix.eval_pure_instruction Index64 first instruction env=PurePrefix.eval_pure_instruction Index64 second instruction env).
 { destruct instruction;cbn[PurePrefix.pure_prefix_instruction]in HeadPure;
   cbn[readonly_prefix_primitiveb]in HeadReadonly;try discriminate;
   unfold PurePrefix.eval_pure_instruction;rewrite First,Second;reflexivity. }
 cbn[PurePrefix.eval_pure_prefix];rewrite Head.
 destruct(PurePrefix.eval_pure_instruction Index64 second instruction env)as[local| | | |];cbn[bind_execution];try reflexivity.
 apply IH;assumption.
Qed.
Theorem subgroup_parent_capture_context:forall syntax first second root group column,
 check_execution_context Index64 first=Returned tt ->check_execution_context Index64 second=Returned tt ->
 forallb PurePrefix.pure_prefix_instruction(SubgroupSourceExecution.source_row_prefix syntax)=true ->
 forallb PurePrefix.pure_prefix_instruction(SubgroupSourceExecution.source_column_prefix syntax)=true ->
 forallb readonly_prefix_primitiveb(SubgroupSourceExecution.source_row_prefix syntax)=true ->
 forallb readonly_prefix_primitiveb(SubgroupSourceExecution.source_column_prefix syntax)=true ->
 SubgroupCapturedAddress.subgroup_parent_capture syntax first root group column=
 SubgroupCapturedAddress.subgroup_parent_capture syntax second root group column.
Proof.
 intros syntax first second root group column First Second RowPure ColumnPure Row Column.
 unfold SubgroupCapturedAddress.subgroup_parent_capture,SubgroupSourceExecution.subgroup_source_capture.
 destruct(bind_fresh root(SubgroupSourceExecution.source_group syntax)(ScalarBinding(make_bits Index64 Index group)))as[entered| | | |];
 cbn[bind_execution];try reflexivity.
 rewrite(subgroup_pure_prefix_context _ _ _ _ First Second RowPure Row).
 destruct(PurePrefix.eval_pure_prefix Index64 second(SubgroupSourceExecution.source_row_prefix syntax)entered)as[row| | | |];
 cbn[bind_execution];try reflexivity.
 destruct(bind_fresh row(SubgroupSourceExecution.source_column syntax)(ScalarBinding(make_bits Index64 Index column)))as[parent| | | |];
 cbn[bind_execution];try reflexivity.
 apply subgroup_pure_prefix_context;assumption.
Qed.
