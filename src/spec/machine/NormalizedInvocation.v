(** * Exact normalized kernel selection and target-bound initialization *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR StaticTypes StaticStructured NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace FiniteMemory StaticAttributions
  AttributedInvocation LaunchCoverage CollectiveRank.
Import ListNotations.
Open Scope string_scope.
Record kernel_selector := { selector_module:string;selector_function:string }.
Fixpoint lookup_decoded_gpu_module items name := match items with []=>None | DecodedGpuItem module::rest=>
  if String.eqb name (decoded_gpu_symbol module) then Some module else lookup_decoded_gpu_module rest name
| _::rest=>lookup_decoded_gpu_module rest name end.
Fixpoint lookup_decoded_function functions name := match functions with []=>None | function::rest=>
  if String.eqb name (decoded_function_symbol function) then Some function else lookup_decoded_function rest name end.
Lemma lookup_decoded_gpu_member : forall items name module,
  lookup_decoded_gpu_module items name=Some module -> In (DecodedGpuItem module) items /\ decoded_gpu_symbol module=name.
Proof.
  induction items as [|[function|head] rest IH];intros name module H;cbn in H;try discriminate.
  - destruct (IH _ _ H) as [Hin E];split;[right;exact Hin|exact E].
  - destruct (String.eqb name (decoded_gpu_symbol head)) eqn:E.
    + inversion H;subst;apply String.eqb_eq in E;split;[left;reflexivity|symmetry;exact E].
    + destruct (IH _ _ H) as [Hin Eq];split;[right;exact Hin|exact Eq].
Qed.
Lemma lookup_decoded_function_member : forall functions name function,
  lookup_decoded_function functions name=Some function -> In function functions /\ decoded_function_symbol function=name.
Proof.
  induction functions as [|head rest IH];intros name function H;cbn in H;[discriminate|].
  destruct (String.eqb name (decoded_function_symbol head)) eqn:E.
  - inversion H;subst;apply String.eqb_eq in E;split;[left;reflexivity|symmetry;exact E].
  - destruct (IH _ _ H) as [Hin Eq];split;[right;exact Hin|exact Eq].
Qed.
Lemma paired_member_right : forall A B (R:A->B->Prop) sources targets target,
  Forall2 R sources targets -> In target targets -> exists source,In source sources /\ R source target.
Proof.
  intros A B R sources targets target H;induction H;intros Hin;[contradiction|].
  destruct Hin as [E|Hin];[subst y;exists x;split;[left;reflexivity|exact H]|].
  destruct (IHForall2 Hin) as [source [Hs Hr]];exists source;split;[right;exact Hs|exact Hr].
Qed.
Definition select_decoded_kernel module selector := match lookup_decoded_gpu_module (decoded_module_items module) (selector_module selector) with
| Some gpu=>lookup_decoded_function (decoded_gpu_functions gpu) (selector_function selector) | None=>None end.
Definition selected_kernel_corresponds iw source module selector kernel : Prop :=
  normalized_module_corresponds iw source module /\ exists gpu_source gpu function_source,
    In (GpuModuleItem gpu_source) (module_items source) /\
    normalized_gpu_module_corresponds iw gpu_source gpu /\ decoded_gpu_symbol gpu=selector_module selector /\
    In function_source (gpu_module_functions gpu_source) /\ normalized_function_corresponds iw function_source kernel /\
    decoded_function_role kernel=KernelFunction /\ decoded_function_symbol kernel=selector_function selector.
Lemma module_children_correspond : forall iw source module,
  normalized_module_corresponds iw source module -> Forall2 (normalized_module_item_corresponds iw) (module_items source) (decoded_module_items module).
Proof. intros iw source module H;destruct H;cbn;assumption. Qed.
Lemma gpu_functions_correspond : forall iw source module,
  normalized_gpu_module_corresponds iw source module -> Forall2 (scoped_function_corresponds iw KernelFunction) (gpu_module_functions source) (decoded_gpu_functions module).
Proof. intros iw source module H;destruct H;cbn;assumption. Qed.
Theorem select_decoded_kernel_sound : forall iw source module selector kernel,
  normalized_module_corresponds iw source module -> select_decoded_kernel module selector=Some kernel ->
  selected_kernel_corresponds iw source module selector kernel.
Proof.
  intros iw source module selector kernel Hmodule Hselect;split;[exact Hmodule|].
  unfold select_decoded_kernel in Hselect.
  destruct (lookup_decoded_gpu_module _ _) as [gpu|] eqn:Eg;[|discriminate].
  destruct (lookup_decoded_gpu_member _ _ _ Eg) as [Hin Egname].
  destruct (paired_member_right _ _ _ _ _ _ (module_children_correspond _ _ _ Hmodule) Hin) as [item [Hi Hitem]].
  inversion Hitem as [|gpu_source other Hgpu];subst other;subst item;clear Hitem.
  destruct (lookup_decoded_function_member _ _ _ Hselect) as [Hfunction Hname].
  destruct (paired_member_right _ _ _ _ _ _ (gpu_functions_correspond _ _ _ Hgpu) Hfunction) as [function_source [Hfsource [Hfc Hrole]]].
  exists gpu_source,gpu,function_source;split;[exact Hi|];split;[exact Hgpu|];split;[exact Egname|].
  split;[exact Hfsource|];split;[exact Hfc|];split;[exact Hrole|exact Hname].
Qed.
Definition optional_launch_sizeb known actual := match known with None=>true | Some size=>dimensions_eqb size actual end.
Definition optional_launch_size (known:option dimensions) (actual:dimensions) : Prop := match known with None=>True | Some size=>size=actual end.
Lemma optional_launch_sizeb_spec : forall known actual,optional_launch_sizeb known actual=true <-> optional_launch_size known actual.
Proof. intros [known|] actual;cbn;[apply dimensions_eqb_spec|tauto]. Qed.
Definition function_launch_check kernel shape :=
  optional_launch_sizeb (property_known_block (decoded_function_properties kernel)) (launch_block shape) &&
  optional_launch_sizeb (property_known_grid (decoded_function_properties kernel)) (launch_grid shape).
Definition function_launch_valid kernel shape : Prop :=
  optional_launch_size (property_known_block (decoded_function_properties kernel)) (launch_block shape) /\
  optional_launch_size (property_known_grid (decoded_function_properties kernel)) (launch_grid shape).
Lemma function_launch_check_spec : forall kernel shape,function_launch_check kernel shape=true <-> function_launch_valid kernel shape.
Proof. intros;unfold function_launch_check,function_launch_valid;rewrite Bool.andb_true_iff,!optional_launch_sizeb_spec;tauto. Qed.
Record normalized_invocation_input := {
  input_shape:launch_shape;input_contexts:list launch_context;input_values:list runtime_binding;
  input_caller:list allocation_entry;input_instances:list attribution_instance;
}.
Fixpoint check_entry_environment iw ids types (env:runtime_environment) := match ids,types with
| [],[]=>true | id::ids,ty::types=>match env id with Some binding=>runtime_binding_check iw ty binding && check_entry_environment iw ids types env | None=>false end
| _,_=>false end.
Definition entry_environment_typed iw ids types (env:runtime_environment) : Prop :=
  Forall2 (fun id ty=>exists binding,env id=Some binding /\ runtime_binding_check iw ty binding=true) ids types.
Lemma check_entry_environment_spec : forall iw ids types env,
  check_entry_environment iw ids types env=true <-> entry_environment_typed iw ids types env.
Proof.
  intros iw ids;induction ids as [|id ids IH];intros [|ty types] env;cbn [check_entry_environment];unfold entry_environment_typed in *.
  - split;[intros;constructor|intros;reflexivity].
  - split;[discriminate|intros H;inversion H].
  - split;[discriminate|intros H;inversion H].
  - destruct (env id) as [binding|] eqn:E.
    + rewrite Bool.andb_true_iff,IH;split.
      * intros [Hb Hrest];constructor;[exists binding;auto|exact Hrest].
      * intros H;inversion H as [|id' ty' ids' types' Hhead Htail];subst;destruct Hhead as [value [Ev Hv]];rewrite E in Ev;inversion Ev;subst;auto.
    + split;[discriminate|intros H;inversion H as [|id' ty' ids' types' Hhead Htail];subst;destruct Hhead as [value [Ev Hv]];rewrite E in Ev;discriminate].
Qed.
Definition initial_thread_binding_check iw kernel thread := match thread_state (collective_thread thread) with
| ThreadRunning _ _ _ env _=>check_entry_environment iw (decoded_argument_ids (decoded_function_region kernel))
    (decoded_argument_types (decoded_function_region kernel)) env | ThreadFinished=>false end.
Definition initial_thread_bindings_typed iw kernel thread : Prop := exists expected returns body env continuation,
  thread_state (collective_thread thread)=ThreadRunning expected returns body env continuation /\
  entry_environment_typed iw (decoded_argument_ids (decoded_function_region kernel)) (decoded_argument_types (decoded_function_region kernel)) env.
Lemma initial_thread_binding_check_spec : forall iw kernel thread,
  initial_thread_binding_check iw kernel thread=true <-> initial_thread_bindings_typed iw kernel thread.
Proof.
  intros iw kernel thread;unfold initial_thread_binding_check,initial_thread_bindings_typed.
  destruct (thread_state (collective_thread thread)) as [expected returns body env continuation|] eqn:E.
  - rewrite check_entry_environment_spec;split.
    + intros H;exists expected,returns,body,env,continuation;auto.
    + intros [expected' [returns' [body' [env' [continuation' [Eq Htyped]]]]]];inversion Eq;subst;exact Htyped.
  - split;[discriminate|intros [expected [returns [body [env [continuation [Eq Htyped]]]]]];discriminate].
Qed.
Definition initial_bindings_check iw kernel initial := forallb (initial_thread_binding_check iw kernel) (collective_threads initial).
Lemma initial_bindings_check_spec : forall iw kernel initial,
  initial_bindings_check iw kernel initial=true <-> Forall (initial_thread_bindings_typed iw kernel) (collective_threads initial).
Proof. intros;unfold initial_bindings_check;apply forallb_Forall_spec;apply initial_thread_binding_check_spec. Qed.
Record prepared_invocation := { prepared_module:decoded_module;prepared_kernel:decoded_function;prepared_initial:barrier_state }.
Definition prepare_normalized_invocation target source selector input dynamic digest receipt : execution_outcome prepared_invocation :=
  let iw:=launch_index_width (baseline_launch (selected_contract target)) in
  match decode_normalized_module iw source with Some module=>match select_decoded_kernel module selector with Some kernel=>
    if check_target_program target (decoded_body (decoded_function_region kernel)) (decoded_function_parameters kernel) (decoded_function_attributions kernel) && function_launch_check kernel (input_shape input) &&
      check_target_request target (input_shape input) (decoded_function_attributions kernel) dynamic (decoded_function_symbol kernel) digest receipt then
      bind_execution (initialize_attributed_invocation (baseline_settings target (input_shape input)) (baseline_barriers (selected_contract target))
        (decoded_body (decoded_function_region kernel)) (input_contexts input) (decoded_function_parameters kernel) (input_values input)
        (input_caller input) (decoded_function_attributions kernel) (input_instances input))
        (fun initial=>if initial_bindings_check iw kernel initial then Returned {|prepared_module:=module;prepared_kernel:=kernel;prepared_initial:=initial|} else Unsupported "runtime entry signature")
    else Unsupported "normalized target, launch assertions, or resource request"
  | None=>Unsupported "normalized kernel symbol" end | None=>Unsupported "normalized module declaration" end.
Definition prepared_invocation_origin target source selector input dynamic digest receipt prepared : Prop :=
  let iw:=launch_index_width (baseline_launch (selected_contract target)) in
  decode_normalized_module iw source=Some (prepared_module prepared) /\
  selected_kernel_corresponds iw source (prepared_module prepared) selector (prepared_kernel prepared) /\
  target_program_valid target (decoded_body (decoded_function_region (prepared_kernel prepared))) (decoded_function_parameters (prepared_kernel prepared)) (decoded_function_attributions (prepared_kernel prepared)) /\ function_launch_valid (prepared_kernel prepared) (input_shape input) /\
  target_request_valid target (input_shape input) (decoded_function_attributions (prepared_kernel prepared)) dynamic
    (decoded_function_symbol (prepared_kernel prepared)) digest receipt /\
  initialize_attributed_invocation (baseline_settings target (input_shape input)) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (prepared_kernel prepared))) (input_contexts input)
    (decoded_function_parameters (prepared_kernel prepared)) (input_values input) (input_caller input)
    (decoded_function_attributions (prepared_kernel prepared)) (input_instances input)=Returned (prepared_initial prepared) /\
  initial_bindings_check iw (prepared_kernel prepared) (prepared_initial prepared)=true.
Theorem prepare_normalized_invocation_sound : forall target source selector input dynamic digest receipt prepared,
  prepare_normalized_invocation target source selector input dynamic digest receipt=Returned prepared ->
  prepared_invocation_origin target source selector input dynamic digest receipt prepared.
Proof.
  intros target source selector input dynamic digest receipt prepared H;unfold prepare_normalized_invocation in H.
  destruct (decode_normalized_module _ _) as [module|] eqn:Em;[|discriminate]. destruct (select_decoded_kernel _ _) as [kernel|] eqn:Ek;[|discriminate].
  destruct (check_target_program _ _ _ _ && function_launch_check _ _ && check_target_request _ _ _ _ _ _ _) eqn:E;[|discriminate].
  destruct (initialize_attributed_invocation _ _ _ _ _ _ _ _ _) as [initial|r| |r|r] eqn:Ei;cbn -[initial_bindings_check] in H;try discriminate.
  destruct (initial_bindings_check _ _ _) eqn:Ebindings;[|discriminate].
  inversion H;subst;clear H;unfold prepared_invocation_origin;cbn;repeat rewrite Bool.andb_true_iff in E;destruct E as [[Ef El] Et].
  split;[exact Em|]. split;[apply select_decoded_kernel_sound;[apply decode_normalized_module_sound;exact Em|exact Ek]|].
  split;[apply check_target_program_spec;exact Ef|]. split;[apply function_launch_check_spec;exact El|].
  split;[apply check_target_request_spec;exact Et|]. split;[exact Ei|exact Ebindings].
Qed.
Theorem prepared_invocation_initial_valid : forall target source selector input dynamic digest receipt prepared,
  prepared_invocation_origin target source selector input dynamic digest receipt prepared ->
  launch_pool_complete (prepared_initial prepared) /\ collective_positive (prepared_initial prepared) /\
  collective_settings (prepared_initial prepared)=baseline_settings target (input_shape input) /\
  collective_memory (prepared_initial prepared)=listed_memory (invocation_entries (input_caller input) (input_instances input)).
Proof.
  intros target source selector input dynamic digest receipt prepared H;destruct H as [_ [_ [_ [_ [_ [Hi Hbindings]]]]]].
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Hi) as [Hv [Es [Em Hrest]]].
  split;[exact Hv|]. split;[|auto].
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Hi) as [_ [_ [_ [_ [arguments [participants [_ [_ [_ Hlaunch]]]]]]]]].
  destruct (initialize_full_launch_origin _ _ _ _ _ _ Hlaunch) as [Hb _]. apply initialize_barriers_positive in Hb;exact Hb.
Qed.
Theorem prepared_invocation_typed : forall target source selector input dynamic digest receipt prepared,
  prepared_invocation_origin target source selector input dynamic digest receipt prepared ->
  region_typed (launch_index_width (baseline_launch (selected_contract target)))
    (decoded_local_environment (decoded_function_region (prepared_kernel prepared))) ReturnExit []
    (decoded_body (decoded_function_region (prepared_kernel prepared))).
Proof.
  intros target source selector input dynamic digest receipt prepared H;destruct H as [_ [[Hmodule [gpu_source [gpu [function_source [_ [_ [_ [_ [Hfunction [Hrole Hname]]]]]]]]]] _]].
  pose proof (normalized_function_typed _ _ _ Hfunction) as Ht.
  rewrite (normalized_kernel_returns_void _ _ _ Hfunction Hrole) in Ht;exact Ht.
Qed.
