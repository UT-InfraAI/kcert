(** * A nonempty input family has derived completion, without a source-success premise. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Resources.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering KernelArguments FiniteMemory AttributedInvocation
 LaunchCoverage Progress CollectiveRank OperationalConfluence OwnershipFrontier PhaseSchedule.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.machine Require Import PhaseAdmission NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.profiles.a100_v0 Require Import Minimum.
From Kcert.Test.ir Require Import BarrierRegression InvocationRegression LaunchCoverageRegression ResourceRegression BaselineRegression NormalizedStructuredRegression NormalizedDeclarationsRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Definition target:=a100_default_target "family-test-device".
Definition selector:={|selector_module:="device";selector_function:="kernel"|}.
Definition source:=root None [("gpu.container_module",UnitDeclaration)] [GpuModuleItem (gpu_module "device" []
 [simple_function "gpu.func" "kernel" [(0%nat,NormalizedInteger 32 Signless)] [] [] [] kernel_attrs
 (region [(0%nat,NormalizedInteger 32 Signless)] (ending "gpu.return" []))])].
Definition input value : normalized_invocation_input := {|input_shape:=InvocationRegression.single;
 input_contexts:=InvocationRegression.contexts InvocationRegression.single;input_values:=[ScalarBinding (Bits (Integer W32) value)];input_caller:=[];input_instances:=[]|}.
Definition receipt:=BaselineRegression.receipt (a100_selection "family-test-device") "kernel" "family-binary" ResourceRegression.two_thread.
Definition prepare value:=prepare_normalized_invocation target source selector (input value) 0 "family-binary" receipt.
Definition environment value:=argument_environment [{|argument_identity:=0;argument_type:=ScalarType (Integer W32);argument_binding:=ScalarBinding (Bits (Integer W32) value)|}].
Definition context:=participant_context (grid_participant InvocationRegression.single (xyz 0 0 0) (xyz 0 0 0)).
Definition thread value:=start_collective (start_thread {|seed_context:=context;seed_body:=RegionEnd ReturnExit [];seed_environment:=environment value|}).
Definition initial value : barrier_state :={|collective_settings:=baseline_settings target InvocationRegression.single;
 collective_capabilities:=baseline_barriers (selected_contract target);collective_threads:=[thread value];collective_memory:=listed_memory [];collective_publications:=[]|}.
Definition finished value:=with_collective (initial value) [{|collective_thread:={|thread_context:=context;thread_state:=ThreadFinished|};collective_generation:=0;collective_wait:=None|}] (listed_memory []) [].
Lemma preparation_exists : forall value,value_well_formed Index64 (Bits (Integer W32) value) ->
 exists prepared,prepare value=Returned prepared /\ prepared_initial prepared=initial value.
Proof.
 intros value Hvalue;apply value_wfb_spec in Hvalue.
 unfold prepare,prepare_normalized_invocation;cbv -[value_wfb].
 rewrite Hvalue;cbv -[value_wfb];rewrite ?Hvalue;cbv -[value_wfb].
 eexists;split;reflexivity.
Qed.
Definition checkpoints value:=[initial value;finished value].
Lemma checkpoint_step : forall value state action next events,
 In state (checkpoints value) -> traced_action action state=Returned (next,events) ->
 In next (checkpoints value) /\ events=[].
Proof.
 intros value state [index|index] next events Hin H.
 all:destruct Hin as [E|[E|[]]];subst state;destruct index as [|index].
 all:try (unfold traced_action,collective_action,advance_collective,release_block in H;cbn in H;rewrite nth_error_nil in H;discriminate).
 all:vm_compute in H;try discriminate.
 all:inversion H;subst;split.
 all:first [right;left;reflexivity|reflexivity].
Qed.
Lemma reachable_checkpoint : forall value state,reachable_collective (initial value) state -> In state (checkpoints value).
Proof. intros value state H;induction H;[left;reflexivity|exact (proj1 (checkpoint_step value _ _ _ _ IHreachable_collective H0))]. Qed.
Lemma checkpoint_safe : forall value state,In state (checkpoints value) -> collective_local_safety state.
Proof.
 intros value state [E|[E|[]]];subst state;intros [|index] t Et Hw Hf;cbn in Et;try (rewrite nth_error_nil in Et;discriminate).
 all:inversion Et;subst t;clear Et.
 all:try (exfalso;apply Hf;reflexivity).
 all:eexists _,_;vm_compute;reflexivity.
Qed.
Lemma checkpoint_uniform : forall value state,In state (checkpoints value) -> collective_uniform state.
Proof. intros value state [E|[E|[]]];subst state;intros t wait [Et|[]] Hw;subst t;discriminate. Qed.
Lemma checkpoint_layouts : forall value state,In state (checkpoints value) -> state_layouts_valid state.
Proof.
 intros value state [E|[E|[]]];subst state;constructor.
 all:try constructor.
 intros id descriptor H;unfold environment,argument_environment,lookup_argument in H;cbn in H;destruct (Nat.eqb id 0);discriminate.
Qed.
Lemma actual_trace_silent : forall value schedule state next events,
 In state (checkpoints value) -> run_trace schedule state=Returned (next,events) -> events=[].
Proof.
 intros value schedule;induction schedule as [|action rest IH];intros state next events Hin H;cbn in H.
 - inversion H;reflexivity.
 - destruct (traced_action action state) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
   destruct (run_trace rest middle) as [[final later]|r| |r|r] eqn:Er;cbn in H;try discriminate.
   inversion H;subst;destruct (checkpoint_step value _ _ _ _ Hin E) as [Hm Ef].
   rewrite Ef,(IH _ _ _ Hm Er);reflexivity.
Qed.
Definition certificate value prepared (Eprepare:prepare value=Returned prepared) (Einitial:prepared_initial prepared=initial value) : phase_source_certificate (initial value).
Proof.
 pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Eprepare) as Horigin.
 pose proof (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Horigin) as [Hv [Hp _]]. rewrite Einitial in Hv,Hp.
 refine (ownership_phase_certificate (initial value) (fun _ _ _=>SharedReadPermission) Hp (proj1 Hv) _ _ _ _ _).
 - intros state Hr;exact (checkpoint_safe value state (reachable_checkpoint value state Hr)).
 - intros state Hr;exact (checkpoint_uniform value state (reachable_checkpoint value state Hr)).
 - intros state Hr index next events E access Hin.
   pose proof (proj2 (checkpoint_step value _ _ _ _ (reachable_checkpoint value state Hr) E)) as Ee;rewrite Ee in Hin;contradiction.
 - intros state Hr;exact (checkpoint_layouts value state (reachable_checkpoint value state Hr)).
 - intros schedule final events E;rewrite (actual_trace_silent value schedule _ _ _ (or_introl eq_refl) E).
   apply check_phase_ordered_trace_spec;reflexivity.
Defined.
Definition contract actual:=exists value,value_well_formed Index64 (Bits (Integer W32) value) /\ actual=input value.
Definition family : admitted_source_family target source selector 0 "family-binary" receipt contract.
Proof.
 constructor.
 - exists (input 0);exists 0%Z;split;[apply value_wfb_spec;vm_compute;reflexivity|reflexivity].
 - intros actual [value [Hv ->]];destruct (preparation_exists value Hv) as [prepared [Ep Ei]];exists prepared;exact Ep.
 - intros actual prepared [value [Hv ->]] Ep;change (prepare value=Returned prepared) in Ep.
   destruct (preparation_exists value Hv) as [checked [Ec Ei]]. rewrite Ep in Ec;inversion Ec;subst checked.
   rewrite Ei;exact (certificate value prepared Ep Ei).
Defined.
Example arbitrary_canonical_i32_arguments_have_a_complete_execution : forall value,
 value_well_formed Index64 (Bits (Integer W32) value) -> exists prepared schedule final events,
 prepare value=Returned prepared /\
 execute_normalized_invocation (collective_variant (prepared_initial prepared)) target source selector (input value) 0 "family-binary" receipt=
 Returned (schedule,(retire_invocation final [],events)) /\ collective_finished final.
Proof.
 intros value Hv;assert (Hcontract:contract (input value)) by (exists value;auto).
 destruct (a100_minimum_family_complete _ _ _ _ _ _ _ family _ Hcontract)
 as [prepared [schedule [final [events [Ep [Ho [Ee [Er [Hf Hall]]]]]]]]].
 exists prepared,schedule,final,events;split;[exact Ep|];split;[exact Ee|exact Hf].
Qed.
Example the_source_contract_accepts_more_than_one_argument : contract (input 0) /\ contract (input 4294967295).
Proof. split;[exists 0%Z|exists 4294967295%Z];split;try reflexivity;apply value_wfb_spec;vm_compute;reflexivity. Qed.

Print Assumptions family.
Print Assumptions arbitrary_canonical_i32_arguments_have_a_complete_execution.
