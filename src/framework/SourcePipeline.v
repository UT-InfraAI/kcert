(** Ordered composition of checked exact source stages over one caller memory.
    Every stage's read regions are initialized at setup. Source execution can
    change their values but cannot invalidate later contracts. Private buffers
    may therefore be initialized once, outside resident launch timing. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission base.InitializationEvidence
  memory.InitializedCallerTransport.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement.
Import ListNotations.

Inductive source_pipeline_argument :=
 | PipelineArgument (position:nat)
 | PipelineIndex (value:Z).
Fixpoint bind_pipeline_arguments bindings (values:list runtime_binding) : option(list runtime_binding) :=
 match bindings with
 |[]=>Some []
 |binding::rest=>match (match binding with
     |PipelineArgument position=>nth_error values position
     |PipelineIndex value=>Some(ScalarBinding(Bits Index value)) end),
     bind_pipeline_arguments rest values with
   |Some value,Some following=>Some(value::following)|_,_=>None end end.
Record source_pipeline_component target := {
 pipeline_session:source_session target;
 pipeline_handle:source_handle target pipeline_session;
 pipeline_arguments:list source_pipeline_argument;
 pipeline_native_dimensions:option (Z*Z); (* requested native (grid, block) for a retained serial reference *)
}.
Definition make_source_pipeline_component target session (handle:source_handle target session) arguments :=
 {|pipeline_session:=session;pipeline_handle:=handle;pipeline_arguments:=arguments;pipeline_native_dimensions:=None|}.
Definition with_pipeline_native_dimensions target (component:source_pipeline_component target) dimensions :=
 {|pipeline_session:=pipeline_session _ component;pipeline_handle:=pipeline_handle _ component;
   pipeline_arguments:=pipeline_arguments _ component;pipeline_native_dimensions:=dimensions|}.
Fixpoint source_pipeline_arguments target (components:list(source_pipeline_component target)) values :=
 match components with
 |[]=>Some []
 |component::rest=>match bind_pipeline_arguments(pipeline_arguments _ component)values,
     source_pipeline_arguments target rest values with
   |Some arguments,Some following=>Some(arguments::following)|_,_=>None end end.
Definition pipeline_original_stage target (component:source_pipeline_component target) :=
 SerialSourceStage (session_admission _ (pipeline_session _ component)).
Definition pipeline_current_stage target (component:source_pipeline_component target) :=
 stage_checked _ _ _ _ _ (pipeline_handle _ component).
Definition pipeline_component_callers target component values entries :=
 source_stage_callers target _ _ _ (pipeline_original_stage target component) (serial_input values entries).
Definition pipeline_component_outcome target (candidate:bool) component values entries memory :=
 if candidate then source_stage_outcome target _ _ _ (pipeline_current_stage target component)
   (serial_input values entries) memory
 else source_stage_outcome target _ _ _ (pipeline_original_stage target component)
   (serial_input values entries) memory.
Fixpoint source_pipeline_callers target (components:list(source_pipeline_component target))
    (values:list(list runtime_binding)) entries : Prop :=
 match components,values with
 |[],[]=>True
 |component::rest,arguments::following=>pipeline_component_callers target component arguments entries /\
     source_pipeline_callers target rest following entries
 |_,_=>False end.
Fixpoint source_pipeline_check_evidence target (components:list(source_pipeline_component target))
    (values:list(list runtime_binding)) entries (evidence:initialization_evidence entries) :=
 match components,values with
 |[],[]=>true
 |component::rest,arguments::following=>
     source_api_input_check_evidence target (pipeline_session _ component) (pipeline_handle _ component)
       arguments entries evidence && source_pipeline_check_evidence target rest following entries evidence
 |_,_=>false end.

Theorem source_pipeline_check_sound : forall target components values entries evidence,
 source_pipeline_check_evidence target components values entries evidence=true ->
 source_pipeline_callers target components values entries.
Proof.
 intros target components;induction components as[|component rest IH];intros[|arguments following]entries evidence Check;
 try discriminate;[exact I|].
 cbn[source_pipeline_check_evidence]in Check;apply Bool.andb_true_iff in Check as[First Rest].
 cbn[source_pipeline_callers];split;[|eapply IH;exact Rest].
 unfold source_api_input_check_evidence in First;apply Bool.andb_true_iff in First as[Contract Globals].
 apply checked_input_contract_evidence in Contract.
 unfold pipeline_component_callers,pipeline_original_stage.
 apply(proj2(source_stage_same_signature _ _ _ _ _
   (SerialSourceStage(session_admission _ (pipeline_session _ component)))
   (pipeline_current_stage target component)
   (stage_parameters _ _ _ _ _ (pipeline_handle _ component)) (serial_input arguments entries))).
 exists arguments,entries;split;[reflexivity|];split;assumption.
Qed.

Theorem pipeline_callers_refresh : forall target components values entries memory,
 source_pipeline_callers target components values entries ->
 memory_initialized_extension (listed_memory entries) memory ->
 source_pipeline_callers target components values (refreshed_entries memory entries).
Proof.
 intros target components;induction components as[|component rest IH];intros[|arguments following]entries memory Valid Extension;
 try contradiction;[exact I|].
 destruct Valid as[First Rest];split;[|eapply IH;eassumption].
 destruct First as[actual[caller[Equal[Contract Globals]]]];injection Equal as Values Entries;subst actual caller.
 exists arguments,(refreshed_entries memory entries);split;[reflexivity|];split.
 - eapply input_contract_initialized_refresh;eassumption.
 - rewrite refreshed_globals;exact Globals.
Qed.

Lemma caller_result_initialized_extension : forall values entries memory,
 memory_initialized_extension (listed_memory entries) memory ->
 memory_initialized_extension (listed_memory entries) (caller_result (serial_input values entries) memory).
Proof.
 intros values entries memory Extension id;unfold caller_result;cbn[serial_input input_caller].
 destruct(existsb(fun entry=>PeanoNat.Nat.eqb id(entry_identity entry))entries)eqn:Present;[apply Extension|].
 destruct(listed_memory entries id)as[allocation|]eqn:Lookup;[|exact I].
 destruct(lookup_allocation_entry _ _ _ Lookup)as[entry[Member[Identity Allocation]]].
 assert(TruePresent:existsb(fun entry=>PeanoNat.Nat.eqb id(entry_identity entry))entries=true).
 { apply existsb_exists;exists entry;split;[exact Member|apply Nat.eqb_eq;symmetry;exact Identity]. }
 rewrite TruePresent in Present;discriminate.
Qed.

Theorem pipeline_original_initialized_extension : forall target component values entries memory,
 pipeline_component_callers target component values entries ->
 pipeline_component_outcome target false component values entries memory ->
 memory_initialized_extension (listed_memory entries) memory.
Proof.
 intros target component values entries memory Caller Outcome.
 destruct Caller as[actual[caller[Equal[Contract Globals]]]];injection Equal as Values Entries;subst actual caller.
 pose(session:=pipeline_session _ component).
 pose(initial:=session_admission target session).
 assert(Length:List.length(decoded_function_parameters(serial_plan_kernel _ _ _ _
   (serial_source_plan _ _ _ _ initial)))=List.length values).
 { destruct Contract as[Types _];pose proof(Forall2_length Types)as Length;rewrite length_map in Length;exact Length. }
 destruct(attach_arguments_complete _ _ Length)as[arguments Attached].
 destruct(serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ initial))
   as[_[_[_[_[_[_[_[_[Launch _]]]]]]]]].
 destruct(source_execution_total _ _ _ _ _
   (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ initial)) _ _ _ _ Contract Attached
   (serial_execution_context_checked _ Launch))as[final[Execute Extension]].
 pose proof(serial_stage_outcome_matches_evaluation _ _ _ _ initial _ _ _ _ _ _
   Contract Globals Attached Execute Outcome)as Equal.
 eapply memory_initialized_extension_trans.
 - apply caller_result_initialized_extension;exact Extension.
 - apply initialized_extension_equiv;exact Equal.
Qed.

Theorem pipeline_component_exact : forall target component values entries memory,
 pipeline_component_callers target component values entries ->
 pipeline_component_outcome target true component values entries memory ->
 pipeline_component_outcome target false component values entries memory.
Proof.
 intros target component values entries memory Caller Outcome.
 exact(stage_refinement _ _ _ _ _ (pipeline_handle _ component) _ _ Caller Outcome).
Qed.

Inductive source_pipeline_outcome target candidate :
 list(source_pipeline_component target)->list(list runtime_binding)->list allocation_entry->byte_memory->Prop :=
 | SourcePipelineEnd : forall entries memory,
     byte_memory_equiv (listed_memory entries) memory ->
     source_pipeline_outcome target candidate [] [] entries memory
 | SourcePipelineStep : forall component rest arguments following entries middle memory,
     pipeline_component_outcome target candidate component arguments entries middle ->
     source_pipeline_outcome target candidate rest following (refreshed_entries middle entries) memory ->
     source_pipeline_outcome target candidate (component::rest) (arguments::following) entries memory.

Theorem source_pipeline_preserves_complete_memory : forall target components values entries memory,
 source_pipeline_callers target components values entries ->
 source_pipeline_outcome target true components values entries memory ->
 source_pipeline_outcome target false components values entries memory.
Proof.
 intros target components values entries memory Valid Outcome;induction Outcome.
 - apply SourcePipelineEnd;exact H.
 - destruct Valid as[Caller Rest].
   pose proof(pipeline_component_exact _ _ _ _ _ Caller H)as Original.
   eapply SourcePipelineStep;[exact Original|].
   apply IHOutcome;eapply pipeline_callers_refresh;[exact Rest|].
   eapply pipeline_original_initialized_extension;eassumption.
Qed.

Theorem source_pipeline_complete : forall target candidate components values entries,
 source_pipeline_callers target components values entries ->
 exists memory,source_pipeline_outcome target candidate components values entries memory.
Proof.
 intros target candidate components;induction components as[|component rest IH];intros[|arguments following]entries Valid;
 try contradiction.
 - exists(listed_memory entries);apply SourcePipelineEnd,byte_memory_equiv_refl.
 - destruct Valid as[Caller Rest].
   assert(CurrentCaller:source_stage_callers target _ _ _ (pipeline_current_stage target component)
     (serial_input arguments entries)).
   { apply(proj1(source_stage_same_signature _ _ _ _ _
     (pipeline_original_stage target component)(pipeline_current_stage target component)
     (stage_parameters _ _ _ _ _ (pipeline_handle _ component))(serial_input arguments entries)));exact Caller. }
   destruct candidate.
   + destruct(source_stage_outcome_exists _ _ _ _ _ _ CurrentCaller)as[middle Outcome].
     pose proof(pipeline_component_exact _ _ _ _ _ Caller Outcome)as Original.
     destruct(IH following(refreshed_entries middle entries)
       (pipeline_callers_refresh _ _ _ _ _ Rest
         (pipeline_original_initialized_extension _ _ _ _ _ Caller Original)))as[memory Following].
     exists memory;eapply SourcePipelineStep;eassumption.
   + destruct(source_stage_outcome_exists _ _ _ _ _ _ Caller)as[middle Outcome].
     destruct(IH following(refreshed_entries middle entries)
       (pipeline_callers_refresh _ _ _ _ _ Rest
         (pipeline_original_initialized_extension _ _ _ _ _ Caller Outcome)))as[memory Following].
     exists memory;eapply SourcePipelineStep;eassumption.
Qed.

Definition source_pipeline_bound_check target components values entries evidence :=
 match source_pipeline_arguments target components values with
 |Some arguments=>source_pipeline_check_evidence target components arguments entries evidence
 |None=>false end.
Theorem source_pipeline_bound_check_sound : forall target components values entries evidence,
 source_pipeline_bound_check target components values entries evidence=true ->
 exists arguments,source_pipeline_arguments target components values=Some arguments /\
   source_pipeline_callers target components arguments entries /\
   (exists memory,source_pipeline_outcome target true components arguments entries memory) /\
   (forall memory,source_pipeline_outcome target true components arguments entries memory ->
     source_pipeline_outcome target false components arguments entries memory).
Proof.
 intros target components values entries evidence Check;unfold source_pipeline_bound_check in Check.
 destruct(source_pipeline_arguments target components values)as[arguments|]eqn:Arguments;[|discriminate].
 pose proof(source_pipeline_check_sound _ _ _ _ _ Check)as Callers.
 exists arguments;split;[reflexivity|];split;[exact Callers|];split.
 - apply source_pipeline_complete;exact Callers.
 - intros memory Outcome;eapply source_pipeline_preserves_complete_memory;eassumption.
Qed.
