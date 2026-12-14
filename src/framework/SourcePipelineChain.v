(** * Chains of same-index fusions compose (generic-fusion F1).
    A pipeline [c0; c1; ...; cm] fused pairwise, [F1] from [c0; c1], [F2] from [F1; c2], ..., each link
    checked by [same_index_fusable] (mode keep) or [same_index_inplace_fusable] (mode inplace), refines the
    original pipeline bit for bit: every serial outcome of [Fm] is an outcome of [c0; ...; cm]
    ([same_index_chain_refines]). The composition rests on the transport of a stage's outcome to equivalent
    caller entries ([pipeline_outcome_transport]): equal identities, address bindings and domains, and
    allocation-equivalent memory. The callers of every intermediate fused session are hypotheses. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory AddressBinding
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation ThreadStep ThreadCorrespondence OperationalMemory.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion.
Import ListNotations.

(** Caller entries of the same shape: identities, address bindings and domains. *)
Definition entries_shape (first second:list allocation_entry) : Prop :=
 map entry_identity first=map entry_identity second /\ listed_bindings first=listed_bindings second /\
 caller_globalsb first=caller_globalsb second.
Definition entries_equiv first second : Prop :=
 entries_shape first second /\ byte_memory_equiv (listed_memory first) (listed_memory second).

Lemma entries_shape_refl : forall e,entries_shape e e.
Proof. intros;repeat split. Qed.
Lemma entries_shape_trans : forall a b c,entries_shape a b -> entries_shape b c -> entries_shape a c.
Proof. intros a b c[I1[B1 G1]][I2[B2 G2]];split;[congruence|split;congruence]. Qed.
Lemma entries_shape_sym : forall a b,entries_shape a b -> entries_shape b a.
Proof. intros a b[I[B G]];split;[congruence|split;congruence]. Qed.
Lemma entries_shape_refresh : forall memory e,entries_shape (refreshed_entries memory e) e.
Proof. intros;split;[apply refreshed_ids|split;[apply refreshed_bindings|apply refreshed_globals]]. Qed.

Lemma extension_equiv_transport : forall a b c d,
 byte_memory_equiv a c -> byte_memory_equiv b d -> memory_initialized_extension a b -> memory_initialized_extension c d.
Proof.
 intros a b c d AC BD AB;eapply memory_initialized_extension_trans;[apply initialized_extension_equiv,byte_memory_equiv_sym;exact AC|].
 eapply memory_initialized_extension_trans;[exact AB|apply initialized_extension_equiv;exact BD].
Qed.

Lemma entries_equiv_refresh : forall e1 e2 m1 m2,
 entries_equiv e1 e2 -> byte_memory_equiv m1 m2 -> memory_initialized_extension (listed_memory e1) m1 ->
 entries_equiv (refreshed_entries m1 e1) (refreshed_entries m2 e2).
Proof.
 intros e1 e2 m1 m2[Shape Memory]Equal Extension.
 split.
 - eapply entries_shape_trans;[apply entries_shape_refresh|];eapply entries_shape_trans;[exact Shape|].
   apply entries_shape_sym,entries_shape_refresh.
 - eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact Extension|].
   eapply byte_memory_equiv_trans;[exact Equal|].
   apply byte_memory_equiv_sym,refreshed_memory_equiv;eapply extension_equiv_transport;eassumption.
Qed.

Lemma input_contract_entries_equiv : forall iw cfg signature schema values e1 e2,
 input_contract_valid iw cfg signature schema values e1 -> entries_equiv e1 e2 ->
 input_contract_valid iw cfg signature schema values e2.
Proof.
 intros iw cfg signature schema values e1 e2[Types[Distinct[Bindings[Arguments[Scalars[Buffers Separate]]]]]]
   [[Ids[Binds _]]Memory].
 pose proof(initialized_extension_equiv _ _ Memory)as Extension.
 split;[exact Types|];split;[rewrite<-Ids;exact Distinct|];split.
 - rewrite<-Binds;apply check_canonical_bindings_spec.
   rewrite<-(check_canonical_bindings_headers_equal _ _ _ _ (byte_memory_equiv_headers _ _ Memory)).
   apply check_canonical_bindings_spec;exact Bindings.
 - split;[eapply Forall_impl;[|exact Arguments];intros value Valid;eapply caller_binding_initialized_extension;eassumption|].
   split;[exact Scalars|];split;[|exact Separate].
   rewrite<-Binds;eapply Forall_impl;[|exact Buffers];intros requirement Valid.
   eapply buffer_requirement_initialized_extension;eassumption.
Qed.

Lemma component_callers_entries_equiv : forall target component values e1 e2,
 pipeline_component_callers target component values e1 -> entries_equiv e1 e2 ->
 pipeline_component_callers target component values e2.
Proof.
 intros target component values e1 e2[actual[caller[Equal[Contract Globals]]]]Same.
 injection Equal as <- <-;exists values,e2;split;[reflexivity|];split.
 - eapply input_contract_entries_equiv;eassumption.
 - destruct Same as[[_[_ G]]_];rewrite<-G;exact Globals.
Qed.

Lemma existsb_identity : forall id (entries:list allocation_entry),
 existsb(fun entry=>Nat.eqb id(entry_identity entry))entries=existsb(Nat.eqb id)(map entry_identity entries).
Proof. intros id entries;induction entries as[|e rest IH];[reflexivity|cbn;rewrite IH;reflexivity]. Qed.
Lemma caller_result_shape : forall values e1 e2 memory,
 map entry_identity e1=map entry_identity e2 ->
 byte_memory_equiv (caller_result (serial_input values e1) memory) (caller_result (serial_input values e2) memory).
Proof.
 intros values e1 e2 memory Ids id;unfold caller_result;cbn[serial_input input_caller].
 assert(Same:existsb(fun entry=>Nat.eqb id(entry_identity entry))e1=existsb(fun entry=>Nat.eqb id(entry_identity entry))e2).
 { rewrite !existsb_identity,Ids;reflexivity. }
 rewrite Same;destruct(existsb _ e2);[destruct(memory id);[apply allocation_equiv_refl|exact I]|exact I].
Qed.

(** A stage's original outcome on equivalent caller entries. *)
Theorem component_outcome_transport : forall target component values e1 e2 m1,
 pipeline_component_callers target component values e1 -> entries_equiv e1 e2 ->
 pipeline_component_outcome target false component values e1 m1 ->
 pipeline_component_callers target component values e2 /\
 exists m2,pipeline_component_outcome target false component values e2 m2 /\ byte_memory_equiv m1 m2.
Proof.
 intros target component values e1 e2 m1 Caller Same Outcome.
 pose proof(component_callers_entries_equiv _ _ _ _ _ Caller Same)as Caller2;split;[exact Caller2|].
 destruct(pipeline_component_run _ _ _ _ Caller)as[args1[fuel1[final1[_[Attach1[_[_[Run1[_ Out1]]]]]]]]].
 destruct(pipeline_component_run _ _ _ _ Caller2)as[args2[fuel2[final2[_[Attach2[_[_[Run2[_ Out2]]]]]]]]].
 rewrite Attach1 in Attach2;injection Attach2 as <-.
 destruct(source_stage_outcome_exists _ _ _ _ _ _ Caller2)as[m2 Outcome2].
 exists m2;split;[exact Outcome2|].
 pose proof(eval_region_thread_execution _ _ _ _ _ _ _ _ _ _ _ FinishThread ThreadFinished Run1 eq_refl)as Thread1.
 pose proof(eval_region_thread_execution _ _ _ _ _ _ _ _ _ _ _ FinishThread ThreadFinished Run2 eq_refl)as Thread2.
 destruct(thread_execution_equiv _ _ _ _ _ _ _ _ Thread1(proj2 Same))as[final'[Thread1' Equal]].
 pose proof(completed_thread_execution_unique _ _ _ _ _ _ _ Thread1' Thread2)as Same';subst final'.
 eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact(Out1 _ Outcome)|].
 eapply byte_memory_equiv_trans;[apply caller_result_equiv;exact Equal|].
 eapply byte_memory_equiv_trans;[apply caller_result_shape;exact(proj1(proj1 Same))|exact(Out2 _ Outcome2)].
Qed.

Theorem pipeline_outcome_transport : forall target components values e1 m1,
 source_pipeline_outcome target false components values e1 m1 ->
 source_pipeline_callers target components values e1 -> forall e2,entries_equiv e1 e2 ->
 exists m2,source_pipeline_outcome target false components values e2 m2 /\ byte_memory_equiv m1 m2.
Proof.
 intros target components values e1 m1 Outcome;induction Outcome as[entries memory End|component rest arguments following
   entries middle memory First Rest IH];intros Callers e2 Same.
 - exists(listed_memory e2);split;[apply SourcePipelineEnd,byte_memory_equiv_refl|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact End|exact(proj2 Same)].
 - destruct Callers as[Caller RestCallers].
   destruct(component_outcome_transport _ _ _ _ _ _ Caller Same First)as[_[middle2[First2 Middle]]].
   pose proof(pipeline_original_initialized_extension _ _ _ _ _ Caller First)as Extension.
   destruct(IH(pipeline_callers_refresh _ _ _ _ _ RestCallers Extension)_
     (entries_equiv_refresh _ _ _ _ Same Middle Extension))as[m2[Rest2 Equal]].
   exists m2;split;[eapply SourcePipelineStep;eassumption|exact Equal].
Qed.

Theorem pipeline_outcome_app : forall target first values entries memory,
 source_pipeline_outcome target false first values entries memory ->
 forall second following (property:byte_memory->Prop),
 (forall e,entries_shape e entries -> byte_memory_equiv (listed_memory e) memory ->
   exists m,source_pipeline_outcome target false second following e m /\ property m) ->
 exists m,source_pipeline_outcome target false (first++second) (values++following) entries m /\ property m.
Proof.
 intros target first values entries memory Outcome;induction Outcome as[entries memory End|component rest arguments following'
   entries middle memory First Rest IH];intros second following property Then.
 - apply Then;[apply entries_shape_refl|exact End].
 - destruct(IH second following property)as[m[Outcome Property]].
   { intros e Shape Equal;apply Then;[eapply entries_shape_trans;[exact Shape|apply entries_shape_refresh]|exact Equal]. }
   exists m;split;[cbn[app];eapply SourcePipelineStep;eassumption|exact Property].
Qed.

(** A stage whose outcomes are the outcomes of a pipeline [prefix] can replace that prefix. *)
Theorem pipeline_prefix_replacement : forall target fused prefix prefix_values fused_values rest rest_values entries,
 (forall memory,pipeline_component_outcome target false fused fused_values entries memory ->
   exists m,source_pipeline_outcome target false prefix prefix_values entries m /\ byte_memory_equiv m memory) ->
 pipeline_component_callers target fused fused_values entries ->
 source_pipeline_callers target rest rest_values entries ->
 forall memory,source_pipeline_outcome target false (fused::rest) (fused_values::rest_values) entries memory ->
 exists m,source_pipeline_outcome target false (prefix++rest) (prefix_values++rest_values) entries m /\ byte_memory_equiv m memory.
Proof.
 intros target fused prefix prefix_values fused_values rest rest_values entries Replace Caller RestCallers memory Outcome.
 inversion Outcome as[|component rest' arguments following entries' middle memory' First Rest];subst.
 destruct(Replace _ First)as[mp[Prefix Equal]].
 pose proof(pipeline_original_initialized_extension _ _ _ _ _ Caller First)as Extension.
 pose proof(pipeline_callers_refresh _ _ _ _ _ RestCallers Extension)as RestCallers'.
 apply(pipeline_outcome_app _ _ _ _ _ Prefix rest rest_values(fun m=>byte_memory_equiv m memory)).
 intros e Shape Listed.
 assert(Same:entries_equiv(refreshed_entries middle entries)e).
 { split;[eapply entries_shape_trans;[apply entries_shape_refresh|apply entries_shape_sym;exact Shape]|].
   eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact Extension|].
   eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Equal|apply byte_memory_equiv_sym;exact Listed]. }
 destruct(pipeline_outcome_transport _ _ _ _ _ Rest RestCallers' _ Same)as[m2[Rest2 Equal2]].
 exists m2;split;[exact Rest2|apply byte_memory_equiv_sym;exact Equal2].
Qed.

Lemma source_pipeline_arguments_app : forall target first second values,
 source_pipeline_arguments target (first++second) values=
 match source_pipeline_arguments target first values,source_pipeline_arguments target second values with
 | Some a,Some b=>Some (a++b) | _,_=>None end.
Proof.
 intros target first;induction first as[|component rest IH];intros second values;cbn[app source_pipeline_arguments].
 - destruct(source_pipeline_arguments target second values);reflexivity.
 - rewrite IH;destruct(bind_pipeline_arguments(pipeline_arguments _ component)values);
   destruct(source_pipeline_arguments target rest values);destruct(source_pipeline_arguments target second values);reflexivity.
Qed.
Lemma source_pipeline_arguments_length : forall target components values arguments,
 source_pipeline_arguments target components values=Some arguments -> length arguments=length components.
Proof.
 intros target components;induction components as[|component rest IH];intros values arguments Bind;cbn in Bind.
 - injection Bind as <-;reflexivity.
 - destruct(bind_pipeline_arguments _ values);[|discriminate];destruct(source_pipeline_arguments target rest values)eqn:Rest;
   [|discriminate];injection Bind as <-;cbn;f_equal;eapply IH;exact Rest.
Qed.
Lemma source_pipeline_callers_app : forall target first second values following entries,
 length values=length first ->
 source_pipeline_callers target (first++second) (values++following) entries ->
 source_pipeline_callers target first values entries /\ source_pipeline_callers target second following entries.
Proof.
 intros target first;induction first as[|component rest IH];intros second[|arguments values]following entries Length Callers;
 cbn in Length;try discriminate;[split;[exact I|exact Callers]|].
 destruct Callers as[Caller Rest];destruct(IH second values following entries ltac:(lia)Rest)as[A B];split;[split;assumption|exact B].
Qed.

(** A fused chain: [stages] fused pairwise into [last]; [fused] lists the producer of every link and [last]. *)
Inductive same_index_chain target : list (source_pipeline_component target) -> list (source_pipeline_component target) ->
    source_pipeline_component target -> Prop :=
 | SameIndexChainStart : forall component,same_index_chain target [component] [component] component
 | SameIndexChainLink : forall stages fused producer consumer result plan,
     same_index_chain target stages fused producer ->
     same_index_inplace_fusable target producer consumer result=Some plan \/
       same_index_fusable target producer consumer result true=Some plan \/
       same_index_inplace_self_fusable target producer consumer result=Some plan ->
     same_index_chain target (stages++[consumer]) (fused++[result]) result.

Lemma same_index_chain_last : forall target stages fused last,same_index_chain target stages fused last -> In last fused.
Proof. intros target stages fused last Chain;destruct Chain;[left;reflexivity|apply in_or_app;right;left;reflexivity]. Qed.

Theorem same_index_chain_refines : forall target stages fused last,
 same_index_chain target stages fused last ->
 forall values entries arguments last_values memory,
 source_pipeline_arguments target stages values=Some arguments ->
 bind_pipeline_arguments (pipeline_arguments _ last) values=Some last_values ->
 source_pipeline_callers target stages arguments entries ->
 (forall component,In component fused -> exists component_values,
   bind_pipeline_arguments (pipeline_arguments _ component) values=Some component_values /\
   pipeline_component_callers target component component_values entries) ->
 pipeline_component_outcome target false last last_values entries memory ->
 exists original,source_pipeline_outcome target false stages arguments entries original /\
   byte_memory_equiv original memory.
Proof.
 intros target stages fused last Chain;induction Chain as[component|stages fused producer consumer result plan Chain IH Link];
 intros values entries arguments last_values memory Arguments Last Callers Fused Outcome.
 - cbn in Arguments;rewrite Last in Arguments;injection Arguments as <-.
   destruct Callers as[Caller _].
   pose proof(pipeline_original_initialized_extension _ _ _ _ _ Caller Outcome)as Extension.
   exists(listed_memory(refreshed_entries memory entries));split.
   + eapply SourcePipelineStep;[exact Outcome|apply SourcePipelineEnd,byte_memory_equiv_refl].
   + apply refreshed_memory_equiv;exact Extension.
 - rewrite source_pipeline_arguments_app in Arguments.
   destruct(source_pipeline_arguments target stages values)as[prefix_values|]eqn:Prefix;[|discriminate].
   cbn[source_pipeline_arguments]in Arguments.
   destruct(bind_pipeline_arguments(pipeline_arguments _ consumer)values)as[consumer_values|]eqn:Consumer;[|discriminate].
   injection Arguments as <-.
   destruct(source_pipeline_callers_app _ _ _ _ _ _(source_pipeline_arguments_length _ _ _ _ Prefix)Callers)
     as[PrefixCallers[ConsumerCaller _]].
   destruct(Fused producer ltac:(apply in_or_app;left;eapply same_index_chain_last;exact Chain))
     as[producer_values[Producer ProducerCaller]].
   destruct(Fused result ltac:(apply in_or_app;right;left;reflexivity))as[result_values[Result ResultCaller]].
   rewrite Last in Result;injection Result as <-.
   assert(Pair:source_pipeline_arguments target[producer;consumer]values=Some[producer_values;consumer_values]).
   { cbn;rewrite Producer,Consumer;reflexivity. }
   assert(PairCallers:source_pipeline_callers target[producer;consumer][producer_values;consumer_values]entries).
   { split;[exact ProducerCaller|split;[exact ConsumerCaller|exact I]]. }
   assert(Step:exists m,source_pipeline_outcome target false[producer;consumer][producer_values;consumer_values]entries m /\
     byte_memory_equiv m memory).
   { destruct Link as[Inplace|[Keep|InplaceSelf]].
     - destruct(same_index_inplace_fusion_refines _ _ _ _ _ _ _ _ _ _ _ Inplace Pair Last PairCallers ResultCaller Outcome)
         as[m[_[Pipeline[_ Equal]]]];exists m;auto.
     - destruct(same_index_fusion_refines _ _ _ _ _ _ _ _ _ _ _ _ Keep Pair Last PairCallers ResultCaller Outcome)
         as[m[_[Pipeline[_ Equal]]]];exists m;auto.
     - destruct(same_index_inplace_self_fusion_refines _ _ _ _ _ _ _ _ _ _ _ InplaceSelf Pair Last PairCallers ResultCaller Outcome)
         as[m[_[Pipeline[_ Equal]]]];exists m;auto. }
   destruct Step as[mp[Pairwise Equal]].
   destruct(pipeline_prefix_replacement target producer stages prefix_values producer_values[consumer][consumer_values]entries
     (fun m Out=>IH values entries prefix_values producer_values m Prefix Producer PrefixCallers
       (fun c Member=>Fused c ltac:(apply in_or_app;left;exact Member))Out)
     ProducerCaller(conj ConsumerCaller I)mp Pairwise)as[original[Whole Equal']].
   exists original;split;[exact Whole|eapply byte_memory_equiv_trans;eassumption].
Qed.
