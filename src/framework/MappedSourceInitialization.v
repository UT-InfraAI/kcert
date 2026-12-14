(** * Universal caller initialization for a checked static launch.
    Source metadata, launch readiness, and caller facts are separate evidence. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep SingleThread
  Interleaving Barrier Invocation NormalizedInvocation SourceInitialization.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ContractInitialization base.LaunchInitialization.
From Kcert.Framework Require Import SourceInputContract SourceFamily.
Import ListNotations.

Definition mapped_input shape contexts values entries : normalized_invocation_input :=
  {|input_shape:=shape;input_contexts:=contexts;input_values:=values;input_caller:=entries;input_instances:=[]|}.

Theorem mapped_source_prepared : forall target source selector schema
  (contract:checked_source_input_contract target source selector schema) shape contexts
  (Hkernel:launch_kernel_check target shape (contract_decoded_kernel _ _ _ _ contract)=true)
  (Hlaunch:checked_launch_initialization (baseline_settings target shape) (baseline_barriers (selected_contract target))
    (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract))) contexts) values entries,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract))) schema values entries ->
  caller_globalsb entries=true -> exists prepared arguments,
    prepare_source_invocation target source selector (mapped_input shape contexts values entries)=Returned prepared /\
    attach_arguments (decoded_function_parameters (contract_decoded_kernel _ _ _ _ contract)) values=Returned arguments /\
    prepared_initial prepared=initial_launch_state (baseline_settings target shape) (baseline_barriers (selected_contract target))
      contexts (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ contract)))
      (argument_environment arguments) (listed_memory entries).
Proof.
  intros target source selector schema contract shape contexts Hkernel Hlaunch values entries Hi Hglobals.
  pose (kernel:=contract_decoded_kernel _ _ _ _ contract).
  destruct (launch_kernel_check_sound _ _ _ Hkernel)
    as [Hattrs [Hids [Hint [Hidentity [Eids [Etypes [Htarget [Hfunction [Hshape [Hfixed Hbarriers]]]]]]]]]].
  fold kernel in Hattrs,Hids,Hint,Hidentity,Eids,Etypes,Htarget,Hfunction,Hfixed,Hbarriers,Hlaunch,Hi.
  assert (Hlength:List.length (decoded_function_parameters kernel)=List.length values).
  { destruct Hi as [Htypes _];pose proof (Forall2_length Htypes) as E;rewrite length_map in E;exact E. }
  destruct (attach_arguments_complete _ _ Hlength) as [arguments Earguments].
  pose proof (contract_finite_memory_checked _ _ _ _ _ _ Hi) as Hmemory.
  pose proof (contract_attached_arguments_checked _ _ _ _ _ _ _ Hi Hids Hint Earguments) as Harguments.
  pose proof (contract_entry_environment_checked _ _ _ _ _ _ _ Hi Hids Earguments) as Hentry.
  pose proof (checked_attributed_launch_initialized _ _ _ _ Hlaunch _ _ _ _ Hglobals Hmemory Earguments Harguments) as Einitialize.
  pose (initial:=initial_launch_state (baseline_settings target shape) (baseline_barriers (selected_contract target))
    contexts (decoded_body (decoded_function_region kernel)) (argument_environment arguments) (listed_memory entries)).
  assert (Hbindings:initial_bindings_check (source_contract_index target) kernel initial=true).
  { unfold initial_bindings_check,initial,initial_launch_state;cbn [collective_threads].
    unfold initial_launch_threads;apply forallb_forall;intros thread Hthread.
    apply in_map_iff in Hthread as [context [<- Hcontext]].
    cbn [initial_thread_binding_check single_thread collective_thread thread_state initial_thread_control].
    rewrite Eids,Etypes,Hentry;reflexivity. }
  exists {|prepared_module:=contract_decoded_module _ _ _ _ contract;prepared_kernel:=kernel;prepared_initial:=initial|},arguments.
  split;[|split;[exact Earguments|reflexivity]].
  unfold prepare_source_invocation;fold (source_contract_index target).
  rewrite (contract_module_decoded _ _ _ _ contract),(contract_kernel_selected _ _ _ _ contract).
  change (contract_decoded_kernel _ _ _ _ contract) with kernel.
  cbn [mapped_input input_shape input_contexts input_values input_caller input_instances].
  rewrite Hattrs,Htarget,Hfunction;cbn [andb];rewrite Einitialize;cbn [bind_execution].
  fold initial;rewrite Hbindings;reflexivity.
Qed.
