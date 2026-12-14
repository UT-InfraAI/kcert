(** Positional names propose a sparse SSA renaming. The complete decoded
    syntax, operand order, finite support, and injection are then rechecked.
    No correctness claim depends on the inference heuristic. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.readonly Require Import ReadonlyFixedViews.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.memory Require Import ScopedReadonlyTransport.
Import ListNotations.

Fixpoint structured_name_order region:list nat:=match region with
 |RegionEnd _ ids=>ids
 |RegionDo instruction following=>instruction_name_order instruction++structured_name_order following end
with instruction_name_order instruction:list nat:=match instruction with
 |ForInstruction lower upper stride induction arguments initial results _ nested=>
   lower::upper::stride::induction::arguments++initial++results++structured_name_order nested
 |IfInstruction condition results _ yes no=>condition::results++structured_name_order yes++structured_name_order no
 |_=>match elementwise_instruction_ids instruction with Some ids=>ids|None=>[]end end.
Fixpoint inferred_name_map pairs id:=match pairs with
 |[]=>id|(source,target)::following=>if Nat.eqb source id then target else inferred_name_map following id end.
Definition proposed_scoped_name_pairs source worker:=combine(structured_name_order source)(structured_name_order worker).
Definition inferred_scoped_rename source worker:=inferred_name_map(proposed_scoped_name_pairs source worker).
Definition inferred_scoped_support source:=nodup Nat.eq_dec(structured_name_order source).
Definition prepare_inferred_readonly_transport bound views source worker:=
 certify_scoped_readonly_transport bound views(inferred_scoped_support source)(inferred_scoped_rename source worker)source worker.

Theorem inferred_readonly_transport_execution:forall bound views source worker
 (checked:checked_scoped_readonly_transport bound views(inferred_scoped_support source)
   (inferred_scoped_rename source worker)source worker)
 source_fuel worker_fuel iw cfg source_context worker_context expected types
 source_environment worker_environment source_memory worker_memory source_values source_final worker_values worker_final,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 memory_global_domains source_memory->
 scoped_renamed_environment(fun id=>In id(inferred_scoped_support source))(inferred_scoped_rename source worker)
   source_environment worker_environment->
 fixed_views_memory_agree views source_environment source_memory worker_memory->
 eval_region_in_context source_fuel iw cfg source_context expected types source source_environment source_memory=
   Returned(source_values,source_final)->
 eval_region_in_context worker_fuel iw cfg worker_context expected types worker worker_environment worker_memory=
   Returned(worker_values,worker_final)->
 worker_values=source_values/\source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros bound views source worker checked.
 exact(checked_scoped_readonly_completed_results bound views(inferred_scoped_support source)
   (inferred_scoped_rename source worker)source worker checked).
Qed.
