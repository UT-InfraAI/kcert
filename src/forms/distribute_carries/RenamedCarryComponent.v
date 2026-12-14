(** A checked worker component returns the value actually yielded by one
    source carry. Entry carry and capture agreement remain loop invariants;
    they are not accepted as a public transformation certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection CarryComponentExecution.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
Import ListNotations.

Record checked_renamed_carry_component body lane before component after outputs result support rename worker:={
 renamed_carry_source:checked_carry_component body lane before component after outputs result;
 renamed_carry_syntax:scoped_structured_region(fun id=>In id support)rename
   (fold_right RegionDo(RegionEnd YieldExit[result])component)worker;
 renamed_carry_injection:scoped_injectiveb support rename=true;
 renamed_carry_prior_frame:result_ids_disjointb support(runtime_prefix_result_ids before)=true
}.
Definition certify_renamed_carry_component body lane before component after outputs result support rename worker:
 option(checked_renamed_carry_component body lane before component after outputs result support rename worker).
Proof.
 destruct(certify_carry_component body lane before component after outputs result)as[Source|];[|exact None].
 destruct(certify_scoped_structured_region support rename
   (fold_right RegionDo(RegionEnd YieldExit[result])component)worker)as[Syntax|];[|exact None].
 destruct(scoped_injectiveb support rename)eqn:Injection;[|exact None].
 destruct(result_ids_disjointb support(runtime_prefix_result_ids before))eqn:Frame;[|exact None].
 exact(Some{|renamed_carry_source:=Source;renamed_carry_syntax:=Syntax;
   renamed_carry_injection:=Injection;renamed_carry_prior_frame:=Frame|}).
Defined.
Theorem checked_worker_returns_actual_source_carry:forall body lane before component after outputs result support rename worker
 (checked:checked_renamed_carry_component body lane before component after outputs result support rename worker)
 source_fuel worker_fuel iw cfg context count ty source_env worker_env memory source_values source_final worker_values worker_final,
 (lane<count)%nat->check_execution_context iw context=Returned tt->
 scoped_renamed_environment(fun id=>In id support)rename source_env worker_env->
 eval_region_in_context source_fuel iw cfg context YieldExit(repeat ty count)body source_env memory=
   Returned(source_values,source_final)->
 eval_region_in_context worker_fuel iw cfg context YieldExit[ty]worker worker_env memory=
   Returned(worker_values,worker_final)->
 worker_values=singleton_carry_projection lane source_values/\worker_final=memory/\source_final=memory.
Proof.
 intros body lane before component after outputs result support rename worker checked source_fuel worker_fuel iw cfg context count ty
 source_env worker_env memory source_values source_final worker_values worker_final Lane Context Entry Source Worker.
 destruct checked as[Site Syntax Injection Frame].
 destruct(checked_carry_component_projection body lane before component after outputs result Site source_fuel iw cfg context count ty
 source_env memory source_values source_final Lane Source)
 as[before_fuel[before_env[after_fuel[after_env[Final[Before[Component Projected]]]]]]].
 assert(Agree:scoped_renamed_environment(fun id=>In id support)rename before_env worker_env).
 { eapply scoped_prefix_environment_frame;[|exact Entry|exact Before].
   intros id Included;exact(result_ids_disjointb_sound _ _ Frame id Included). }
 destruct(scoped_completed_region_results before_fuel worker_fuel(fun id=>In id support)rename iw cfg context YieldExit[ty]
   (fold_right RegionDo(RegionEnd YieldExit[result])component)worker before_env worker_env memory
   (singleton_carry_projection lane source_values)memory worker_values worker_final
   Context(scoped_injectiveb_sound _ _ Injection)Agree Syntax Projected Worker)as[Values Memory].
 repeat split;congruence.
Qed.
