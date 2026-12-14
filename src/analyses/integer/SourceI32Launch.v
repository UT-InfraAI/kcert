(** Whole-launch bytes connected to the values returned by actual source
    reduction loops. The byte epilogue is supplied unchanged by the source;
    its execution and input/output separation remain separate obligations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import I32Subgroup I32SubgroupLaunch ByteMemory.
From Kcert.Analyses.integer Require Import SourceI32Fold I32SubgroupRefinement I32SubgroupLaunch.
Import ListNotations.
Open Scope Z_scope.

Theorem source_i32_completed_launch_bytes:forall active counts terms state initial epilogue
 (body:nat->runtime_loop_body) fuel memory source_result source_final,
 (forall output,(output<active)%nat ->0<=initial output<subgroup_i32_modulus) ->
 (forall output,(output<active)%nat ->source_i32_iteration_summary(counts output)(body output)(terms output)memory) ->
 (forall output,(output<active)%nat ->
  run_runtime_for(fuel output)Index64[ScalarType(Integer W32)](body output)0(Z.of_nat(counts output))1
   [source_i32_binding(initial output)]memory=Returned([source_i32_binding(source_result output)],source_final output)) ->
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun output=>subgroup_source_indices(counts output)))state ->
 subgroup_launch_finished active state ->
 (forall output value,List.length(epilogue output value)=4%nat) ->
 forall cells address,
 subgroup_log_cells initial epilogue(subgroup_write_log state)cells address=
 subgroup_reference_cells(fun output=>epilogue output(source_result output))(seq 0 active)cells address.
Proof.
 intros active counts terms state initial epilogue body fuel memory source_result source_final
  Initial Summary Source Reach Finished Length cells address.
 rewrite(subgroup_complete_launch_bytes _ _ _ _ _ _ Reach Finished ltac:(intros;apply Length)).
 assert(Results:forall output,(output<active)%nat ->source_result output=
  subgroup_i32_fold(map(terms output)(seq 0(counts output)))(initial output)).
 { intros output Output.
   destruct(source_i32_full_fold_value _ _ _ _ _ _ _ _ (Initial _ Output)(Summary _ Output)(Source _ Output))as[Values Memory].
   injection Values as Value;exact Value. }
 assert(All:forall outputs,(forall output,In output outputs ->(output<active)%nat)->forall address,
  subgroup_reference_cells(subgroup_source_payload counts terms initial epilogue)outputs cells address=
  subgroup_reference_cells(fun output=>epilogue output(source_result output))outputs cells address).
 { induction outputs;intros Bounds location;[reflexivity|cbn[subgroup_reference_cells]].
   change(write_bytes(subgroup_reference_cells(subgroup_source_payload counts terms initial epilogue)outputs cells)
    (4*Z.of_nat a)(epilogue a(subgroup_i32_fold(map(terms a)(seq 0(counts a)))(initial a)))location=
    write_bytes(subgroup_reference_cells(fun output=>epilogue output(source_result output))outputs cells)
    (4*Z.of_nat a)(epilogue a(source_result a))location).
   rewrite <-(Results a ltac:(apply Bounds;left;reflexivity)).
   apply subgroup_write_cells_equiv;intros;apply IHoutputs;intros output Member;apply Bounds;right;exact Member. }
 apply All;intros output Member;apply in_seq in Member;lia.
Qed.

Theorem source_i32_completed_loops_preserve_memory:forall active counts terms initial
 (body:nat->runtime_loop_body) fuel memory values final,
 (forall output,(output<active)%nat ->0<=initial output<subgroup_i32_modulus) ->
 (forall output,(output<active)%nat ->source_i32_iteration_summary(counts output)(body output)(terms output)memory) ->
 (forall output,(output<active)%nat ->
  run_runtime_for(fuel output)Index64[ScalarType(Integer W32)](body output)0(Z.of_nat(counts output))1
   [source_i32_binding(initial output)]memory=Returned(values output,final output)) ->
 forall output,(output<active)%nat ->final output=memory.
Proof.
 intros active counts terms initial body fuel memory values final Initial Summary Source output Output.
 exact(proj2(source_i32_full_fold_value _ _ _ _ _ _ _ _ (Initial _ Output)(Summary _ Output)(Source _ Output))).
Qed.
