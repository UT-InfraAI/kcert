(** Actual scalar loop execution connected to the executing subgroup.
    A source-form checker must derive the readonly iteration summary; this
    theorem accepts no approximation and preserves every accumulator bit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR Structured RuntimeStructured RuntimeTypes RuntimeBinding ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory I32Subgroup.
From Kcert.Analyses.execution Require Import StridedReductionIteration.
From Kcert.Analyses.integer Require Import I32SubgroupArithmetic I32SubgroupExecution I32SubgroupRefinement.
Import ListNotations.
Open Scope Z_scope.
Definition source_i32_binding value:=ScalarBinding(Bits(Integer W32)value).
Definition source_i32_iteration_summary count (body:runtime_loop_body) (term:nat->Z) memory:=
 forall index initial values final,(index<count)%nat ->
 0<=initial<subgroup_i32_modulus ->
 body(Z.of_nat index)[source_i32_binding initial]memory=Returned(values,final) ->
 values=[source_i32_binding(subgroup_i32_add initial(term index))] /\final=memory.
Lemma source_i32_checked_result:forall iw types outcome values memory,
 check_runtime_region_result iw types outcome=Returned(values,memory) ->outcome=Returned(values,memory).
Proof.
 intros iw types[[actual state]| | | |]values memory Checked;cbn in Checked;try discriminate.
 unfold check_runtime_region_result,check_typed_region_result in Checked;cbn[bind_execution]in Checked.
 destruct(runtime_arguments_check iw types actual);[injection Checked as <- <-;reflexivity|discriminate].
Qed.
Lemma source_i32_nat_ltb:forall first second,
 (Z.of_nat first <? Z.of_nat second)=Nat.ltb first second.
Proof.
 intros;destruct(Nat.ltb first second)eqn:Less.
 - apply Nat.ltb_lt in Less;apply Z.ltb_lt;lia.
 - apply Nat.ltb_ge in Less;apply Z.ltb_ge;lia.
Qed.
Theorem source_i32_run_summary:forall fuel body term memory start count stride initial values final,
 0<=initial<subgroup_i32_modulus ->source_i32_iteration_summary count body term memory ->
 run_runtime_for fuel Index64 [ScalarType(Integer W32)]body (Z.of_nat start)(Z.of_nat count)(Z.of_nat stride)
  [source_i32_binding initial]memory=Returned(values,final) ->
 values=[source_i32_binding(subgroup_i32_fold(map term(strided_runtime_indices fuel start count stride))initial)] /\final=memory.
Proof.
 induction fuel as[|fuel IH];intros body term memory start count stride initial values final Initial Summary Run;
 unfold run_runtime_for in Run;cbn[run_typed_for]in Run;rewrite source_i32_nat_ltb in Run;
 destruct(Nat.ltb start count)eqn:Active;try discriminate.
 - injection Run as <- <-;cbn[strided_runtime_indices];cbn;rewrite Z.mod_small by exact Initial;split;reflexivity.
 - destruct(signed_index_rangeb Index64(Z.of_nat start+Z.of_nat stride));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check Index64 [ScalarType(Integer W32)])
    (body(Z.of_nat start)[source_i32_binding initial]memory))as[[carried state]| | | |]eqn:Body;
    cbn[bind_execution]in Run;try discriminate.
   pose proof(source_i32_checked_result _ _ _ _ _ Body)as Returned.
   destruct(Summary _ _ _ _ (proj1(Nat.ltb_lt _ _)Active) Initial Returned)as[Carried State];subst carried state.
   rewrite <-Nat2Z.inj_add in Run.
   specialize(IH body term memory(start+stride)%nat count stride(subgroup_i32_add initial(term start))values final
    ltac:(unfold subgroup_i32_add;apply Z.mod_pos_bound;unfold subgroup_i32_modulus;lia)Summary Run).
   cbn[strided_runtime_indices];rewrite Active;exact IH.
 - injection Run as <- <-;cbn[strided_runtime_indices];rewrite Active;cbn;rewrite Z.mod_small by exact Initial;split;reflexivity.
Qed.
Theorem source_i32_run_budget:forall fuel body types start count stride carried memory values final,
 (0<stride)%nat ->
 run_runtime_for fuel Index64 types body(Z.of_nat start)(Z.of_nat count)(Z.of_nat stride)carried memory=Returned(values,final) ->
 (count<=start+fuel*stride)%nat.
Proof.
 induction fuel as[|fuel IH];intros body types start count stride carried memory values final Positive Run;
  unfold run_runtime_for in Run;cbn[run_typed_for]in Run;rewrite source_i32_nat_ltb in Run;
  destruct(Nat.ltb start count)eqn:Active;try discriminate.
 - apply Nat.ltb_ge in Active;cbn;lia.
 - destruct(signed_index_rangeb Index64(Z.of_nat start+Z.of_nat stride));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check Index64 types)
    (body(Z.of_nat start)carried memory))as[[next state]| | | |];cbn[bind_execution]in Run;try discriminate.
   rewrite <-Nat2Z.inj_add in Run;specialize(IH body types(start+stride)%nat count stride next state values final Positive Run);nia.
 - apply Nat.ltb_ge in Active;nia.
Qed.
Lemma source_i32_scalar_indices:forall fuel count,(count<=fuel)%nat ->strided_runtime_indices fuel 0 count 1=seq 0 count.
Proof.
 intros fuel count Budget;apply strongly_sorted_natural_same_members.
 - apply strided_runtime_indices_sorted;lia.
 - apply strongly_sorted_natural_seq.
 - intros index;rewrite strided_runtime_indices_member by lia;rewrite in_seq;split.
   + intros[[Low High]Round];lia.
   + intros[Low High];split;[lia|exists index;lia].
Qed.
Theorem source_i32_full_fold_value:forall fuel body term memory count initial values final,
 0<=initial<subgroup_i32_modulus ->source_i32_iteration_summary count body term memory ->
 run_runtime_for fuel Index64 [ScalarType(Integer W32)]body 0(Z.of_nat count)1
  [source_i32_binding initial]memory=Returned(values,final) ->
 values=[source_i32_binding(subgroup_i32_fold(map term(seq 0 count))initial)] /\final=memory.
Proof.
 intros fuel body term memory count initial values final Initial Summary Run.
 pose proof(source_i32_run_budget _ _ _ 0 count 1 _ _ _ _ ltac:(lia)Run)as Budget.
 destruct(source_i32_run_summary _ _ _ _ 0 count 1 _ _ _ Initial Summary Run)as[Values Memory].
 rewrite source_i32_scalar_indices in Values by lia;split;assumption.
Qed.
Theorem source_i32_subgroup_observation_refinement:forall fuel body term memory count initial values final state result,
 0<=initial<subgroup_i32_modulus ->source_i32_iteration_summary count body term memory ->
 run_runtime_for fuel Index64 [ScalarType(Integer W32)]body 0(Z.of_nat count)1
  [source_i32_binding initial]memory=Returned(values,final) ->
 subgroup_reachable subgroup_full32 term(subgroup_initial(subgroup_source_indices count))state ->
 subgroup_published state=Some result ->
 values=[source_i32_binding(subgroup_i32_add initial result)] /\final=memory.
Proof.
 intros fuel body term memory count initial values final state result Initial Summary Run Reach Published.
 destruct(source_i32_full_fold_value _ _ _ _ _ _ _ _ Initial Summary Run)as[Values Memory].
 rewrite(subgroup_published_refines_scalar_fold _ _ _ _ initial Reach Published);split;assumption.
Qed.
