(** A three-instruction prefix supplies the physical lane and output slice. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment base.BoundedBindingDomain mapping.RectangularPrefixBindings affine.LaunchDimensionConstants memory.BoundedIndexArithmetic coalesce.CoalescedLaunch coalesce.CoalescedIndexArithmetic.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_setup_prefix groups base :=
 [ScalarInstruction base(launch_index_constant groups)[];
  generated_identity_instruction GpuThreadId(base+1)%nat;
  ScalarInstruction(base+2)%nat(unsigned_index_binary_operation RemU)[(base+1)%nat;base]].
Definition coalesced_setup_bindings groups base context(environment:runtime_environment):=
 environment base=Some(ScalarBinding(Bits Index groups)) /\
 environment(base+1)%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates context)))) /\
 environment(base+2)%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates context)mod groups))).
Lemma coalesced_setup_pure:forall groups base,forallb pure_prefix_instruction(coalesced_setup_prefix groups base)=true.
Proof. reflexivity. Qed.
Lemma coalesced_setup_fresh:forall groups base,
 forallb(fresh_pure_instructionb base)(coalesced_setup_prefix groups base)=true.
Proof.
 intros;cbn[coalesced_setup_prefix forallb fresh_pure_instructionb pure_instruction_result generated_identity_instruction].
 repeat rewrite andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.
Lemma coalesced_bind_available:forall(env:runtime_environment)id value,
 env id=None->exists after,bind_fresh env id value=Returned after.
Proof. intros;unfold bind_fresh;rewrite H;eexists;reflexivity. Qed.
Lemma coalesced_setup_rem_exact:forall iw context result thread groups lane divisor env,
 check_execution_context iw context=Returned tt->
 env lane=Some(ScalarBinding(Bits Index thread))->env divisor=Some(ScalarBinding(Bits Index groups))->
 eval_scalar iw(unsigned_index_binary_operation RemU)[Bits Index thread;Bits Index groups]=Returned(Bits Index(thread mod groups))->
 eval_pure_instruction iw context(ScalarInstruction result(unsigned_index_binary_operation RemU)[lane;divisor])env=
 bind_fresh env result(ScalarBinding(Bits Index(thread mod groups))).
Proof.
 intros iw context result thread groups lane divisor env Context Lane Divisor Execute.
 unfold eval_pure_instruction;rewrite Context;cbn[bind_execution lookup_scalars];rewrite Lane,Divisor;
 cbn[bind_execution];rewrite Execute;reflexivity.
Qed.
Theorem coalesced_setup_total:forall limits groups original physical base env,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 environment_absent_above base env->
 exists local,eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 (coalesced_setup_prefix groups base)env=Returned local /\
 coalesced_setup_bindings groups base physical local /\environments_agree_below base env local /\
 environment_absent_above(base+3)%nat local.
Proof.
 intros limits groups original physical base env Checked Shape Context Absent.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 destruct(coalesced_physical_index_ranges _ _ _ _ Checked Shape Physical)as[Groups _].
 assert(Value:value_well_formed(launch_index_width limits)(Bits Index groups)).
 { unfold value_well_formed;pose proof(index_half_below_modulus(launch_index_width limits));lia. }
 destruct(coalesced_bind_available env base(ScalarBinding(Bits Index groups))(Absent base ltac:(lia)))as[first Constant].
 assert(FirstAbsent:first(base+1)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Constant)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available first(base+1)%nat
 (ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical))))FirstAbsent)as[second Thread].
 assert(SecondAbsent:second(base+2)%nat=None).
 { rewrite(bind_fresh_frame _ _ _ _ _ Thread)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Constant)by lia;apply Absent;lia. }
 destruct(coalesced_bind_available second(base+2)%nat
 (ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)mod groups)))SecondAbsent)as[local Slot].
 assert(Lane:second(base+1)%nat=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical))))).
 { eapply bind_fresh_lookup;exact Thread. }
 assert(Divisor:second base=Some(ScalarBinding(Bits Index groups))).
 { eapply bind_fresh_preserves_existing;[exact Thread|];eapply bind_fresh_lookup;exact Constant. }
 pose proof(proj1(coalesced_coordinate_instructions_exact _ _ _ _ Checked Shape Physical))as Rem.
 assert(Run:eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 (coalesced_setup_prefix groups base)env=Returned local).
 { cbn[coalesced_setup_prefix eval_pure_prefix].
   rewrite(pure_launch_index_constant_exact _ _ _ _ _ Context Value),Constant;cbn[bind_execution].
   rewrite(generated_identity_pure_exact _ _ _ _ _ _ Context).
   change(bind_execution(bind_fresh first(base+1)%nat(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical)))))
   (fun next=>eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
   [ScalarInstruction(base+2)%nat(unsigned_index_binary_operation RemU)[(base+1)%nat;base]]next)=Returned local).
   rewrite Thread;cbn[bind_execution eval_pure_prefix].
   rewrite(coalesced_setup_rem_exact _ _ _ _ _ _ _ _ Context Lane Divisor Rem),Slot;reflexivity. }
 exists local;split;[exact Run|];split.
 - unfold coalesced_setup_bindings;split.
   + eapply bind_fresh_preserves_existing;[exact Slot|exact Divisor].
   + split;[eapply bind_fresh_preserves_existing;[exact Slot|exact Lane]|eapply bind_fresh_lookup;exact Slot].
 - split.
   + eapply pure_prefix_preserves_below;[apply coalesced_setup_fresh|exact Run].
   + intros id Bound;rewrite(bind_fresh_frame _ _ _ _ _ Slot)by lia;
     rewrite(bind_fresh_frame _ _ _ _ _ Thread)by lia;rewrite(bind_fresh_frame _ _ _ _ _ Constant)by lia;apply Absent;lia.
Qed.
