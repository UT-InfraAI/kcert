(** Successful invocations with the same bindings differ only in rewritten control. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ThreadStep Interleaving Barrier LaunchCoverage AttributedInvocation KernelArguments.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax.
Import ListNotations.
Lemma pure_initial_barrier_record:forall settings capabilities body participants memory initial,
 initialize_barriers settings capabilities body participants memory=Returned initial->
 initial={|collective_settings:=settings;collective_capabilities:=capabilities;
 collective_threads:=map(fun participant=>start_collective(start_thread
  {|seed_context:=participant_context participant;seed_body:=body;seed_environment:=participant_environment participant|}))participants;
 collective_memory:=memory;collective_publications:=[]|}.
Proof.
 intros;unfold initialize_barriers,initialize_interleaving in H.
 destruct(_&&_&&_);[|discriminate];destruct(check_launch _ _)as[[]|r| |r|r];cbn[bind_execution]in H;try discriminate.
 destruct(check_pool _ _)as[[]|r| |r|r];cbn[bind_execution]in H;try discriminate.
 destruct(owners_distinctb _);cbn[bind_execution]in H;try discriminate.
 destruct(full_blocksb _ _);[|discriminate];inversion H;subst;rewrite !map_map;reflexivity.
Qed.
Theorem pure_attributed_initial:forall rule settings capabilities body contexts parameters values caller declarations instances first second,
 initialize_attributed_invocation settings capabilities body contexts parameters values caller declarations instances=Returned first->
 initialize_attributed_invocation settings capabilities(pure_region rule body)contexts parameters values caller declarations instances=Returned second->
 second=pure_state rule first.
Proof.
 intros rule settings capabilities body contexts parameters values caller declarations instances first second First Second.
 unfold initialize_attributed_invocation in First,Second.
 destruct(_&&_&&_&&_);[|discriminate];destruct(attach_arguments _ _)as[arguments|r| |r|r];
 cbn[bind_execution]in First,Second;try discriminate;destruct(check_arguments _ _ _ _);[|discriminate].
 destruct(attributed_participants _ _ _ _)as[participants|r| |r|r];cbn[bind_execution]in First,Second;try discriminate.
 apply initialize_full_launch_origin in First as[First _];apply initialize_full_launch_origin in Second as[Second _].
 apply pure_initial_barrier_record in First,Second;rewrite First,Second;unfold pure_state;cbn;f_equal.
 rewrite map_map;apply map_ext;intros;reflexivity.
Qed.
