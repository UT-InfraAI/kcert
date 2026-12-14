(** Build one guarded, private fused prefix from the current source plan.
    The retained barrier and following region keep their exact source syntax. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import fusion.FusedSourceDecode prefix.PurePrefix execution.ScopedRegionApplication execution.ScopedPairedRegion execution.CheckedScopedPairedRegion execution.ScopedReadonlyLoopFusion publication.ScopedFusionPublication readonly.ReadonlyControlGuard execution.StructuredInstructionChain readonly.ReadonlyRegion rewrite.ScalarReplayFacts execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import fusion.FusedSetupExports.
Import ListNotations.
Open Scope nat_scope.
Record fusion_program_ids := {
 fusion_ids_truth:nat;
 fusion_ids_first_exports:list nat;fusion_ids_second_exports:list nat;
 fusion_ids_induction:nat;
 fusion_ids_first_arguments:list nat;fusion_ids_second_arguments:list nat;
 fusion_ids_first_results:list nat;fusion_ids_second_results:list nat;
 fusion_ids_first_yields:list nat;fusion_ids_second_yields:list nat;
 fusion_ids_guard_base:nat
}.
Definition allocate_fusion_program_ids bound first_static second_static first_carries second_carries :=
 let exports:=S bound in
 let induction:=exports+first_static+second_static in
 let arguments:=S induction in
 let results:=arguments+first_carries+second_carries in
 let yields:=results+first_carries+second_carries in
 {|fusion_ids_truth:=bound;fusion_ids_first_exports:=seq exports first_static;
 fusion_ids_second_exports:=seq(exports+first_static)second_static;fusion_ids_induction:=induction;
 fusion_ids_first_arguments:=seq arguments first_carries;fusion_ids_second_arguments:=seq(arguments+first_carries)second_carries;
 fusion_ids_first_results:=seq results first_carries;fusion_ids_second_results:=seq(results+first_carries)second_carries;
 fusion_ids_first_yields:=seq yields first_carries;fusion_ids_second_yields:=seq(yields+first_carries)second_carries;
 fusion_ids_guard_base:=yields+first_carries+second_carries|}.
Definition fusion_member_setup member := fusion_member_outer_setup member++fusion_member_inner_setup member.
Definition fusion_member_captures member := fusion_setup_bindings(fusion_member_setup member).
Definition fusion_member_capture_ids member := map fst(fusion_member_captures member).
Definition fusion_member_capture_types member := map snd(fusion_member_captures member).
Definition fusion_phase_ids bound phase := allocate_fusion_program_ids bound
 (length(fusion_member_captures(fusion_phase_first phase)))(length(fusion_member_captures(fusion_phase_second phase)))
 (length(fusion_member_types(fusion_phase_first phase)))(length(fusion_member_types(fusion_phase_second phase))).
Fixpoint fusion_exported_id (originals exported:list nat) id := match originals,exported with
 |original::rest,value::tail=>if Nat.eqb original id then value else fusion_exported_id rest tail id
 |_,_=>id end.
Definition fusion_exported_ids member exported ids := map(fusion_exported_id(fusion_member_capture_ids member)exported)ids.
Definition fusion_member_controls member := [fusion_member_lower member;fusion_member_upper member;fusion_member_step member].
Definition fusion_phase_control_pairs bound phase := let ids:=fusion_phase_ids bound phase in combine
 (fusion_exported_ids(fusion_phase_first phase)(fusion_ids_first_exports ids)(fusion_member_controls(fusion_phase_first phase)))
 (fusion_exported_ids(fusion_phase_second phase)(fusion_ids_second_exports ids)(fusion_member_controls(fusion_phase_second phase))).
Definition fusion_phase_guard bound phase := let ids:=fusion_phase_ids bound phase in
 index_control_guard_program(fusion_ids_truth ids)(fusion_ids_guard_base ids)(fusion_phase_control_pairs bound phase).
Definition fusion_setup_export truth member exported := let body:=fold_right RegionDo
 (RegionEnd YieldExit(fusion_member_capture_ids member))(fusion_member_setup member)in
 IfInstruction truth exported(fusion_member_capture_types member)body body.
Definition fusion_loop_source_arguments member := fusion_member_capture_ids member++fusion_member_induction member::fusion_member_arguments member.
Definition fusion_loop_source_types member := fusion_member_capture_types member++ScalarType Index::fusion_member_types member.
Definition fusion_joint_body bound phase := let ids:=fusion_phase_ids bound phase in
 scoped_paired_region(fusion_ids_truth ids)
 (fusion_loop_source_arguments(fusion_phase_first phase))(fusion_loop_source_types(fusion_phase_first phase))
 (fusion_ids_first_exports ids++fusion_ids_induction ids::fusion_ids_first_arguments ids)
 (fusion_ids_first_yields ids)(fusion_member_types(fusion_phase_first phase))(fusion_member_body(fusion_phase_first phase))(fusion_ids_first_arguments ids)
 (fusion_loop_source_arguments(fusion_phase_second phase))(fusion_loop_source_types(fusion_phase_second phase))
 (fusion_ids_second_exports ids++fusion_ids_induction ids::fusion_ids_second_arguments ids)
 (fusion_ids_second_yields ids)(fusion_member_types(fusion_phase_second phase))(fusion_member_body(fusion_phase_second phase))(fusion_ids_second_arguments ids).
Definition fusion_joint_instruction bound phase := let ids:=fusion_phase_ids bound phase in
 let member:=fusion_phase_first phase in
 let rename:=fusion_exported_id(fusion_member_capture_ids member)(fusion_ids_first_exports ids)in
 ForInstruction(rename(fusion_member_lower member))(rename(fusion_member_upper member))(rename(fusion_member_step member))
 (fusion_ids_induction ids)(fusion_ids_first_arguments ids++fusion_ids_second_arguments ids)
 (fusion_exported_ids member(fusion_ids_first_exports ids)(fusion_member_initial member)++
 fusion_exported_ids(fusion_phase_second phase)(fusion_ids_second_exports ids)(fusion_member_initial(fusion_phase_second phase)))
 (fusion_ids_first_results ids++fusion_ids_second_results ids)
 (fusion_member_types member++fusion_member_types(fusion_phase_second phase))(fusion_joint_body bound phase).
Definition fusion_member_publication truth member exported results := scoped_region_application truth
 (fusion_member_capture_ids member++fusion_member_results member)
 (fusion_member_capture_types member++fusion_member_types member)(exported++results)[][](fusion_member_suffix member)[].
Definition fusion_phase_publications bound phase := let ids:=fusion_phase_ids bound phase in
 [fusion_member_publication(fusion_phase_truth phase)(fusion_phase_first phase)(fusion_ids_first_exports ids)(fusion_ids_first_results ids);
 fusion_member_publication(fusion_phase_truth phase)(fusion_phase_second phase)(fusion_ids_second_exports ids)(fusion_ids_second_results ids)].
Definition fusion_phase_setup bound phase := let ids:=fusion_phase_ids bound phase in
 [fusion_source_truth(fusion_ids_truth ids);
 fusion_setup_export(fusion_phase_truth phase)(fusion_phase_first phase)(fusion_ids_first_exports ids);
 fusion_setup_export(fusion_phase_truth phase)(fusion_phase_second phase)(fusion_ids_second_exports ids)]++fst(fusion_phase_guard bound phase).
Definition fusion_phase_fast_region bound phase := RegionDo(fusion_joint_instruction bound phase)
 (fold_right RegionDo(RegionEnd YieldExit[])(fusion_phase_publications bound phase)).
Definition fusion_phase_fallback phase := fold_right RegionDo(RegionEnd YieldExit[])(fusion_phase_prefix phase).
Definition fusion_phase_private_prefix bound phase := private_void_scope(fusion_phase_truth phase)
 (fold_right RegionDo
 (RegionDo(IfInstruction(snd(fusion_phase_guard bound phase))[][](fusion_phase_fast_region bound phase)(fusion_phase_fallback phase))
 (RegionEnd YieldExit[]))(fusion_phase_setup bound phase)).
Definition fusion_phase_candidate_region bound phase := RegionDo(fusion_source_truth(fusion_phase_truth phase))
 (RegionDo(fusion_phase_private_prefix bound phase)
 (RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase))).
Definition fusion_phase_program_checkb bound phase := let ids:=fusion_phase_ids bound phase in
 forallb pure_prefix_instruction(fusion_member_setup(fusion_phase_first phase))&&
 forallb pure_prefix_instruction(fusion_member_setup(fusion_phase_second phase))&&
 scoped_joint_loop_checksb bound(fusion_ids_truth ids)(fusion_ids_induction ids)
 (fusion_loop_source_arguments(fusion_phase_first phase))(fusion_loop_source_arguments(fusion_phase_second phase))
 (fusion_ids_first_arguments ids)(fusion_ids_second_arguments ids)(fusion_ids_first_yields ids)(fusion_ids_second_yields ids)
 (fusion_member_capture_types(fusion_phase_first phase))(fusion_member_capture_types(fusion_phase_second phase))
 (fusion_member_types(fusion_phase_first phase))(fusion_member_types(fusion_phase_second phase))
 (fusion_member_body(fusion_phase_first phase))(fusion_member_body(fusion_phase_second phase))&&
 scoped_publication_checksb bound(fusion_member_capture_ids(fusion_phase_first phase)++fusion_member_results(fusion_phase_first phase))
 (fusion_member_capture_types(fusion_phase_first phase)++fusion_member_types(fusion_phase_first phase))(fusion_member_suffix(fusion_phase_first phase))&&
 scoped_publication_checksb bound(fusion_member_capture_ids(fusion_phase_second phase)++fusion_member_results(fusion_phase_second phase))
 (fusion_member_capture_types(fusion_phase_second phase)++fusion_member_types(fusion_phase_second phase))(fusion_member_suffix(fusion_phase_second phase)).
Record checked_fusion_phase_program bound phase := {
 fusion_phase_program_checked:fusion_phase_program_checkb bound phase=true
}.
Definition certify_fusion_phase_program bound phase:option(checked_fusion_phase_program bound phase).
Proof.
 destruct(fusion_phase_program_checkb bound phase)eqn:Check;[|exact None].
 exact(Some{|fusion_phase_program_checked:=Check|}).
Defined.
Theorem fusion_joint_instruction_readonly:forall bound phase,
 readonly_regionb(fusion_member_body(fusion_phase_first phase))=true->
 readonly_regionb(fusion_member_body(fusion_phase_second phase))=true->
 readonly_instructionb(fusion_joint_instruction bound phase)=true.
Proof. intros;unfold fusion_joint_instruction;cbn[readonly_instructionb];unfold fusion_joint_body;apply scoped_pair_readonly;assumption. Qed.
Theorem fusion_candidate_retains_barrier_and_continuation:forall bound phase,
 fusion_phase_candidate_region bound phase=RegionDo(fusion_source_truth(fusion_phase_truth phase))
 (RegionDo(fusion_phase_private_prefix bound phase)
 (RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase))).
Proof. reflexivity. Qed.
