(** Decode the current paired member prefix. All retained syntax is checked
    against the actual source. No execution evidence is an input to decoding. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixSplit execution.BoundedStructured execution.StructuredBodyCorrespondence execution.StructuredEquality readonly.ReadonlyRegion prefix.PurePrefix base.BoundedEnvironment coarsen.CoarsenedPhaseDecode execution.StructuredInstructionChain prefix.InferredPrefixCursor scheduling.ThreadFragmentContext.
Import ListNotations.

Record fusion_source_member := {
 fusion_member_outer_setup:list structured_instruction;
 fusion_member_inner_setup:list structured_instruction;
 fusion_member_lower:nat; fusion_member_upper:nat; fusion_member_step:nat;
 fusion_member_induction:nat;
 fusion_member_arguments:list nat; fusion_member_initial:list nat;
 fusion_member_results:list nat; fusion_member_types:list runtime_type;
 fusion_member_body:structured_region; fusion_member_suffix:structured_region
}.
Definition fusion_member_loop member := ForInstruction
 (fusion_member_lower member)(fusion_member_upper member)(fusion_member_step member)(fusion_member_induction member)
 (fusion_member_arguments member)(fusion_member_initial member)(fusion_member_results member)(fusion_member_types member)
 (fusion_member_body member).
Definition fusion_member_inner_region member := fold_right RegionDo
 (RegionDo(fusion_member_loop member)(fusion_member_suffix member))(fusion_member_inner_setup member).
Definition fusion_member_outer_region truth member := fold_right RegionDo
 (RegionDo(private_void_scope truth(fusion_member_inner_region member))(RegionEnd YieldExit[]))
 (fusion_member_outer_setup member).
Definition fusion_member_instruction truth member := private_void_scope truth(fusion_member_outer_region truth member).

Definition fusion_split_readonly_setup:=readonly_prefix_split.
Theorem fusion_split_readonly_setup_exact:forall source prefix rest,
 fusion_split_readonly_setup source=(prefix,rest)->source=fold_right RegionDo rest prefix.
Proof. apply readonly_prefix_split_exact. Qed.
Theorem fusion_split_readonly_setup_checked:forall source prefix rest,
 fusion_split_readonly_setup source=(prefix,rest)->forallb readonly_primitiveb prefix=true.
Proof. apply readonly_prefix_split_checked. Qed.
Definition decode_fusion_member instruction:option fusion_source_member := match instruction with
 |IfInstruction _[][]outer(RegionEnd YieldExit[])=>
 let '(outer_setup,outer_tail):=coarsened_split_setup outer in
 match outer_tail with
 |RegionDo(IfInstruction _[][]inner(RegionEnd YieldExit[]))(RegionEnd YieldExit[])=>
 let '(inner_setup,inner_tail):=fusion_split_readonly_setup inner in
 match inner_tail with
 |RegionDo(ForInstruction lower upper step induction arguments initial results types body)suffix=>
 Some{|fusion_member_outer_setup:=outer_setup;fusion_member_inner_setup:=inner_setup;
 fusion_member_lower:=lower;fusion_member_upper:=upper;fusion_member_step:=step;fusion_member_induction:=induction;
 fusion_member_arguments:=arguments;fusion_member_initial:=initial;fusion_member_results:=results;
 fusion_member_types:=types;fusion_member_body:=body;fusion_member_suffix:=suffix|}
 |_=>None end|_=>None end|_=>None end.
Definition fusion_member_checkb bound member :=
 forallb pure_prefix_instruction(fusion_member_outer_setup member)&&
 forallb readonly_primitiveb(fusion_member_inner_setup member)&&readonly_regionb(fusion_member_body member)&&
 Nat.eqb(length(fusion_member_arguments member))(length(fusion_member_types member))&&
 Nat.eqb(length(fusion_member_initial member))(length(fusion_member_types member))&&
 Nat.eqb(length(fusion_member_results member))(length(fusion_member_types member))&&
 fragment_void_rootb YieldExit(fusion_member_suffix member)&&
 bounded_structured_regionb bound(RegionDo(fusion_member_loop member)(fusion_member_suffix member)).
Record checked_fusion_member bound truth instruction := {
 checked_fusion_member_source:fusion_source_member;
 checked_fusion_member_exact:instruction=fusion_member_instruction truth checked_fusion_member_source;
 checked_fusion_member_checks:fusion_member_checkb bound checked_fusion_member_source=true
}.
Definition certify_fusion_member bound truth instruction:option(checked_fusion_member bound truth instruction).
Proof.
 destruct(decode_fusion_member instruction)as[member|];[|exact None].
 destruct(structured_instruction_eq_dec instruction(fusion_member_instruction truth member))as[Exact|Different];[|exact None].
 destruct(fusion_member_checkb bound member)eqn:Checks;[|exact None].
 exact(Some{|checked_fusion_member_source:=member;checked_fusion_member_exact:=Exact;checked_fusion_member_checks:=Checks|}).
Defined.
Theorem checked_fusion_member_readonly_loop:forall bound truth instruction(checked:checked_fusion_member bound truth instruction),
 readonly_instructionb(fusion_member_loop(checked_fusion_member_source _ _ _ checked))=true.
Proof.
 intros bound truth instruction[member Exact Checks];cbn;unfold fusion_member_checkb in Checks;
 repeat rewrite Bool.andb_true_iff in Checks;unfold fusion_member_loop;cbn[readonly_instructionb];tauto.
Qed.
Theorem checked_fusion_member_loop_arities:forall bound truth instruction(checked:checked_fusion_member bound truth instruction),
 let member:=checked_fusion_member_source _ _ _ checked in
 length(fusion_member_arguments member)=length(fusion_member_types member)/\
 length(fusion_member_initial member)=length(fusion_member_types member)/\
 length(fusion_member_results member)=length(fusion_member_types member).
Proof.
 intros bound truth instruction[member Exact Checks];cbn;unfold fusion_member_checkb in Checks;
 repeat rewrite Bool.andb_true_iff in Checks;repeat split;apply Nat.eqb_eq;tauto.
Qed.

Definition fusion_source_truth truth := ScalarInstruction truth
 {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[].
Record fusion_source_phase := {
 fusion_phase_truth:nat;
 fusion_phase_first:fusion_source_member; fusion_phase_second:fusion_source_member;
 fusion_phase_barrier:barrier_operation; fusion_phase_after:structured_region
}.
Definition fusion_phase_prefix phase :=
 [fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase);
  fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase)].
Definition fusion_phase_source_region phase := RegionDo(fusion_source_truth(fusion_phase_truth phase))
 (fold_right RegionDo(RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase))
 (fusion_phase_prefix phase)).
Record checked_fusion_source_phase bound source := {
 checked_fusion_phase:fusion_source_phase;
 checked_fusion_phase_exact:source=fusion_phase_source_region checked_fusion_phase;
 checked_fusion_phase_first:fusion_member_checkb bound(fusion_phase_first checked_fusion_phase)=true;
 checked_fusion_phase_second:fusion_member_checkb bound(fusion_phase_second checked_fusion_phase)=true;
 checked_fusion_phase_barrier:barrier_declaration_check(fusion_phase_barrier checked_fusion_phase)=true;
 checked_fusion_phase_bounded:structured_identity_bound_check bound source=true
}.
Definition certify_fusion_source_phase bound source:option(checked_fusion_source_phase bound source).
Proof.
 destruct source as[kind values|head tail];[exact None|].
 destruct head as[truth operation operands| | | | | | | | | | | ];
 [|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None|exact None].
 destruct tail as[kind values|first tail];[exact None|].
 destruct tail as[kind values|second tail];[exact None|].
 destruct tail as[kind values|barrier after];[exact None|].
 destruct barrier as[| | | | | | |barrier operands'| | | | ];
 [exact None|exact None|exact None|exact None|exact None|exact None|exact None| |exact None|exact None|exact None|exact None].
 destruct(certify_fusion_member bound truth first)as[First|];[|exact None].
 destruct(certify_fusion_member bound truth second)as[Second|];[|exact None].
 pose(phase:={|fusion_phase_truth:=truth;fusion_phase_first:=checked_fusion_member_source _ _ _ First;
 fusion_phase_second:=checked_fusion_member_source _ _ _ Second;fusion_phase_barrier:=barrier;fusion_phase_after:=after|}).
 pose(source:=RegionDo(ScalarInstruction truth operation operands)
 (RegionDo first(RegionDo second(RegionDo(BarrierInstruction barrier operands')after)))).
 destruct(structured_region_eq_dec source(fusion_phase_source_region phase))as[Exact|Different];[|exact None].
 destruct(barrier_declaration_check barrier)eqn:Barrier;[|exact None].
 destruct(structured_identity_bound_check bound source)eqn:Bound;[|exact None].
 refine(Some{|checked_fusion_phase:=phase;checked_fusion_phase_exact:=Exact;
 checked_fusion_phase_first:=checked_fusion_member_checks _ _ _ First;
 checked_fusion_phase_second:=checked_fusion_member_checks _ _ _ Second;
 checked_fusion_phase_barrier:=Barrier;checked_fusion_phase_bounded:=Bound|}).
Defined.
Theorem checked_fusion_phase_retained_continuation:forall bound source(checked:checked_fusion_source_phase bound source),
 source=RegionDo(fusion_source_truth(fusion_phase_truth(checked_fusion_phase _ _ checked)))
 (fold_right RegionDo
 (RegionDo(BarrierInstruction(fusion_phase_barrier(checked_fusion_phase _ _ checked))[])
 (fusion_phase_after(checked_fusion_phase _ _ checked)))(fusion_phase_prefix(checked_fusion_phase _ _ checked))).
Proof. intros;exact(checked_fusion_phase_exact _ _ checked). Qed.
