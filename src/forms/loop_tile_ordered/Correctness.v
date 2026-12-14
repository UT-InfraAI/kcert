(** Exact instruction law for the canonical decoded ordered-tiling candidate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStraightRegion.
From Kcert.Forms.loop_tile_ordered Require Import OrderedTileScopedComparison.
From Kcert.Analyses Require Import execution.TerminalValueLoopExecution base.OrdinaryTerminalSuffix.
From Kcert.Forms.loop_tile_ordered Require Import Decoded.
From Kcert.Analyses Require Import execution.StructuredBodyCorrespondence.
Import ListNotations.
Open Scope Z_scope.
Theorem ordered_tile_decoded_instruction_joint_completion : forall iw cfg context base source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments initial results types body candidate env values memory source_local source_memory target_local target_memory,
 ordered_tile_runtime_instruction base(Z.of_nat width)stride(ForInstruction lower upper step induction arguments initial results types body)=Some candidate->
 check_execution_context iw context=Returned tt->bounded_structured_regionb base body=true->
 identities_below base(induction::arguments)->~In induction arguments->
 (0<width)%nat->0<stride->0<=lane<stride->0<=rows<cap->
 cap+stride<scalar_half iw Index->Z.of_nat width*stride<scalar_half iw Index->
 env lower=Some(ScalarBinding(Bits Index lane))->env upper=Some(ScalarBinding(Bits Index rows))->env step=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings env initial=Returned values->runtime_arguments_check iw types values=true->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results types body)env memory=Returned(source_local,source_memory)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 candidate env memory=Returned(target_local,target_memory)->
 source_local=target_local /\source_memory=target_memory.
Proof.
 intros iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results types body candidate env values memory source_local source_memory target_local target_memory
 Candidate Context Body Ids Fresh Width Stride Lane Rows Cap Span Lower Upper Step Initial Values Source Target.
 unfold ordered_tile_runtime_instruction in Candidate;injection Candidate as Equal;subst candidate.
 unfold ordered_tile_runtime_controls in Target.
 eapply(tile_scoped_instruction_joint_completion iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results
 (seq(base+16)%nat(length arguments))(seq(base+16+length arguments)%nat(length arguments))
 (seq(base+16+2*length arguments)%nat(length arguments))(seq(base+16+3*length arguments)%nat(length arguments))
 (seq(base+16+4*length arguments)%nat(length arguments))types body env values memory source_local source_memory target_local target_memory);try eassumption.
 all:apply Forall_forall;intros id Member;apply in_seq in Member;lia.
Qed.
Theorem ordered_tile_decoded_instruction_thread_prefix : forall iw cfg context base source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments initial results types body candidate env values memory source_local target_local target_memory expected following_types following continuation,
 ordered_tile_runtime_instruction base(Z.of_nat width)stride(ForInstruction lower upper step induction arguments initial results types body)=Some candidate->
 check_execution_context iw context=Returned tt->bounded_structured_regionb base body=true->
 identities_below base(induction::arguments)->~In induction arguments->
 (0<width)%nat->0<stride->0<=lane<stride->0<=rows<cap->
 cap+stride<scalar_half iw Index->Z.of_nat width*stride<scalar_half iw Index->
 env lower=Some(ScalarBinding(Bits Index lane))->env upper=Some(ScalarBinding(Bits Index rows))->env step=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings env initial=Returned values->runtime_arguments_check iw types values=true->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results types body)env memory=Returned(source_local,memory)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 candidate env memory=Returned(target_local,target_memory)->
 thread_execution iw cfg context
 (ThreadRunning expected following_types(RegionDo candidate following)env continuation)memory
 (ThreadRunning expected following_types following source_local continuation)memory.
Proof.
 intros iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results types body candidate env values memory source_local target_local target_memory expected following_types following continuation
 Candidate Context Body Ids Fresh Width Stride Lane Rows Cap Span Lower Upper Step Initial Values Source Target.
 destruct(ordered_tile_decoded_instruction_joint_completion iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results types body candidate env values memory source_local memory target_local target_memory
 Candidate Context Body Ids Fresh Width Stride Lane Rows Cap Span Lower Upper Step Initial Values Source Target)as[SameEnvironment SameMemory].
 subst target_local target_memory.
 eapply instruction_thread_execution;[exact Context| |exact Target].
 unfold region_thread_correspondence;intros;eapply eval_region_thread_execution;eassumption.
Qed.
Theorem ordered_tile_decoded_publication_prefix : forall iw cfg context base source_fuel target_fuel width stride lane rows cap
 lower upper step induction arguments initial results types body candidate env values memory source_local target_local target_memory expected following_types following continuation terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory,
 ordered_tile_runtime_instruction base(Z.of_nat width)stride(ForInstruction lower upper step induction arguments initial results types body)=Some candidate->
 check_execution_context iw context=Returned tt->bounded_structured_regionb base body=true->
 identities_below base(induction::arguments)->~In induction arguments->
 (0<width)%nat->0<stride->0<=lane<stride->0<=rows<cap->
 cap+stride<scalar_half iw Index->Z.of_nat width*stride<scalar_half iw Index->
 env lower=Some(ScalarBinding(Bits Index lane))->env upper=Some(ScalarBinding(Bits Index rows))->env step=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings env initial=Returned values->runtime_arguments_check iw types values=true->
 eval_instruction_in_context iw cfg context source_fuel(eval_region_in_context source_fuel iw cfg context)
 (ForInstruction lower upper step induction arguments initial results types body)env memory=Returned(source_local,memory)->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
 candidate env memory=Returned(target_local,target_memory)->
 thread_execution iw cfg context
 (ThreadRunning expected following_types(RegionDo(ForInstruction lower upper step induction arguments initial results types body)following)env continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory->
 thread_execution iw cfg context
 (ThreadRunning expected following_types(RegionDo candidate following)env continuation)memory
 (ThreadRunning terminal_expected terminal_types(RegionDo(BarrierInstruction operation operands)terminal_following)terminal_env terminal_continuation)final_memory.
Proof.
 intros iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results types body candidate env values memory source_local target_local target_memory
 expected following_types following continuation terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory
 Candidate Context Body Ids Fresh Width Stride Lane Rows Cap Span Lower Upper Step Initial Values Source Target Publication.
 pose proof(actual_terminal_loop_evaluation_has_thread_prefix source_fuel iw cfg context lower upper step induction arguments initial results types body env memory source_local expected following_types following continuation Context Source)as SourcePrefix.
 pose proof(thread_execution_barrier_suffix iw cfg context _ _ _ _ terminal_expected terminal_types operation operands terminal_following terminal_env terminal_continuation final_memory SourcePrefix Publication)as Suffix.
 eapply thread_execution_trans;[|exact Suffix].
 eapply(ordered_tile_decoded_instruction_thread_prefix iw cfg context base source_fuel target_fuel width stride lane rows cap lower upper step induction arguments initial results types body candidate env values memory source_local target_local target_memory expected following_types following continuation);eassumption.
Qed.
