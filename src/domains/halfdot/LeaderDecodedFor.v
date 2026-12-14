(** Exact structured For invocation and complete published-list extraction. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
From Kcert.Domains.halfdot Require Import LeaderDecodedLoop.
Import ListNotations.
Open Scope Z_scope.
Theorem leader_decoded_for_actual_runtime : forall iw cfg context fuel parent memory lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids
 lower_raw upper_raw stride_raw initial local final,
 lookup_scalar parent lower_id=Returned(Bits Index lower_raw)->
 lookup_scalar parent upper_id=Returned(Bits Index upper_raw)->
 lookup_scalar parent stride_id=Returned(Bits Index stride_raw)->
 lookup_bindings parent[zero_id;true_word_id]=Returned initial ->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (leader_decoded_for lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids)parent memory=Returned(local,final)->
 (0<signed_bits iw Index stride_raw) /\exists values,
 run_runtime_for fuel iw leader_region_types(leader_decoded_loop_body fuel iw cfg context parent ids)
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)initial memory=Returned(values,final) /\
 bind_runtime_values parent[result_id;flag_id]values=Returned local.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids
 lower_raw upper_raw stride_raw initial local final Lower Upper Stride Initial Execute.
 unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 cbn[leader_decoded_for]in Execute;rewrite Lower,Upper,Stride,Initial in Execute;cbn[bind_execution leader_region_types]in Execute.
 unfold leader_region_types in Execute;cbn[List.length Nat.eqb andb]in Execute.
 unfold eval_runtime_for,eval_typed_for in Execute.
 destruct(scalar_arguments_check iw[Index;Index;Index][Bits Index lower_raw;Bits Index upper_raw;Bits Index stride_raw]&&
 runtime_arguments_check iw[FloatingType Binary32;ScalarType(Integer W32)]initial);cbn[bind_execution]in Execute;try discriminate.
 destruct(0<?signed_bits iw Index stride_raw)eqn:Positive;[|discriminate].
 change(bind_instruction_results parent[result_id;flag_id]
 (run_runtime_for fuel iw leader_region_types(leader_decoded_loop_body fuel iw cfg context parent ids)
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)initial memory)=Returned(local,final))in Execute.
 unfold bind_instruction_results in Execute.
 destruct(run_runtime_for fuel iw leader_region_types(leader_decoded_loop_body fuel iw cfg context parent ids)
 (signed_bits iw Index lower_raw)(signed_bits iw Index upper_raw)(signed_bits iw Index stride_raw)initial memory)
 as[[values state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values parent[result_id;flag_id]values)as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst bound state;split;[apply Z.ltb_lt;exact Positive|exists values;auto].
Qed.
Lemma leader_index_signed_small : forall iw index,
 0<=index<scalar_half iw Index ->signed_bits iw Index index=index.
Proof.
 intros iw index Range;assert(HalfMod:scalar_half iw Index<scalar_modulus iw Index)by(destruct iw;vm_compute;reflexivity).
 unfold signed_bits;rewrite normalize_bits_small by lia.
 assert(Test:index>=?scalar_half iw Index=false)by(rewrite Z.geb_leb;apply Z.leb_gt;lia).
 rewrite Test;reflexivity.
Qed.
Theorem actual_decoded_leader_for_complete_trace : forall iw cfg context fuel parent memory lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids
 partial_view flag_view published initial valid local final,
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view(Z.of_nat(length published))->
 dense_owned_word_access iw cfg(execution_access_context context)memory flag_view(Z.of_nat(length published))->
 Z.of_nat(length published)<scalar_half iw Index ->
 leader_slots_from iw cfg memory partial_view flag_view 0 published ->
 parent(leader_partial_view_id ids)=Some(FloatingMemrefBinding Binary32 partial_view)->
 parent(leader_flag_view_id ids)=Some(MemrefBinding flag_view)->
 lookup_scalar parent lower_id=Returned(Bits Index 0)->
 lookup_scalar parent upper_id=Returned(Bits Index(Z.of_nat(length published)))->
 lookup_scalar parent stride_id=Returned(Bits Index 1)->
 lookup_bindings parent[zero_id;true_word_id]=Returned[initial;leader_flag_binding valid]->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (leader_decoded_for lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids)parent memory=Returned(local,final)->
 exists result flag,final=memory /\
 bind_runtime_values parent[result_id;flag_id][result;leader_flag_binding flag]=Returned local /\
 published_leader_fold_trace iw cfg(execution_access_context context)memory partial_view flag_view(Z.of_nat(length published))0 initial valid published result flag.
Proof.
 intros iw cfg context fuel parent memory lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids
 partial_view flag_view published initial valid local final PA FA UpperRange Slots PV FV Lower Upper Stride Initial Execute.
 destruct(leader_decoded_for_actual_runtime iw cfg context fuel parent memory lower_id upper_id stride_id zero_id true_word_id result_id flag_id ids
 0(Z.of_nat(length published))1[initial;leader_flag_binding valid]local final Lower Upper Stride Initial Execute)
 as[Positive[values[Run Bind]]].
 assert(HalfLarge:1<scalar_half iw Index)by(destruct iw;vm_compute;reflexivity).
 rewrite(leader_index_signed_small iw 0 ltac:(lia)),(leader_index_signed_small iw 1 ltac:(lia)),
 (leader_index_signed_small iw(Z.of_nat(length published))ltac:(lia))in Run.
 assert(ModBound:Z.of_nat(length published)<=scalar_modulus iw Index).
 { assert(HalfMod:scalar_half iw Index<scalar_modulus iw Index)by(destruct iw;vm_compute;reflexivity);lia. }
 replace(Z.of_nat(length published))with(0+Z.of_nat(length published))in Run by lia.
 destruct(actual_runtime_leader_complete_trace published fuel fuel iw cfg context parent ids memory partial_view flag_view
 (Z.of_nat(length published))0 initial valid values final PA FA ltac:(lia)ltac:(lia)ModBound Slots PV FV Run)
 as(result&flag&Values&Memory&Trace).
 subst values;exists result,flag;repeat split;assumption.
Qed.
