(** A checked eight-slot schema discharges global layout and initialization for
    arbitrary caller entries from which the runtime actually prepared its grid. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext Interleaving FiniteMemory NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract GridSourceRefinement.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.grid Require Import RnnSourceRun RnnSourcePhases.
From Kcert.Analyses.phases Require Import WordMemory ViewAccess.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnValue RnnRun2 RnnFootPairs RnnLaunchApart
 RnnStageSchema RnnCallerBytes RnnScratchRebase RnnRebasedLaunch RnnActualCaller RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_input_word cfg (memory:byte_memory) view i :=
 match memory (view_allocation view) with Some a=>rnn_caller_word cfg a i | None=>0 end.

Lemma rnn_schema_caller_placement : forall target source selector input kernel ps init aligned cfg sig schema ext lstm,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) -> rnn_rebased_memory init aligned ->
 input_contract_valid Index64 cfg sig schema (input_values input) (input_caller input) ->
 rnn_stage_schema_check lstm sig schema ext=true -> forall k,In k global_ids ->
 let v:=rnn_prepared_view (input_values input) (input_instances input) ext 0 k in
 nth_error (input_values input) k=Some (FloatingMemrefBinding Binary32 v) /\
 (exists a,listed_memory (input_caller input) (view_allocation v)=Some a) /\
 rnn_prepared_domain aligned v=GlobalDomain /\
 rnn_view_placement aligned v (ext k) (rnn_prepared_domain aligned v) (rnn_prepared_base aligned v).
Proof.
 intros * Prep Rel Contract Check k K v.
 destruct (rnn_schema_slot _ _ _ _ Check _ K) as [Sig _].
 assert (Present:nth_error (input_values input) k<>None).
 { apply nth_error_Some. destruct Contract as [Types _].
   rewrite <-(Forall2_length Types);apply nth_error_Some;rewrite Sig;discriminate. }
 destruct (nth_error (input_values input) k) as [val|] eqn:Val;[|contradiction].
 destruct (input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract Sig Val)
   as [view[a[->[_[Found[Live[Dom[Admit[El[_[Off[Ext[Stride _]]]]]]]]]]]]].
 assert (Equal:v=view).
 { unfold v,rnn_prepared_view;rewrite (proj2 (Nat.ltb_lt _ _) (proj1 (rnn_global_small _) K)),Val;reflexivity. }
 rewrite Equal. destruct (rnn_rebased_caller_lookup _ _ _ _ _ _ _ _ _ _ Prep Rel Found) as [At _].
 unfold rnn_prepared_domain,rnn_prepared_base;rewrite At,Dom.
 split;[reflexivity|split;[exists a;exact Found|split;[reflexivity|]]].
 exists a;split;[exact At|split;[exact Dom|split;[reflexivity|]]].
 split;[unfold flat_view;auto|split;[exact Live|]]. intros i I.
 destruct (admit_descriptor_sound _ _ _ _ Admit) as [_ [b [Hit [_ [_ [_ Bound]]]]]].
 rewrite Found in Hit;injection Hit as <-.
 unfold view_byte_end,view_last_element,view_empty in Bound;rewrite El,Off,Ext,Stride in Bound.
 cbn [storage_bytes List.existsb view_span] in Bound.
 destruct (Z.eqb_spec (ext k) 0);[lia|];cbn [orb] in Bound;change (Z.of_nat 4) with 4 in Bound;lia.
Qed.

Theorem rnn_schema_caller_data : forall target source selector input kernel ps init aligned cfg sig schema ext lstm,
 prepare_grid_invocation target source selector input=Returned (kernel,ps,init) -> rnn_rebased_memory init aligned ->
 input_contract_valid Index64 cfg sig schema (input_values input) (input_caller input) ->
 rnn_stage_schema_check lstm sig schema ext=true -> config_alignment cfg Store32=4 ->
 forall k context owner mode,In k global_ids -> rnn_slot_access lstm k mode=true ->
 let v:=rnn_prepared_view (input_values input) (input_instances input) ext 0 k in
 let m:=listed_memory (input_caller input) in let word:=rnn_input_word cfg m v in
 nth_error (input_values input) k=Some (FloatingMemrefBinding Binary32 v) /\
 rnn_prepared_domain aligned v=GlobalDomain /\
 view_at Index64 cfg owner mode aligned v (ext k) (rnn_prepared_domain aligned v) (rnn_prepared_base aligned v) /\
 rs_view cfg context mode m v (ext k) /\
 (exists a,m (view_allocation v)=Some a) /\
 (forall n,rnn_initialized_slot lstm k=true -> ext k=Z.of_nat n ->
  (forall i,word_valid (word i)) /\ rk_words cfg m v n word /\ words_at cfg aligned (view_allocation v) n word).
Proof.
 intros target source selector input kernel ps init aligned cfg sig schema ext lstm Prep Rel Contract Check Cfg
 k context owner mode K Can v m word.
 destruct (rnn_schema_slot _ _ _ _ Check _ K) as [Sig[Half[[req[Req[Position[Align[Read[Write Init]]]]]] _]]].
 assert (Mode:(match mode with ReadAccess=>buffer_readable req|WriteAccess=>buffer_writable req end)=true).
 { destruct mode;[apply Read|apply Write];exact Can. }
 destruct (rnn_actual_caller_view _ _ _ _ _ _ _ _ _ _ _ Prep Rel Contract k ext req context owner mode 0
  (proj1 (rnn_global_small _) K) Sig Req Position Align Mode Cfg Half) as [Val[Dom[Ready[Serial[a[Found[At Regions]]]]]]].
 fold v in Val,Dom,Ready,Serial,Found,At;fold m in Serial,Found. split;[exact Val|split;[exact Dom|]].
 split;[rewrite Dom;exact Ready|split;[exact Serial|split;[exists a;exact Found|]]].
 intros n First Ext;destruct (Init First) as [region[Member Full]].
 destruct Ready as [other[R _]];destruct (ready_flat _ _ _ _ _ _ _ _ R) as [El[Off _]].
 destruct (rnn_region_full _ _ _ _ _ Full Val El Off) as [Start Count].
 rewrite Ext in Count;unfold word,rnn_input_word;rewrite Found.
 eapply rnn_shared_caller_words;[exact Regions|exact Member|exact Start|exact Count|exact Found|exact At].
Qed.
