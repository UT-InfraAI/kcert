(** Every actual source output event writes its warp payload. Inputs stay
    unchanged because the caller separates them from the output. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue RuntimeMemory NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame IterationFootprints IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures SubgroupSourceKernel I32SubgroupMemory
 SubgroupCallerViews SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldFold
 WarpFoldIteration WarpFoldFoldRun WarpFoldTail WarpFoldEvent WarpFoldSourceEvents WarpFoldWrites WarpFoldKernel.
Import ListNotations.
Open Scope Z_scope.

Lemma wf_mul_value:forall operation a b value,
 scalar_instruction operation=Binary Mul->scalar_result operation=Index->
 eval_scalar Index64 operation[Bits Index a;Bits Index b]=Returned value->value=make_bits Index64 Index(a*b).
Proof.
 intros operation a b value Opcode Result Eval;unfold eval_scalar in Eval.
 destruct(validate_scalar_operation Index64 operation);[|discriminate].
 destruct(scalar_arguments_check Index64(scalar_operands operation)[Bits Index a;Bits Index b]);[|discriminate].
 unfold eval_scalar_payload in Eval;rewrite Opcode in Eval;cbn[payload_of eval_binary_payload]in Eval.
 cbn[bind_execution]in Eval;injection Eval as <-;rewrite Result;reflexivity.
Qed.
Lemma wf_constant_pure:forall instructions,forallb wf_constantb instructions=true->forallb pure_prefix_instruction instructions=true.
Proof.
 induction instructions as[|instruction rest IH];intros Checked;[reflexivity|].
 cbn in Checked|-*;apply Bool.andb_true_iff in Checked as[Head Tail];rewrite IH by exact Tail.
 destruct instruction as[id operation[|]| | | | | | | | | |id operation[|]|];cbn in Head|-*;try discriminate;try reflexivity.
 all:destruct operation;try discriminate;reflexivity.
Qed.
Lemma wf_constant_readonly:forall instructions,forallb wf_constantb instructions=true->Forall readonly_instruction instructions.
Proof.
 induction instructions as[|instruction rest IH];intros Checked;constructor;cbn in Checked;apply Bool.andb_true_iff in Checked as[Head Tail];
 [destruct instruction as[id operation[|]| | | | | | | | | |id operation[|]|];cbn in Head|-*;try discriminate;exact I|apply IH;exact Tail].
Qed.
Lemma wf_pure_bound:forall instructions iw(cfg:byte_memory_config)context env local(memory:byte_memory),
 check_execution_context iw context=Returned tt->forallb pure_prefix_instruction instructions=true->
 Forall readonly_instruction instructions->eval_pure_prefix iw context instructions env=Returned local->
 forall id,In id(runtime_prefix_result_ids instructions)->local id<>None.
Proof.
 intros instructions iw cfg context env local memory Context Pure Readonly Run id Member.
 pose proof(subgroup_pure_prefix_run _ _ cfg _ _ _ memory Context Pure Run)as Prefix.
 assert(Straight:forallb warp_fold_straightb instructions=true).
 { clear-Readonly;induction Readonly as[|instruction rest Head Tail IH];[reflexivity|].
   cbn;rewrite IH;destruct instruction;cbn in Head|-*;try contradiction;reflexivity. }
 exact(warp_fold_prefix_bound _ _ _ _ _ _ _ _ _ _ Straight Prefix id Member).
Qed.

Section Chain.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable trees epilogue:list structured_instruction.
Variable roots:list nat.
Variable out_base:nat.
Variable parameters:list(nat*runtime_type).
Variable out_position:nat.
Variable columns count:Z.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis facts:wf_source_facts syntax families shared size captures trees epilogue roots out_base.
Hypothesis kernel:wf_kernel_facts syntax families shared size captures out_base parameters out_position columns count.

Lemma wf_root_literal:forall env root id value,
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root syntax)env=Returned root->
 In(subgroup_source_constant id Index value)(wf_root syntax)->root id=Some(ScalarBinding(make_bits Index64 Index value)).
Proof.
 intros env root id value Context Root Member.
 exact(subgroup_source_literal_capture(wf_root syntax)cfg context env root(fun _=>None)id Index value Context
  (wf_constant_pure _(wfk_root_constants _ _ _ _ _ _ _ _ _ _ kernel))(wf_constant_readonly _(wfk_root_constants _ _ _ _ _ _ _ _ _ _ kernel))Root Member).
Qed.

Theorem wf_event_writes:forall env root snapshot schema values entries output_view rows events memory final,
 input_contract_valid Index64 cfg(map snd parameters)schema values entries->
 native_argument_noaliasb(map snd parameters)schema out_position=true->
 parameter_environment parameters values env->argument_view values out_position=Some output_view->
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_root syntax)env=Returned root->
 wf_chain syntax cfg context memory events final->
 Forall(wf_event_capture syntax context root)events->
 Forall(fun event=>0<=wf_event_row event<rows /\0<=wf_event_column event<columns)events->
 rows*columns<2147483648->
 subgroup_unchanged_inputs(view_allocation output_view)memory snapshot->
 Forall(wf_event_write(view_allocation output_view)columns
  (wf_source_payload syntax families shared size captures epilogue roots columns count cfg context snapshot root))events /\
 subgroup_unchanged_inputs(view_allocation output_view)final snapshot.
Proof.
 intros env root snapshot schema values entries output_view rows events memory final Contract Noalias Parameters Output Context Root Chain.
 assert(RootParameters:parameter_environment parameters values root)
  by(eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Root|exact Parameters]).
 pose proof(wfk_root_constants _ _ _ _ _ _ _ _ _ _ kernel)as RootConstants.
 assert(Literal:forall id value,In(subgroup_source_constant id Index value)(wf_root syntax)->
  root id=Some(ScalarBinding(make_bits Index64 Index value)))by(intros;eapply wf_root_literal;eassumption).
 pose proof(wfk_columns_range _ _ _ _ _ _ _ _ _ _ kernel)as ColumnsRange.
 pose proof(wfk_count_range _ _ _ _ _ _ _ _ _ _ kernel)as CountRange.
 induction Chain as[memory|event following final Execute Chain IH];intros Captures Bounds Area Frame.
 - split;[constructor|exact Frame].
 - inversion Captures as[|? ? Capture TailCaptures];subst.
   inversion Bounds as[|? ? Bound TailBounds];subst;destruct Bound as[RowBound ColumnBound].
   unfold wf_event_capture,wf_column_capture in Capture.
   set(row:=wf_event_row event)in *.
   set(column:=wf_event_column event)in *.
   destruct(bind_fresh root(wf_row syntax)(ScalarBinding(make_bits Index64 Index row)))as[entered| | | |]eqn:Entered;
    cbn[bind_execution]in Capture;try discriminate.
   destruct(eval_pure_prefix Index64 context(wf_row_prefix syntax)entered)as[rowenv| | | |]eqn:RowEnv;cbn[bind_execution]in Capture;try discriminate.
   pose proof Execute as Run;unfold wf_event_exec,wf_column_region in Run.
   destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context(wfs_column_pure _ _ _ _ _ _ _ _ _ facts)Run)
    as[remaining[parent[Parent _]]].
   (* Every root, row and column binding persists into the output's parent. *)
   assert(EnteredKept:forall id value,root id=Some value->entered id=Some value)
    by(intros;eapply bind_fresh_preserves_known;eassumption).
   assert(RowKept:forall id value,entered id=Some value->rowenv id=Some value)by(eapply pure_prefix_preserves_existing;exact RowEnv).
   assert(ColumnKept:forall id value,rowenv id=Some value->wf_event_env event id=Some value)
    by(intros;eapply bind_fresh_preserves_known;eassumption).
   assert(ParentKept:forall id value,wf_event_env event id=Some value->parent id=Some value)
    by(eapply pure_prefix_preserves_existing;exact Parent).
   assert(Kept:forall id value,root id=Some value->parent id=Some value)
    by(intros;apply ParentKept,ColumnKept,RowKept,EnteredKept;assumption).
   assert(Small:forall value,0<=value<4611686018427387904->make_bits Index64 Index value=Bits Index value).
   { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
     change(scalar_modulus Index64 Index)with 18446744073709551616;lia. }
   assert(Zero:parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))).
   { apply Kept;rewrite(Literal _ _(wfk_zero _ _ _ _ _ _ _ _ _ _ kernel));reflexivity. }
   assert(One:parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))).
   { apply Kept;rewrite(Literal _ _(wfk_one _ _ _ _ _ _ _ _ _ _ kernel));reflexivity. }
   assert(Count:parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))).
   { apply Kept;rewrite(Literal _ _(wfk_count _ _ _ _ _ _ _ _ _ _ kernel)),Small by lia;reflexivity. }
   assert(Columns:root(wf_columns syntax)=Some(ScalarBinding(Bits Index columns))).
   { rewrite(Literal _ _(wfk_columns _ _ _ _ _ _ _ _ _ _ kernel)),Small by lia;reflexivity. }
   assert(CaptureBound:forall capture,In capture captures->parent(fst capture)<>None).
   { intros capture Member;destruct(wfk_capture_roots _ _ _ _ _ _ _ _ _ _ kernel capture Member)as[raw[Constant Range]].
     rewrite(Kept _ _(Literal _ _ Constant));discriminate. }
   assert(CaptureLanes:forall lane id scale,(lane<wf_lanes)%nat->In id(wf_support syntax shared size lane)->
    In(wf_rename syntax shared size lane id,scale)captures->
    parent id=wf_lane_parent captures parent lane(wf_rename syntax shared size lane id)).
   { intros lane id scale Lane Member Captured.
     destruct(wfk_capture_lanes _ _ _ _ _ _ _ _ _ _ kernel lane id scale Lane Member Captured)as[raw0[First[Constant Range]]].
     rewrite(Kept _ _(Literal _ _ Constant)).
     unfold wf_lane_parent.
     assert(Found:find(fun capture=>Nat.eqb(fst capture)(wf_rename syntax shared size lane id))captures=
      Some(wf_rename syntax shared size lane id,scale)).
     { pose proof(wfk_capture_names _ _ _ _ _ _ _ _ _ _ kernel)as Names.
       clear-Names Captured;induction captures as[|[name other]rest IHcaptures];[contradiction|].
       cbn in Captured|-*;inversion Names as[|? ? Outside Distinct];subst.
       destruct Captured as[Same|Inside].
       - injection Same as <- <-;rewrite Nat.eqb_refl;reflexivity.
       - destruct(Nat.eqb name(wf_rename syntax shared size lane id))eqn:Equal;[|apply IHcaptures;assumption].
         apply Nat.eqb_eq in Equal;subst name;exfalso;apply Outside;apply in_map_iff;
         exists(wf_rename syntax shared size lane id,scale);auto. }
     rewrite Found,(Kept _ _(Literal _ _ First)),(Small raw0)by lia;reflexivity. }
   assert(ParentParameters:parameter_environment parameters values parent)
    by(eapply parameter_environment_preserved;[intros id value Known;apply Kept;exact Known|exact RootParameters]).
   assert(Views:prefix_load_allocations_agree(wf_shared_part syntax shared++wf_segment_at syntax shared size 0)parent
    (wf_event_before event)snapshot).
   { eapply subgroup_caller_prefix_snapshot_frame;[exact Contract|exact Noalias|exact ParentParameters|exact Output|
     exact(wfk_inputs _ _ _ _ _ _ _ _ _ _ kernel)|exact Frame]. }
   destruct(subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParameters(wfk_view_parameter _ _ _ _ _ _ _ _ _ _ kernel))
    as[actual[ParentView[Width[Offset Strides]]]].
   assert(SameOutput:actual=output_view).
   { pose proof(wfk_view_position _ _ _ _ _ _ _ _ _ _ kernel)as Position.
     destruct(nth_error parameters out_position)as[[id ty]|]eqn:At;[|discriminate].
     apply Nat.eqb_eq in Position;subst id.
     destruct(ParentParameters _ _ _ At)as[binding[Value Known]].
     rewrite ParentView in Known;injection Known as <-.
     unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
   subst actual.
   destruct(wfk_out_base _ _ _ _ _ _ _ _ _ _ kernel)as[operation[BaseMember[Opcode Result]]].
   destruct(subgroup_pure_prefix_facts(wf_row_prefix syntax)cfg context entered rowenv(wf_event_before event)Context
    (wfk_row_pure _ _ _ _ _ _ _ _ _ _ kernel)(wfk_row_readonly _ _ _ _ _ _ _ _ _ _ kernel)RowEnv)as[_ RowFacts].
   rewrite Forall_forall in RowFacts;pose proof(RowFacts _ BaseMember)as BaseFact.
   destruct BaseFact as[args[value[Args[Eval BaseBound]]]].
   assert(RowValue:entered(wf_row syntax)=Some(ScalarBinding(Bits Index row))).
   { rewrite(bind_fresh_lookup _ _ _ _ Entered),Small by nia;reflexivity. }
   cbn[lookup_scalars]in Args;rewrite(RowKept _ _ RowValue),(RowKept _ _(EnteredKept _ _ Columns))in Args;cbn[bind_execution]in Args;injection Args as <-.
   rewrite(wf_mul_value _ _ _ _ Opcode Result Eval)in BaseBound.
   assert(Base:parent out_base=Some(ScalarBinding(Bits Index(row*columns)))).
   { apply ParentKept,ColumnKept;rewrite BaseBound,Small by nia;reflexivity. }
   assert(ColumnValue:parent(wf_column syntax)=Some(ScalarBinding(Bits Index column))).
   { apply ParentKept;rewrite(bind_fresh_lookup _ _ _ _ Capture),Small by lia;reflexivity. }
   destruct(wf_event_store_payload syntax families shared size captures trees epilogue roots out_base cfg context snapshot facts
    (wf_event_env event)parent(wf_event_fuel event)(wf_event_before event)(wf_event_after event)count(row*columns)column output_view
    Context Parent Zero One Count ltac:(change(scalar_half Index64 Index)with 9223372036854775808;lia)
    CaptureBound CaptureLanes(wfk_views _ _ _ _ _ _ _ _ _ _ kernel)Views ParentView Width Offset Strides Base ColumnValue
    ltac:(change(scalar_half Index64 Index)with 9223372036854775808;nia)Execute)
    as[allocation[Present Written]].
   assert(Write:wf_event_write(view_allocation output_view)columns
    (wf_source_payload syntax families shared size captures epilogue roots columns count cfg context snapshot root)event).
   { exists allocation;split;[exact Present|rewrite Written].
     unfold wf_event_output;fold row column.
     rewrite Z2Nat.id by nia.
     unfold wf_source_payload,wf_output_parent.
     rewrite Z2Nat.id by nia.
     replace((row*columns+column)/columns)with row by(apply Z.div_unique with(r:=column);lia).
     replace((row*columns+column)mod columns)with column by(apply Z.mod_unique with(q:=row);lia).
     unfold wf_column_capture;rewrite Entered;cbn[bind_execution];rewrite RowEnv;cbn[bind_execution];rewrite Capture;cbn[bind_execution].
     rewrite Parent;reflexivity. }
   assert(NextFrame:subgroup_unchanged_inputs(view_allocation output_view)(wf_event_after event)snapshot).
   { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different;apply Frame;exact Different. }
   destruct(IH TailCaptures TailBounds Area NextFrame)as[Writes FinalFrame].
   split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.
End Chain.
