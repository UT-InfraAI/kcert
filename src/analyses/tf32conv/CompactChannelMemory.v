(** Execute the scalar addressing, phase reads and output stores of the
    accepted channel source with the ordinary prefix interpreter. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome FloatingBits.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext Memref.
From Kcert.Analyses.execution Require Import ParallelCoordinateExecution StructuredBindingFrame.
From Kcert.Analyses.integer Require Import I32SubgroupEpilogue I32SubgroupMemory.
From Kcert.Analyses.memory Require Import MemoryInstructionScheduling.
From Kcert.Analyses.prefix Require Import PrefixExecution ScalarPrefixProvenance.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration Tf32SourceSteps.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import StructuredEquality.
Import ListNotations.

Lemma vcr_checked_instruction_run : forall template code result rest prefix cfg context fuel initial memory remaining final state,
  vcr_instruction template code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  exists step next local before middle,
    check_execution_context Index64 context=Returned tt /\
    eval_instruction_prefix fuel Index64 cfg context prefix initial memory=Returned (S step,(next,before)) /\
    eval_instruction_prefix (S step) Index64 cfg context (template result::rest) next before
      =Returned (remaining,(final,state)) /\
    eval_instruction_in_context Index64 cfg context step (eval_region_in_context step Index64 cfg context)
      (template result) next before=Returned (local,middle) /\
    eval_instruction_prefix step Index64 cfg context rest local middle=Returned (remaining,(final,state)).
Proof.
  intros template code result rest prefix cfg context fuel initial memory remaining final state Checked Run.
  apply vcr_instruction_checked in Checked as (actual & -> & Id & Normalized).
  destruct (instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Run)
    as (next_fuel & next & before & Earlier & Suffix).
  cbn [eval_instruction_prefix] in Suffix.
  destruct (check_execution_context Index64 context) as [[]| | | |] eqn:Context;
    cbn [bind_execution] in Suffix;try discriminate.
  destruct next_fuel as [|step];[discriminate|].
  rewrite (vcr_normalize_step_execution actual (template result) _ _ _ _ _ _ _ Normalized) in Suffix.
  destruct (eval_instruction_in_context Index64 cfg context step (eval_region_in_context step Index64 cfg context)
    (template result) next before) as [[local middle]| | | |] eqn:Executed;
    cbn [bind_execution] in Suffix;try discriminate.
  exists step,next,local,before,middle. split;[reflexivity|]. split;[exact Earlier|]. split;[|now split].
  cbn [eval_instruction_prefix]. now rewrite Context,Executed.
Qed.

Lemma vcr_checked_eq_value : forall left right code result rest prefix cfg context fuel initial memory remaining final state x y,
  vcr_eq left right code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final left=Some (ScalarBinding (Bits Index x)) ->
  final right=Some (ScalarBinding (Bits Index y)) ->
  (exists used,code=used++rest) /\
  final result=Some (ScalarBinding (make_bits Index64 (Integer W1) (if Z.eqb x y then 1 else 0)%Z)).
Proof.
  intros left right code result rest prefix cfg context fuel initial memory remaining final state x y Checked Run Left Right.
  unfold vcr_eq in Checked.
  destruct (vcr_checked_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Run)
    as (step & env & local & before & middle & Context & Earlier & Suffix & Instruction & Rest).
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Instruction)
    as (values & value & Args & Operation & Bound & ->).
  assert (Frame:forall id binding,env id=Some binding -> final id=Some binding).
  { intros id binding Known. eapply instruction_prefix_preserves_existing;[exact Suffix|exact Known]. }
  pose proof (lookup_scalars_existing_transport _ _ _ _ Frame Args) as Read.
  cbn [lookup_scalars] in Read. rewrite Left,Right in Read. cbn [bind_execution] in Read.
  injection Read as <-. apply (tc_eval_compare _ _ Eq) in Operation;[|reflexivity].
  cbn [compare_bits tc_op scalar_result] in Operation. subst value.
  split.
  { apply vcr_instruction_checked in Checked as [head [-> _]]. now exists [head]. }
  eapply instruction_prefix_preserves_existing; [exact Rest|eapply bind_fresh_lookup;exact Bound].
Qed.

Lemma vcr_checked_load_run : forall view address code result rest prefix cfg context fuel initial memory remaining final state,
  vcr_load view address code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  exists step env local before descriptor index value,
    eval_instruction_prefix fuel Index64 cfg context prefix initial memory=Returned (S step,(env,before)) /\
    lookup_runtime_view env view=Returned descriptor /\
    lookup_scalars env [address]=Returned [index] /\
    eval_runtime_memref_load Index64 cfg (execution_access_context context) before descriptor [index]=Returned value /\
    final result=Some value /\
    (forall identity binding,env identity=Some binding -> final identity=Some binding) /\
    eval_instruction_prefix step Index64 cfg context rest local before=Returned (remaining,(final,state)).
Proof.
  intros view address code result rest prefix cfg context fuel initial memory remaining final state Checked Run.
  unfold vcr_load in Checked.
  destruct (vcr_checked_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Run)
    as (step & env & local & before & middle & Context & Earlier & Suffix & Instruction & Rest).
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Instruction)
    as (descriptor & indices & value & View & Address & Value & Bound & ->).
  assert (Single:exists index,indices=[index]).
  { cbn [lookup_scalars] in Address. destruct (env address) as [binding|];[|discriminate].
    destruct binding;cbn [bind_execution] in Address;try discriminate.
    injection Address as <-. eauto. }
  destruct Single as [index ->].
  exists step,env,local,before,descriptor,index,value.
  split;[exact Earlier|]. split;[exact View|]. split;[exact Address|]. split;[exact Value|].
  split.
  { eapply instruction_prefix_preserves_existing; [exact Rest|eapply bind_fresh_lookup;exact Bound]. }
  split;[|exact Rest]. intros identity binding Known.
  eapply instruction_prefix_preserves_existing; [exact Suffix|exact Known].
Qed.

Theorem vcr_checked_fp32_load : forall view address code result rest prefix cfg context fuel initial memory remaining final state input index,
  vcr_load view address code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final view=Some (FloatingMemrefBinding Binary32 input) ->
  final address=Some (ScalarBinding (Bits Index index)) ->
  exists step env before,
    eval_instruction_prefix fuel Index64 cfg context prefix initial memory=Returned (S step,(env,before)) /\
    final result=Some (FloatingBinding (FloatBits Binary32 (tc_load_word cfg context before input index))) /\
    floating_raw_valid Binary32 (tc_load_word cfg context before input index).
Proof.
  intros view address code result rest prefix cfg context fuel initial memory remaining final state input index
    Checked Run Source Address.
  destruct (vcr_checked_load_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Run)
    as (step & env & local & before & descriptor & found_index & value & Earlier & View & At & Load & Word & Frame & Rest).
  pose proof (lookup_runtime_view_preserved _ _ _ _ Frame View) as ActualView.
  unfold lookup_runtime_view in ActualView. rewrite Source in ActualView. injection ActualView as <-.
  pose proof (lookup_scalars_existing_transport _ _ _ _ Frame At) as ActualAddress.
  cbn [lookup_scalars] in ActualAddress. rewrite Address in ActualAddress.
  cbn [bind_execution] in ActualAddress. injection ActualAddress as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Load) as [-> Valid].
  exists step,env,before. now split;[|split].
Qed.

Lemma vcr_checked_store_run : forall view address input code rest prefix cfg context fuel initial memory remaining final state,
  vcr_store view address input code=Some (tt,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  exists step env before stored descriptor index value,
    eval_instruction_prefix fuel Index64 cfg context prefix initial memory=Returned (S step,(env,before)) /\
    lookup_runtime_view env view=Returned descriptor /\
    lookup_scalars env [address]=Returned [index] /\
    env input=Some value /\
    eval_runtime_memref_store Index64 cfg (execution_access_context context) before descriptor [index] value=Returned stored /\
    eval_instruction_prefix step Index64 cfg context rest env stored=Returned (remaining,(final,state)).
Proof.
  intros view address input code rest prefix cfg context fuel initial memory remaining final state Checked Run.
  unfold vcr_store,vcr_bind,vcr_return in Checked.
  destruct (vcr_instruction (fun _=>StoreInstruction view input [address]) code) as [[id tail]|] eqn:Store;[|discriminate].
  injection Checked as <-.
  destruct (vcr_checked_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ Store Run)
    as (step & env & local & before & stored & Context & Earlier & Suffix & Instruction & Rest).
  destruct (subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ Instruction)
    as (-> & descriptor & value & indices & View & Value & Address & Write).
  assert (Single:exists index,indices=[index]).
  { cbn [lookup_scalars] in Address. destruct (env address) as [binding|];[|discriminate].
    destruct binding;cbn [bind_execution] in Address;try discriminate.
    injection Address as <-. eauto. }
  destruct Single as [index ->].
  exists step,env,before,stored,descriptor,index,value.
  split;[exact Earlier|]. split;[exact View|]. split;[exact Address|].
  split;[exact Value|]. split;[exact Write|exact Rest].
Qed.

Lemma vcr_checked_index_value : forall op left right code result rest prefix cfg context fuel initial memory remaining final state x y,
  vcr_index op left right code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final left=Some (ScalarBinding (Bits Index x)) ->
  final right=Some (ScalarBinding (Bits Index y)) ->
  In op [Add;Mul;DivU;RemU;And] ->
  (0<=tc_binary_value op x y<scalar_half Index64 Index)%Z ->
  (exists used,code=used++rest) /\ final result=Some (ScalarBinding (Bits Index (tc_binary_value op x y))).
Proof.
  intros op left right code result rest prefix cfg context fuel initial memory remaining final state
    x y Checked Run Left Right Opcode Range.
  unfold vcr_index in Checked.
  destruct (vcr_checked_instruction_run _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Run)
    as (step & env & local & before & middle & Context & Earlier & Suffix & Instruction & Rest).
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Instruction)
    as (values & value & Args & Operation & Bound & ->).
  assert (Frame:forall id binding,env id=Some binding -> final id=Some binding).
  { intros id binding Known. eapply instruction_prefix_preserves_existing;[exact Rest|].
    eapply structured_instruction_preserves_existing;[exact Instruction|exact Known]. }
  pose proof (lookup_scalars_existing_transport _ _ _ _ Frame Args) as Read.
  cbn [lookup_scalars] in Read. rewrite Left,Right in Read. cbn [bind_execution] in Read.
  injection Read as <-.
  apply (tc_eval_binary _ _ op) in Operation;[|reflexivity|exact Opcode].
  change (value=make_bits Index64 Index (tc_binary_value op x y)) in Operation.
  rewrite tc_make_index_small in Operation by exact Range. subst value.
  split.
  { apply vcr_instruction_checked in Checked as [head [-> _]]. now exists [head]. }
  eapply instruction_prefix_preserves_existing; [exact Rest|eapply bind_fresh_lookup;exact Bound].
Qed.

Lemma vcr_k_checked : forall root word code identity rest,
  vcr_k root word code=Some (identity,rest) ->
  rest=code /\ In (ScalarInstruction identity (tc_op (Constant word) [] Index) []) root.
Proof.
  intros root word code identity rest Check. unfold vcr_k,vcr_const in Check.
  destruct (find (vcr_is_index word) root) as [op|] eqn:Found;[|discriminate].
  apply find_some in Found as [Member IndexWord].
  destruct op as [id operation arguments| | | | | | | | | | | ];try discriminate.
  destruct arguments;try discriminate.
  cbn [vcr_is_index] in IndexWord.
  destruct (structured_instruction_eq_dec _ _) as [Equal|];[|discriminate].
  cbn [tc_result] in Check. injection Check as <- <-. split;[reflexivity|].
  now rewrite <-Equal.
Qed.

Lemma vcr_checked_ix_const_value : forall root op left right code result rest prefix cfg context fuel initial memory remaining final state x,
  (forall identity word,In (ScalarInstruction identity (tc_op (Constant word) [] Index) []) root ->
    final identity=Some (ScalarBinding (Bits Index word))) ->
  vcr_ix_const root op left right code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final left=Some (ScalarBinding (Bits Index x)) ->
  In op [Add;Mul;DivU;RemU;And] ->
  (0<=tc_binary_value op x right<scalar_half Index64 Index)%Z ->
  (exists used,code=used++rest) /\
  final result=Some (ScalarBinding (Bits Index (tc_binary_value op x right))).
Proof.
  intros root op left right code result rest prefix cfg context fuel initial memory remaining final state
    x Constants Check Run Left Allowed Range.
  unfold vcr_ix_const,vcr_bind in Check.
  destruct (vcr_k root right code) as [[identity next]|] eqn:Const;[|discriminate].
  apply vcr_k_checked in Const as [-> Const].
  eapply vcr_checked_index_value;[exact Check|exact Run|exact Left|now apply Constants|exact Allowed|exact Range].
Qed.

Theorem vcr_checked_fp32_store : forall view address input code rest prefix cfg context fuel initial memory remaining final state output index raw,
  vcr_store view address input code=Some (tt,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final view=Some (FloatingMemrefBinding Binary32 output) ->
  final address=Some (ScalarBinding (Bits Index index)) ->
  final input=Some (FloatingBinding (FloatBits Binary32 raw)) ->
  view_element output=Store32 -> view_offset output=0%Z -> view_strides output=[1%Z] ->
  exists step env before allocation,
    eval_instruction_prefix fuel Index64 cfg context prefix initial memory=Returned (S step,(env,before)) /\
    before (view_allocation output)=Some allocation /\
    eval_instruction_prefix step Index64 cfg context rest env
      (subgroup_output_memory before (view_allocation output) allocation
        (write_bytes (allocation_cells allocation) (4*index)%Z (encode_integer (config_byte_order cfg) Store32 raw)))
      =Returned (remaining,(final,state)).
Proof.
  intros view address input code rest prefix cfg context fuel initial memory remaining final state output index raw
    Checked Run Target Address Value Width Offset Stride.
  destruct (vcr_checked_store_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ Checked Run)
    as (step & env & before & stored & descriptor & found_index & value & Earlier & View & At & Word & Store & Rest).
  assert (Frame:forall id binding,env id=Some binding -> final id=Some binding).
  { intros id binding Known. eapply instruction_prefix_preserves_existing;[exact Rest|exact Known]. }
  pose proof (lookup_runtime_view_preserved _ _ _ _ Frame View) as ActualView.
  unfold lookup_runtime_view in ActualView. rewrite Target in ActualView. injection ActualView as <-.
  pose proof (lookup_scalars_existing_transport _ _ _ _ Frame At) as ActualAddress.
  cbn [lookup_scalars] in ActualAddress. rewrite Address in ActualAddress.
  cbn [bind_execution] in ActualAddress. injection ActualAddress as <-.
  specialize (Frame _ _ Word). rewrite Value in Frame. injection Frame as <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Stride Store)
    as (actual & allocation & Same & Valid & Present & Stored).
  injection Same as <-. subst stored. exists step,env,before,allocation.
  now split;[|split].
Qed.

Lemma vcr_pixel_step_other_allocation : forall output output_view step cfg context fuel run env memory local state other,
  vcr_pixel_memoryb output step=true ->
  env output=Some (FloatingMemrefBinding Binary32 output_view) ->
  other<>view_allocation output_view ->
  eval_instruction_in_context Index64 cfg context fuel run step env memory=Returned (local,state) ->
  state other=memory other.
Proof.
  intros output output_view step cfg context fuel run env memory local state other Checked Output Separate Run.
  destruct step;cbn [vcr_pixel_memoryb] in Checked;try discriminate.
  all: try (assert (Same:state=memory) by (eapply readonly_primitive_memory;[|exact Run];reflexivity);now subst state).
  apply Nat.eqb_eq in Checked. subst view.
  pose proof (proj1 (subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ Run)) as Same.
  subst local.
  eapply store_instruction_other_allocation with (binding:=FloatingMemrefBinding Binary32 output_view)
    (descriptor:=output_view);[|reflexivity|exact Run|exact Separate].
  unfold lookup_runtime_view. now rewrite Output.
Qed.

Theorem vcr_pixel_prefix_other_allocation : forall steps output output_view fuel cfg context env memory remaining final state other,
  forallb (vcr_pixel_memoryb output) steps=true ->
  env output=Some (FloatingMemrefBinding Binary32 output_view) ->
  other<>view_allocation output_view ->
  eval_instruction_prefix fuel Index64 cfg context steps env memory=Returned (remaining,(final,state)) ->
  state other=memory other.
Proof.
  induction steps as [|head rest IH];intros output output_view fuel cfg context env memory remaining final state other
    Allowed Output Separate Run;cbn [eval_instruction_prefix] in Run.
  - now injection Run as _ _ <-.
  - apply andb_true_iff in Allowed as [Head Rest].
    destruct (check_execution_context Index64 context) as [[]| | | |] eqn:Context;
      cbn [bind_execution] in Run;try discriminate.
    destruct fuel as [|step];[discriminate|].
    destruct (eval_instruction_in_context Index64 cfg context step (eval_region_in_context step Index64 cfg context)
      head env memory) as [[local middle]| | | |] eqn:Executed;
      cbn [bind_execution] in Run;try discriminate.
    assert (Local:local output=Some (FloatingMemrefBinding Binary32 output_view)).
    { eapply structured_instruction_preserves_existing;eassumption. }
    rewrite (IH output output_view step cfg context local middle remaining final state other Rest Local Separate Run).
    exact (vcr_pixel_step_other_allocation output output_view head cfg context step
      (eval_region_in_context step Index64 cfg context) env memory local middle other Head Output Separate Executed).
Qed.

Theorem vcr_checked_readonly_word : forall output output_view view input address index code result rest prefix
    cfg context fuel initial memory remaining final state,
  forallb (vcr_pixel_memoryb output) (prefix++code)=true ->
  initial output=Some (FloatingMemrefBinding Binary32 output_view) ->
  view_allocation input<>view_allocation output_view ->
  vcr_load view address code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final view=Some (FloatingMemrefBinding Binary32 input) ->
  final address=Some (ScalarBinding (Bits Index index)) ->
  (exists used,code=used++rest) /\
  final result=Some (FloatingBinding (FloatBits Binary32 (tc_load_word cfg context memory input index))) /\
  floating_raw_valid Binary32 (tc_load_word cfg context memory input index).
Proof.
  intros output output_view view input address index code result rest prefix cfg context fuel initial memory remaining final state
    Allowed Target Separate Checked Run Source Address.
  destruct (vcr_checked_fp32_load view address code result rest prefix cfg context fuel initial memory remaining final state
    input index Checked Run Source Address) as (step & env & before & Earlier & Result & Valid).
  rewrite forallb_app in Allowed. apply andb_true_iff in Allowed as [Allowed _].
  assert (Same:tc_load_word cfg context before input index=tc_load_word cfg context memory input index).
  { unfold tc_load_word. erewrite runtime_load_allocation_local with (descriptor:=input) (second:=memory).
    - reflexivity.
    - reflexivity.
    - eapply vcr_pixel_prefix_other_allocation; eassumption. }
  split.
  { unfold vcr_load in Checked. apply vcr_instruction_checked in Checked as [head [-> _]]. now exists [head]. }
  now rewrite <-Same.
Qed.
