(** Check the serial channel epilogue graph using the SSA identities of the
    decoded source. Every load, branch choice, rounding operation and store
    in the body participates in the check. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome NormalizedStructured
  NormalizedDeclarations FloatingBits FloatingCompute FloatingConversions FloatingOps FloatingHardware.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Analyses.execution Require Import ScopedPairedRegion StructuredBindingFrame StructuredEquality.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Local Open Scope Z_scope.

Definition vcr_check A := list structured_instruction -> option (A * list structured_instruction).

Definition vcr_return {A} (value:A) : vcr_check A := fun rest=>Some (value,rest).
Definition vcr_bind {A B} (first:vcr_check A) (next:A->vcr_check B) : vcr_check B :=
  fun input=>match first input with Some (value,rest)=>next value rest | None=>None end.
Local Notation "x <- a ;; b" := (vcr_bind a (fun x=>b))
  (at level 100, a at next level, right associativity).

Definition vcr_normalize_step step :=
  match step with
  | ScalarInstruction result op operands=>
    option_map (fun plain=>ScalarInstruction result plain operands) (strip_empty_overflow_operation op)
  | _=>Some step end.

Definition vcr_instruction template : vcr_check nat :=
  fun input=>match input with
  | head::rest=>
    let id:=tc_result head in
    match vcr_normalize_step head with
    | Some plain=>if structured_instruction_eq_dec plain (template id) then Some (id,rest) else None
    | None=>None end
  | _=>None end.

Lemma vcr_normalize_step_execution : forall step plain iw cfg context fuel run env memory,
  vcr_normalize_step step=Some plain ->
  eval_instruction_in_context iw cfg context fuel run step env memory=
  eval_instruction_in_context iw cfg context fuel run plain env memory.
Proof.
  intros step plain iw cfg context fuel run env memory Checked.
  destruct step;cbn [vcr_normalize_step] in Checked;try (injection Checked as <-;reflexivity).
  destruct (strip_empty_overflow_operation operation) as [canonical|] eqn:Flags; [|discriminate].
  injection Checked as <-. unfold eval_instruction_in_context.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution]; try reflexivity.
  destruct (lookup_scalars env operands) as [values| | | |];cbn [bind_execution];try reflexivity.
  now rewrite (strip_empty_overflow_operation_execution _ _ _ _ Flags).
Qed.

Lemma vcr_instruction_checked : forall template code id rest,
  vcr_instruction template code=Some (id,rest) ->
  exists head,code=head::rest /\ tc_result head=id /\ vcr_normalize_step head=Some (template id).
Proof.
  intros template [|head tail] id rest Checked; [discriminate|].
  cbn [vcr_instruction] in Checked.
  destruct (vcr_normalize_step head) as [plain|] eqn:Plain; [|discriminate].
  destruct (structured_instruction_eq_dec plain (template (tc_result head))) as [->|]; [|discriminate].
  injection Checked as <- <-. exists head. repeat split;assumption || reflexivity.
Qed.

Lemma vcr_float_prefix_value : forall steps fuel iw cfg context initial memory remaining final state result op operands,
  In (FloatingInstruction result op operands) steps ->
  eval_instruction_prefix fuel iw cfg context steps initial memory=Returned (remaining,(final,state)) ->
  exists arguments value,
    lookup_bindings final operands=Returned arguments /\
    eval_floating_in (config_hardware cfg) iw op arguments=Returned value /\ final result=Some value.
Proof.
  intros steps. induction steps as [|head following IH];
    intros fuel iw cfg context initial memory remaining final state result op operands Member Run;
    [contradiction|].
  cbn [eval_instruction_prefix] in Run.
  destruct (check_execution_context iw context) as [[]| | | |] eqn:Context;
    cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|rest];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context)
    head initial memory) as [[local next_memory]| | | |] eqn:Step;
    cbn [bind_execution] in Run;try discriminate.
  destruct Member as [->|Member];[|eapply IH;eassumption].
  assert (Frame:forall id value,initial id=Some value -> final id=Some value).
  { intros id value Bound. eapply instruction_prefix_preserves_existing;[exact Run|].
    eapply structured_instruction_preserves_existing;[exact Step|exact Bound]. }
  unfold eval_instruction_in_context in Step. rewrite Context in Step. cbn [bind_execution] in Step.
  destruct (lookup_bindings initial operands) as [arguments| | | |] eqn:Lookup;
    cbn [bind_execution] in Step;try discriminate.
  destruct (eval_floating_in (config_hardware cfg) iw op arguments) as [value| | | |] eqn:Eval;
    cbn [bind_execution] in Step;try discriminate.
  destruct (bind_fresh initial result value) as [bound| | | |] eqn:Bind;
    cbn [bind_execution] in Step;try discriminate.
  injection Step as <- <-. exists arguments,value. split;[|split;[exact Eval|]].
  - eapply runtime_lookup_existing_frame;[exact Frame|exact Lookup].
  - eapply instruction_prefix_preserves_existing;[exact Run|].
    eapply bind_fresh_lookup;exact Bind.
Qed.

Definition vcr_store view index value : vcr_check unit :=
  vcr_bind (vcr_instruction (fun _=>StoreInstruction view value [index])) (fun _=>vcr_return tt).

Definition vcr_index code left right :=
  vcr_instruction (fun id=>ScalarInstruction id (tc_index_op code) [left;right]).
Definition vcr_floating code operands :=
  vcr_instruction (fun id=>FloatingInstruction id code operands).
Definition vcr_fp_op code left right := vcr_floating (FloatBinary Binary32 NearestEven code) [left;right].
Definition vcr_load view index := vcr_instruction (fun id=>LoadInstruction id view [index]).
Definition vcr_eq left right :=
  vcr_instruction (fun id=>ScalarInstruction id (tc_op (Compare Eq) [Index;Index] (Integer W1)) [left;right]).
Definition vcr_select condition yes no := vcr_floating (FloatSelect Binary32) [condition;yes;no].
Definition vcr_max left right :=
  greater <- vcr_floating (FloatCompare Binary32 FloatOrderedGreater) [right;left];;
  vcr_select greater right left.
Definition vcr_exp input := vcr_floating (FloatHardwareUnary HardwareFP32ExpV1) [input].
Definition vcr_div numerator denominator :=
  vcr_floating (FloatHardwareBinary HardwareFP32DivV1) [numerator;denominator].

Fixpoint vcr_traverse {A B} (check:A->vcr_check B) input : vcr_check (list B) :=
  match input with
  | []=>vcr_return []
  | head::tail=>value <- check head;; values <- vcr_traverse check tail;; vcr_return (value::values)
  end.

Fixpoint vcr_choose_pairs (condition:nat) (input:list nat) : vcr_check (list nat) :=
  match input with
  | a::b::rest=>value <- vcr_select condition b a;; values <- vcr_choose_pairs condition rest;;
    vcr_return (value::values)
  | []=>vcr_return []
  | [_]=>fun _=>None end.

Fixpoint vcr_reduce levels (combine:nat->nat->vcr_check nat) input : vcr_check nat :=
  match levels with
  | O=>match input with [result]=>vcr_return result | _=>fun _=>None end
  | S level=>
    let width:=(List.length input/2)%nat in
    next <- vcr_traverse (fun '(a,b)=>combine a b) (List.combine (firstn width input) (skipn width input));;
    vcr_reduce level combine next
  end.

Definition vcr_is_index value instruction :=
  match instruction with
  | ScalarInstruction id _ []=>
    if structured_instruction_eq_dec instruction (ScalarInstruction id (tc_op (Constant value) [] Index) [])
    then true else false
  | _=>false end.
Definition vcr_is_float value instruction :=
  match instruction with FloatingInstruction _ (FloatConstant Binary32 word) []=>Z.eqb word value | _=>false end.

Definition vcr_const root check : vcr_check nat :=
  fun rest=>match find check root with Some op=>Some (tc_result op,rest) | None=>None end.
Definition vcr_k root value := vcr_const root (vcr_is_index value).
Definition vcr_fp_const root value := vcr_const root (vcr_is_float value).
Definition vcr_ix_const root op left value :=
  rhs <- vcr_k root value;; vcr_index op left rhs.

Definition vcr_axis root coord :=
  parity <- vcr_ix_const root RemU coord 2;;
  one <- vcr_k root 1;;
  odd <- vcr_eq parity one;;
  half <- vcr_ix_const root DivU coord 2;; vcr_return (odd,half).

Definition vcr_channel_logit root phases bias packed w_odd h_odd d_odd (channel:nat) :=
  c <- vcr_k root (Z.of_nat channel);;
  index <- vcr_index Add packed c;;
  choices <- vcr_traverse (fun phase=>vcr_load phase index) phases;;
  w <- vcr_choose_pairs w_odd choices;;
  h <- vcr_choose_pairs h_odd w;;
  d <- vcr_choose_pairs d_odd h;;
  match d with
  | [chosen]=>b <- vcr_load bias c;; vcr_fp_op ComputeAdd chosen b
  | _=>fun _=>None end.

Definition vcr_channel_activation root denominator term :=
  zero <- vcr_fp_const root 0;; one <- vcr_fp_const root 1065353216;;
  q <- vcr_div term denominator;;
  neg <- vcr_fp_op ComputeSubtract zero q;;
  power <- vcr_exp neg;;
  divisor <- vcr_fp_op ComputeAdd one power;;
  vcr_div one divisor.

Definition vcr_channel_store root output outside denominator (channel:nat) term :=
  word <- vcr_channel_activation root denominator term;;
  index <- vcr_ix_const root Add outside (Z.of_nat channel*131072);;
  vcr_store output index word.

Definition vcr_shift_term maximum word :=
  shifted <- vcr_fp_op ComputeSubtract word maximum;; vcr_exp shifted.

Record vcr_pixel_addresses := {
  vcr_parity_d : nat;
  vcr_parity_h : nat;
  vcr_parity_w : nat;
  vcr_input_pixel : nat;
  vcr_output_pixel : nat
}.

Definition vcr_addresses root batch pixel : vcr_check vcr_pixel_addresses :=
  d <- vcr_ix_const root DivU pixel 4096;;
  hr <- vcr_ix_const root DivU pixel 64;;
  h <- vcr_ix_const root RemU hr 64;;
  w <- vcr_ix_const root RemU pixel 64;;
  dz <- vcr_axis root d;; hz <- vcr_axis root h;; wz <- vcr_axis root w;;
  bd <- vcr_ix_const root Mul batch 16;;
  depth <- vcr_index Add bd (snd dz);; dh <- vcr_ix_const root Mul depth 32;;
  height <- vcr_index Add dh (snd hz);; hw <- vcr_ix_const root Mul height 32;;
  width <- vcr_index Add hw (snd wz);; packed <- vcr_ix_const root Mul width 64;;
  outside_batch <- vcr_ix_const root Mul batch 8388608;;
  outside <- vcr_index Add outside_batch pixel;;
  vcr_return {|vcr_parity_d:=fst dz;vcr_parity_h:=fst hz;vcr_parity_w:=fst wz;
    vcr_input_pixel:=packed;vcr_output_pixel:=outside|}.

Definition vcr_channel_finish root output outside logits : vcr_check unit :=
  maximum <- vcr_reduce 6 vcr_max logits;;
  terms <- vcr_traverse (vcr_shift_term maximum) logits;;
  denominator <- vcr_reduce 6 (vcr_fp_op ComputeAdd) terms;;
  stores <- vcr_traverse (fun '(channel,term)=>vcr_channel_store root output outside denominator channel term)
      (List.combine (seq 0 64) terms);;
  vcr_return tt.

Definition vcr_pixel root phases bias output batch pixel : vcr_check unit :=
  addresses <- vcr_addresses root batch pixel;;
  logits <- vcr_traverse (vcr_channel_logit root phases bias (vcr_input_pixel addresses)
    (vcr_parity_w addresses) (vcr_parity_h addresses) (vcr_parity_d addresses)) (seq 0 64);;
  vcr_channel_finish root output (vcr_output_pixel addresses) logits.

Definition vcr_root_constantb instruction :=
  match instruction with
  | ScalarInstruction _ (Build_scalar_operation (Constant value) [] Index []) []=>
    (0<=?value) && (value<=?8388608)
  | FloatingInstruction _ (FloatConstant Binary32 value) []=>Z.eqb value 0 || Z.eqb value 1065353216
  | _=>false end.

Definition vcr_viewb extent ty :=
  match ty with
  | FloatingMemrefType Binary32 constraints=>
    match constraint_space constraints,constraint_extents constraints with
    | GlobalSpace,[Some n]=>Z.eqb n extent && constraint_identity constraints
    | _,_=>false end
  | _=>false end.

Fixpoint vcr_steps body := match body with
  | RegionDo ((ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _ |
       StoreInstruction _ _ _) as step) rest=>
    let '(instructions,stop):=vcr_steps rest in (step::instructions,stop)
  | _=>([],body) end.

Definition vcr_pixel_memoryb output step :=
  match step with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _=>true
  | StoreInstruction view _ _=>Nat.eqb view output
  | _=>false end.

Lemma vcr_steps_region : forall body,
  let '(steps,ending):=vcr_steps body in body=fold_right RegionDo ending steps.
Proof.
  intros body. induction body as [exit values|instruction following IH];[reflexivity|].
  destruct instruction; cbn [vcr_steps];try reflexivity;
    destruct (vcr_steps following) as [steps ending]; cbn [fold_right]; now rewrite <-IH.
Qed.

Definition vcr_match function :=
  match decode_normalized_function Index64 function with
  | Some decoded=>
    let parameters:=decoded_function_parameters decoded in
    let phases:=firstn 8 parameters in
    match skipn 8 parameters with
    | [(bias,bias_type);(output,output_type);(batches,ScalarType Index)]=>
      if forallb (fun '(_,ty)=>vcr_viewb 16777216 ty) phases &&
         vcr_viewb 64 bias_type && vcr_viewb 134217728 output_type then
        let '(root,loop):=wf_take_straight (decoded_body (decoded_function_region decoded)) in
        match loop with
        | RegionDo (ForInstruction lo hi one batch [] [] [] []
           (RegionDo (ForInstruction start stop delta pixel [] [] [] [] body) (RegionEnd YieldExit [])))
           (RegionEnd ReturnExit []) =>
          if forallb vcr_root_constantb root &&
             (Nat.eqb batches hi && tc_constant_is root lo Index 0 && tc_constant_is root start Index 0 &&
              tc_constant_is root stop Index 131072 && tc_constant_is root one Index 1 &&
              tc_constant_is root delta Index 1) then
            let '(steps,exit):=vcr_steps body in
            match vcr_pixel root (map fst phases) bias output batch pixel steps,exit with
            | Some (tt,[]),RegionEnd YieldExit []=>forallb (vcr_pixel_memoryb output) steps
            | _,_=>false end
          else false
        | _=>false end
      else false
    | _=>false end
  | None=>false end.

Theorem vcr_match_checked : forall function,
  vcr_match function=true ->
  exists decoded root steps bias bias_type output output_type batches
    lower outer_step batch inner_begin inner_end inner_step pixel,
    decode_normalized_function Index64 function=Some decoded /\
    let parameters:=decoded_function_parameters decoded in
    let phases:=firstn 8 parameters in
    skipn 8 parameters=[(bias,bias_type);(output,output_type);(batches,ScalarType Index)] /\
    forallb (fun '(_,ty)=>vcr_viewb 16777216 ty) phases=true /\
    vcr_viewb 64 bias_type=true /\ vcr_viewb 134217728 output_type=true /\
    decoded_body (decoded_function_region decoded)=fold_right RegionDo
      (RegionDo (ForInstruction lower batches outer_step batch [] [] [] []
        (RegionDo (ForInstruction inner_begin inner_end inner_step pixel [] [] [] []
          (fold_right RegionDo (RegionEnd YieldExit []) steps)) (RegionEnd YieldExit [])))
        (RegionEnd ReturnExit [])) root /\
    forallb vcr_root_constantb root=true /\
    tc_constant_is root lower Index 0=true /\ tc_constant_is root inner_begin Index 0=true /\
    tc_constant_is root inner_end Index 131072=true /\
    tc_constant_is root outer_step Index 1=true /\ tc_constant_is root inner_step Index 1=true /\
    forallb (vcr_pixel_memoryb output) steps=true /\
    vcr_pixel root (map fst phases) bias output batch pixel steps=Some (tt,[]).
Proof.
  intros function Checked. unfold vcr_match in Checked.
  destruct (decode_normalized_function Index64 function) as [decoded|] eqn:Decode;[|discriminate].
  set (parameters:=decoded_function_parameters decoded) in *.
  set (phases:=firstn 8 parameters) in *.
  destruct (skipn 8 parameters) as [|[bias bias_type] [|[output output_type] [|[batches batch_type] rest]]]
    eqn:Arguments;try discriminate.
  destruct batch_type as [scalar| | | ];try discriminate. destruct scalar;try discriminate.
  destruct rest;[|discriminate].
  destruct (_ && _ && _) eqn:Views;[|discriminate].
  repeat rewrite andb_true_iff in Views. destruct Views as [[PhaseTypes BiasType] OutType].
  set (body:=decoded_body (decoded_function_region decoded)) in *.
  destruct (wf_take_straight body) as [root loop] eqn:Parsed.
  destruct loop as [|outer outer_end];[discriminate|].
  destruct outer as [ | | | | | | | | |lower upper outer_step batch args init outputs types inner| |];try discriminate.
  destruct args,init,outputs,types;try discriminate.
  destruct inner as [|inner_loop inner_end'];[discriminate|].
  destruct inner_loop as [ | | | | | | | | |inner_begin inner_end inner_step pixel args init outputs types pixel_body| |];try discriminate.
  destruct args,init,outputs,types;try discriminate.
  destruct inner_end' as [exit end_values|];try discriminate. destruct exit,end_values;try discriminate.
  destruct outer_end as [exit end_values|];try discriminate. destruct exit,end_values;try discriminate.
  destruct (_ && _) eqn:Header;[|discriminate].
  repeat rewrite andb_true_iff in Header.
  destruct Header as [Constants [[[[[Id Lower] Start] End] OuterStep] InnerStep]].
  apply Nat.eqb_eq in Id. subst upper.
  destruct (vcr_steps pixel_body) as [steps end_body] eqn:Steps.
  destruct (vcr_pixel root (map fst phases) bias output batch pixel steps) as [[[ ] remaining]|] eqn:Pixel;
    [|discriminate]. destruct remaining;[|discriminate].
  destruct end_body as [exit end_values|];try discriminate. destruct exit,end_values;try discriminate.
  pose proof (vcr_steps_region pixel_body) as Rebuild. rewrite Steps in Rebuild.
  assert (Outer:forall region,
      let '(prefix,tail):=wf_take_straight region in region=fold_right RegionDo tail prefix).
  { intro region. induction region as [kind ids|step following IH];[reflexivity|].
    cbn [wf_take_straight]. destruct (warp_fold_straightb step);[|reflexivity].
    destruct (wf_take_straight following). cbn [fold_right]. now rewrite <-IH. }
  specialize (Outer body). rewrite Parsed in Outer. rewrite Rebuild in Outer.
  exists decoded,root,steps,bias,bias_type,output,output_type,batches,lower,outer_step,batch,
    inner_begin,inner_end,inner_step,pixel.
  split;[reflexivity|]. fold parameters phases. fold body.
  repeat split;assumption.
Qed.
