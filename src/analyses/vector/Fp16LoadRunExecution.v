(** * Execution of FP16 load runs.
    A run executes only scalar, floating and load instructions, so memory is
    unchanged. Lane [k] then holds the scalar load at [index + k] from the
    memory and environment where the run began. The guarded native transport
    falls back to exactly these scalar loads. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR StaticStructured
 FloatingOps NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedFp16LoadRun.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints.
Import ListNotations.
Open Scope string_scope.

Definition readonly_instruction instruction := match instruction with
 | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _=>True | _=>False end.

Section Run.
Context (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).

Inductive run_executes : list structured_instruction -> runtime_environment -> byte_memory ->
  runtime_environment -> byte_memory -> Prop :=
 | RunDone : forall env memory,run_executes [] env memory env memory
 | RunStep : forall fuel run instruction rest env memory middle state final last,
   eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (middle,state) ->
   run_executes rest middle state final last ->
   run_executes (instruction::rest) env memory final last.

(** The result of an executed instruction, read in a later environment. *)
Definition instruction_fact memory (env:runtime_environment) instruction : Prop := match instruction with
 | ScalarInstruction id operation operands=>exists values value,
   lookup_scalars env operands=Returned values /\ eval_scalar iw operation values=Returned value /\
   env id=Some (ScalarBinding value)
 | LoadInstruction id view indices=>exists binding values value,
   lookup_runtime_view env view=Returned binding /\ lookup_scalars env indices=Returned values /\
   eval_runtime_memref_load iw cfg (execution_access_context context) memory binding values=Returned value /\
   env id=Some value
 | _=>True end.

Lemma lookup_scalars_preserved : forall before after ids values,
 existing_bindings_preserved before after -> lookup_scalars before ids=Returned values -> lookup_scalars after ids=Returned values.
Proof.
 intros before after ids;induction ids as [|id ids IH];intros values Preserved Found;[exact Found|].
 cbn in Found|-*;destruct (before id) as [found|] eqn:Bound;[|discriminate].
 rewrite (Preserved _ _ Bound);destruct found;try discriminate.
 destruct (lookup_scalars before ids) as [rest| | | |] eqn:Rest;cbn in Found;try discriminate.
 rewrite (IH _ Preserved eq_refl);exact Found.
Qed.
Lemma lookup_runtime_view_preserved : forall before after view binding,
 existing_bindings_preserved before after -> lookup_runtime_view before view=Returned binding ->
 lookup_runtime_view after view=Returned binding.
Proof.
 intros before after view binding Preserved Found;unfold lookup_runtime_view in Found|-*.
 destruct (before view) as [found|] eqn:Bound;[|discriminate].
 rewrite (Preserved _ _ Bound);exact Found.
Qed.
Lemma instruction_fact_preserved : forall memory before after instruction,
 existing_bindings_preserved before after -> instruction_fact memory before instruction ->
 instruction_fact memory after instruction.
Proof.
 intros memory before after [id operation operands|id view indices| | | | | | | | | id operation operands|name] Preserved Fact;
  cbn in Fact|-*;try exact I.
 - destruct Fact as [values [value [Values [Value Bound]]]].
   exists values,value;repeat split;[eapply lookup_scalars_preserved;eassumption|exact Value|apply Preserved;exact Bound].
 - destruct Fact as [binding [values [value [View [Values [Load Bound]]]]]].
   exists binding,values,value;repeat split;
    [eapply lookup_runtime_view_preserved;eassumption|eapply lookup_scalars_preserved;eassumption|exact Load|apply Preserved;exact Bound].
Qed.

Lemma bind_fresh_binds : forall env id value next,
 bind_fresh env id value=Returned next -> env id=None /\ next id=Some value /\
 forall other,other<>id -> next other=env other.
Proof.
 intros env id value next Bind;unfold bind_fresh in Bind;destruct (env id) eqn:Bound;[discriminate|].
 injection Bind as <-;split;[reflexivity|split;[rewrite Nat.eqb_refl;reflexivity|]].
 intros other Different;apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
Qed.

(** One readonly step: memory is unchanged and only the result is bound. *)
Lemma readonly_step : forall fuel run instruction env memory middle state,
 readonly_instruction instruction ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (middle,state) ->
 state=memory /\ existing_bindings_preserved env middle /\ instruction_fact memory middle instruction /\
 forall id,env id=None -> middle id<>None -> In id (instruction_result_ids instruction).
Proof.
 intros fuel run [id operation operands|id view indices| | | | | | | | | id operation operands|name] env memory middle state Readonly Execute;
  cbn in Readonly;try contradiction;unfold eval_instruction_in_context in Execute;
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Execute;try discriminate.
 - destruct (lookup_scalars env operands) as [values| | | |] eqn:Values;cbn [bind_execution] in Execute;try discriminate.
   destruct (eval_scalar iw operation values) as [value| | | |] eqn:Value;cbn [bind_execution] in Execute;try discriminate.
   destruct (bind_fresh env id (ScalarBinding value)) as [next| | | |] eqn:Bind;cbn [bind_execution] in Execute;try discriminate.
   injection Execute as <- <-;pose proof (bind_fresh_preserves_existing _ _ _ _ Bind) as Preserved.
   destruct (bind_fresh_binds _ _ _ _ Bind) as [_ [Bound Others]].
   split;[reflexivity|split;[exact Preserved|split]].
   + exists values,value;repeat split;[eapply lookup_scalars_preserved;eassumption|exact Value|exact Bound].
   + intros other Before After;cbn;destruct (Nat.eq_dec other id) as [->|Different];[left;reflexivity|].
     rewrite (Others _ Different) in After;contradiction.
 - destruct (lookup_runtime_view env view) as [binding| | | |] eqn:View;cbn [bind_execution] in Execute;try discriminate.
   destruct (lookup_scalars env indices) as [values| | | |] eqn:Values;cbn [bind_execution] in Execute;try discriminate.
   destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory binding values) as [value| | | |] eqn:Load;
    cbn [bind_execution] in Execute;try discriminate.
   destruct (bind_fresh env id value) as [next| | | |] eqn:Bind;cbn [bind_execution] in Execute;try discriminate.
   injection Execute as <- <-;pose proof (bind_fresh_preserves_existing _ _ _ _ Bind) as Preserved.
   destruct (bind_fresh_binds _ _ _ _ Bind) as [_ [Bound Others]].
   split;[reflexivity|split;[exact Preserved|split]].
   + exists binding,values,value;repeat split;
      [eapply lookup_runtime_view_preserved;eassumption|eapply lookup_scalars_preserved;eassumption|exact Load|exact Bound].
   + intros other Before After;cbn;destruct (Nat.eq_dec other id) as [->|Different];[left;reflexivity|].
     rewrite (Others _ Different) in After;contradiction.
 - destruct (lookup_bindings env operands) as [values| | | |] eqn:Values;cbn [bind_execution] in Execute;try discriminate.
   destruct (eval_floating_in _ iw operation values) as [value| | | |] eqn:Value;cbn [bind_execution] in Execute;try discriminate.
   destruct (bind_fresh env id value) as [next| | | |] eqn:Bind;cbn [bind_execution] in Execute;try discriminate.
   injection Execute as <- <-;pose proof (bind_fresh_preserves_existing _ _ _ _ Bind) as Preserved.
   destruct (bind_fresh_binds _ _ _ _ Bind) as [_ [_ Others]].
   split;[reflexivity|split;[exact Preserved|split;[exact I|]]].
   intros other Before After;cbn;destruct (Nat.eq_dec other id) as [->|Different];[left;reflexivity|].
   rewrite (Others _ Different) in After;contradiction.
Qed.

(** A readonly run: memory is unchanged, bindings persist, every executed
    instruction keeps its result, and every new binding is a result. *)
Theorem readonly_run_facts : forall instructions env memory final last,
 Forall readonly_instruction instructions -> run_executes instructions env memory final last ->
 last=memory /\ existing_bindings_preserved env final /\ Forall (instruction_fact memory final) instructions /\
 forall id,env id=None -> final id<>None -> In id (flat_map instruction_result_ids instructions).
Proof.
 intros instructions env memory final last Readonly Executes;induction Executes as
  [env memory|fuel run instruction rest env memory middle state final last Step Rest IH].
 - split;[reflexivity|split;[intros id value Bound;exact Bound|split;[constructor|intros id Before After;contradiction]]].
 - inversion Readonly as [|? ? Head Tail];subst.
   destruct (readonly_step _ _ _ _ _ _ _ Head Step) as [-> [Preserved [Fact New]]].
   destruct (IH Tail) as [Last [Later [Facts Fresh]]].
   split;[exact Last|split;[intros id value Bound;apply Later,Preserved,Bound|split]].
   + constructor;[eapply instruction_fact_preserved;eassumption|exact Facts].
   + intros id Before After;cbn;apply in_or_app.
     destruct (middle id) eqn:Middle.
     * left;apply New;[exact Before|rewrite Middle;discriminate].
     * right;apply Fresh;[exact Middle|exact After].
Qed.
End Run.

(** Readonly run primitives decode to scalar, floating or load instructions. *)
Definition readonly_code code := match code with
 | CodeStore | CodeDim | CodeViewCast | CodeSubview | CodeIdentity _ | CodeBarrier | CodeGridBarrier=>False | _=>True end.
Lemma readonly_name_code : forall name code,
 lookup_named name primitive_codes=Some code ->
 (String.prefix "arith." name || String.prefix "math." name || String.eqb name "memref.load")=true -> readonly_code code.
Proof.
 intros name code Found Readonly;apply lookup_named_sound in Found;cbn in Found.
 repeat (destruct Found as [Found|Found];[injection Found as <- <-;cbn in Readonly|]);
  first [exact I|discriminate|contradiction].
Qed.
Lemma construct_readonly : forall iw code attrs site operands inputs results outputs instruction,
 construct_code iw code attrs site operands inputs results outputs=Some instruction -> readonly_code code ->
 readonly_instruction instruction.
Proof.
 intros iw code attrs site operands inputs results outputs instruction Construct Readonly.
 unfold construct_code in Construct.
 destruct (construct_floating_instruction iw code attrs operands inputs results outputs) as [floating|] eqn:Floating.
 - injection Construct as <-;unfold construct_floating_instruction in Floating.
   destruct (primitive_floating_code code),(unwrap_floating_attributes attrs),results as [|result [|]],outputs as [|ty [|]];
    try discriminate.
   lazymatch type of Floating with (match ?x with _=>_ end)=_=>destruct x end;[injection Floating as <-;exact I|discriminate].
 - destruct code;cbn in Readonly;try contradiction;cbn in Construct;
    try (unfold construct_arithmetic in Construct;
     destruct results as [|result [|]],outputs as [|[ty| | | ] [|]];try discriminate;
     destruct (scalar_annotation_types inputs);[|discriminate];
     destruct (construct_scalar _ _ _ _ _);[injection Construct as <-;exact I|discriminate]).
   + destruct attrs,operands,results as [|result [|]],outputs as [|ty [|]];try discriminate;
      injection Construct as <-;exact I.
   + discriminate.
Qed.
Lemma decode_readonly : forall iw env operation instruction final,
 decode_normalized_primitive iw env operation=Some (instruction,final) -> load_run_readonlyb operation=true ->
 readonly_instruction instruction.
Proof.
 intros iw env operation instruction final Decode Readonly.
 unfold load_run_readonlyb in Readonly;apply Bool.andb_true_iff in Readonly as [_ Name].
 unfold decode_normalized_primitive in Decode.
 destruct (Nat.eqb (primitive_region_count operation) 0);[|discriminate].
 destruct (lookup_named (primitive_name operation) primitive_codes) as [code|] eqn:Code;[|discriminate].
 destruct (decode_annotations iw (primitive_operands operation)) as [inputs|];[|discriminate].
 destruct (decode_annotations iw (primitive_results operation)) as [outputs|];[|discriminate].
 lazymatch type of Decode with (if ?typed then _ else _)=_=>destruct typed;[|discriminate] end.
 destruct (construct_code _ _ _ _ _ _ _ _) as [built|] eqn:Construct;[|discriminate].
 lazymatch type of Decode with (match ?checked with _=>_ end)=_=>destruct checked;[|discriminate] end.
 lazymatch type of Decode with (if ?typed then _ else _)=_=>destruct typed;[|discriminate] end.
 injection Decode as <- _.
 eapply construct_readonly;[exact Construct|eapply readonly_name_code;eassumption].
Qed.
Lemma decode_sequence_readonly : forall iw env body instructions final,
 decode_normalized_primitive_sequence iw env body=Some (instructions,final) -> forallb load_run_readonlyb body=true ->
 Forall readonly_instruction instructions.
Proof.
 intros iw env body;revert env;induction body as [|operation body IH];intros env instructions final Decode Readonly;
  cbn in Decode,Readonly.
 - injection Decode as <- _;constructor.
 - apply Bool.andb_true_iff in Readonly as [Head Tail].
   destruct (decode_normalized_primitive iw env operation) as [[instruction middle]|] eqn:First;[|discriminate].
   destruct (decode_normalized_primitive_sequence iw middle body) as [[rest last]|] eqn:Rest;[|discriminate].
   injection Decode as <- _;constructor;[eapply decode_readonly;eassumption|eapply IH;eassumption].
Qed.
Lemma decode_sequence_member : forall iw env body instructions final operation,
 decode_normalized_primitive_sequence iw env body=Some (instructions,final) -> In operation body ->
 exists instruction before after,In instruction instructions /\
  decode_normalized_primitive iw before operation=Some (instruction,after).
Proof.
 intros iw env body;revert env;induction body as [|head body IH];intros env instructions final operation Decode Member;
  [contradiction|cbn in Decode].
 destruct (decode_normalized_primitive iw env head) as [[instruction middle]|] eqn:First;[|discriminate].
 destruct (decode_normalized_primitive_sequence iw middle body) as [[rest last]|] eqn:Rest;[|discriminate].
 injection Decode as <- _;destruct Member as [<-|Member].
 - exists instruction,env,middle;split;[left;reflexivity|exact First].
 - destruct (IH _ _ _ _ Rest Member) as [found [before [after [Inside Found]]]].
   exists found,before,after;split;[right;exact Inside|exact Found].
Qed.

(** The three run forms decode to their exact instructions. *)
Ltac decode_conditions Decode :=
 repeat lazymatch type of Decode with
 | (if ?condition then _ else _)=_=>destruct condition;[|discriminate]
 | (match ?scrutinee with Some _=>_ | None=>_ end)=_=>destruct scrutinee;[|discriminate]
 end.
Lemma decode_lane_load : forall iw env view operation instruction final ty index result,
 decode_normalized_primitive iw env operation=Some (instruction,final) ->
 load_run_lane view operation=Some (ty,index,result) -> instruction=LoadInstruction result view [index].
Proof.
 intros iw env view [name operands results attributes regions site] instruction final ty index result Decode Lane.
 unfold load_run_lane in Lane;cbn in Lane.
 destruct (String.eqb name "memref.load" && Nat.eqb regions 0) eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard as [Name Regions];apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[source source_type] [|[lane lane_type] [|]]];try discriminate;destruct lane_type;try discriminate.
 destruct results as [|[target target_type] [|]];try discriminate;destruct target_type;try discriminate;
  destruct attributes;try discriminate.
 destruct (Nat.eqb source view && (fp16_packet_viewb source_type &&
   floating_format_eqb format (fp16_packet_format source_type))) eqn:View;[|discriminate].
 injection Lane as <- <- <-;apply Bool.andb_true_iff in View as [Same _];apply Nat.eqb_eq in Same;subst source.
 unfold decode_normalized_primitive in Decode;cbn [primitive_region_count primitive_name primitive_operands
  primitive_results primitive_attributes primitive_static_site Nat.eqb] in Decode.
 replace (lookup_named "memref.load" primitive_codes) with (Some CodeLoad) in Decode by reflexivity.
 destruct (decode_annotations iw [(view,source_type);(lane,NormalizedIndex)]) as [inputs|];[|discriminate].
 cbn in Decode;decode_conditions Decode;injection Decode as <- _;reflexivity.
Qed.
Lemma decode_index_constant : forall iw env offset operation instruction final,
 decode_normalized_primitive iw env operation=Some (instruction,final) ->
 load_run_constant_operationb offset operation=true ->
 exists result,primitive_results operation=[(result,NormalizedIndex)] /\
  instruction=ScalarInstruction result (scalar_declaration (Constant (normalize_bits iw Index (Z.of_nat offset))) [] Index []) [].
Proof.
 intros iw env offset [name operands results attributes regions site] instruction final Decode Constant.
 unfold load_run_constant_operationb in Constant;cbn in Constant.
 rewrite !Bool.andb_true_iff in Constant;destruct Constant as [[Name Regions] Shape].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands;try discriminate.
 destruct results as [|[target target_type] [|]];try discriminate;destruct target_type;try discriminate.
 destruct attributes as [|[key [value value_type| | | | | | |]] [|]];try discriminate;destruct value_type;try discriminate.
 apply Bool.andb_true_iff in Shape as [Key Value];apply String.eqb_eq in Key;apply Z.eqb_eq in Value;subst key value.
 exists target;split;[reflexivity|].
 unfold decode_normalized_primitive in Decode;cbn [primitive_region_count primitive_name Nat.eqb] in Decode.
 replace (lookup_named "arith.constant" primitive_codes) with (Some CodeConstant) in Decode by reflexivity.
 cbn in Decode.
 decode_conditions Decode;injection Decode as <- _;reflexivity.
Qed.
Lemma decode_offset_addition : forall iw env body base offset operation instruction final,
 decode_normalized_primitive iw env operation=Some (instruction,final) ->
 load_run_addition_operationb body base offset operation=true ->
 exists result constant properties,primitive_results operation=[(result,NormalizedIndex)] /\
  load_run_constantb body constant offset=true /\
  instruction=ScalarInstruction result (scalar_declaration (Binary Add) [Index;Index] Index properties) [base;constant].
Proof.
 intros iw env body base offset [name operands results attributes regions site] instruction final Decode Addition.
 unfold load_run_addition_operationb in Addition;cbn in Addition.
 rewrite !Bool.andb_true_iff in Addition;destruct Addition as [[[Name Regions] Flags] Shape].
 apply String.eqb_eq in Name;apply Nat.eqb_eq in Regions;subst name regions.
 destruct operands as [|[first first_type] [|[constant constant_type] [|]]];try discriminate;
  destruct first_type;try discriminate;destruct constant_type;try discriminate.
 destruct results as [|[target target_type] [|]];try discriminate;destruct target_type;try discriminate.
 apply Bool.andb_true_iff in Shape as [First Constant];apply Nat.eqb_eq in First;subst first.
 unfold load_run_overflow_flagsb in Flags.
 exists target,constant;unfold decode_normalized_primitive in Decode;cbn [primitive_region_count primitive_name Nat.eqb] in Decode.
 replace (lookup_named "arith.addi" primitive_codes) with (Some (CodeBinary Add)) in Decode by reflexivity.
 cbn in Decode.
 destruct attributes as [|[key [| |nsw nuw| | | | |]] [|]];try discriminate.
 - exists [];split;[reflexivity|split;[exact Constant|]].
   cbn in Decode;decode_conditions Decode;injection Decode as <- _;reflexivity.
 - destruct nsw,nuw;try discriminate;apply String.eqb_eq in Flags;subst key.
   exists [OverflowFlags false false];split;[reflexivity|split;[exact Constant|]].
   cbn in Decode;decode_conditions Decode;injection Decode as <- _;reflexivity.
 - destruct nsw,nuw;discriminate.
Qed.

(** The values the decoded index arithmetic computes. *)
Definition load_run_lane_index iw (base:scalar_value) (offset:nat) : scalar_value :=
 match offset with
 | O=>base
 | S _=>match base with Bits _ value=>make_bits iw Index (value+Z.of_nat offset) | Poison _=>Poison Index end end.
Lemma eval_index_constant : forall iw value result,
 eval_scalar iw (scalar_declaration (Constant (normalize_bits iw Index value)) [] Index []) []=Returned result ->
 result=make_bits iw Index value.
Proof.
 intros iw value result Eval;unfold eval_scalar in Eval.
 destruct (validate_scalar_operation _ _);[|discriminate];cbn in Eval.
 injection Eval as <-;unfold make_bits,normalize_bits;rewrite Zmod_mod;reflexivity.
Qed.
Lemma eval_offset_addition : forall iw properties base constant result,
 eval_scalar iw (scalar_declaration (Binary Add) [Index;Index] Index properties) [base;make_bits iw Index constant]=Returned result ->
 result=match base with Bits _ value=>make_bits iw Index (value+constant) | Poison _=>Poison Index end.
Proof.
 intros iw properties base constant result Eval;unfold eval_scalar in Eval.
 destruct (validate_scalar_operation _ _);[|discriminate].
 destruct (scalar_arguments_check _ _ _);[|discriminate].
 cbn in Eval;destruct base as [ty value|ty];cbn in Eval;injection Eval as <-;[|reflexivity].
 unfold make_bits,normalize_bits;rewrite Zplus_mod_idemp_r;reflexivity.
Qed.

(** New bindings of a decoded run are results of its primitives. *)
Lemma decode_sequence_results : forall iw env body instructions final id,
 decode_normalized_primitive_sequence iw env body=Some (instructions,final) ->
 In id (flat_map instruction_result_ids instructions) -> exists operation,In operation body /\ load_run_defines id operation=true.
Proof.
 intros iw env body;revert env;induction body as [|operation body IH];intros env instructions final id Decode Member;cbn in Decode.
 - injection Decode as <- _;contradiction.
 - destruct (decode_normalized_primitive iw env operation) as [[instruction middle]|] eqn:First;[|discriminate].
   destruct (decode_normalized_primitive_sequence iw middle body) as [[rest last]|] eqn:Rest;[|discriminate].
   injection Decode as <- _;cbn in Member;apply in_app_or in Member as [Here|Later].
   + exists operation;split;[left;reflexivity|].
     destruct (decode_normalized_primitive_sound _ _ _ _ _ First) as [_ [code [inputs [outputs [_ [_ [_ [_ [Schema _]]]]]]]]].
     rewrite (primitive_schema_result_ids _ _ _ _ _ _ _ _ _ Schema) in Here.
     unfold load_run_defines;apply existsb_exists;apply in_map_iff in Here as [[found ty] [<- Inside]].
     exists (found,ty);split;[exact Inside|apply Nat.eqb_refl].
   + destruct (IH _ _ _ _ Rest Later) as [found [Inside Defines]].
     exists found;split;[right;exact Inside|exact Defines].
Qed.
Lemma lane_in_body : forall run offset lane,
 nth_error (load_run_lanes run) offset=Some lane ->
 exists operation,In operation (load_run_body run) /\ load_run_lane (load_run_view run) operation=Some lane.
Proof.
 intros run offset lane Found;apply nth_error_In in Found;unfold load_run_lanes in Found.
 apply in_flat_map in Found as [operation [Inside Lane]].
 destruct (load_run_lane (load_run_view run) operation) as [found|] eqn:Load;[|contradiction].
 destruct Lane as [<-|[]];exists operation;split;assumption.
Qed.
Lemma combine_nth_in : forall (A B:Type) (first:list A) (second:list B) position a b,
 nth_error first position=Some a -> nth_error second position=Some b -> In (a,b) (combine first second).
Proof.
 intros A B first;induction first as [|head first IH];intros [|other second] [|position] a b First Second;
  cbn in *;try discriminate.
 - injection First as <-;injection Second as <-;left;reflexivity.
 - right;eapply IH;eassumption.
Qed.
Lemma definition_executed : forall iw cfg context env body instructions final memory last id operation,
 decode_normalized_primitive_sequence iw env body=Some (instructions,final) ->
 Forall (instruction_fact iw cfg context memory last) instructions ->
 load_run_definition body id=Some operation ->
 exists instruction before after,decode_normalized_primitive iw before operation=Some (instruction,after) /\
  instruction_fact iw cfg context memory last instruction /\ In operation body /\ load_run_defines id operation=true.
Proof.
 intros iw cfg context env body instructions final memory last id operation Decode Facts Located.
 destruct (find_some _ _ Located) as [Inside Defines].
 destruct (decode_sequence_member _ _ _ _ _ _ Decode Inside) as [instruction [before [after [Member Found]]]].
 rewrite Forall_forall in Facts;exists instruction,before,after;repeat split;auto.
Qed.
Lemma defined_result : forall operation id result,
 load_run_defines id operation=true -> primitive_results operation=[(result,NormalizedIndex)] -> result=id.
Proof.
 intros operation id result Defines Results;unfold load_run_defines in Defines;rewrite Results in Defines.
 cbn in Defines;rewrite Bool.orb_false_r in Defines;apply Nat.eqb_eq;exact Defines.
Qed.

(** Lane [offset] holds the scalar load at [index + offset] of the view, from
    the memory and environment where the run began. *)
Theorem fp16_load_run_reads_initial_memory : forall iw cfg context run types instructions decoded env memory final last,
 load_run_shapeb run=true ->
 decode_normalized_primitive_sequence iw types (load_run_body run)=Some (instructions,decoded) ->
 run_executes iw cfg context instructions env memory final last ->
 last=memory /\
 forall offset ty index result,nth_error (load_run_lanes run) offset=Some (ty,index,result) ->
 exists view base value,
  lookup_runtime_view env (load_run_view run)=Returned view /\
  lookup_scalar env (load_run_index run)=Returned base /\
  eval_runtime_memref_load iw cfg (execution_access_context context) memory view [load_run_lane_index iw base offset]=Returned value /\
  final result=Some value.
Proof.
 intros iw cfg context run types instructions decoded env memory final last Shape Decode Executes.
 pose proof Shape as Checked;unfold load_run_shapeb in Checked.
 destruct (load_run_lanes run) as [|[[first_type first] first_result] rest] eqn:Lanes;
  [rewrite !Bool.andb_false_r in Checked;discriminate|].
 rewrite !Bool.andb_true_iff in Checked.
 destruct Checked as [[[Readonly NoIndex] NoView] [[First Length] Offsets]].
 apply Bool.negb_true_iff in NoIndex,NoView;apply Nat.eqb_eq in First,Length.
 destruct (readonly_run_facts _ _ _ _ _ _ _ _ (decode_sequence_readonly _ _ _ _ _ Decode Readonly) Executes)
  as [-> [Preserved [Facts Fresh]]].
 split;[reflexivity|].
 (* Bindings the run does not define come from the starting environment. *)
 assert (Outside:forall id binding,existsb (load_run_defines id) (load_run_body run)=false ->
   final id=Some binding -> env id=Some binding).
 { intros id binding Undefined Bound;destruct (env id) as [before|] eqn:Before.
   - rewrite (Preserved _ _ Before) in Bound;exact Bound.
   - exfalso;destruct (decode_sequence_results _ _ _ _ _ _ Decode (Fresh _ Before ltac:(rewrite Bound;discriminate)))
      as [operation [Inside Defines]].
     assert (Defined:existsb (load_run_defines id) (load_run_body run)=true) by (apply existsb_exists;eauto).
     congruence. }
 intros offset ty index result Lane.
 rewrite <-Lanes in Lane;destruct (lane_in_body _ _ _ Lane) as [operation [Inside Load]].
 destruct (decode_sequence_member _ _ _ _ _ _ Decode Inside) as [instruction [before [after [Member Found]]]].
 rewrite (decode_lane_load _ _ _ _ _ _ _ _ _ Found Load) in Member.
 pose proof Facts as FactList;rewrite Forall_forall in Facts;pose proof (Facts _ Member) as Fact;cbn in Fact.
 destruct Fact as [view [values [value [View [Values [Read Bound]]]]]].
 cbn in Values;destruct (final index) as [[lane_value| | | ]|] eqn:LaneIndex;try discriminate.
 injection Values as <-.
 unfold lookup_runtime_view in View;destruct (final (load_run_view run)) as [view_binding|] eqn:ViewBound;[|discriminate].
 pose proof (Outside _ _ NoView ViewBound) as ViewBefore.
 assert (IndexBefore:forall binding,final (load_run_index run)=Some binding -> env (load_run_index run)=Some binding)
  by (intros;apply Outside;assumption).
 rewrite Lanes in Lane;destruct offset as [|position].
 - (* Lane zero reads the run index itself. *)
   cbn in Lane;injection Lane as -> -> ->;rewrite First in LaneIndex.
   exists view,lane_value,value;repeat split;[unfold lookup_runtime_view;rewrite ViewBefore;exact View| |exact Read|exact Bound].
   unfold lookup_scalar;rewrite (IndexBefore _ LaneIndex);reflexivity.
 - (* Lane [S position] reads the checked addition [index + c] with [c = S position]. *)
   cbn in Lane.
   assert (Pair:In ((ty,index,result),S position) (combine rest (seq 1 7))).
   { apply combine_nth_in with (position:=position);[exact Lane|].
     rewrite nth_error_seq;assert (Short:(position<7)%nat) by (rewrite <-Length;apply nth_error_Some;congruence).
     apply Nat.ltb_lt in Short;rewrite Short;reflexivity. }
   rewrite forallb_forall in Offsets;pose proof (Offsets _ Pair) as Offset;cbn in Offset.
   unfold load_run_offsetb in Offset.
   destruct (load_run_definition (load_run_body run) index) as [addition|] eqn:AdditionFound;[|discriminate].
   destruct (definition_executed _ _ _ _ _ _ _ _ _ _ _ Decode FactList AdditionFound)
    as [added [added_before [added_after [AddedDecode [AddedFact [_ AddedDefines]]]]]].
   destruct (decode_offset_addition _ _ _ _ _ _ _ _ AddedDecode Offset)
    as [sum [constant [properties [SumResults [ConstantShape ->]]]]].
   rewrite (defined_result _ _ _ AddedDefines SumResults) in AddedFact.
   cbn in AddedFact;destruct AddedFact as [operands [sum_value [Operands [Sum SumBound]]]].
   unfold load_run_constantb in ConstantShape.
   destruct (load_run_definition (load_run_body run) constant) as [literal|] eqn:ConstantFound;[|discriminate].
   destruct (definition_executed _ _ _ _ _ _ _ _ _ _ _ Decode FactList ConstantFound)
    as [constant_instruction [constant_before [constant_after [ConstantDecode [ConstantFact [_ ConstantDefines]]]]]].
   destruct (decode_index_constant _ _ _ _ _ _ ConstantDecode ConstantShape) as [constant_result [ConstantResults ->]].
   rewrite (defined_result _ _ _ ConstantDefines ConstantResults) in ConstantFact.
   cbn in ConstantFact;destruct ConstantFact as [no_operands [constant_value [NoOperands [ConstantEval ConstantBound]]]].
   cbn in NoOperands;injection NoOperands as <-.
   apply eval_index_constant in ConstantEval;subst constant_value.
   cbn in Operands;destruct (final (load_run_index run)) as [[base| | | ]|] eqn:BaseBound;try discriminate.
   rewrite ConstantBound in Operands;cbn in Operands;injection Operands as <-.
   apply eval_offset_addition in Sum;rewrite LaneIndex in SumBound;injection SumBound as ->;subst sum_value.
   exists view,base,value;repeat split;[unfold lookup_runtime_view;rewrite ViewBefore;exact View| |exact Read|exact Bound].
   unfold lookup_scalar;rewrite (IndexBefore _ eq_refl);reflexivity.
Qed.

(** For a well-formed index, lane [offset] reads index [index + offset]. *)
Theorem load_run_lane_index_bits : forall iw base offset,
 0<=base<scalar_modulus iw Index -> load_run_lane_index iw (Bits Index base) offset=make_bits iw Index (base+Z.of_nat offset).
Proof.
 intros iw base [|offset] Range;[|reflexivity].
 cbn;unfold make_bits,normalize_bits;rewrite Z.add_0_r,Z.mod_small by exact Range;reflexivity.
Qed.
