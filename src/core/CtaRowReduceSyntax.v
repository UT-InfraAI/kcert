(** Source recognition for block-cooperative row reductions (#1687).

    A slice is a list of admitted serial stages over one [rows x C] row space:
    - a map stage [for i < n: out[i] = f(...)], with [i = C*row + column];
    - a fold stage [for g < groups: for s < J: acc = fold over c < C; out[row] = post(acc)],
      with [row = J*g + s].
    Index SSA values are read as forms over (group, sub, column) and moved to
    the row space. Scalar code becomes a straight-line program over caller
    loads and the stage's own floating operations, in source order. Loads of a
    buffer defined inside the slice become references to the retained cell or
    row statistic of its phase; every other load stays a caller load.

    Only the fold is rescheduled. Each leaf term, each post-fold program and
    each mapped cell keeps the operations and operands of its source stage. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR
  FloatingBits FloatingCompute FloatingValue FloatingOps FloatingUnary FloatingConversions.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Index forms *)

(** [RrLinear g s c k] is [g*group + s*sub + c*column + k]. In the row space
    the group is the row and the sub-index is zero. *)
Inductive rr_index :=
  | RrLinear (g s c k:Z)
  | RrPlus (a b:rr_index)
  | RrTimes (a:rr_index) (m:Z)
  | RrQuotient (a:rr_index) (d:Z)
  | RrRemainder (a:rr_index) (d:Z).

Definition rr_index_eq_dec : forall a b:rr_index,{a=b}+{a<>b}.
Proof. decide equality;apply Z.eq_dec. Defined.
Definition rr_index_eqb a b := if rr_index_eq_dec a b then true else false.
Lemma rr_index_eqb_spec : forall a b,rr_index_eqb a b=true <-> a=b.
Proof. intros a b;unfold rr_index_eqb;destruct (rr_index_eq_dec a b);intuition discriminate. Qed.

Fixpoint rr_index_eval (e:rr_index) (group sub column:Z) : Z := match e with
  | RrLinear g s c k=>g*group+s*sub+c*column+k
  | RrPlus a b=>rr_index_eval a group sub column+rr_index_eval b group sub column
  | RrTimes a m=>rr_index_eval a group sub column*m
  | RrQuotient a d=>rr_index_eval a group sub column/d
  | RrRemainder a d=>rr_index_eval a group sub column mod d end.

(** The index ranges of a stage: [group < groups], [sub < subs], [column < columns]. *)
Record rr_space := {rrs_groups:Z;rrs_subs:Z;rrs_columns:Z}.
Definition rr_in_space space group sub column :=
  0<=group<rrs_groups space /\ 0<=sub<rrs_subs space /\ 0<=column<rrs_columns space.

(** An upper bound of a form over its space. *)
Fixpoint rr_index_upper space (e:rr_index) : Z := match e with
  | RrLinear g s c k=>g*(rrs_groups space-1)+s*(rrs_subs space-1)+c*(rrs_columns space-1)+k
  | RrPlus a b=>rr_index_upper space a+rr_index_upper space b
  | RrTimes a m=>rr_index_upper space a*m
  | RrQuotient a d=>rr_index_upper space a/d
  | RrRemainder _ d=>d-1 end.
Fixpoint rr_index_nonnegativeb (e:rr_index) : bool := match e with
  | RrLinear g s c k=>(0<=?g) && (0<=?s) && (0<=?c) && (0<=?k)
  | RrPlus a b=>rr_index_nonnegativeb a && rr_index_nonnegativeb b
  | RrTimes a m=>rr_index_nonnegativeb a && (0<=?m)
  | RrQuotient a d | RrRemainder a d=>rr_index_nonnegativeb a && (0<?d) end.

Definition rr_plus a b := match a,b with
  | RrLinear g s c k,RrLinear g' s' c' k'=>RrLinear (g+g') (s+s') (c+c') (k+k')
  | _,_=>RrPlus a b end.
Definition rr_times a m := match a with
  | RrLinear g s c k=>RrLinear (g*m) (s*m) (c*m) (k*m)
  | _=>RrTimes a m end.

(** Division of a linear form by [d]: the coefficients divisible by [d] form
    the quotient when the remaining part stays below [d] over the space. *)
Definition rr_high d a := if a mod d=?0 then a/d else 0.
Definition rr_low d a := if a mod d=?0 then 0 else a.
Definition rr_split space d e : option (rr_index*rr_index) := match e with
  | RrLinear g s c k=>
    let low:=RrLinear (rr_low d g) (rr_low d s) (rr_low d c) (k mod d) in
    if rr_index_upper space low<?d
    then Some (RrLinear (rr_high d g) (rr_high d s) (rr_high d c) (k/d),low) else None
  | _=>None end.
Definition rr_quotient space e d := match rr_split space d e with Some (high,_)=>high | None=>RrQuotient e d end.
Definition rr_remainder space e d := match rr_split space d e with Some (_,low)=>low | None=>RrRemainder e d end.

(** Forms in the row space [row = subs*group + sub]. *)
Fixpoint rr_to_row (subs:Z) (e:rr_index) : option rr_index := match e with
  | RrLinear g s c k=>if subs=?1 then Some (RrLinear g 0 c k)
    else if g=?subs*s then Some (RrLinear s 0 c k) else None
  | RrPlus a b=>match rr_to_row subs a,rr_to_row subs b with
    | Some x,Some y=>Some (rr_plus x y) | _,_=>None end
  | RrTimes a m=>option_map (fun x=>rr_times x m) (rr_to_row subs a)
  | RrQuotient a d=>option_map (fun x=>RrQuotient x d) (rr_to_row subs a)
  | RrRemainder a d=>option_map (fun x=>RrRemainder x d) (rr_to_row subs a) end.

Definition rr_row_index := RrLinear 1 0 0 0.
Definition rr_element_index columns := RrLinear columns 0 1 0.
Fixpoint rr_index_uses_column (e:rr_index) : bool := match e with
  | RrLinear _ _ c _=>negb (c=?0)
  | RrPlus a b=>rr_index_uses_column a || rr_index_uses_column b
  | RrTimes a _ | RrQuotient a _ | RrRemainder a _=>rr_index_uses_column a end.

(** ** Straight-line programs *)

Inductive rr_instruction :=
  | RrLoad (buffer:nat) (words:Z) (index:rr_index) (* caller load *)
  | RrCell (phase:nat)                              (* the retained cell of a map phase at this column *)
  | RrStat (phase:nat)                              (* the row statistic of a fold phase *)
  | RrApply (op:floating_operation) (operands:list stable_ref).

(** The operations a program may hold: strict Binary32 [addf], [subf], [mulf],
    [divf], [fma], [cmpf], [select] and [sqrt], and the declared software unary
    words. Declared hardware approximations are refused. *)
Definition rr_operationb op := match op with
  | FloatUnary Binary32 NearestEven ComputeSqrt=>true
  | _=>stable_scalar_op op end.

(** What an SSA identity holds while a body is read. *)
Inductive rr_binding := RrIndexValue (e:rr_index) | RrWord (ref:stable_ref).

Definition rr_lookup_index root (env:list (nat*rr_binding)) id : option rr_index :=
  match stable_find env id with
  | Some (RrIndexValue e)=>Some e
  | Some _=>None
  | None=>option_map (RrLinear 0 0 0) (ep_root_index_constant root id) end.
Definition rr_lookup_word root (env:list (nat*rr_binding)) id : option stable_ref :=
  match stable_find env id with
  | Some (RrWord ref)=>Some ref
  | Some _=>None
  | None=>option_map StableLiteral (ep_root_literal root id) end.
Fixpoint rr_lookup_words root env ids : option (list stable_ref) := match ids with
  | []=>Some []
  | id::rest=>match rr_lookup_word root env id,rr_lookup_words root env rest with
    | Some head,Some tail=>Some (head::tail) | _,_=>None end end.

Definition rr_index_limit := 2^63.
Definition rr_constant_form e := match e with RrLinear 0 0 0 k=>Some k | _=>None end.
Definition rr_index_operation space op a b : option rr_index :=
  if rr_index_nonnegativeb a && rr_index_nonnegativeb b then
  match scalar_instruction op,scalar_operands op,scalar_result op with
  | Binary Add,[Index;Index],Index=>Some (rr_plus a b)
  | Binary Mul,[Index;Index],Index=>match rr_constant_form b,rr_constant_form a with
    | Some m,_=>Some (rr_times a m)
    | None,Some m=>Some (rr_times b m)
    | None,None=>None end
  | Binary DivU,[Index;Index],Index=>match rr_constant_form b with
    | Some d=>if 0<?d then Some (rr_quotient space a d) else None | None=>None end
  | Binary RemU,[Index;Index],Index=>match rr_constant_form b with
    | Some d=>if 0<?d then Some (rr_remainder space a d) else None | None=>None end
  | _,_,_=>None end else None.

Section Decode.
Variable space:rr_space.
Variable root:list structured_instruction.
(** The pipeline buffer and extent of a memref parameter. *)
Variable resolve:nat->option (nat*Z).

(** Reading one instruction: the extended environment and the emitted code. *)
Definition rr_decode_instruction env slot instruction : option ((nat*rr_binding)*list rr_instruction) :=
  match instruction with
  | ScalarInstruction id op [a;b]=>match rr_lookup_index root env a,rr_lookup_index root env b with
    | Some x,Some y=>match rr_index_operation space op x y with
      | Some e=>if rr_index_nonnegativeb e && (rr_index_upper space e<?rr_index_limit)
        then Some ((id,RrIndexValue e),[]) else None
      | None=>None end
    | _,_=>None end
  | LoadInstruction id view [index]=>match rr_lookup_index root env index,resolve view with
    | Some e,Some (buffer,words)=>match rr_to_row (rrs_subs space) e with
      | Some row=>Some ((id,RrWord (StableLocal slot)),[RrLoad buffer words row])
      | None=>None end
    | _,_=>None end
  | FloatingInstruction id op operands=>if rr_operationb op then match rr_lookup_words root env operands with
      | Some refs=>Some ((id,RrWord (StableLocal slot)),[RrApply op refs])
      | None=>None end else None
  | _=>None end.

Fixpoint rr_decode_code env slot (instructions:list structured_instruction)
    : option (list (nat*rr_binding)*list rr_instruction) := match instructions with
  | []=>Some (env,[])
  | head::rest=>match rr_decode_instruction env slot head with
    | Some (binding,code)=>match rr_decode_code (binding::env) (slot+List.length code)%nat rest with
      | Some (final,following)=>Some (final,(code++following)%list)
      | None=>None end
    | None=>None end end.
End Decode.

(** Programs outside a column body may not read column-dependent words. *)
Definition rr_row_instructionb instruction := match instruction with
  | RrLoad _ _ index=>negb (rr_index_uses_column index)
  | RrCell _=>false
  | _=>true end.
(** A prefix runs before the fold, so it has no fold result. *)
Definition rr_prefix_instructionb instruction := rr_row_instructionb instruction && match instruction with
  | RrApply _ refs=>forallb (fun ref=>match ref with StableCarry=>false | _=>true end) refs
  | _=>true end.

(** ** Folds *)

(** [RrPick predicate value_first value_on_true] compares [value ? acc] (or
    [acc ? value]) and selects one of them. *)
Inductive rr_fold_op :=
  | RrAdd (value_first:bool)
  | RrFma
  | RrPick (predicate:floating_predicate) (value_first value_on_true:bool).

(** The comparisons that make a pick a maximum or a minimum. *)
Definition rr_pick_keeps_larger predicate value_first value_on_true : option bool :=
  match predicate with
  | FloatOrderedGreater | FloatOrderedGreaterEqual=>Some (Bool.eqb value_first value_on_true)
  | FloatOrderedLess | FloatOrderedLessEqual=>Some (negb (Bool.eqb value_first value_on_true))
  | _=>None end.

(** The last instructions of a fold body: the combining step and its term
    operands. Every earlier instruction belongs to the term. *)
Definition rr_fold_step carry next (body:list structured_instruction)
    : option (rr_fold_op*list structured_instruction*list nat) :=
  match rev body with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven ComputeAdd) [a;b]::rest=>
    if Nat.eqb id next then
      if Nat.eqb a carry then Some (RrAdd false,rev rest,[b])
      else if Nat.eqb b carry then Some (RrAdd true,rev rest,[a]) else None
    else None
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a;b;c]::rest=>
    if Nat.eqb id next && Nat.eqb c carry then Some (RrFma,rev rest,[a;b]) else None
  | FloatingInstruction id (FloatSelect Binary32) [flag;yes;no]::
    FloatingInstruction compare (FloatCompare Binary32 predicate) [x;y]::rest=>
    if Nat.eqb id next && Nat.eqb flag compare then
      let value_first:=negb (Nat.eqb x carry) in let value_on_true:=negb (Nat.eqb yes carry) in
      let value:=if value_first then x else y in
      if Nat.eqb (if value_first then y else x) carry && negb (Nat.eqb value carry) &&
         Nat.eqb (if value_on_true then yes else no) value && Nat.eqb (if value_on_true then no else yes) carry
      then match rr_pick_keeps_larger predicate value_first value_on_true with
        | Some _=>Some (RrPick predicate value_first value_on_true,rev rest,[value])
        | None=>None end
      else None
    else None
  | _=>None end.

(** Seeds: an addition starts from [+0]; a pick starts from any literal that is
    not a NaN. *)
Definition rr_seedb op word := match op with
  | RrAdd _ | RrFma=>Z.eqb word 0
  | RrPick _ _ _=>(0<=?word) && (word<?2^32) && (Z.land word 2147483647<=?2139095040) end.

(** ** Stages *)

Inductive rr_kind :=
  | RrMap
  | RrFold (op:rr_fold_op) (seed:Z).

(** [rrp_prefix] runs once per row, [rrp_body] once per column after it, and
    [rrp_post] once per row with the fold result as [StableCarry]. Slots
    continue from the prefix in both. A map has no prefix and no post. *)
Record rr_phase := {
  rrp_kind:rr_kind;
  rrp_prefix:list rr_instruction;
  rrp_body:list rr_instruction;
  rrp_terms:list stable_ref;
  rrp_post:list rr_instruction;
  rrp_result:stable_ref;
  rrp_output:nat;
  rrp_extent:Z
}.

(** One decoded stage and its iteration count: [count*subs] rows for a fold,
    [count] cells for a map. *)
Record rr_stage := {rrg_phase:rr_phase;rrg_count:source_pipeline_argument;rrg_subs:Z}.

Definition rr_resolve params arguments view : option (nat*Z) :=
  match wf_parameter_position params view with
  | Some position=>match gfw_parameter_extent params position,wgn_pointer_arg arguments position with
    | Some words,Some buffer=>Some (buffer,normalized_natural_integer words)
    | _,_=>None end
  | None=>None end.
Definition rr_count root (params:list (nat*runtime_type)) (arguments:list source_pipeline_argument) id :=
  match wf_parameter_position params id with
  | Some position=>match nth_error params position with
    | Some (_,ScalarType Index)=>nth_error arguments position
    | _=>None end
  | None=>option_map PipelineIndex (ep_root_index_constant root id) end.

(** The views a program loads. *)
Definition rr_load_views (instructions:list structured_instruction) := flat_map (fun instruction=>match instruction with
  | LoadInstruction _ view _=>[view] | _=>[] end) instructions.
(** Every loaded view is an FP32 parameter other than the output, and the
    stage's own contract separates the output from every other pointer. *)
Definition rr_viewsb (params:list (nat*runtime_type)) schema output views :=
  match wf_parameter_position params output with
  | Some position=>forallb (subgroup_caller_fp32_viewb params) (output::views) &&
    subgroup_parameter_read_views_checkb params position views && native_argument_noaliasb (map snd params) schema position
  | None=>false end.

(** The columns of a fold stage, which fix the slice's row width. *)
Definition rr_fold_columns target (stage:source_pipeline_component target) : option Z :=
  match wf_describe (subgroup_origin_body (source_api_native_origin target (pipeline_session _ stage))) with
  | Some syntax=>ep_root_index_constant (wf_root syntax) (wf_count syntax)
  | None=>None end.

Definition rr_words_limit := 2^31.

Definition rr_fold_stage target (stage:source_pipeline_component target) columns : option rr_stage :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let params:=subgroup_origin_parameters origin in let arguments:=pipeline_arguments _ stage in
  match wf_describe (subgroup_origin_body origin) with
  | Some syntax=>
    let root:=wf_root syntax in
    match ep_root_index_constant root (wf_count syntax),ep_root_index_constant root (wf_columns syntax),
          rr_resolve params arguments (wf_view syntax),rr_count root params arguments (wf_rows syntax),
          wf_arguments syntax,wf_initial syntax,wf_results syntax,wf_types syntax,wf_yields syntax with
    | Some count,Some subs,Some (output,extent),Some outer,[carry],[initial],[total],[FloatingType Binary32],[next]=>
      let space:={|rrs_groups:=(extent-1)/subs+1;rrs_subs:=subs;rrs_columns:=columns|} in
      if tc_root_constantsb root && tc_constant_is root (wf_zero syntax) Index 0 &&
         tc_constant_is root (wf_one syntax) Index 1 && Z.eqb count columns && (0<?columns) && (0<?subs) &&
         (extent*subs<?rr_words_limit) && (extent*columns<?rr_words_limit) && (subs<?rr_words_limit) &&
         forallb pure_prefix_instruction (wf_row_prefix syntax) &&
         rr_viewsb params (session_schema _ (pipeline_session _ stage)) (wf_view syntax)
           (rr_load_views (wf_row_prefix syntax++wf_column_prefix syntax++wf_body syntax++wf_tail syntax))
      then
        let resolve:=rr_resolve params arguments in
        let outer_prefix:=match rr_decode_code space root resolve [(wf_row syntax,RrIndexValue (RrLinear 1 0 0 0))] 0 (wf_row_prefix syntax) with
          | Some (renv,rcode)=>match rr_decode_code space root resolve ((wf_column syntax,RrIndexValue (RrLinear 0 1 0 0))::renv)
              (List.length rcode) (wf_column_prefix syntax) with
            | Some (env,ccode)=>Some (env,(rcode++ccode)%list) | None=>None end
          | None=>None end in
        match outer_prefix,rr_fold_step carry next (wf_body syntax),ep_root_literal root initial with
        | Some (env,prefix),Some (op,term,operands),Some seed=>
          let slots:=List.length prefix in
          if rr_seedb op seed && forallb rr_prefix_instructionb prefix then
            match rr_decode_code space root resolve ((wf_induction syntax,RrIndexValue (RrLinear 0 0 1 0))::env) slots term,
                  rr_decode_code space root resolve ((total,RrWord StableCarry)::env) slots (wf_tail syntax) with
            | Some (term_env,body),Some (post_env,post)=>
              match rr_lookup_words root term_env operands,rr_lookup_word root post_env (wf_value syntax),
                    option_map (rr_to_row subs) (rr_lookup_index root post_env (wf_index syntax)) with
              | Some terms,Some result,Some (Some index)=>
                if rr_index_eqb index rr_row_index then Some {|rrg_phase:={|rrp_kind:=RrFold op seed;
                    rrp_prefix:=prefix;rrp_body:=body;rrp_terms:=terms;rrp_post:=post;rrp_result:=result;
                    rrp_output:=output;rrp_extent:=extent|};rrg_count:=outer;rrg_subs:=subs|}
                else None
              | _,_,_=>None end
            | _,_=>None end
          else None
        | _,_,_=>None end
      else None
    | _,_,_,_,_,_,_,_,_=>None end
  | None=>None end.

Definition rr_map_stage target (stage:source_pipeline_component target) columns : option rr_stage :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let params:=subgroup_origin_parameters origin in let arguments:=pipeline_arguments _ stage in
  match describe_store_loop (subgroup_origin_body origin) with
  | Some loop=>
    let root:=sl_prefix loop in
    match rr_resolve params arguments (sl_view loop),rr_count root params arguments (sl_upper loop) with
    | Some (output,extent),Some count=>
      let space:={|rrs_groups:=extent/columns;rrs_subs:=1;rrs_columns:=columns|} in
      if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0 &&
         tc_constant_is root (sl_step loop) Index 1 && (0<?columns) && Z.eqb (extent mod columns) 0 &&
         (extent<?rr_words_limit) &&
         rr_viewsb params (session_schema _ (pipeline_session _ stage)) (sl_view loop) (rr_load_views (sl_body loop))
      then match rr_decode_code space root (rr_resolve params arguments)
            [(sl_induction loop,RrIndexValue (rr_element_index columns))] 0 (sl_body loop) with
        | Some (env,body)=>match rr_lookup_word root env (sl_value loop) with
          | Some result=>Some {|rrg_phase:={|rrp_kind:=RrMap;rrp_prefix:=[];rrp_body:=body;rrp_terms:=[];
              rrp_post:=[];rrp_result:=result;rrp_output:=output;rrp_extent:=extent|};
              rrg_count:=count;rrg_subs:=1|}
          | None=>None end
        | None=>None end
      else None
    | _,_=>None end
  | None=>None end.

Definition rr_decode_stage target columns (stage:source_pipeline_component target) : option rr_stage :=
  match subgroup_origin_index (source_api_native_origin target (pipeline_session _ stage)) with
  | Index64=>match rr_fold_stage target stage columns with
    | Some fold=>Some fold
    | None=>rr_map_stage target stage columns end
  | _=>None end.

Fixpoint rr_all {A B} (f:A->option B) values : option (list B) := match values with
  | []=>Some []
  | head::rest=>match f head,rr_all f rest with Some x,Some xs=>Some (x::xs) | _,_=>None end end.

(** ** Iteration counts *)

(** A count as a multiple of one caller integer, or a constant. [scaled] lists
    the pipeline slots that hold [stride * integer]. *)
Definition rr_symbol (scaled:list (nat*(nat*Z))) argument : option nat*Z := match argument with
  | PipelineIndex value=>(None,value)
  | PipelineArgument slot=>match stable_find scaled slot with
    | Some (source,stride)=>(Some source,stride)
    | None=>(Some slot,1) end end.
Definition rr_symbol_value values (symbol:option nat*Z) : option Z := match fst symbol with
  | None=>Some (snd symbol)
  | Some slot=>match nth_error values slot with
    | Some (ScalarBinding (Bits Index value))=>Some (value*snd symbol)
    | _=>None end end.

(** The rows a stage runs, as a symbol. A map must run whole rows. *)
Definition rr_stage_rows scaled columns stage : option (option nat*Z) :=
  let '(source,stride):=rr_symbol scaled (rrg_count stage) in
  if (0<=?stride) && (stride<?rr_words_limit) then
  match rrp_kind (rrg_phase stage) with
  | RrFold _ _=>Some (source,stride*rrg_subs stage)
  | RrMap=>if Z.eqb (stride mod columns) 0 then Some (source,stride/columns) else None end else None.
Definition rr_symbol_eqb (a b:option nat*Z) :=
  match fst a,fst b with Some x,Some y=>Nat.eqb x y | None,None=>true | _,_=>false end && Z.eqb (snd a) (snd b).
Lemma rr_symbol_eqb_spec : forall a b,rr_symbol_eqb a b=true -> a=b.
Proof.
  intros [[a|] x] [[b|] y] Same;unfold rr_symbol_eqb in Same;cbn [fst snd] in Same;
    apply andb_true_iff in Same as [Source Stride];try discriminate;apply Z.eqb_eq in Stride;subst;
    [apply Nat.eqb_eq in Source;subst|];reflexivity.
Qed.

(** ** Linking *)

(** The phase that defines a buffer. *)
Definition rr_definition (defined:list rr_phase) buffer : option (nat*rr_phase) :=
  find (fun entry=>Nat.eqb (rrp_output (snd entry)) buffer) (combine (seq 0 (List.length defined)) defined).

(** A load of a defined buffer must read the retained value of the same cell
    or the same row. *)
Definition rr_link_instruction columns defined (cell:bool) instruction : option rr_instruction :=
  match instruction with
  | RrLoad buffer _ index=>match rr_definition defined buffer with
    | None=>Some instruction
    | Some (position,phase)=>match rrp_kind phase with
      | RrMap=>if cell && rr_index_eqb index (rr_element_index columns) then Some (RrCell position) else None
      | RrFold _ _=>if rr_index_eqb index rr_row_index then Some (RrStat position) else None end end
  | RrApply _ _=>Some instruction
  | RrCell _ | RrStat _=>None end.

Definition rr_link_phase columns defined phase : option rr_phase :=
  match rr_all (rr_link_instruction columns defined false) (rrp_prefix phase),
        rr_all (rr_link_instruction columns defined true) (rrp_body phase),
        rr_all (rr_link_instruction columns defined false) (rrp_post phase),
        rr_definition defined (rrp_output phase) with
  | Some prefix,Some body,Some post,None=>
    if forallb rr_row_instructionb prefix && forallb rr_row_instructionb post then
    Some {|rrp_kind:=rrp_kind phase;rrp_prefix:=prefix;rrp_body:=body;rrp_terms:=rrp_terms phase;
      rrp_post:=post;rrp_result:=rrp_result phase;rrp_output:=rrp_output phase;rrp_extent:=rrp_extent phase|}
    else None
  | _,_,_,_=>None end.
Fixpoint rr_link columns defined phases : option (list rr_phase) := match phases with
  | []=>Some defined
  | phase::rest=>match rr_link_phase columns defined phase with
    | Some linked=>rr_link columns (defined++[linked])%list rest
    | None=>None end end.

Definition rr_loads (code:list rr_instruction) :=
  flat_map (fun instruction=>match instruction with RrLoad buffer words index=>[(buffer,words,index)] | _=>[] end) code.
Definition rr_phase_loads phase := (rr_loads (rrp_prefix phase)++rr_loads (rrp_body phase)++rr_loads (rrp_post phase))%list.
Definition rr_load_eq_dec : forall a b:nat*Z*rr_index,{a=b}+{a<>b}.
Proof. decide equality;[apply rr_index_eq_dec|decide equality;[apply Z.eq_dec|apply Nat.eq_dec]]. Defined.
