(** * Source-slice binder of [attention.online_softmax] (#1686).
    A slice is the two or three stages of a row softmax:

    - [max]: for every row, an ordered maximum fold of the row from [-inf] or [-FLT_MAX];
    - [sum]: for every row, the fold [acc + exp (x - max)] from [+0], and one stored function of the sum;
    - [normalize] (softmax and log-softmax): one stored value per element.

    [os_walk] executes one decoded stage body symbolically. Index values are linear forms in the induction
    variables of the enclosing loops, and floating values are expression trees over loads and the fold carry.
    [os_fold_stage] and [os_map_stage] then read every load and the store as an element coordinate
    [row * width + column] or a row coordinate [row] of a pipeline buffer with extent [rows * width] or
    [rows]. Row loops may be nested (the outer bound may be an index argument) and a map stage may be one
    flat loop over [row * width + column] with [row] and [column] computed by division.

    [os_bind] accepts the slice when the three bodies are exactly one of the listed forms:
    [os_max_expr] for the maximum step, [os_sum_expr] for the sum step, and [os_tail_expr] for the stored
    result after the sum stage's stored expression replaces the reads of the sum buffer. The profile of the
    exponential, the buffers and the extents come from the stages, never from request parameters.
    [os_bind_sound] states the accepted facts. [os_caller_check] is the launch-time check. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome
  FloatingBits FloatingValue FloatingConversions FloatingCompute FloatingSoftware FloatingOps PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.execution Require Import RegionComparison.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaRnaGroupNormSource WgmmaStridedReductionFusion.
Import ListNotations.
Local Open Scope nat_scope.

(** ** Expressions *)
Inductive os_expr (A:Type) :=
  | OsLeaf (leaf:A)
  | OsNullary (operation:floating_operation)
  | OsUnary (operation:floating_operation) (x:os_expr A)
  | OsBinary (operation:floating_operation) (x y:os_expr A)
  | OsTernary (operation:floating_operation) (x y z:os_expr A).
Arguments OsLeaf {A}. Arguments OsNullary {A}. Arguments OsUnary {A}. Arguments OsBinary {A}. Arguments OsTernary {A}.

Fixpoint os_bind_leaves {A B} (f:A->option (os_expr B)) e : option (os_expr B) :=
  match e with
  | OsLeaf leaf=>f leaf
  | OsNullary op=>Some (OsNullary op)
  | OsUnary op x=>option_map (OsUnary op) (os_bind_leaves f x)
  | OsBinary op x y=>match os_bind_leaves f x,os_bind_leaves f y with
    | Some x,Some y=>Some (OsBinary op x y) | _,_=>None end
  | OsTernary op x y z=>match os_bind_leaves f x,os_bind_leaves f y,os_bind_leaves f z with
    | Some x,Some y,Some z=>Some (OsTernary op x y z) | _,_,_=>None end end.

(** Evaluation with the source semantics of every operation. *)
Definition os_apply iw operation arguments : option runtime_binding :=
  match eval_floating iw operation arguments with Returned value=>Some value | _=>None end.
Fixpoint os_eval {A} iw (env:A->option runtime_binding) e : option runtime_binding :=
  match e with
  | OsLeaf leaf=>env leaf
  | OsNullary op=>os_apply iw op []
  | OsUnary op x=>match os_eval iw env x with Some x=>os_apply iw op [x] | None=>None end
  | OsBinary op x y=>match os_eval iw env x,os_eval iw env y with
    | Some x,Some y=>os_apply iw op [x;y] | _,_=>None end
  | OsTernary op x y z=>match os_eval iw env x,os_eval iw env y,os_eval iw env z with
    | Some x,Some y,Some z=>os_apply iw op [x;y;z] | _,_,_=>None end end.

(** Leaves of a decoded stage: the fold carry (after the loop, the fold result), an element of the row or the
    row's entry of a pipeline buffer. *)
Inductive os_leaf := OsFold | OsElement (buffer:nat) | OsRow (buffer:nat).
Definition os_leaf_eq_dec : forall a b:os_leaf,{a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition os_source := os_expr os_leaf.
Definition os_source_eq_dec : forall a b:os_source,{a=b}+{a<>b}.
Proof. unfold os_source;decide equality;try apply floating_operation_eq_dec;apply os_leaf_eq_dec. Defined.
Definition os_source_eqb a b := if os_source_eq_dec a b then true else false.
Lemma os_source_eqb_spec : forall a b,os_source_eqb a b=true <-> a=b.
Proof. intros a b;unfold os_source_eqb;destruct (os_source_eq_dec a b);intuition discriminate. Qed.

(** ** Symbolic execution of one stage body *)
Inductive os_local := OsCarried | OsLoaded (position:nat) (coefficients:list Z) (constant:Z).
Inductive os_value :=
  | OsIndex (coefficients:list Z) (constant:Z)
  | OsBound (position:nat)
  | OsFloat (value:os_expr os_local).

Fixpoint os_plus (a b:list Z) := match a,b with
  | [],_=>b | _,[]=>a | x::a,y::b=>(x+y)%Z::os_plus a b end.
Definition os_scale z (a:list Z) := map (fun x=>(z*x)%Z) a.
Definition os_zero (a:list Z) := forallb (Z.eqb 0) a.
Fixpoint os_same (a b:list Z) := match a,b with
  | [],_=>os_zero b | _,[]=>os_zero a | x::a,y::b=>Z.eqb x y && os_same a b end.

Definition os_plain_properties (properties:list scalar_property) :=
  forallb (fun property=>match property with OverflowFlags _ _=>true | _=>false end) properties.
Definition os_index_operation operation :=
  forallb (scalar_type_eqb Index) (scalar_operands operation) && scalar_type_eqb Index (scalar_result operation) &&
  os_plain_properties (scalar_properties operation).
(** [flat = Some width]: the stage is one loop over [row * width + column], with levels [row; column]. *)
Definition os_scalar (flat:option Z) operation operands : option os_value :=
  if negb (os_index_operation operation) then None else
  match scalar_instruction operation,operands with
  | Constant bits,[]=>if (0<=?bits)%Z && (bits<?2147483648)%Z then Some (OsIndex [] bits) else None
  | Binary Add,[OsIndex a x;OsIndex b y]=>Some (OsIndex (os_plus a b) (x+y)%Z)
  | Binary Mul,[OsIndex a x;OsIndex b y]=>
    if os_zero b then Some (OsIndex (os_scale y a) (y*x)%Z)
    else if os_zero a then Some (OsIndex (os_scale x b) (x*y)%Z) else None
  | Binary opcode,[OsIndex a 0%Z;OsIndex [] size]=>
    match flat with
    | Some width=>
      if Z.eqb size width && (0<?width)%Z && os_same a [width;1%Z] then
        match opcode with
        | DivU | DivS=>Some (OsIndex [1%Z;0%Z] 0)
        | RemU | RemS=>Some (OsIndex [0%Z;1%Z] 0)
        | _=>None end
      else None
    | None=>None end
  | _,_=>None end.

Definition os_environment := list (nat*os_value).
Definition os_find (env:os_environment) id := option_map snd (find (fun entry=>Nat.eqb (fst entry) id) env).
Fixpoint os_find_all env ids := match ids with
  | []=>Some []
  | id::rest=>match os_find env id,os_find_all env rest with Some v,Some vs=>Some (v::vs) | _,_=>None end end.
Definition os_find_float env id := match os_find env id with Some (OsFloat value)=>Some value | _=>None end.
Definition os_is_constant env id z := match os_find env id with
  | Some (OsIndex a x)=>os_zero a && Z.eqb x z | _=>false end.
Definition os_operation operation operands := match operands with
  | []=>Some (OsNullary operation)
  | [OsFloat x]=>Some (OsUnary operation x)
  | [OsFloat x;OsFloat y]=>Some (OsBinary operation x y)
  | [OsFloat x;OsFloat y;OsFloat z]=>Some (OsTernary operation x y z)
  | _=>None end.

(** What one body does: at most one fold over the innermost loop, and one store at the end. [os_loops] lists
    the bounds of the enclosing loops without results, outermost first. *)
Record os_fold := { os_fold_bound:os_value; os_fold_seed:os_expr os_local; os_fold_step:os_expr os_local }.
Record os_store := {
  os_loops:list os_value; os_folded:option os_fold;
  os_store_position:nat; os_store_value:os_expr os_local; os_store_index:list Z; os_store_constant:Z }.
Inductive os_exit := OsYielded (value:os_expr os_local) | OsStored (store:os_store).

Definition os_unit (flat:option Z) level := match flat with
  | Some width=>if Nat.eqb level 0 then [width;1%Z] else repeat 0%Z (S level)++[1%Z]
  | None=>repeat 0%Z level++[1%Z] end.
Definition os_region_done region := match region with RegionEnd _ []=>true | _=>false end.

Fixpoint os_walk flat (parameters:list (nat*runtime_type)) level (env:os_environment) region {struct region} : option os_exit :=
  match region with
  | RegionEnd YieldExit [id]=>option_map OsYielded (os_find_float env id)
  | RegionEnd _ _=>None
  | RegionDo instruction next=>
    match instruction with
    | ScalarInstruction id operation operands=>
      match os_find_all env operands with
      | Some values=>match os_scalar flat operation values with
        | Some value=>os_walk flat parameters level ((id,value)::env) next
        | None=>None end
      | None=>None end
    | FloatingInstruction id operation operands=>
      match os_find_all env operands with
      | Some values=>match os_operation operation values with
        | Some value=>os_walk flat parameters level ((id,OsFloat value)::env) next
        | None=>None end
      | None=>None end
    | LoadInstruction id view [index]=>
      match wf_parameter_position parameters view,os_find env index with
      | Some position,Some (OsIndex a x)=>
        os_walk flat parameters level ((id,OsFloat (OsLeaf (OsLoaded position a x)))::env) next
      | _,_=>None end
    | StoreInstruction view value [index]=>
      match wf_parameter_position parameters view,os_find_float env value,os_find env index with
      | Some position,Some value,Some (OsIndex a x)=>
        if os_region_done next then Some (OsStored {|os_loops:=[];os_folded:=None;os_store_position:=position;
          os_store_value:=value;os_store_index:=a;os_store_constant:=x|}) else None
      | _,_,_=>None end
    | ForInstruction lower upper step induction [] [] [] [] body=>
      match os_find env upper,
            os_walk flat parameters (S level) ((induction,OsIndex (os_unit flat level) 0)::env) body with
      | Some bound,Some (OsStored inner)=>
        if os_is_constant env lower 0 && os_is_constant env step 1 && os_region_done next then
          Some (OsStored {|os_loops:=bound::os_loops inner;os_folded:=os_folded inner;
            os_store_position:=os_store_position inner;os_store_value:=os_store_value inner;
            os_store_index:=os_store_index inner;os_store_constant:=os_store_constant inner|})
        else None
      | _,_=>None end
    | ForInstruction lower upper step induction [argument] [initial] [result] [FloatingType Binary32] body=>
      match os_find env upper,os_find_float env initial,
            os_walk flat parameters (S level)
              ((argument,OsFloat (OsLeaf OsCarried))::(induction,OsIndex (os_unit flat level) 0)::env) body,
            os_walk flat parameters level ((result,OsFloat (OsLeaf OsCarried))::env) next with
      | Some bound,Some seed,Some (OsYielded step_value),Some (OsStored after)=>
        match os_loops after,os_folded after with
        | [],None=>if os_is_constant env lower 0 && os_is_constant env step 1 then
            Some (OsStored {|os_loops:=[];
              os_folded:=Some {|os_fold_bound:=bound;os_fold_seed:=seed;os_fold_step:=step_value|};
              os_store_position:=os_store_position after;os_store_value:=os_store_value after;
              os_store_index:=os_store_index after;os_store_constant:=os_store_constant after|})
          else None
        | _,_=>None end
      | _,_,_,_=>None end
    | _=>None end end.

Fixpoint os_bounds (parameters:list (nat*runtime_type)) position : os_environment := match parameters with
  | []=>[]
  | (id,ScalarType Index)::rest=>(id,OsBound position)::os_bounds rest (S position)
  | _::rest=>os_bounds rest (S position) end.
Definition os_decode flat target (stage:source_pipeline_component target) : option os_store :=
  let origin:=source_api_native_origin target (pipeline_session _ stage) in
  let parameters:=subgroup_origin_parameters origin in
  match os_walk flat parameters 0 (os_bounds parameters 0) (subgroup_origin_body origin) with
  | Some (OsStored store)=>Some store | _=>None end.

(** ** Coordinates and activity *)
(** Strides of nested row loops from the constant bounds of every loop but the outermost. *)
Fixpoint os_strides (inner:list Z) : list Z*Z := match inner with
  | []=>([1%Z],1%Z)
  | count::rest=>let '(strides,size):=os_strides rest in ((count*size)%Z::strides,(count*size)%Z) end.
Fixpoint os_constants (values:list os_value) : option (list Z) := match values with
  | []=>Some []
  | OsIndex a x::rest=>if os_zero a && (0<?x)%Z then option_map (cons x) (os_constants rest) else None
  | _=>None end.

Definition os_coordinate target (stage:source_pipeline_component target) rows width strides position coefficients
    (constant:Z) : option os_leaf :=
  match gfw_parameter_extent (subgroup_origin_parameters (source_api_native_origin target (pipeline_session _ stage))) position,
        wgn_pointer_arg (pipeline_arguments _ stage) position with
  | Some extent,Some buffer=>
    if negb (Z.eqb constant 0) then None
    else if os_same coefficients (os_scale (Z.of_nat width) strides++[1%Z]) && Nat.eqb extent (rows*width)
      then Some (OsElement buffer)
    else if os_same coefficients strides && Nat.eqb extent rows then Some (OsRow buffer)
    else None
  | _,_=>None end.
Definition os_resolve target stage rows width strides :=
  os_bind_leaves (fun leaf=>match leaf with
    | OsCarried=>Some (OsLeaf OsFold)
    | OsLoaded position a x=>option_map OsLeaf (os_coordinate target stage rows width strides position a x) end).
(** A loop bound as a pipeline argument. *)
Definition os_bound_argument target (stage:source_pipeline_component target) bound : option source_pipeline_argument :=
  match bound with
  | OsIndex a x=>if os_zero a && (0<=?x)%Z then Some (PipelineIndex x) else None
  | OsBound position=>nth_error (pipeline_arguments _ stage) position
  | OsFloat _=>None end.

(** [os_active = (bound, factor)]: the stage covers the first [bound * factor] elements of the matrix. *)
Definition os_activity := (source_pipeline_argument*Z)%type.
Record os_row_fold := {
  os_row_buffer:nat; os_row_seed:os_source; os_row_step:os_source; os_row_value:os_source;
  os_row_outer:source_pipeline_argument; os_row_inner:Z }.
Definition os_fold_stage target stage rows width : option os_row_fold :=
  match os_decode None target stage with
  | Some store=>match os_loops store,os_folded store with
    | outer::inner,Some fold=>match os_constants inner,os_constants [os_fold_bound fold],os_bound_argument target stage outer with
      | Some inner,Some [columns],Some argument=>
        let '(strides,size):=os_strides inner in
        let resolve:=os_resolve target stage rows width strides in
        match os_coordinate target stage rows width strides (os_store_position store) (os_store_index store) (os_store_constant store),
              resolve (os_fold_seed fold),resolve (os_fold_step fold),resolve (os_store_value store) with
        | Some (OsRow buffer),Some seed,Some step,Some value=>
          if Z.eqb columns (Z.of_nat width) && (size<=?Z.of_nat rows)%Z then
            Some {|os_row_buffer:=buffer;os_row_seed:=seed;os_row_step:=step;os_row_value:=value;
              os_row_outer:=argument;os_row_inner:=size|}
          else None
        | _,_,_,_=>None end
      | _,_,_=>None end
    | _,_=>None end
  | None=>None end.

(** The constant row loops inside the outermost one fit the buffers, so [os_row_inner] is a small literal
    even when the outermost bound is zero. *)
Lemma os_strides_positive : forall values inner,os_constants values=Some inner -> (1<=snd (os_strides inner))%Z.
Proof.
  induction values as [|value rest Rest];intros inner Constants;cbn in Constants.
  - injection Constants as <-;cbn;lia.
  - destruct value as [a x| |];try discriminate.
    destruct (os_zero a && (0<?x)%Z) eqn:Positive;[|discriminate].
    apply andb_true_iff in Positive as [_ Positive];apply Z.ltb_lt in Positive.
    destruct (os_constants rest) as [tail|];[|discriminate];cbn in Constants;injection Constants as <-.
    specialize (Rest tail eq_refl);cbn [os_strides];destruct (os_strides tail) as [strides size];cbn [snd] in *;nia.
Qed.
Lemma os_fold_stage_inner : forall target stage rows width fold,
  os_fold_stage target stage rows width=Some fold -> (1<=os_row_inner fold<=Z.of_nat rows)%Z.
Proof.
  intros target stage rows width fold Bound;unfold os_fold_stage in Bound.
  destruct (os_decode None target stage) as [store|];[|discriminate].
  destruct (os_loops store) as [|outer inner];[discriminate|].
  destruct (os_folded store) as [folded|];[|discriminate].
  destruct (os_constants inner) as [counts|] eqn:Counts;[|discriminate].
  pose proof (os_strides_positive _ _ Counts) as Positive.
  destruct (os_constants [os_fold_bound folded]) as [[|columns [|]]|];try discriminate.
  destruct (os_bound_argument target stage outer) as [argument|];[|discriminate].
  destruct (os_strides counts) as [strides size];cbn [snd] in Positive;cbv zeta in Bound.
  repeat match type of Bound with match ?x with _=>_ end=Some _=>destruct x eqn:?;try discriminate end.
  injection Bound as <-;cbn [os_row_inner].
  match goal with H:(_ && (size<=?_)%Z)=true|-_=>apply andb_true_iff in H as [_ H];apply Z.leb_le in H end;lia.
Qed.

Record os_element_map := { os_map_buffer:nat; os_map_value:os_source; os_map_activity:os_activity }.
Definition os_map_finish target stage rows width strides store activity : option os_element_map :=
  match os_coordinate target stage rows width strides (os_store_position store) (os_store_index store) (os_store_constant store),
        os_resolve target stage rows width strides (os_store_value store),os_folded store with
  | Some (OsElement buffer),Some value,None=>
    Some {|os_map_buffer:=buffer;os_map_value:=value;os_map_activity:=activity|}
  | _,_,_=>None end.
Definition os_map_stage target stage rows width : option os_element_map :=
  match os_decode None target stage with
  | Some store=>match os_loops store with
    | outer::inner=>match os_constants inner,os_bound_argument target stage outer with
      | Some inner,Some argument=>match rev inner with
        | columns::row_inner=>
          let '(strides,size):=os_strides (rev row_inner) in
          if Z.eqb columns (Z.of_nat width) && (size<=?Z.of_nat rows)%Z then
            os_map_finish target stage rows width strides store (argument,(size*Z.of_nat width)%Z)
          else None
        | []=>None end
      | _,_=>None end
    | []=>None end
  | None=>match os_decode (Some (Z.of_nat width)) target stage with
    | Some store=>match os_loops store with
      | [outer]=>match os_bound_argument target stage outer with
        | Some argument=>os_map_finish target stage rows width [1%Z] store (argument,1%Z)
        | None=>None end
      | _=>None end
    | None=>None end end.

(** ** The accepted bodies *)
Definition os_binary operation x y : os_source := OsBinary (FloatBinary Binary32 NearestEven operation) x y.
Definition os_compare predicate x y : os_source := OsBinary (FloatCompare Binary32 predicate) x y.
Definition os_select c x y : os_source := OsTernary (FloatSelect Binary32) c x y.
Definition os_word raw : os_source := OsNullary (FloatConstant Binary32 raw).
Definition os_negative_infinity : Z := 4286578688.
Definition os_lowest : Z := 4286578687.

Inductive os_max_form := OsMaxPropagating | OsMaxGreater | OsMaxKeep | OsMaxLess.
Definition os_max_forms := [OsMaxPropagating;OsMaxGreater;OsMaxKeep;OsMaxLess].
Definition os_max_expr form x : os_source :=
  let acc:=OsLeaf OsFold in let v:=OsLeaf (OsElement x) in
  match form with
  | OsMaxPropagating=>os_select (os_compare FloatUnordered v v) v (os_select (os_compare FloatOrderedGreater v acc) v acc)
  | OsMaxGreater=>os_select (os_compare FloatOrderedGreater v acc) v acc
  | OsMaxKeep=>os_select (os_compare FloatOrderedLessEqual v acc) acc v
  | OsMaxLess=>os_select (os_compare FloatOrderedLess acc v) v acc end.

Definition os_exp_expr algorithm x m : os_source :=
  OsUnary (FloatSoftwareUnary algorithm) (os_binary ComputeSubtract (OsLeaf (OsElement x)) (OsLeaf (OsRow m))).
Definition os_sum_expr (carry_first:bool) algorithm x m : os_source :=
  let acc:=OsLeaf OsFold in let term:=os_exp_expr algorithm x m in
  if carry_first then os_binary ComputeAdd acc term else os_binary ComputeAdd term acc.

Inductive os_tail :=
  | OsQuotient (approximate:bool)
  | OsReciprocal (approximate exp_first:bool)
  | OsLogSumExp (max_first:bool)
  | OsLogShifted
  | OsLogTotal (max_first:bool).
Definition os_one : Z := 1065353216.
Definition os_divide (approximate:bool) x y : os_source :=
  if approximate then OsBinary (FloatSoftwareBinary SoftwareFP32DivApproxV1) x y else os_binary ComputeDivide x y.
Definition os_log_expr : os_source := OsUnary (FloatSoftwareUnary SoftwareFP32LogApproxV1) (OsLeaf OsFold).
Definition os_lse_expr (max_first:bool) m : os_source :=
  if max_first then os_binary ComputeAdd (OsLeaf (OsRow m)) os_log_expr else os_binary ComputeAdd os_log_expr (OsLeaf (OsRow m)).
(** The stored result as a function of the row sum ([OsFold]), the row maximum and the element. *)
Definition os_tail_expr tail algorithm x m : os_source :=
  let sum:=OsLeaf OsFold in let term:=os_exp_expr algorithm x m in let v:=OsLeaf (OsElement x) in
  match tail with
  | OsQuotient approximate=>os_divide approximate term sum
  | OsReciprocal approximate exp_first=>
    let inverse:=os_divide approximate (os_word os_one) sum in
    if exp_first then os_binary ComputeMultiply term inverse else os_binary ComputeMultiply inverse term
  | OsLogSumExp max_first=>os_lse_expr max_first m
  | OsLogShifted=>os_binary ComputeSubtract (os_binary ComputeSubtract v (OsLeaf (OsRow m))) os_log_expr
  | OsLogTotal max_first=>os_binary ComputeSubtract v (os_lse_expr max_first m) end.

Inductive os_kind := OsSoftmax | OsLse | OsLogSoftmax.
Definition os_kind_eqb a b := match a,b with
  | OsSoftmax,OsSoftmax | OsLse,OsLse | OsLogSoftmax,OsLogSoftmax=>true | _,_=>false end.
Definition os_tail_kind tail := match tail with
  | OsQuotient _ | OsReciprocal _ _=>OsSoftmax | OsLogSumExp _=>OsLse | OsLogShifted | OsLogTotal _=>OsLogSoftmax end.
Definition os_tails := [OsQuotient false;OsQuotient true;OsReciprocal false true;OsReciprocal false false;
  OsReciprocal true true;OsReciprocal true false;OsLogSumExp true;OsLogSumExp false;OsLogShifted;OsLogTotal true;OsLogTotal false].
Definition os_exponentials := [SoftwareFP32ExpApproxV1;SoftwareFP32ExpV2].

(** Reads of the sum buffer become the expression the sum stage stored. *)
Definition os_inline s stored :=
  os_bind_leaves (fun leaf=>match leaf with
    | OsRow buffer=>if Nat.eqb buffer s then Some stored else Some (OsLeaf leaf)
    | OsElement _=>Some (OsLeaf leaf)
    | OsFold=>None end).

Record os_plan := {
  os_rows:nat; os_width:nat;
  os_input:nat; os_maximum:nat; os_sum:option nat; os_output:nat;
  os_seed:Z; os_max:os_max_form; os_exponential:floating_software_algorithm; os_carry_first:bool; os_tail_form:os_tail;
  os_outer:source_pipeline_argument; os_inner:Z; os_activities:list os_activity }.
Definition os_discarded plan := os_maximum plan::match os_sum plan with Some s=>[s] | None=>[] end.
Definition os_discarded_sizes plan := map (fun _=>os_rows plan) (os_discarded plan).
Definition os_output_words plan :=
  match os_tail_kind (os_tail_form plan) with OsLse=>os_rows plan | _=>os_rows plan*os_width plan end.

Definition os_first_element (e:os_source) : option nat :=
  match e with
  | OsTernary _ (OsBinary _ (OsLeaf (OsElement x)) _) _ _ | OsTernary _ (OsBinary _ _ (OsLeaf (OsElement x))) _ _=>Some x
  | _=>None end.
Definition os_seed_word (e:os_source) : option Z := match e with
  | OsNullary (FloatConstant Binary32 raw)=>if Z.eqb raw os_negative_infinity || Z.eqb raw os_lowest then Some raw else None
  | _=>None end.
Definition os_sum_forms := list_prod [true;false] os_exponentials.
Fixpoint os_distinct (buffers:list nat) := match buffers with
  | []=>true | head::rest=>negb (existsb (Nat.eqb head) rest) && os_distinct rest end.

(** The result expression and its buffer, from the sum stage alone or from the normalize stage. *)
Definition os_result target (normalize:option (source_pipeline_component target)) rows width total :=
  match normalize with
  | None=>Some (os_row_value total,os_row_buffer total,None,[])
  | Some stage=>match os_map_stage target stage rows width with
    | Some map=>option_map (fun value=>(value,os_map_buffer map,Some (os_row_buffer total),[os_map_activity map]))
        (os_inline (os_row_buffer total) (os_row_value total) (os_map_value map))
    | None=>None end end.

Definition os_bind target (slice:list (source_pipeline_component target)) rows width : option os_plan :=
  match (match slice with
    | [first;second]=>Some (first,second,None)
    | [first;second;third]=>Some (first,second,Some third)
    | _=>None end) with
  | Some (first,second,normalize)=>
    match os_fold_stage target first rows width,os_fold_stage target second rows width with
    | Some maximum,Some total=>
      match os_first_element (os_row_step maximum),os_seed_word (os_row_seed maximum),
            os_result target normalize rows width total with
      | Some x,Some seed,Some (value,out,scratch,activity)=>
        let m:=os_row_buffer maximum in
        match find (fun form=>os_source_eqb (os_row_step maximum) (os_max_expr form x)) os_max_forms,
              find (fun form=>os_source_eqb (os_row_step total) (os_sum_expr (fst form) (snd form) x m)) os_sum_forms with
        | Some form,Some (carry_first,algorithm)=>
          match find (fun tail=>os_source_eqb value (os_tail_expr tail algorithm x m)) os_tails with
          | Some tail=>
            let covers fold:=(os_row_outer fold,(os_row_inner fold*Z.of_nat width)%Z) in
            if (1<=?rows) && (1<=?width) &&
               os_source_eqb (os_row_value maximum) (OsLeaf OsFold) && os_source_eqb (os_row_seed total) (os_word 0) &&
               eqb (os_kind_eqb (os_tail_kind tail) OsLse) (match normalize with None=>true | Some _=>false end) &&
               os_distinct (x::out::m::match scratch with Some s=>[s] | None=>[] end)
            then Some {|os_rows:=rows;os_width:=width;os_input:=x;os_maximum:=m;os_sum:=scratch;os_output:=out;
              os_seed:=seed;os_max:=form;os_exponential:=algorithm;os_carry_first:=carry_first;os_tail_form:=tail;
              os_outer:=os_row_outer maximum;os_inner:=os_row_inner maximum;
              os_activities:=covers maximum::covers total::activity|}
            else None
          | None=>None end
        | _,_=>None end
      | _,_,_=>None end
    | _,_=>None end
  | None=>None end.

(** ** Launch-time check *)
(** Every stage covers the same whole rows, at most the buffers' capacity. *)
Definition os_activity_check plan values :=
  match wgn_bound_index values (os_outer plan) with
  | Some outer=>
    let active:=(outer*os_inner plan)%Z in
    (0<=?outer)%Z && (0<=?active)%Z && (active<=?Z.of_nat (os_rows plan))%Z &&
    forallb (fun '(argument,factor)=>match wgn_bound_index values argument with
      | Some bound=>Z.eqb (bound*factor) (active*Z.of_nat (os_width plan)) | None=>false end) (os_activities plan)
  | None=>false end.
(** The allocation behind a view grants [access]. *)
Definition os_permitted (access:byte_allocation->bool) (entries:list allocation_entry) values position :=
  match argument_view values position with
  | Some view=>match listed_memory entries (view_allocation view) with Some a=>access a | None=>false end
  | None=>false end.
Definition os_access_check plan values entries :=
  os_permitted allocation_readable entries values (os_input plan) &&
  os_permitted allocation_writable entries values (os_output plan).
Definition os_caller_check target plan (retained:list (source_pipeline_component target)) values entries :=
  os_activity_check plan values && os_access_check plan values entries &&
  match wgn_pointer_ranges entries values (os_output plan::os_discarded plan) (os_output_words plan::os_discarded_sizes plan),
        wgn_view_bytes entries values (os_input plan) (os_rows plan*os_width plan) with
  | Some written,Some input=>
    wgn_ranges_disjoint written && forallb (fun view=>wgn_ranges_separate view input) written &&
    forallb (fun scratch=>forallb (fun stage=>forallb (gr_dead_binding values entries scratch)
      (pipeline_arguments _ stage)) retained) (os_discarded plan)
  | _,_=>false end.

(** ** Accepted facts *)
Definition os_accepted target slice rows width plan : Prop :=
  exists first second normalize maximum total value activity,
    slice=first::second::match normalize with Some stage=>[stage] | None=>[] end /\
    os_rows plan=rows /\ os_width plan=width /\ 1<=rows /\ 1<=width /\
    os_fold_stage target first rows width=Some maximum /\ os_fold_stage target second rows width=Some total /\
    os_row_buffer maximum=os_maximum plan /\ os_row_seed maximum=os_word (os_seed plan) /\
    (os_seed plan=os_negative_infinity \/ os_seed plan=os_lowest) /\
    os_row_step maximum=os_max_expr (os_max plan) (os_input plan) /\ os_row_value maximum=OsLeaf OsFold /\
    os_row_seed total=os_word 0 /\
    os_row_step total=os_sum_expr (os_carry_first plan) (os_exponential plan) (os_input plan) (os_maximum plan) /\
    (os_exponential plan=SoftwareFP32ExpApproxV1 \/ os_exponential plan=SoftwareFP32ExpV2) /\
    os_result target normalize rows width total=Some (value,os_output plan,os_sum plan,activity) /\
    value=os_tail_expr (os_tail_form plan) (os_exponential plan) (os_input plan) (os_maximum plan) /\
    (os_tail_kind (os_tail_form plan)=OsLse <-> normalize=None) /\
    os_distinct (os_input plan::os_output plan::os_discarded plan)=true /\
    os_inner plan=os_row_inner maximum.

Theorem os_bind_sound : forall target slice rows width plan,
  os_bind target slice rows width=Some plan -> os_accepted target slice rows width plan.
Proof.
  intros target slice rows width plan Bound;unfold os_bind in Bound.
  destruct (match slice with
    | [first;second]=>Some (first,second,None)
    | [first;second;third]=>Some (first,second,Some third)
    | _=>None end) as [[[first second] normalize]|] eqn:Slice;[|discriminate].
  destruct (os_fold_stage target first rows width) as [maximum|] eqn:Maximum;[|discriminate].
  destruct (os_fold_stage target second rows width) as [total|] eqn:Total;[|discriminate].
  destruct (os_first_element (os_row_step maximum)) as [x|];[|discriminate].
  destruct (os_seed_word (os_row_seed maximum)) as [seed|] eqn:Seed;[|discriminate].
  destruct (os_result target normalize rows width total) as [[[[value out] scratch] activity]|] eqn:Result;[|discriminate].
  cbv zeta in Bound.
  match type of Bound with context[find ?f os_max_forms]=>destruct (find f os_max_forms) as [form|] eqn:Form;[|discriminate] end.
  match type of Bound with context[find ?f os_sum_forms]=>destruct (find f os_sum_forms) as [[carry algorithm]|] eqn:Sum;[|discriminate] end.
  match type of Bound with context[find ?f os_tails]=>destruct (find f os_tails) as [tail|] eqn:Tail;[|discriminate] end.
  match type of Bound with (if ?c then _ else _)=_=>destruct c eqn:Checked;[|discriminate] end.
  injection Bound as <-.
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[[[[Rows Width] Post] Zero] Kind] Distinct].
  apply Nat.leb_le in Rows,Width;apply os_source_eqb_spec in Post,Zero;apply eqb_prop in Kind.
  apply find_some in Form as [_ Form];apply find_some in Sum as [Listed Sum];apply find_some in Tail as [_ Tail].
  apply os_source_eqb_spec in Form,Sum,Tail;cbn [fst snd] in Sum.
  assert (SeedFact:os_row_seed maximum=os_word seed /\ (seed=os_negative_infinity \/ seed=os_lowest)).
  { unfold os_seed_word in Seed.
    destruct (os_row_seed maximum) as [|op| | | ];try discriminate;destruct op as [format raw| | | | | | | | | | | | | | | |];try discriminate.
    destruct format;try discriminate.
    destruct (Z.eqb raw os_negative_infinity) eqn:A.
    - cbn in Seed;injection Seed as <-;apply Z.eqb_eq in A;split;[reflexivity|left;exact A].
    - destruct (Z.eqb raw os_lowest) eqn:B;cbn in Seed;[|discriminate].
      injection Seed as <-;apply Z.eqb_eq in B;split;[reflexivity|right;exact B]. }
  destruct SeedFact as [SeedExpr SeedCase].
  exists first,second,normalize,maximum,total,value,activity.
  cbn [os_rows os_width os_maximum os_seed os_max os_input os_carry_first os_exponential os_output os_sum os_tail_form].
  split.
  { destruct slice as [|a [|b [|c [|d rest]]]];try discriminate;injection Slice as <- <- <-;reflexivity. }
  repeat (split;[first [reflexivity|assumption]|]).
  split.
  { unfold os_sum_forms,os_exponentials in Listed;cbn in Listed.
    repeat destruct Listed as [Listed|Listed];try contradiction;injection Listed as _ <-;auto. }
  split;[exact Result|split;[exact Tail|split;[|split;[exact Distinct|reflexivity]]]].
  destruct normalize;cbn in Kind;split;intros H;try reflexivity;try discriminate.
  - rewrite H in Kind;discriminate.
  - destruct (os_tail_kind tail);try discriminate;reflexivity.
Qed.

Theorem os_caller_active_rows : forall target plan retained values entries,
  os_caller_check target plan retained values entries=true ->
  exists outer,wgn_bound_index values (os_outer plan)=Some outer /\
    (0<=outer*os_inner plan<=Z.of_nat (os_rows plan))%Z /\
    forall argument factor,In (argument,factor) (os_activities plan) ->
      exists bound,wgn_bound_index values argument=Some bound /\
        (bound*factor=outer*os_inner plan*Z.of_nat (os_width plan))%Z.
Proof.
  intros target plan retained values entries Checked.
  apply andb_true_iff in Checked as [Checked _];apply andb_true_iff in Checked as [Active _];unfold os_activity_check in Active.
  destruct (wgn_bound_index values (os_outer plan)) as [outer|];[|discriminate].
  repeat rewrite andb_true_iff in Active;destruct Active as [[[_ Low] High] All].
  apply Z.leb_le in Low,High;exists outer;split;[reflexivity|split;[lia|]].
  intros argument factor Listed;rewrite forallb_forall in All;specialize (All _ Listed);cbn in All.
  destruct (wgn_bound_index values argument) as [bound|];[|discriminate].
  apply Z.eqb_eq in All;exists bound;split;[reflexivity|exact All].
Qed.

Theorem os_caller_access : forall target plan retained values entries,
  os_caller_check target plan retained values entries=true ->
  os_permitted allocation_readable entries values (os_input plan)=true /\
  os_permitted allocation_writable entries values (os_output plan)=true.
Proof.
  intros target plan retained values entries Checked.
  apply andb_true_iff in Checked as [Checked _];apply andb_true_iff in Checked as [_ Access].
  apply andb_true_iff in Access;exact Access.
Qed.

Theorem os_caller_separate : forall target plan retained values entries,
  os_caller_check target plan retained values entries=true ->
  exists input output,
    wgn_view_bytes entries values (os_input plan) (os_rows plan*os_width plan)=Some input /\
    wgn_view_bytes entries values (os_output plan) (os_output_words plan)=Some output /\
    wgn_ranges_separate output input=true.
Proof.
  intros target plan retained values entries Checked;apply andb_true_iff in Checked as [_ Checked].
  cbn [wgn_pointer_ranges] in Checked.
  destruct (wgn_view_bytes entries values (os_output plan) (os_output_words plan)) as [output|];[|discriminate].
  destruct (wgn_pointer_ranges entries values (os_discarded plan) (os_discarded_sizes plan)) as [rest|];[|discriminate].
  destruct (wgn_view_bytes entries values (os_input plan) (os_rows plan*os_width plan)) as [input|];[|discriminate].
  exists input,output;split;[reflexivity|split;[reflexivity|]].
  repeat rewrite andb_true_iff in Checked;destruct Checked as [[_ Separate] _].
  cbn [forallb] in Separate;apply andb_true_iff in Separate as [Separate _];exact Separate.
Qed.

Theorem os_caller_scratch_dead : forall target plan retained values entries scratch stage binding,
  os_caller_check target plan retained values entries=true ->
  In scratch (os_discarded plan) -> In stage retained -> In binding (pipeline_arguments _ stage) ->
  gr_dead_binding values entries scratch binding=true.
Proof.
  intros target plan retained values entries scratch stage binding Checked Private Retained Used.
  apply andb_true_iff in Checked as [_ Checked].
  destruct (wgn_pointer_ranges entries values (os_output plan::os_discarded plan)
    (os_output_words plan::os_discarded_sizes plan)) as [written|];[|discriminate].
  destruct (wgn_view_bytes entries values (os_input plan) (os_rows plan*os_width plan)) as [input|];[|discriminate].
  apply andb_true_iff in Checked as [_ Lifetime].
  rewrite forallb_forall in Lifetime;specialize (Lifetime _ Private).
  rewrite forallb_forall in Lifetime;specialize (Lifetime _ Retained).
  rewrite forallb_forall in Lifetime;exact (Lifetime _ Used).
Qed.
