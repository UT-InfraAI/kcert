(** Source form for the im2col channel minimum. The two mapped loops
    own images and plane positions. Each channel iteration computes
    its own weight base, runs the existing bias-free term fold, loads
    the channel bias, and selects the first minimum from +infinity. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StaticTypes
  StructuredIR FloatingBits FloatingCompute FloatingConversions FloatingOps FloatingHardware
  NormalizedPrimitive NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvFacts.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope nat_scope.

(** Undo only the two mapped loop headers. Keep the entire column
    region, including the nested term loop, for decoding and checking
    against the immutable source. The channel loop's zero and one are
    read after the column setup of the grouped form (none in the plain). *)
Definition wcm_reference_function (f:normalized_function) :=
  let '(NormalizedRegion header body):=function_body f in
  let '(prefix,tail):=wf_take_primitives body in
  match rev prefix,tail with
  | bd::tid::gd::bid::roots,
    NormalizedDo (NormalizedForInstruction outer (NormalizedRegion oh row)) (NormalizedEnd ret) =>
    let '(setup,rest):=wf_take_primitives row in
    match rest with
    | NormalizedDo (NormalizedForInstruction inner (NormalizedRegion ih col)) (NormalizedEnd yield) =>
      match snd (wf_take_primitives col) with
      | NormalizedDo (NormalizedForInstruction channel _) _ =>
        match primitive_operands outer,primitive_operands inner,primitive_operands channel,
              wf_query_id "gpu.block_id" bid, wf_query_id "gpu.grid_dim" gd,
              wf_query_id "gpu.thread_id" tid, wf_query_id "gpu.block_dim" bd with
        | [(a,NormalizedIndex);_;(b,NormalizedIndex)],[(c,NormalizedIndex);_;(d,NormalizedIndex)],
          (zero,NormalizedIndex)::_::(one,NormalizedIndex)::_,
          Some block,Some grid,Some thread,Some size =>
          if (a=?block) && (b=?grid) && (c=?thread) && (d=?size) then
            match normalized_rewrite_loop_header outer zero one,
                  normalized_rewrite_loop_header inner zero one with
            | Some o,Some i =>
              let row':=wf_primitives_body setup (NormalizedDo
                (NormalizedForInstruction i (NormalizedRegion ih col)) (NormalizedEnd yield)) in
              Some (operand_function_body f (NormalizedRegion header (wf_primitives_body (rev roots)
                (NormalizedDo (NormalizedForInstruction o (NormalizedRegion oh row')) (NormalizedEnd ret)))))
            | _,_=>None end else None
        | _,_,_,_,_,_,_=>None end
      | _=>None end
    | _=>None end
  | _,_=>None end.

(** The two source forms share one record. The plain form (L2 #32, [wcm_groups = 1]) folds all [OC] channels of a
    plane position [p] and stores at [b*OP + p]. The grouped form (the pair route of L2 #25, [wcm_groups = n >= 2])
    loops over the [n*OP] output words [j] of an image: its column setup computes the conv position [j / n], the
    group [j mod n] and the group base [(j mod n)*(OC/n)]; its channel loop runs over the [OC/n] channels [k] of the
    group, whose conv channel [base + k] is computed first; the bias word is [k]; it stores at [b*(n*OP) + j]. *)
Record wcm_loops := {
  wcm_terms:warp_fold_syntax;
  wcm_owner_setup:list structured_instruction;
  wcm_columns:nat; wcm_column:nat;
  wcm_column_setup:list structured_instruction;
  wcm_count:nat; wcm_induction:nat;
  wcm_channel_setup:list structured_instruction;
  wcm_weight_base:structured_instruction;
  wcm_carry:nat; wcm_seed:nat; wcm_yield:nat;
  wcm_lane_tail:list structured_instruction;
  wcm_tail:list structured_instruction; wcm_index:nat;
  wcm_groups:nat
}.

Definition wcm_owners loops :=
  let t:=wcm_terms loops in let base:=tgi_base (tg_propose t) in
  {|wf_root:=wf_root t;wf_zero:=wf_zero t;wf_one:=wf_one t;wf_rows:=wf_rows t;wf_row:=tid_batch base;
    wf_row_prefix:=wcm_owner_setup loops;wf_columns:=wcm_columns loops;wf_column:=wcm_column loops;
    wf_column_prefix:=wcm_column_setup loops;
    wf_count:=wcm_count loops;wf_induction:=wcm_induction loops;wf_arguments:=[wcm_carry loops];
    wf_initial:=[wcm_seed loops];wf_results:=[wf_row t];wf_types:=[FloatingType Binary32];
    wf_body:=wcm_channel_setup loops++wcm_weight_base loops::wf_fold_instruction t::wcm_lane_tail loops;
    wf_yields:=[wcm_yield loops];wf_tail:=wcm_tail loops;wf_view:=wf_view t;wf_index:=wcm_index loops;
    wf_value:=wf_row t|}.
(** The owner's output base: the last instruction of the owner setup. *)
Definition wcm_obase loops := tc_result (last (wcm_owner_setup loops) (UnsupportedInstruction EmptyString)).

(** The first root index constant of value [z] (a proposal; the template check decides). *)
Fixpoint wcm_find_index (root:list structured_instruction) (z:Z) : nat :=
  match root with
  | []=>0
  | ScalarInstruction result operation []::rest=>
    match scalar_instruction operation,scalar_result operation with
    | Constant value,Index=>if Z.eqb value z then result else wcm_find_index rest z
    | _,_=>wcm_find_index rest z end
  | _::rest=>wcm_find_index rest z end.

(** Parse the actual instructions. The candidate is accepted only after
    reassembly against the decoded body and checks of both templates. *)
Definition wcm_parse body : option wcm_loops :=
  let '(root,top):=wf_take_straight body in
  match top with
  | RegionDo (ForInstruction z images one b [] [] [] [] row) (RegionEnd ReturnExit []) =>
    let '(setup,next):=wf_take_straight row in
    match next with
    | RegionDo (ForInstruction _ columns _ p [] [] [] [] colr) (RegionEnd YieldExit []) =>
      let '(cprefix,cnext):=wf_take_straight colr in
      match cnext with
      | RegionDo (ForInstruction _ count _ k [acc] [inf] [out] [FloatingType Binary32] channel) after =>
        let '(chprefix,chrest):=wf_take_straight channel in
        match rev chprefix,chrest,wf_parse_tail after with
        | wbase::rchan,RegionDo (ForInstruction tz n tone t args init dots tys terms) post,
          Some ([address],view,value,index) =>
          match wf_parse_fold terms,wf_parse_fold post with
          | Some (term_body,term_yield),Some (lane_tail,[y]) =>
            (* [out] is fresh inside the channel loop. Reuse its name
               only in this projection for the synthetic convolution row. *)
            let form:=match setup,cprefix,rev rchan with
              | [base;obase],[],[] =>
                Some ([ScalarInstruction b (tc_index_op DivU) [out;count];
                  ScalarInstruction k (tc_index_op RemU) [out;count]; base; wbase;
                  ScalarInstruction (tc_result obase) (tc_index_op Mul) [out;columns]],p,columns,[address],1%nat)
              | [base;ob0;_],[pos;_;_],[chan] =>
                let groups:=match tc_root_constant root (tc_operand pos 1) Index with Some g=>g | None=>0%Z end in
                let size:=match tc_root_constant root count Index with Some g=>g | None=>0%Z end in
                let oc:=wcm_find_index root (groups*size)%Z in
                Some ([ScalarInstruction b (tc_index_op DivU) [out;oc];
                  ScalarInstruction (tc_result chan) (tc_index_op RemU) [out;oc]; base; wbase;
                  ScalarInstruction (tc_result ob0) (tc_index_op Mul) [out;tc_operand ob0 1]],
                  tc_result pos,tc_operand ob0 1,
                  [ScalarInstruction (tc_result address) (tc_index_op Add) [tc_result ob0;tc_result pos]],
                  Z.to_nat groups)
              | _,_,_=>None end in
            match form with
            | Some (prefix,position,conv_columns,conv_tail,groups) =>
              let conv:={|wf_root:=root;wf_zero:=tz;wf_one:=tone;wf_rows:=images;wf_row:=out;
                wf_row_prefix:=prefix;wf_columns:=conv_columns;wf_column:=position;wf_column_prefix:=[];
                wf_count:=n;wf_induction:=t;wf_arguments:=args;wf_initial:=init;wf_results:=dots;
                wf_types:=tys;wf_body:=term_body;wf_yields:=term_yield;wf_tail:=conv_tail;
                wf_view:=view;wf_index:=index;wf_value:=nth 0 dots 0|} in
              Some {|wcm_terms:=conv;wcm_owner_setup:=setup;wcm_columns:=columns;wcm_column:=p;
                wcm_column_setup:=cprefix;wcm_count:=count;wcm_induction:=k;wcm_channel_setup:=rev rchan;
                wcm_weight_base:=wbase;wcm_carry:=acc;wcm_seed:=inf;wcm_yield:=y;wcm_lane_tail:=lane_tail;
                wcm_tail:=[address];wcm_index:=index;wcm_groups:=groups|}
            | None=>None end
          | _,_=>None end
        | _,_,_=>None end
      | _=>None end
    | _=>None end
  | _=>None end.

(** The lane of a channel. Two forms (#1093):
    - the minimum (L2 #32, #25; seven instructions): the bias word, [(dot + bias) * scale], the source's select from
      the carry ([keep = carry ole carry ? (carry ole lane ? carry : lane) : carry]);
    - the sum of exponentials ([wcml_sum], L2 #91's channel softmax with the constant shift; five instructions):
      the bias word, [e = exp_hw((dot + bias) - shift)] ([fp32-exp-hw/v1]) and [carry + e]. Its shift is read at
      [wcml_scale], [wcml_scaled] is the shifted word and [wcml_picked] the exponential. *)
Record wcm_lane_ids := {
  wcml_bias:nat; wcml_loaded:nat; wcml_biased:nat; wcml_scale:nat; wcml_scaled:nat;
  wcml_ordered:nat; wcml_le:nat; wcml_picked:nat; wcml_next:nat; wcml_sum:bool
}.
Definition wcm_propose_lane tail :=
  let at_ i:=nth i tail (UnsupportedInstruction EmptyString) in
  if Nat.eqb (List.length tail) 5 then
  {|wcml_bias:=tc_view (at_ 0);wcml_loaded:=tc_result (at_ 0);
    wcml_biased:=tc_result (at_ 1);wcml_scale:=tc_operand (at_ 2) 1;wcml_scaled:=tc_result (at_ 2);
    wcml_ordered:=0;wcml_le:=0;wcml_picked:=tc_result (at_ 3);wcml_next:=tc_result (at_ 4);wcml_sum:=true|}
  else
  {|wcml_bias:=tc_view (at_ 0);wcml_loaded:=tc_result (at_ 0);
    wcml_biased:=tc_result (at_ 1);wcml_scale:=tc_operand (at_ 2) 1;wcml_scaled:=tc_result (at_ 2);
    wcml_ordered:=tc_result (at_ 3);wcml_le:=tc_result (at_ 4);
    wcml_picked:=tc_result (at_ 5);wcml_next:=tc_result (at_ 6);wcml_sum:=false|}.
Definition wcm_min_template l k dot acc :=
  [LoadInstruction (wcml_loaded l) (wcml_bias l) [k];
   FloatingInstruction (wcml_biased l) (FloatBinary Binary32 NearestEven ComputeAdd) [dot;wcml_loaded l];
   FloatingInstruction (wcml_scaled l) (FloatBinary Binary32 NearestEven ComputeMultiply) [wcml_biased l;wcml_scale l];
   FloatingInstruction (wcml_ordered l) (FloatCompare Binary32 FloatOrderedLessEqual) [acc;acc];
   FloatingInstruction (wcml_le l) (FloatCompare Binary32 FloatOrderedLessEqual) [acc;wcml_scaled l];
   FloatingInstruction (wcml_picked l) (FloatSelect Binary32) [wcml_le l;acc;wcml_scaled l];
   FloatingInstruction (wcml_next l) (FloatSelect Binary32) [wcml_ordered l;wcml_picked l;acc]].
Definition wcm_sum_template l k dot acc :=
  [LoadInstruction (wcml_loaded l) (wcml_bias l) [k];
   FloatingInstruction (wcml_biased l) (FloatBinary Binary32 NearestEven ComputeAdd) [dot;wcml_loaded l];
   FloatingInstruction (wcml_scaled l) (FloatBinary Binary32 NearestEven ComputeSubtract) [wcml_biased l;wcml_scale l];
   FloatingInstruction (wcml_picked l) (FloatHardwareUnary HardwareFP32ExpV1) [wcml_scaled l];
   FloatingInstruction (wcml_next l) (FloatBinary Binary32 NearestEven ComputeAdd) [acc;wcml_picked l]].
Definition wcm_lane_template l k dot acc :=
  if wcml_sum l then wcm_sum_template l k dot acc else wcm_min_template l k dot acc.

(** The fold kinds: the minimum at scale 2 (#32) or 1 (#25), and the sum of exponentials at shift 1 (#91, the shift
    bound of its policy). [wcm_scale] is the scale or the shift word. *)
Inductive wcm_kind := WcmMinTwo | WcmMinOne | WcmExpSumOne.
Definition wcm_scale kind : Z := match kind with WcmMinTwo=>1073741824 | WcmMinOne | WcmExpSumOne=>1065353216 end.
Definition wcm_sum kind := match kind with WcmExpSumOne=>true | _=>false end.
(** The fold's seed: +inf for the minimum, +0 for the sum. *)
Definition wcm_seed_word kind : Z := if wcm_sum kind then 0%Z else 2139095040%Z.
Definition wcm_kind_of root (lane:wcm_lane_ids) := match ep_root_literal root (wcml_scale lane) with
  | Some word=>if wcml_sum lane then (if Z.eqb word (wcm_scale WcmExpSumOne) then Some WcmExpSumOne else None) else
    if Z.eqb word (wcm_scale WcmMinTwo) then Some WcmMinTwo else
    if Z.eqb word (wcm_scale WcmMinOne) then Some WcmMinOne else None
  | None=>None end.

Record wcm_recipe := {
  wcm_reference:normalized_function; wcm_decoded:decoded_function; wcm_syntax:wcm_loops;
  wcm_conv_ids:tg_ids; wcm_shape:tg_shape; wcm_lane:wcm_lane_ids; wcm_fold:wcm_kind;
  wcm_input_position:nat; wcm_weight_position:nat; wcm_bias_position:nat;
  wcm_output_position:nat; wcm_images_position:nat
}.

Definition wcm_output_words recipe images :=
  images*(wcm_groups (wcm_syntax recipe)*tg_out_plane (wcm_shape recipe)).

(** The plain form (#32): two owner instructions, no column or channel setup, the channel loop over [OC]. *)
Definition wcm_plain_setup loops ids :=
  let t:=wcm_terms loops in let base:=tgi_base ids in
  [ScalarInstruction (tid_base base) (tc_index_op Mul) [tid_batch base;tid_bstride base];
   ScalarInstruction (tid_obase base) (tc_index_op Mul) [tid_batch base;wf_columns t]].
Definition wcm_plainb loops ids :=
  let t:=wcm_terms loops in let base:=tgi_base ids in
  Nat.eqb (wcm_groups loops) 1 &&
  tc_instructions_equalb (map tc_erase (wcm_owner_setup loops)) (wcm_plain_setup loops ids) &&
  Nat.eqb (wcm_columns loops) (wf_columns t) && Nat.eqb (wcm_column loops) (wf_column t) &&
  tc_instructions_equalb (wcm_column_setup loops) [] && tc_instructions_equalb (wcm_channel_setup loops) [] &&
  Nat.eqb (wcm_count loops) (tid_oc base) && Nat.eqb (wcm_induction loops) (tid_channel base).
Definition wcm_plain_form loops ids : Prop :=
  let t:=wcm_terms loops in let base:=tgi_base ids in
  wcm_groups loops=1 /\ map tc_erase (wcm_owner_setup loops)=wcm_plain_setup loops ids /\
  wcm_columns loops=wf_columns t /\ wcm_column loops=wf_column t /\
  wcm_column_setup loops=[] /\ wcm_channel_setup loops=[] /\
  wcm_count loops=tid_oc base /\ wcm_induction loops=tid_channel base.
Lemma wcm_plainb_sound loops ids : wcm_plainb loops ids=true -> wcm_plain_form loops ids.
Proof.
  unfold wcm_plainb,wcm_plain_form;intros H;repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[[G S] Cs] C] CS] CH] K] I].
  apply Nat.eqb_eq in G,Cs,C,K,I;apply tc_instructions_equalb_spec in S,CS,CH.
  repeat split;assumption.
Qed.

(** The grouped form ([n >= 2] groups of [OC/n] channels). [gid] is the root constant [n]. *)
Definition wcm_grouped_setup loops ids gid :=
  let t:=wcm_terms loops in let base:=tgi_base ids in
  [ScalarInstruction (tid_base base) (tc_index_op Mul) [tid_batch base;tid_bstride base];
   ScalarInstruction (tid_obase base) (tc_index_op Mul) [tid_batch base;wf_columns t];
   ScalarInstruction (wcm_obase loops) (tc_index_op Mul) [tid_obase base;gid]].
Definition wcm_grouped_columns loops gid par gb :=
  [ScalarInstruction (wf_column (wcm_terms loops)) (tc_index_op DivU) [wcm_column loops;gid];
   ScalarInstruction par (tc_index_op RemU) [wcm_column loops;gid];
   ScalarInstruction gb (tc_index_op Mul) [par;wcm_count loops]].
Definition wcm_grouped_channel loops ids gb :=
  [ScalarInstruction (tid_channel (tgi_base ids)) (tc_index_op Add) [gb;wcm_induction loops]].
Definition wcm_groupedb loops ids s :=
  let t:=wcm_terms loops in let root:=wf_root t in
  let n:=wcm_groups loops in let oc:=tg_out_channels s in
  match wcm_column_setup loops with
  | [pos;par;gb]=>let gid:=tc_operand pos 1 in
    (2 <=? n) && Nat.eqb (n*(oc/n)) oc &&
    tc_constant_is root gid Index (tc_fast_z n) &&
    tc_constant_is root (wcm_count loops) Index (tc_fast_z (oc/n)) &&
    tc_constant_is root (wcm_columns loops) Index (tc_fast_z (n*tg_out_plane s)) &&
    tc_instructions_equalb (map tc_erase (wcm_owner_setup loops)) (wcm_grouped_setup loops ids gid) &&
    tc_instructions_equalb (map tc_erase [pos;par;gb]) (wcm_grouped_columns loops gid (tc_result par) (tc_result gb)) &&
    tc_instructions_equalb (map tc_erase (wcm_channel_setup loops)) (wcm_grouped_channel loops ids (tc_result gb))
  | _=>false end.
Definition wcm_grouped_form loops ids s : Prop :=
  let t:=wcm_terms loops in let root:=wf_root t in
  let n:=wcm_groups loops in let oc:=tg_out_channels s in
  exists pos par gb,wcm_column_setup loops=[pos;par;gb] /\ let gid:=tc_operand pos 1 in
    2<=n /\ n*(oc/n)=oc /\
    tc_constant_is root gid Index (Z.of_nat n)=true /\
    tc_constant_is root (wcm_count loops) Index (Z.of_nat (oc/n))=true /\
    tc_constant_is root (wcm_columns loops) Index (Z.of_nat (n*tg_out_plane s))=true /\
    map tc_erase (wcm_owner_setup loops)=wcm_grouped_setup loops ids gid /\
    map tc_erase [pos;par;gb]=wcm_grouped_columns loops gid (tc_result par) (tc_result gb) /\
    map tc_erase (wcm_channel_setup loops)=wcm_grouped_channel loops ids (tc_result gb).
Lemma wcm_groupedb_sound loops ids s : wcm_groupedb loops ids s=true -> wcm_grouped_form loops ids s.
Proof.
  unfold wcm_groupedb,wcm_grouped_form.
  destruct (wcm_column_setup loops) as [|pos [|par [|gb [|]]]];try discriminate.
  intros H;repeat rewrite andb_true_iff in H. rewrite !tc_fast_z_spec in H.
  destruct H as [[[[[[[N D] G] K] C] S] CS] CH].
  apply Nat.leb_le in N;apply Nat.eqb_eq in D;apply tc_instructions_equalb_spec in S,CS,CH.
  exists pos,par,gb. repeat split;assumption.
Qed.

(** The sum of exponentials is accepted in the plain form only (one group of every channel). *)
Definition wcm_source_checkb body loops ids s lane :=
  let o:=wcm_owners loops in let t:=wcm_terms loops in let base:=tgi_base ids in
  structured_region_equalb body (wf_kernel o) &&
  tg_source_checkb t ids s && negb (tg_bias s || tg_weight_flipped s) &&
  (wcm_plainb loops ids || negb (wcml_sum lane) && wcm_groupedb loops ids s) &&
  tc_instructions_equalb [tc_erase (wcm_weight_base loops)]
    [ScalarInstruction (tid_wbase base) (tc_index_op Mul) [tid_channel base;tid_terms base]] &&
  tc_instructions_equalb (wcm_lane_tail loops)
    (wcm_lane_template lane (wcm_induction loops) (wf_value t) (wcm_carry loops)) &&
  Nat.eqb (wcm_yield loops) (wcml_next lane) &&
  tc_instructions_equalb (map tc_erase (wcm_tail loops))
    [ScalarInstruction (wcm_index loops) (tc_index_op Add) [wcm_obase loops;wcm_column loops]] &&
  match ep_root_literal (wf_root o) (wcm_seed loops) with
  | Some w=>Z.eqb w (if wcml_sum lane then 0 else 2139095040) | None=>false end.

Definition wcm_parameters_checkb params o ids lane output images :=
  tg_views_checkb params o ids output && subgroup_caller_fp32_viewb params (wcml_bias lane) &&
  subgroup_parameter_read_views_checkb params output [wcml_bias lane] &&
  match nth_error params images with Some (_,ScalarType Index)=>true | _=>false end.

Definition wcm_check_recipe f : option wcm_recipe :=
  match wcm_reference_function f with
  | Some ref=>match decode_normalized_function Index64 ref with
    | Some d=>let body:=decoded_body (decoded_function_region d) in
      match wcm_parse body with
      | Some loops=>let t:=wcm_terms loops in let o:=wcm_owners loops in let ids:=tg_propose t in
        let base:=tgi_base ids in let lane:=wcm_propose_lane (wcm_lane_tail loops) in
        let params:=decoded_function_parameters d in
        match tg_source_shape t ids,wcm_kind_of (wf_root o) lane,
          wf_parameter_position params (tid_input base),wf_parameter_position params (tid_weight base),
          wf_parameter_position params (wcml_bias lane),wf_parameter_position params (wf_view o),
          wf_parameter_position params (wf_rows o) with
        | Some s,Some kind,Some x,Some w,Some b,Some out,Some images=>
          if wcm_source_checkb body loops ids s lane && wcm_parameters_checkb params o ids lane out images then
            Some {|wcm_reference:=ref;wcm_decoded:=d;wcm_syntax:=loops;wcm_conv_ids:=ids;
              wcm_shape:=s;wcm_lane:=lane;wcm_fold:=kind;wcm_input_position:=x;wcm_weight_position:=w;
              wcm_bias_position:=b;wcm_output_position:=out;wcm_images_position:=images|}
          else None
        | _,_,_,_,_,_,_=>None end
      | None=>None end
    | None=>None end
  | None=>None end.

Theorem wcm_check_recipe_sound : forall f r, wcm_check_recipe f=Some r ->
  let loops:=wcm_syntax r in let o:=wcm_owners loops in let t:=wcm_terms loops in
  let d:=wcm_decoded r in let body:=decoded_body (decoded_function_region d) in
  let params:=decoded_function_parameters d in let ids:=wcm_conv_ids r in let lane:=wcm_lane r in
  wcm_reference_function f=Some (wcm_reference r) /\
  decode_normalized_function Index64 (wcm_reference r)=Some d /\ wcm_parse body=Some loops /\
  ids=tg_propose t /\ body=wf_kernel o /\ tg_source_facts t ids (wcm_shape r) /\
  wcm_source_checkb body loops ids (wcm_shape r) lane=true /\
  wcm_kind_of (wf_root o) lane=Some (wcm_fold r) /\
  wf_parameter_position params (tid_input (tgi_base ids))=Some (wcm_input_position r) /\
  wf_parameter_position params (tid_weight (tgi_base ids))=Some (wcm_weight_position r) /\
  wf_parameter_position params (wcml_bias lane)=Some (wcm_bias_position r) /\
  wf_parameter_position params (wf_view o)=Some (wcm_output_position r) /\
  wf_parameter_position params (wf_rows o)=Some (wcm_images_position r) /\
  wcm_parameters_checkb params o ids lane (wcm_output_position r) (wcm_images_position r)=true.
Proof.
  intros f r Checked. unfold wcm_check_recipe in Checked.
  destruct (wcm_reference_function f) as [ref|] eqn:Ref; [|discriminate].
  destruct (decode_normalized_function Index64 ref) as [d|] eqn:Dec; [|discriminate].
  destruct (wcm_parse _) as [loops|] eqn:Parsed; [|discriminate].
  destruct (tg_source_shape _ _) as [s|] eqn:Shape; [|discriminate].
  destruct (wcm_kind_of _ _) as [kind|] eqn:Kind; [|discriminate].
  repeat match type of Checked with context [wf_parameter_position ?p ?v] =>
    destruct (wf_parameter_position p v) eqn:?; [|discriminate] end.
  destruct (wcm_source_checkb _ _ _ _ _ && _) eqn:Checks; [|discriminate].
  injection Checked as <-. apply andb_true_iff in Checks as [Source Params].
  pose proof Source as Structure. unfold wcm_source_checkb in Structure.
  repeat rewrite andb_true_iff in Structure.
  destruct Structure as [[[[[[[[Body Conv] _] _] _] _] _] _] _].
  apply structured_region_equalb_spec in Body. apply tg_source_checkb_sound in Conv.
  cbn zeta. repeat first [assumption | reflexivity | split].
Qed.

Lemma wcm_source_fields body loops s lane kind :
  let t:=wcm_terms loops in let base:=tgi_base (tg_propose t) in
  wcm_source_checkb body loops (tg_propose t) s lane=true ->
  wcm_kind_of (wf_root t) lane=Some kind ->
  tg_bias s=false /\ tg_weight_flipped s=false /\
  (wcm_plain_form loops (tg_propose t) \/ wcm_grouped_form loops (tg_propose t) s) /\
  tc_erase (wcm_weight_base loops)=ScalarInstruction (tid_wbase base) (tc_index_op Mul)
    [tid_channel base;tid_terms base] /\
  wcm_lane_tail loops=wcm_lane_template lane (wcm_induction loops) (wf_value t) (wcm_carry loops) /\
  wcm_yield loops=wcml_next lane /\
  map tc_erase (wcm_tail loops)=
    [ScalarInstruction (wcm_index loops) (tc_index_op Add) [wcm_obase loops;wcm_column loops]] /\
  ep_root_literal (wf_root t) (wcm_seed loops)=Some (wcm_seed_word kind) /\
  ep_root_literal (wf_root t) (wcml_scale lane)=Some (wcm_scale kind) /\
  wcml_sum lane=wcm_sum kind /\ (wcm_sum kind=true -> wcm_plain_form loops (tg_propose t)).
Proof.
  intros t base Check Kind. unfold wcm_source_checkb in Check.
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[[[[[_ _] NoBias] Form] Weight] Tail] Next] OTail] Inf].
  apply negb_true_iff,orb_false_iff in NoBias as [NB NF].
  apply tc_instructions_equalb_spec in Weight,Tail,OTail. injection Weight as Weight.
  apply Nat.eqb_eq in Next.
  assert (Forms:wcm_plain_form loops (tg_propose t) \/ wcm_grouped_form loops (tg_propose t) s).
  { apply orb_true_iff in Form as [F|F];[left;apply wcm_plainb_sound;exact F|].
    apply andb_true_iff in F as [_ F]. right;apply wcm_groupedb_sound;exact F. }
  assert (Plain:wcml_sum lane=true -> wcm_plain_form loops (tg_propose t)).
  { intros Sum. apply orb_true_iff in Form as [F|F];[apply wcm_plainb_sound;exact F|].
    rewrite Sum in F. discriminate. }
  change (match ep_root_literal (wf_root t) (wcm_seed loops) with
    Some w=>Z.eqb w (if wcml_sum lane then 0 else 2139095040) | None=>false end=true) in Inf.
  destruct (ep_root_literal (wf_root t) (wcm_seed loops)) as [seed|] eqn:Seed; [|discriminate].
  apply Z.eqb_eq in Inf; subst seed.
  unfold wcm_kind_of in Kind. destruct (ep_root_literal (wf_root t) (wcml_scale lane)) as [scale|] eqn:Scale; [|discriminate].
  destruct (wcml_sum lane) eqn:Sum.
  - destruct (Z.eqb_spec scale (wcm_scale WcmExpSumOne)) as [->|]; [injection Kind as <-|discriminate].
    do 9 (split;[first [assumption|reflexivity]|]). split;[reflexivity|]. intros _;apply Plain;reflexivity.
  - destruct (Z.eqb_spec scale (wcm_scale WcmMinTwo)) as [->|N]; [injection Kind as <-|].
    + do 9 (split;[first [assumption|reflexivity]|]). split;[reflexivity|]. intros H;discriminate H.
    + destruct (Z.eqb_spec scale (wcm_scale WcmMinOne)) as [->|]; [injection Kind as <-|discriminate].
      do 9 (split;[first [assumption|reflexivity]|]). split;[reflexivity|]. intros H;discriminate H.
Qed.
