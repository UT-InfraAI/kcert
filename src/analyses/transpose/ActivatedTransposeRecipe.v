(** Immutable NCHW output iteration with a packed NHWC load and a scalar
    channel epilogue. The tile can evaluate the scalar graph at the load
    owner; the graph depends on the input word and channel only. *)
From Stdlib Require Import Bool.Bool Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeTypes RuntimeBinding StaticTypes FloatingValue FloatingOps.
From Kcert.Analyses Require Import epilogue.ScalarEpilogue epilogue.ScalarEpilogueWord integer.SubgroupCallerViews integer.SubgroupInputPositions integer.SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.transpose Require Import PhaseTransposeTile SquarePhaseTile.
Import ListNotations.
Open Scope nat_scope.

Definition ta_channels := 64.
Inductive ta_layout := TaPacked | TaFourPhases | TaSquarePhases (geometry : square_phase_layout).

Definition ta_layout_channels layout :=
  match layout with TaSquarePhases geometry=>sqp_channels geometry | _=>ta_channels end.

Definition ta_input_planes layout plane :=
  match layout with
  | TaPacked=>[plane]
  | TaFourPhases=>[ptt_plane false false;ptt_plane false true;ptt_plane true false;ptt_plane true true]
  | TaSquarePhases geometry=>repeat (sqp_plane geometry) 4
  end.

Record ta_read := {
  ta_read_layout:ta_layout;ta_read_pattern:list structured_instruction;
  ta_input_views:list nat;ta_loaded:nat;ta_read_constants:list (nat*nat)
}.
Record ta_projection := {
  ta_plane:nat;ta_channel:nat;ta_channels_id:nat;ta_output_row:nat;ta_row:list structured_instruction;
  ta_read_spec:ta_read;ta_value:nat;ta_epilogue:list structured_instruction
}.

Definition ta_index dst op a b := ScalarInstruction (tc_result dst) (tc_index_op op) [a;b].
Definition ta_packed_read syntax plane channel channels src_batch : option ta_read :=
  match wf_body syntax with
  | [pixel;base;index;load]=>
    Some {|ta_read_layout:=TaPacked;ta_input_views:=[tc_view load];ta_loaded:=tc_result load;
       ta_read_pattern:=[ta_index pixel Mul (wf_column syntax) channels;
         ta_index base Add (tc_result src_batch) (tc_result pixel);
         ta_index index Add (tc_result base) channel;
         LoadInstruction (tc_result load) (tc_view load) [tc_result index]];
       ta_read_constants:=[(tc_operand src_batch 1,plane*ta_channels)]|}
  | _=>None end.

Definition ta_phase_read batch channel channels hq wq odd_h odd_w instructions :=
  match instructions with
  | [base;hoff;local;pixel;shift;scaled;address;load]=>
    let stride:=tc_operand base 1 in let width:=tc_operand hoff 1 in let offset:=tc_operand shift 1 in
    Some ([ta_index base Mul batch stride;ta_index hoff Mul hq width;
      ta_index local Add (tc_result hoff) wq;ta_index pixel Add (tc_result base) (tc_result local);
      ta_index shift Add (tc_result pixel) offset;ta_index scaled Mul (tc_result shift) channels;
      ta_index address Add (tc_result scaled) channel;
      LoadInstruction (tc_result load) (tc_view load) [tc_result address]],
      [(stride,ptt_plane odd_h odd_w);(width,ptt_width odd_w);(offset,ptt_offset odd_h odd_w)],
      tc_view load,tc_result load)
  | _=>None end.

Definition ta_square_phase_read geometry batch channel channels hq wq (odd_h odd_w:bool) instructions :=
  match instructions with
  | [base;hoff;local;crop;wrap;pixel;scaled;address;load]=>
    let stride:=tc_operand base 1 in let width:=tc_operand hoff 1 in let offset:=tc_operand crop 1 in
    let ph:=if odd_h then 1 else 0 in let pw:=if odd_w then 1 else 0 in
    Some ([ta_index base Mul batch stride;ta_index hoff Mul hq width;
      ta_index local Add (tc_result hoff) wq;ta_index crop Add (tc_result local) offset;
      ta_index wrap RemU (tc_result crop) stride;ta_index pixel Add (tc_result base) (tc_result wrap);
      ta_index scaled Mul (tc_result pixel) channels;ta_index address Add (tc_result scaled) channel;
      LoadInstruction (tc_result load) (tc_view load) [tc_result address]],
      [(stride,sqp_plane geometry);(width,sqp_phase_side geometry);
       (offset,sqp_crop geometry ph*sqp_phase_side geometry+sqp_crop geometry pw)],
      tc_view load,tc_result load)
  | _=>None end.

Definition ta_phases_layout plane :=
  if Nat.eqb plane 65536 then Some TaFourPhases
  else if Nat.eqb plane (sqp_output_plane OddCrop) then Some (TaSquarePhases OddCrop)
  else if Nat.eqb plane (sqp_output_plane EvenUncropped) then Some (TaSquarePhases EvenUncropped)
  else None.

Definition ta_phase_cmp id x y := ScalarInstruction (tc_result id) (tc_op (Compare Eq) [Index;Index] (Integer W1)) [x;y].
Definition ta_phase_select id cond x y := FloatingInstruction (tc_result id) (FloatSelect Binary32) [tc_result cond;x;y].
Definition ta_phases_read syntax plane layout batch channel channels : option ta_read :=
  let body:=wf_body syntax in
  let '(side, size):=match layout with
    | TaSquarePhases geometry=>(sqp_output_side geometry,9) | _=>(256,8) end in
  match firstn 6 body,skipn (6+4*size) body with
  | [h;w;hr;wr;hq;wq],[even_h;even_w;even;odd;selected]=>
    let parities:=fun n h w=>
      let section:=firstn size (skipn (6+size*n) body) in
      match layout with
      | TaPacked=>None
      | TaFourPhases=>ta_phase_read batch channel channels (tc_result hq) (tc_result wq) h w section
      | TaSquarePhases geometry=>ta_square_phase_read geometry batch channel channels (tc_result hq)
          (tc_result wq) h w section
      end in
    match parities 0 false false,parities 1 false true,parities 2 true false,parities 3 true true with
    | Some (b0,c0,v0,x0),Some (b1,c1,v1,x1),Some (b2,c2,v2,x2),Some (b3,c3,v3,x3)=>
      let width:=tc_operand h 1 in let two:=tc_operand hr 1 in let pixel:=wf_column syntax in
      Some {|ta_read_layout:=layout;ta_loaded:=tc_result selected;ta_input_views:=[v0;v1;v2;v3];
        ta_read_constants:=(wf_columns syntax,plane)::(width,side)::(two,2)::c0++c1++c2++c3;
        ta_read_pattern:=[ta_index h DivU pixel width;ta_index w RemU pixel width;
          ta_index hr RemU (tc_result h) two;ta_index wr RemU (tc_result w) two;
          ta_index hq DivU (tc_result h) two;ta_index wq DivU (tc_result w) two]++b0++b1++b2++b3++
          [ta_phase_cmp even_h (tc_result hr) (wf_zero syntax);ta_phase_cmp even_w (tc_result wr) (wf_zero syntax);
           ta_phase_select even even_w x0 x1;ta_phase_select odd even_w x2 x3;
           ta_phase_select selected even_h (tc_result even) (tc_result odd)]|}
    | _,_,_,_=>None end
  | _,_=>None end.

Definition ta_propose syntax : option ta_projection :=
  match tc_root_constant (wf_root syntax) (wf_columns syntax) Index,
    wf_row_prefix syntax,wf_results syntax,rev(wf_tail syntax) with
  | Some signed_plane,batch::channel::suffix,[value],_::epilogue=>
    if (0<?signed_plane)%Z then
      let plane:=Z.to_nat signed_plane in let channels:=tc_operand batch 1 in
      let row:=wf_row syntax in let b:=tc_result batch in let c:=tc_result channel in
      let propose dst middle read:=
        option_map (fun r=>{|ta_plane:=plane;ta_channel:=c;ta_channels_id:=channels;ta_output_row:=tc_result dst;
          ta_row:=[ta_index batch DivU row channels;ta_index channel RemU row channels]++middle++
            [ta_index dst Mul row (wf_columns syntax)];
          ta_read_spec:=r;ta_value:=value;ta_epilogue:=rev epilogue|}) read in
      match suffix with
      | [src_batch;dst]=>if (Z.modulo signed_plane 4=?0)%Z then
          propose dst [ta_index src_batch Mul b (tc_operand src_batch 1)]
            (ta_packed_read syntax plane c channels src_batch) else None
      | [dst]=>match ta_phases_layout plane with
        | Some layout=>propose dst [] (ta_phases_read syntax plane layout b c channels)
        | None=>None end
      | _=>None end
    else None
  | _,_,_,_=>None end.
Definition ta_scope p := {|eps_floats:=[ta_value p];eps_conditions:=[];eps_indices:=[]|}.
Definition ta_epilogue_instructionb p instruction :=
  match instruction with
  | FloatingInstruction _ _ _=>true
  | LoadInstruction _ _ [channel]=>Nat.eqb channel (ta_channel p)
  | _=>false end.
Definition ta_epilogue_checkb syntax p :=
  forallb (ta_epilogue_instructionb p) (ta_epilogue p) &&
  match ep_tail_scope (wf_root syntax) (ta_output_row p) (wf_column syntax)
    [ta_channel p] (ta_scope p) (ta_epilogue p),ep_tail_value (ta_epilogue p) with
  | Some _,Some result=>Nat.eqb (wf_value syntax) result
  | _,_=>false end.

Definition ta_source_checkb syntax p :=
  let root:=wf_root syntax in
  let read:=ta_read_spec p in
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (ta_row p) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (ta_read_pattern read) &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax))
    (ta_epilogue p++[ep_output_index (ta_output_row p) (wf_column syntax) (wf_index syntax)]) &&
  ta_epilogue_checkb syntax p &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [ta_loaded read] && tc_nat_listb (wf_results syntax) [ta_value p] &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  Nat.eqb (wf_count syntax) (wf_one syntax) &&
  tc_constant_is root (ta_channels_id p) Index (tc_fast_z (ta_layout_channels (ta_read_layout read))) &&
  forallb (fun '(id,value)=>tc_constant_is root id Index (tc_fast_z value)) (ta_read_constants read) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (ta_plane p)) &&
  tc_root_constantsb root.

Theorem ta_source_layout_sound syntax p : ta_source_checkb syntax p=true ->
  map tc_erase (wf_row_prefix syntax)=ta_row p /\
  wf_column_prefix syntax=[] /\ map tc_erase (wf_body syntax)=ta_read_pattern (ta_read_spec p) /\
  map tc_erase (wf_tail syntax)=
    ta_epilogue p++[ep_output_index (ta_output_row p) (wf_column syntax) (wf_index syntax)] /\
  ta_epilogue_checkb syntax p=true.
Proof.
  unfold ta_source_checkb. intro Valid. repeat rewrite Bool.andb_true_iff in Valid.
  decompose [and] Valid. repeat split; try assumption;
    apply tc_instructions_equalb_spec; assumption.
Qed.

Theorem ta_epilogue_channel_only syntax p : ta_epilogue_checkb syntax p=true ->
  forall instruction,In instruction (ta_epilogue p) ->
  (exists id op operands,instruction=FloatingInstruction id op operands) \/
  (exists id view,instruction=LoadInstruction id view [ta_channel p]).
Proof.
  unfold ta_epilogue_checkb. intro Valid.
  apply Bool.andb_true_iff in Valid as [Only _].
  intros instruction In_. eapply forallb_forall in Only;[|exact In_].
  destruct instruction as [id op operands|id view indices| | | | | | | | |id op operands|];
    cbn [ta_epilogue_instructionb] in Only;try discriminate.
  - destruct indices as [|index [|other rest]];try discriminate.
    apply Nat.eqb_eq in Only. subst index. right. repeat eexists.
  - left. repeat eexists.
Qed.

Definition ta_viewsb parameters syntax p output :=
  let inputs:=ta_input_views (ta_read_spec p) in let reads:=inputs++ep_tail_views (ta_epilogue p) in
  Nat.eqb (List.length inputs) (List.length (nodup Nat.eq_dec inputs)) &&
  subgroup_caller_fp32_viewb parameters (wf_view syntax) &&
  forallb (subgroup_caller_fp32_viewb parameters) reads &&
  subgroup_parameter_read_views_checkb parameters output reads.

Record ta_recipe := {
  tar_syntax:warp_fold_syntax;tar_projection:ta_projection;tar_positions:list (nat*runtime_type);
  tar_inputs:list (nat*nat);tar_output:nat;tar_rows:nat
}.
Fixpoint ta_input_positions parameters views :=
  match views with
  | []=>Some []
  | id::rest=>match wf_parameter_position parameters id,ta_input_positions parameters rest with
    | Some position,Some other=>Some ((position,id)::other) | _,_=>None end
  end.
Definition ta_parse parameters body : option ta_recipe :=
  match wf_describe body with
  | Some syntax=>match ta_propose syntax with
    | Some p=>if ta_source_checkb syntax p then
      match ta_input_positions parameters (ta_input_views (ta_read_spec p)),wf_parameter_position parameters (wf_view syntax),
        wf_parameter_position parameters (wf_rows syntax) with
      | Some i,Some o,Some r=>
        if ta_viewsb parameters syntax p o then
          Some {|tar_syntax:=syntax;tar_projection:=p;tar_positions:=parameters;
                 tar_inputs:=i;tar_output:=o;tar_rows:=r|}
        else None
      | _,_,_=>None end
      else None
    | None=>None end
  | None=>None end.

Theorem ta_parse_sound parameters body recipe : ta_parse parameters body=Some recipe ->
  wf_describe body=Some (tar_syntax recipe) /\
  ta_propose (tar_syntax recipe)=Some (tar_projection recipe) /\
  ta_source_checkb (tar_syntax recipe) (tar_projection recipe)=true /\
  ta_viewsb parameters (tar_syntax recipe) (tar_projection recipe) (tar_output recipe)=true.
Proof.
  unfold ta_parse. destruct (wf_describe _) as [syntax|] eqn:Syntax;[|discriminate].
  destruct (ta_propose _) as [p|] eqn:P;[|discriminate].
  destruct (ta_source_checkb _ _) eqn:Source;[|discriminate].
  destruct (ta_input_positions _ _) as [i|];[|discriminate].
  destruct (wf_parameter_position _ _) as [o|];[|discriminate].
  destruct (wf_parameter_position _ _) as [r|];[|discriminate].
  destruct (ta_viewsb _ _ _ _) eqn:Views;[|discriminate].
  intro Valid. inversion Valid. cbn. auto.
Qed.

(** The meaning of the channel expression does not depend on the physical
    output index. This permits computation at the NHWC load owner and
    publication of the same value at the NCHW store owner. *)
Lemma ta_run_output_independent hw load old new ops :
  (forall instruction,In instruction ops ->
    (exists id op args,instruction=FloatingInstruction id op args) \/
    (exists id view index,instruction=LoadInstruction id view [index])) ->
  forall env,ep_run hw load old env ops=ep_run hw load new env ops.
Proof.
  induction ops as [|current rest IH];intros Operations env;[reflexivity|].
  destruct (Operations current (or_introl eq_refl)) as [[id [op [args ->]]]|[id [view [index ->]]]].
  - cbn [ep_run ep_step]. destruct (lookup_bindings env args);try reflexivity.
    destruct (ep_eval _ _ _);try reflexivity.
    apply IH. intros instruction Member. apply Operations. now right.
  - cbn [ep_run ep_step].
    destruct (env index) as [[[t n|t]|mv|fv|fmt mv]|];try reflexivity.
    destruct t;try reflexivity. destruct (load view (Z.to_nat n));[|reflexivity].
    apply IH. intros instruction Member. apply Operations. now right.
Qed.

Theorem ta_channel_value_independent syntax p hw load old new channel word :
  ta_epilogue_checkb syntax p=true ->
  ep_word hw (wf_root syntax) (ta_epilogue p) (ta_value p) [(ta_channel p,channel)] old load word =
  ep_word hw (wf_root syntax) (ta_epilogue p) (ta_value p) [(ta_channel p,channel)] new load word.
Proof.
  intro Checked. unfold ep_word.
  erewrite ta_run_output_independent;[reflexivity|].
  intros instruction Member.
  destruct (ta_epilogue_channel_only syntax p Checked instruction Member) as [Floating|[id [view Load]]].
  - now left.
  - right. now exists id,view,(ta_channel p).
Qed.
