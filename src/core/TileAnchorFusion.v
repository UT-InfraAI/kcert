(** Checked tile-epilogue links for the seven-argument GEMM ABI and the
    three-argument flat ReLU ABI. Each source is decoded independently. The
    existing ordered and single-TF32 recipes check the full fold and operands. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate
 GemmEpilogueEvent GemmEpilogueWord GemmLoggedTail.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Framework Require Import SourceApi SourcePipeline SourcePipelineFusion.
Import ListNotations.
Open Scope nat_scope.

Definition tile_shape_equal (a b:gt_shape) : {a=b}+{a<>b}.
Proof. decide equality;try apply Nat.eq_dec;decide equality;try apply Nat.eq_dec;decide equality. Defined.

Definition tile_gemm_shape rows form arith dims :=
 {|gt_rows_cap:=rows;gt_columns:=gmd_columns dims;gt_pitch:=gmd_pitch dims;gt_arith:=arith;
   gt_operands:=gm_layout form dims;gt_mask:=GtMaskNone|}.

Definition tile_source_recipe (tf32:bool) := if tf32 then te_source_recipe else ge_source_recipe.

Definition tile_parameter_at params id position :=
 match wf_parameter_position params id with Some n=>Nat.eqb n position | None=>false end.

Definition tile_gemm_desc tf32 (relu:bool) rows parameters body :=
 match tile_source_recipe tf32 parameters body,ge_decoded_bias_roles body with
 | Some (syntax,ids,arith,dims,positions,epilogue,views),Some (flag,has_relu,p,_,_) =>
   match views with
   | [(v,3)]=>if Bool.eqb relu has_relu && Bool.eqb flag tf32 &&
     tc_nat_listb [gpos_a positions;gpos_b positions;gpos_c positions;gpos_rows positions;gpos_count positions]
       [0;1;2;4;6] &&
     tc_nat_listb [geb_view p;geb_row p;geb_col p;geb_dot p]
       [v;wf_row syntax;wf_column syntax;ge_dot syntax] && tile_parameter_at parameters (geb_view p) 3 then
     Some (tile_gemm_shape rows (gm_form_of syntax) arith dims,p,syntax,epilogue)
     else None
   | _=>None end
 | _,_=>None end.

Definition tile_relu_desc parameters body :=
 match ge_decoded_consumer body with
 | Some (loop,p)=>match wf_parameter_position parameters (gec_input p),
     wf_parameter_position parameters (sl_view loop),wf_parameter_position parameters (sl_upper loop) with
   | Some 0,Some 1,Some 2=>Some (loop,p)
   | _,_,_=>None end
 | None=>None end.

(** F binds the original A and B operands, bias and scalar dimensions. Only
    the output binding changes. The consumed intermediate and final output
    must be distinct; the caller fixes B's iteration count to rows * columns. *)
Definition tile_argument_roles bindingsA bindingsB bindingsF :=
 match bindingsA,bindingsB,bindingsF with
 | [PipelineArgument a;PipelineArgument b;PipelineArgument t;PipelineArgument bias;
      PipelineIndex rows;PipelineIndex cols;PipelineIndex k],
   [PipelineArgument t';PipelineArgument u;PipelineIndex count],
   [PipelineArgument a';PipelineArgument b';PipelineArgument u';PipelineArgument bias';
      PipelineIndex rows';PipelineIndex cols';PipelineIndex k'] =>
   if tc_nat_listb [a;b;bias;t;u] [a';b';bias';t';u'] &&
      negb (tc_wf_inb t [a;b;bias;u]) && negb (tc_wf_inb u [a;b;bias]) &&
      (0 <=? rows)%Z && (0 <? cols)%Z && (0 <=? k)%Z &&
      (rows =? rows')%Z && (cols =? cols')%Z && (k =? k')%Z && (count =? rows*cols)%Z
   then Some (Z.to_nat rows,Z.to_nat cols,t) else None
 | _,_,_=>None end.

Definition tile_anchor_check tf32 paramsA bodyA bindingsA paramsB bodyB bindingsB paramsF bodyF bindingsF :=
 match tile_argument_roles bindingsA bindingsB bindingsF with
 | Some (rows,cols,t)=>match tile_gemm_desc tf32 false rows paramsA bodyA,tile_relu_desc paramsB bodyB,
     tile_gemm_desc tf32 true rows paramsF bodyF with
   | Some (sa,_,_,_),Some _,Some (sf,_,_,_)=>if tile_shape_equal sa sf then
      if Nat.eqb (gt_columns sa) cols then Some t else None else None
   | _,_,_=>None end
 | None=>None end.

Definition tile_gemm_separations schema :=
 let pairs:=contract_separations schema in separatedb pairs 0 2 && separatedb pairs 1 2 && separatedb pairs 2 3.
Definition tile_caller_separations target (a b f:source_session target) :=
 tile_gemm_separations (session_schema _ a) && separatedb (contract_separations (session_schema _ b)) 0 1 &&
 tile_gemm_separations (session_schema _ f).

Definition source_api_tile_anchor_check tf32 target (a b f:source_session target) bindingsA bindingsB bindingsF :=
 let oa:=source_api_native_origin target a in let ob:=source_api_native_origin target b in
 let ofused:=source_api_native_origin target f in
 if tile_caller_separations target a b f then
 tile_anchor_check tf32 (subgroup_origin_parameters oa) (subgroup_origin_body oa) bindingsA
   (subgroup_origin_parameters ob) (subgroup_origin_body ob) bindingsB
   (subgroup_origin_parameters ofused) (subgroup_origin_body ofused) bindingsF else None.

From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueRecipe.
Lemma tile_recipe_projects : forall tf32 params body syntax ids arith d pos ep views,
 tile_source_recipe tf32 params body=Some (syntax,ids,arith,d,pos,ep,views) ->
 wf_describe body=Some syntax /\ ge_epilogue syntax (gm_propose syntax)=Some ep.
Proof.
 intros [] params body syntax ids arith d pos ep views R;cbn [tile_source_recipe] in R.
 - destruct (te_source_recipe_sound _ _ _ _ _ _ _ _ _ R) as [W [-> [_ [_ [E _]]]]];auto.
 - destruct (ge_source_recipe_sound _ _ _ _ _ _ _ _ _ R) as [W [-> [_ [_ [E _]]]]];auto.
Qed.

Lemma tile_gemm_desc_projects : forall tf32 relu rows params body shape p syntax ep,
 tile_gemm_desc tf32 relu rows params body=Some (shape,p,syntax,ep) ->
 ge_decoded_bias_roles body=Some (tf32,relu,p,syntax,ep).
Proof.
 intros tf32 relu rows params body shape p syntax ep;unfold tile_gemm_desc.
 destruct (tile_source_recipe tf32 params body) as [[[[[[[s ids] arith] d] pos] tail] views]|] eqn:R;[|discriminate].
 destruct (ge_decoded_bias_roles body) as [[[[[flag b] roles] parsed] t]|] eqn:D;[|discriminate].
 destruct views as [|[v k] vs];[discriminate|]. destruct k as [|[|[|[|k]]]];try discriminate. destruct vs;[|discriminate].
 match goal with |- context[if ?b then _ else _]=>destruct b eqn:Check;[|discriminate] end.
 intros E;injection E as <- <- <- <-.
 repeat rewrite andb_true_iff in Check;destruct Check as [[[[B F] _] _] _].
 apply Bool.eqb_prop in B,F;subst flag b.
 destruct (ge_decoded_bias_checked _ _ _ _ _ _ D) as [Body [Tail _]].
 destruct (tile_recipe_projects _ _ _ _ _ _ _ _ _ _ R) as [Body' Tail'].
 rewrite Body in Body';injection Body' as <-;congruence.
Qed.

Lemma tile_gemm_bias_position : forall tf32 relu rows params body shape p syntax ep,
 tile_gemm_desc tf32 relu rows params body=Some (shape,p,syntax,ep) ->
 exists ty,nth_error params 3=Some (geb_view p,ty).
Proof.
 intros tf32 relu rows params body shape p syntax ep;unfold tile_gemm_desc.
 destruct (tile_source_recipe tf32 params body) as [[[[[[[s ids] arith] d] pos] tail] views]|];[|discriminate].
 destruct (ge_decoded_bias_roles body) as [[[[[flag b] roles] parsed] t]|];[|discriminate].
 destruct views as [|[v k] vs];[discriminate|]. destruct k as [|[|[|[|k]]]];try discriminate. destruct vs;[|discriminate].
 match goal with |- context[if ?b then _ else _]=>destruct b eqn:Check;[|discriminate] end.
 intros E;injection E as <- <- <- <-;apply andb_true_iff in Check as [_ At].
 unfold tile_parameter_at in At. destruct (wf_parameter_position params (geb_view roles)) as [idx|] eqn:P;[|discriminate].
 apply Nat.eqb_eq in At;subst idx;apply (proj2 (wf_position_from_sound _ _ _ _ P)).
Qed.

Lemma tile_anchor_check_stages : forall tf32 pa ba aa pb bb ab pf bf af t,
 tile_anchor_check tf32 pa ba aa pb bb ab pf bf af=Some t ->
 exists rows cols shape a sa ta loop b f sf tf,
 tile_argument_roles aa ab af=Some (rows,cols,t) /\ gt_columns shape=cols /\
 tile_gemm_desc tf32 false rows pa ba=Some (shape,a,sa,ta) /\
 ge_decoded_consumer bb=Some (loop,b) /\
 tile_gemm_desc tf32 true rows pf bf=Some (shape,f,sf,tf).
Proof.
 intros tf32 pa ba aa pb bb ab pf bf af t;unfold tile_anchor_check.
 destruct (tile_argument_roles aa ab af) as [[[rows cols] id]|] eqn:Args;[|discriminate].
 destruct (tile_gemm_desc tf32 false rows pa ba) as [[[[s a] sa] ta]|] eqn:A;[|discriminate].
 unfold tile_relu_desc;destruct (ge_decoded_consumer bb) as [[loop b]|] eqn:B;[|discriminate].
 destruct (wf_parameter_position pb (gec_input b)) as [[|x]|];try discriminate.
 destruct (wf_parameter_position pb (sl_view loop)) as [[|[|x]]|];try discriminate.
 destruct (wf_parameter_position pb (sl_upper loop)) as [[|[|[|x]]]|];try discriminate.
 destruct (tile_gemm_desc tf32 true rows pf bf) as [[[[s' f] sf] tf]|] eqn:F;[|discriminate].
 destruct (tile_shape_equal s s') as [<-|];[|discriminate].
 destruct (Nat.eqb (gt_columns s) cols) eqn:Cols;[|discriminate].
 intros E;injection E as <-;apply Nat.eqb_eq in Cols.
 exists rows,cols,s,a,sa,ta,loop,b,f,sf,tf;repeat split;auto.
Qed.

Lemma tile_argument_bias_link : forall aa ab af rows cols t,
 tile_argument_roles aa ab af=Some (rows,cols,t) ->
 exists binding,nth_error aa 3=Some binding /\ nth_error af 3=Some binding.
Proof.
 intros aa ab af rows cols t;unfold tile_argument_roles.
 destruct aa as [|[a|] [|[b|] [|[tmp|] [|[bias|] [|[|r] [|[|c] [|[|k] [|extra xs]]]]]]]];try discriminate.
 destruct ab as [|[tmp'|] [|[u|] [|[|count] [|extra xs]]]];try discriminate.
 destruct af as [|[a'|] [|[b'|] [|[u'|] [|[bias'|] [|[|r'] [|[|c'] [|[|k'] [|extra xs]]]]]]]];try discriminate.
 match goal with |- context[if ?check then _ else _]=>destruct check eqn:C;[|discriminate] end.
 repeat rewrite andb_true_iff in C.
 repeat match type of C with _ /\ _=>destruct C as [C _] end.
 unfold tc_nat_listb in C;destruct (list_eq_dec _ _ _) as [Eq|];[|discriminate].
 injection Eq as _ _ Same _ _;subst bias';intros;eexists;split;reflexivity.
Qed.

From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.tf32mma Require Import Tf32SourceFold Tf32SourceIteration Tf32SourceValues.
From Kcert.Spec.ir Require Import FloatingBits.
Definition tile_caller_word cfg context memory env p syntax tail shape r c acc :=
 ge_word (wf_root syntax) tail (geb_dot p) (geb_row p) (geb_col p) (gt_columns shape)
   (ge_event_load cfg context env memory) r c acc.

Theorem source_api_tile_anchor_check_sound : forall tf32 target (A B F:source_session target) aa ab af intermediate,
 source_api_tile_anchor_check tf32 target A B F aa ab af=Some intermediate ->
 let oa:=source_api_native_origin target A in let ob:=source_api_native_origin target B in
 let ofused:=source_api_native_origin target F in
 exists rows cols shape a sa ta loop b f sf tf,
 tile_argument_roles aa ab af=Some (rows,cols,intermediate) /\ gt_columns shape=cols /\
 tile_gemm_desc tf32 false rows (subgroup_origin_parameters oa) (subgroup_origin_body oa)=Some (shape,a,sa,ta) /\
 ge_decoded_consumer (subgroup_origin_body ob)=Some (loop,b) /\
 tile_gemm_desc tf32 true rows (subgroup_origin_parameters ofused) (subgroup_origin_body ofused)=Some (shape,f,sf,tf) /\
 forall cfg context memory caller argsA argsF envA envF r c acc,
 bind_pipeline_arguments aa caller=Some argsA -> bind_pipeline_arguments af caller=Some argsF ->
 parameter_environment (subgroup_origin_parameters oa) argsA envA ->
 parameter_environment (subgroup_origin_parameters ofused) argsF envF ->
 (exists view,nth_error argsA 3=Some (FloatingMemrefBinding Binary32 view)) ->
 (Z.of_nat c<scalar_half Index64 Index)%Z -> floating_raw_valid Binary32 acc ->
 tile_caller_word cfg context memory envF f sf tf shape r c acc=
 ge_relu_word (tile_caller_word cfg context memory envA a sa ta shape r c acc).
Proof.
 intros tf32 target A B F aa ab af intermediate Check oa ob ofused.
 unfold source_api_tile_anchor_check in Check;destruct (tile_caller_separations target A B F) eqn:Separate;[|discriminate].
 destruct (tile_anchor_check_stages _ _ _ _ _ _ _ _ _ _ _ Check)
   as [rows [cols [shape [a [sa [ta [loop [b [f [sf [tf [Args [Cols [DA [DB DF]]]]]]]]]]]]]]].
 exists rows,cols,shape,a,sa,ta,loop,b,f,sf,tf;repeat split;try assumption.
 intros cfg context memory caller argsA argsF envA envF r c acc BindA BindF EnvA EnvF [view View] Bound Valid.
 destruct (tile_argument_bias_link _ _ _ _ _ _ Args) as [binding [LinkA LinkF]].
 destruct (tile_gemm_bias_position _ _ _ _ _ _ _ _ _ DA) as [tyA PA].
 destruct (tile_gemm_bias_position _ _ _ _ _ _ _ _ _ DF) as [tyF PF].
 destruct (EnvA _ _ _ PA) as [vA [VA EA]];destruct (EnvF _ _ _ PF) as [vF [VF EF]].
 rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindA LinkA) in VA.
 rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindF LinkF) in VF.
 rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindA LinkA) in View.
 assert (vA=FloatingMemrefBinding Binary32 view) by congruence;subst vA.
 assert (vF=FloatingMemrefBinding Binary32 view) by congruence;subst vF.
 unfold tile_caller_word.
 eapply (ge_decoded_anchor_relu_projection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tc_load_word cfg context memory view (Z.of_nat c))).
 - eapply tile_gemm_desc_projects;exact DA.
 - eapply tile_gemm_desc_projects;exact DF.
 - exact Bound.
 - unfold ge_event_load;rewrite EA;reflexivity.
 - unfold ge_event_load;rewrite EF;reflexivity.
 - exact Valid.
 - apply tc_load_word_valid.
Qed.

Theorem source_api_tile_anchor_caller_separation : forall tf32 target (A B F:source_session target) aa ab af t,
 source_api_tile_anchor_check tf32 target A B F aa ab af=Some t ->
 forall iw cfg signature values entries,
 input_contract_valid iw cfg signature (session_schema _ B) values entries ->
 exists input output,argument_view values 0=Some input /\ argument_view values 1=Some output /\
 view_allocation input<>view_allocation output.
Proof.
 intros tf32 target A B F aa ab af t;unfold source_api_tile_anchor_check.
 destruct (tile_caller_separations target A B F) eqn:C;[|discriminate].
 intros _ iw cfg sig vals entries [_ [_ [_ [_ [_ Sep]]]]].
 unfold tile_caller_separations in C;rewrite !andb_true_iff in C;destruct C as [[_ Bsep] _].
 exact (separatedb_sound vals (contract_separations (session_schema _ B)) 0 1 (proj2 Sep) Bsep).
Qed.
