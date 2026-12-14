(** Compose an independently checked pointwise tail with the word log of a tile
    anchor. An approximate anchor retains its relation to the original accumulator
    at each index, including when the suffix selects between two words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps FloatingConversions.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate GemmEpilogueWord.
Import ListNotations.

Definition logged_anchor_outputs count (source:nat->Z) (related:nat->Z->Z->Prop) log :=
 forall i,(i<count)%nat -> exists w,gt_log_word log i=Some w /\ related i (source i) w.

Theorem logged_anchor_tail_refinement : forall count source related log first tail,
 logged_anchor_outputs count source related log ->
 ge_publish_log tail (ge_publish_log first log)=ge_publish_log (fun i w=>tail i (first i w)) log /\
 forall i,(i<count)%nat -> exists w,gt_log_word log i=Some w /\ related i (source i) w /\
 gt_log_word (ge_publish_log tail (ge_publish_log first log)) i=Some (tail i (first i w)).
Proof.
 intros count source related log first tail Logs;split.
 - unfold ge_publish_log;rewrite map_map;apply map_ext;intros [i w];reflexivity.
 - intros i Active;destruct (Logs i Active) as [w[Found Related]]. exists w;repeat split;try assumption.
   rewrite !ge_publish_lookup,Found;reflexivity.
Qed.

Lemma ge_run_append : forall load output prefix suffix env,
 ge_run load output env (prefix++suffix)=
 match ge_run load output env prefix with Some intermediate=>ge_run load output intermediate suffix | None=>None end.
Proof. intros load output prefix;induction prefix as [|head rest IH];intros;cbn[ge_run app];[reflexivity|].
 destruct(ge_step load output env head);[apply IH|reflexivity]. Qed.

Definition ge_relu_suffix value zero condition result :=
 [FloatingInstruction condition (FloatCompare Binary32 FloatOrderedLessEqual) [value;zero];
  FloatingInstruction result (FloatSelect Binary32) [condition;zero;value]].
Definition ge_relu_word w:Z :=
 match floating_compute_compare Binary32 FloatOrderedLessEqual w 0 with Some true=>0%Z | _=>w end.
Lemma ge_relu_suffix_run : forall load output env value zero condition result w,
 env value=Some (ge_word_binding w) -> env zero=Some (ge_word_binding 0) ->
 condition<>value -> condition<>zero -> floating_raw_valid Binary32 w ->
 exists final,ge_run load output env (ge_relu_suffix value zero condition result)=Some final /\
 final result=Some (ge_word_binding (ge_relu_word w)).
Proof.
 intros load out env value zero condition result w V Z C1 C2 W.
 destruct (floating_compute_compare_total Binary32 FloatOrderedLessEqual w 0 W ltac:(unfold floating_raw_valid;cbn;lia)) as [test C].
 unfold ge_relu_suffix,ge_relu_word;cbn[ge_run ge_step lookup_bindings].
 rewrite V,Z;cbn[bind_execution eval_floating_payload ge_word_binding];rewrite C.
 unfold ge_update;rewrite Nat.eqb_refl.
 rewrite (proj2 (Nat.eqb_neq zero condition) ltac:(congruence)),(proj2 (Nat.eqb_neq value condition) ltac:(congruence)),V,Z.
 destruct test;cbn[bind_execution ge_run eval_floating_payload];eexists;split;try reflexivity;
 unfold ge_update;rewrite Nat.eqb_refl;reflexivity.
Qed.

Theorem ge_gemm_relu_word : forall root prefix dot row col columns load r c acc value zero condition result env w,
 ge_tail_value prefix=Some value ->
 ge_run load (r*columns+c) (ge_initial root dot row col r c acc) prefix=Some env ->
 env value=Some (ge_word_binding w) -> env zero=Some (ge_word_binding 0) ->
 condition<>value -> condition<>zero -> floating_raw_valid Binary32 w ->
 ge_word root (prefix++ge_relu_suffix value zero condition result) dot row col columns load r c acc=
 ge_relu_word (ge_word root prefix dot row col columns load r c acc).
Proof.
 intros root prefix dot row col columns load r c acc value zero condition result env w Tail Run V Z C1 C2 W.
 destruct (ge_relu_suffix_run load (r*columns+c) env value zero condition result w V Z C1 C2 W) as [final [Done Last]].
 unfold ge_word. rewrite Tail,Run,V.
 assert (Tail':ge_tail_value (prefix++ge_relu_suffix value zero condition result)=Some result)
   by (unfold ge_tail_value;rewrite rev_app_distr;reflexivity).
 rewrite Tail',ge_run_append,Run,Done,Last;reflexivity.
Qed.

From Kcert.Spec.ir Require Import FloatingCompute.
Definition ge_bias_tail acc col bias loaded result :=
 [LoadInstruction loaded bias [col];
  FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [acc;loaded]].

Lemma ge_bias_tail_run : forall load output env acc col bias loaded result column a b,
 env acc=Some (ge_word_binding a) ->
 env col=Some (ScalarBinding (Bits Index (Z.of_nat column))) ->
 load bias column=Some b -> loaded<>acc ->
 floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
 exists w,floating_compute_binary Binary32 NearestEven ComputeAdd a b=Some w /\
 floating_raw_valid Binary32 w /\
 ge_run load output env (ge_bias_tail acc col bias loaded result)=
 Some (ge_update (ge_update env loaded (ge_word_binding b)) result (ge_word_binding w)).
Proof.
 intros load output env acc col bias loaded result column a b A Col B Fresh Va Vb.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd a b Va Vb) as [w W].
 exists w;split;[exact W|split;[eapply floating_compute_binary_valid;exact W|]].
 unfold ge_bias_tail;cbn [ge_run ge_step];rewrite Col,Nat2Z.id,B.
 cbn [lookup_bindings];unfold ge_update at 1;rewrite (proj2 (Nat.eqb_neq acc loaded) ltac:(congruence)),A.
 unfold ge_update at 1;rewrite Nat.eqb_refl.
 cbn [ge_word_binding bind_execution eval_floating_payload floating_raw_outcome];rewrite W;reflexivity.
Qed.

(** Single-slice TF32 GEMM publishes (positive zero + dot) + bias.
    Keep the first addition in the projected word, including for signed zero. *)
Definition ge_zero_add zero dot sum :=
 FloatingInstruction sum (FloatBinary Binary32 NearestEven ComputeAdd) [zero;dot].

Lemma ge_zero_add_step : forall load output env zero dot sum a,
 env zero=Some (ge_word_binding 0) -> env dot=Some (ge_word_binding a) ->
 floating_raw_valid Binary32 a ->
 exists w,floating_compute_binary Binary32 NearestEven ComputeAdd 0 a=Some w /\
 floating_raw_valid Binary32 w /\
 ge_step load output env (ge_zero_add zero dot sum)=Some (ge_update env sum (ge_word_binding w)).
Proof.
 intros load output env zero dot sum a Z A Va.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd 0 a
   ltac:(unfold floating_raw_valid;cbn;lia) Va) as [w W].
 exists w;split;[exact W|split;[eapply floating_compute_binary_valid;exact W|]].
 unfold ge_zero_add;cbn [ge_step lookup_bindings];rewrite Z,A.
 cbn [ge_word_binding bind_execution eval_floating_payload floating_raw_outcome];rewrite W;reflexivity.
Qed.

Definition ge_acc_projection (with_zero:bool) a :=
 if with_zero then gt_binary_word ComputeAdd 0 a else a.
Definition ge_bias_prefix (with_zero:bool) zero dot sum col bias loaded result :=
 (if with_zero then [ge_zero_add zero dot sum] else []) ++
 ge_bias_tail (if with_zero then sum else dot) col bias loaded result.

Lemma ge_update_same : forall env id b,ge_update env id b id=Some b.
Proof. intros;unfold ge_update;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma ge_update_other : forall env id b n,n<>id -> ge_update env id b n=env n.
Proof. intros;unfold ge_update;rewrite (proj2 (Nat.eqb_neq _ _) H);reflexivity. Qed.

Theorem ge_bias_prefix_run : forall (with_zero:bool) load output env zero dot sum col bias loaded result column a b,
 env zero=Some (ge_word_binding 0) -> env dot=Some (ge_word_binding a) ->
 env col=Some (ScalarBinding (Bits Index (Z.of_nat column))) ->
 load bias column=Some b -> col<>sum -> zero<>sum -> zero<>loaded -> zero<>result ->
 loaded<>(if with_zero then sum else dot) ->
 floating_raw_valid Binary32 a -> floating_raw_valid Binary32 b ->
 let w:=gt_binary_word ComputeAdd (ge_acc_projection with_zero a) b in
 exists final,ge_run load output env (ge_bias_prefix with_zero zero dot sum col bias loaded result)=Some final /\
 final result=Some (ge_word_binding w) /\ final zero=Some (ge_word_binding 0) /\ floating_raw_valid Binary32 w.
Proof.
 intros flag load output env zero dot sum col bias loaded result column a b Z A Col B Cs Zs Zl Zr L Va Vb.
 destruct flag;cbn [ge_acc_projection ge_bias_prefix app].
 - destruct (ge_zero_add_step load output env zero dot sum a Z A Va) as [s [S [Vs Step]]].
   destruct (ge_bias_tail_run load output (ge_update env sum (ge_word_binding s)) sum col bias loaded result column s b
     (ge_update_same _ _ _) ltac:(exact (eq_trans (ge_update_other env sum (ge_word_binding s) col Cs) Col)) B L Vs Vb) as [w [W [Vw Run]]].
   unfold gt_binary_word;rewrite S,W;cbn [ge_run];rewrite Step,Run;eexists;split;[reflexivity|].
   split;[apply ge_update_same|]. split;[rewrite !ge_update_other by assumption;exact Z|exact Vw].
 - destruct (ge_bias_tail_run load output env dot col bias loaded result column a b A Col B L Va Vb)
     as [w [W [Vw Run]]].
   unfold gt_binary_word;rewrite W,Run;eexists;split;[reflexivity|].
   split;[apply ge_update_same|]. split;[rewrite !ge_update_other by assumption;exact Z|exact Vw].
Qed.

From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration.
Record ge_bias_roles := {
 geb_zero:nat; geb_dot:nat; geb_row:nat; geb_col:nat; geb_sum:nat;
 geb_view:nat; geb_loaded:nat; geb_value:nat; geb_condition:nat; geb_result:nat
}.

Definition ge_role_prefix with_zero p :=
 ge_bias_prefix with_zero (geb_zero p) (geb_dot p) (geb_sum p) (geb_col p)
   (geb_view p) (geb_loaded p) (geb_value p).
Definition ge_role_tail with_zero (relu:bool) p :=
 ge_role_prefix with_zero p ++
 if relu then ge_relu_suffix (geb_value p) (geb_zero p) (geb_condition p) (geb_result p) else [].

Definition ge_positive_zero_bindingb root id :=
 match ge_root_environment root id with
 | Some (FloatingBinding (FloatBits Binary32 w))=>Z.eqb w 0
 | _=>false end.
Lemma ge_positive_zero_bindingb_sound : forall root id, ge_positive_zero_bindingb root id=true ->
 ge_root_environment root id=Some (ge_word_binding 0).
Proof.
 intros root id;unfold ge_positive_zero_bindingb.
 destruct (ge_root_environment root id) as [binding|];try discriminate.
 destruct binding as [x|x|[fmt w|fmt]|fmt x];try discriminate;destruct fmt;try discriminate.
 intros E;apply Z.eqb_eq in E;subst;reflexivity.
Qed.

Definition ge_role_checkb with_zero relu root tail p :=
 tc_instructions_equalb tail (ge_role_tail with_zero relu p) &&
 ge_positive_zero_bindingb root (geb_zero p) &&
 negb (Nat.eqb (geb_zero p) (geb_row p)) &&
 negb (Nat.eqb (geb_zero p) (geb_col p)) &&
 negb (Nat.eqb (geb_zero p) (geb_dot p)) &&
 negb (Nat.eqb (geb_col p) (geb_dot p)) &&
 negb (Nat.eqb (geb_col p) (geb_sum p)) &&
 negb (Nat.eqb (geb_zero p) (geb_sum p)) &&
 negb (Nat.eqb (geb_zero p) (geb_loaded p)) &&
 negb (Nat.eqb (geb_zero p) (geb_value p)) &&
 negb (Nat.eqb (geb_loaded p) (if with_zero then geb_sum p else geb_dot p)) &&
 negb (Nat.eqb (geb_condition p) (geb_value p)) &&
 negb (Nat.eqb (geb_condition p) (geb_zero p)).

Definition ge_projected_word with_zero (relu:bool) a b :=
 let w:=gt_binary_word ComputeAdd (ge_acc_projection with_zero a) b in
 if relu then ge_relu_word w else w.

Theorem ge_checked_bias_projection : forall with_zero relu root tail p columns load r c acc b,
 ge_role_checkb with_zero relu root tail p=true ->
 (Z.of_nat c < scalar_half Index64 Index)%Z -> load (geb_view p) c=Some b ->
 floating_raw_valid Binary32 acc -> floating_raw_valid Binary32 b ->
 ge_word root tail (geb_dot p) (geb_row p) (geb_col p) columns load r c acc=
 ge_projected_word with_zero relu acc b.
Proof.
 intros flag relu root tail p columns load r c acc b Check Bound Bias Va Vb.
 unfold ge_role_checkb in Check;rewrite !andb_true_iff, !negb_true_iff, !Nat.eqb_neq in Check.
 destruct Check as [[[[[[[[[[[[Shape Zero] Zr] Zc] Zd] Cd] Cs] Zs] Zl] Zv] Loaded] Cv] Cz].
 apply tc_instructions_equalb_spec in Shape;subst tail.
 apply ge_positive_zero_bindingb_sound in Zero.
 set (env:=ge_initial root (geb_dot p) (geb_row p) (geb_col p) r c acc).
 assert (V:env (geb_dot p)=Some (ge_word_binding acc)) by apply ge_update_same.
 assert (Z:env (geb_zero p)=Some (ge_word_binding 0))
   by (unfold env,ge_initial;rewrite !ge_update_other by assumption;exact Zero).
 assert (C:env (geb_col p)=Some (ScalarBinding (Bits Index (Z.of_nat c)))).
 { unfold env,ge_initial;rewrite ge_update_other by assumption;rewrite ge_update_same.
   unfold ge_index_binding;rewrite tc_index_value by lia;reflexivity. }
 destruct (ge_bias_prefix_run flag load (r*columns+c) env (geb_zero p) (geb_dot p)
   (geb_sum p) (geb_col p) (geb_view p) (geb_loaded p) (geb_value p) c acc b Z V C Bias
   Cs Zs Zl Zv Loaded Va Vb) as [final [Run [Last [Zero' Valid]]]].
 assert (Tail:ge_tail_value (ge_role_prefix flag p)=Some (geb_value p)) by (destruct flag;reflexivity).
 fold (ge_role_prefix flag p) in Run.
 unfold ge_role_tail,ge_projected_word;destruct relu.
 - rewrite (ge_gemm_relu_word root (ge_role_prefix flag p) (geb_dot p) (geb_row p) (geb_col p)
     columns load r c acc (geb_value p) (geb_zero p) (geb_condition p) (geb_result p)
     final _ Tail Run Last Zero' Cv Cz Valid).
   unfold ge_word;fold env;rewrite Tail,Run,Last;reflexivity.
 - rewrite app_nil_r;unfold ge_word;fold env;rewrite Tail,Run,Last;reflexivity.
Qed.

From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmEpilogueEvent.
Definition ge_propose_bias_roles root dot row col (tail:list structured_instruction)
 : option (bool*bool*ge_bias_roles) :=
 let '(flag,zero,sum,rest):=
   match tail with
   | FloatingInstruction s _ [z;_]::rest=>(true,z,s,rest)
   | _=>(false,0%nat,dot,tail) end in
 match rest with
 | LoadInstruction loaded view _::FloatingInstruction value _ _::suffix=>
   let build relu z condition result := Some (flag,relu,
     {|geb_zero:=z;geb_dot:=dot;geb_row:=row;geb_col:=col;geb_sum:=sum;
       geb_view:=view;geb_loaded:=loaded;geb_value:=value;geb_condition:=condition;geb_result:=result|}) in
   match suffix with
   | []=>if flag then build false zero (S (Nat.max zero value)) value else
      match find (fun instr=>match instr with
        | FloatingInstruction id (FloatConstant Binary32 w) []=>Z.eqb w 0
        | _=>false end) root with
      | Some (FloatingInstruction z _ _)=>build false z (S (Nat.max z value)) value
      | _=>None end
   | [FloatingInstruction condition _ [_;z];FloatingInstruction result _ _]=>build true z condition result
   | _=>None end
 | _=>None end.

Definition ge_decoded_bias_roles body :=
 match wf_describe body with
 | Some syntax=>match ge_epilogue syntax (gm_propose syntax) with
   | Some tail=>match ge_propose_bias_roles (wf_root syntax) (ge_dot syntax) (wf_row syntax) (wf_column syntax) tail with
     | Some (flag,relu,p)=>if ge_role_checkb flag relu (wf_root syntax) tail p then
       Some (flag,relu,p,syntax,tail) else None
     | None=>None end
   | None=>None end
 | None=>None end.

Lemma ge_decoded_bias_checked : forall body flag relu p syntax tail,
 ge_decoded_bias_roles body=Some (flag,relu,p,syntax,tail) ->
 wf_describe body=Some syntax /\ ge_epilogue syntax (gm_propose syntax)=Some tail /\
 ge_role_checkb flag relu (wf_root syntax) tail p=true.
Proof.
 intros body flag relu p syntax tail;unfold ge_decoded_bias_roles.
 destruct (wf_describe body) as [s|] eqn:Body;[|discriminate].
 destruct (ge_epilogue s (gm_propose s)) as [t|] eqn:Tail;[|discriminate].
 destruct (ge_propose_bias_roles _ _ _ _ _) as [[[f b] roles]|];[|discriminate].
 destruct (ge_role_checkb f b (wf_root s) t roles) eqn:Check;[|discriminate].
 intros E;injection E as <- <- <- <- <-;auto.
Qed.

Theorem ge_decoded_anchor_relu_projection : forall bodyA bodyF flag a f sa sf ta tf columns loadA loadF r c acc bias,
 ge_decoded_bias_roles bodyA=Some (flag,false,a,sa,ta) ->
 ge_decoded_bias_roles bodyF=Some (flag,true,f,sf,tf) ->
 (Z.of_nat c < scalar_half Index64 Index)%Z ->
 loadA (geb_view a) c=Some bias -> loadF (geb_view f) c=Some bias ->
 floating_raw_valid Binary32 acc -> floating_raw_valid Binary32 bias ->
 ge_word (wf_root sf) tf (geb_dot f) (geb_row f) (geb_col f) columns loadF r c acc=
 ge_relu_word (ge_word (wf_root sa) ta (geb_dot a) (geb_row a) (geb_col a) columns loadA r c acc).
Proof.
 intros bodyA bodyF flag a f sa sf ta tf columns loadA loadF r c acc bias A F Bound BA BF Va Vb.
 destruct (ge_decoded_bias_checked _ _ _ _ _ _ A) as [_ [_ CA]].
 destruct (ge_decoded_bias_checked _ _ _ _ _ _ F) as [_ [_ CF]].
 rewrite (ge_checked_bias_projection flag true _ _ _ _ _ _ _ _ _ CF Bound BF Va Vb),
   (ge_checked_bias_projection flag false _ _ _ _ _ _ _ _ _ CA Bound BA Va Vb);reflexivity.
Qed.

From Kcert.Spec.ir Require Import RuntimeStructured RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.tf32mma Require Import Tf32SourceSteps Tf32SourceFold Tf32SourceValues.
From Kcert.Analyses.ordered_conv Require Import ConvEpilogueSource.
From Kcert.Analyses.samefusion Require Import SameIndexIteration SameIndexForm.

Record ge_consumer_roles := { gec_input:nat; gec_value:nat; gec_zero:nat; gec_condition:nat }.
Definition ge_consumer_body loop p :=
 LoadInstruction (gec_value p) (gec_input p) [sl_induction loop]::
 ge_relu_suffix (gec_value p) (gec_zero p) (gec_condition p) (sl_value loop).
Definition ge_decoded_consumer body :=
 match describe_store_loop body with
 | Some loop=>match sl_body loop with
   | [LoadInstruction value input _;FloatingInstruction condition _ [_;zero];_] =>
     let p:={|gec_input:=input;gec_value:=value;gec_zero:=zero;gec_condition:=condition|} in
     if tc_instructions_equalb (sl_body loop) (ge_consumer_body loop p) &&
        ge_positive_zero_bindingb (sl_prefix loop) zero &&
        tc_constant_is (sl_prefix loop) (sl_lower loop) Index 0 &&
        tc_constant_is (sl_prefix loop) (sl_step loop) Index 1 &&
        tc_root_constantsb (sl_prefix loop)
       then Some (loop,p) else None
   | _=>None end
 | None=>None end.

Lemma ge_consumer_checked : forall body loop p,ge_decoded_consumer body=Some (loop,p) ->
 describe_store_loop body=Some loop /\ sl_body loop=ge_consumer_body loop p /\
 ge_root_environment (sl_prefix loop) (gec_zero p)=Some (ge_word_binding 0).
Proof.
 intros body loop p;unfold ge_decoded_consumer.
 destruct (describe_store_loop body) as [l|] eqn:L;[|discriminate].
 destruct (sl_body l) as [|h [|k [|t [|extra rest]]]] eqn:Shape;try discriminate.
 all: destruct h;try discriminate;destruct k;try discriminate.
 all: repeat match goal with
 | |- context[match ?xs with []=>_ | _::_=>_ end]=>destruct xs;try discriminate
 end.
 all: match goal with |- context[if ?b then _ else _]=>destruct b eqn:Test;[|discriminate] end.
 all: intros E;injection E as <- <-;rewrite !andb_true_iff in Test;destruct Test as [[[[Match Zero] _] _] _];
   split;[reflexivity|split;[apply tc_instructions_equalb_spec in Match;congruence|apply ge_positive_zero_bindingb_sound,Zero]].
Qed.

Theorem ge_consumer_store : forall body loop p cfg context fuel env memory after i input output,
 ge_decoded_consumer body=Some (loop,p) -> check_execution_context Index64 context=Returned tt ->
 env (sl_induction loop)=Some (ScalarBinding (Bits Index i)) ->
 env (gec_zero p)=Some (ge_word_binding 0) ->
 env (gec_input p)=Some (FloatingMemrefBinding Binary32 input) ->
 env (sl_view loop)=Some (FloatingMemrefBinding Binary32 output) ->
 eval_region_in_context fuel Index64 cfg context YieldExit []
   (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop)) env memory=Returned ([],after) ->
 eval_runtime_memref_store Index64 cfg (execution_access_context context) memory (FloatingMemrefBinding Binary32 output)
   [Bits Index i] (ge_word_binding (ge_relu_word (tc_load_word cfg context memory input i)))=Returned after.
Proof.
 intros body loop p cfg context fuel env mem after i input output Checked Context Index Zero Input Output Run.
 destruct (ge_consumer_checked _ _ _ Checked) as [_ [Shape _]];rewrite Shape in Run.
 cbn [ge_consumer_body ge_relu_suffix store_region fold_right] in Run.
 destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context Input Index Run) as [f1 [e1 [K1 [Loaded Next]]]].
 set (w:=tc_load_word cfg context mem input i) in *.
 destruct (floating_compute_compare_total Binary32 FloatOrderedLessEqual w 0
   (tc_load_word_valid _ _ _ _ _) ltac:(unfold floating_raw_valid;cbn;lia)) as [test C].
 destruct (ce_float_head cfg context f1 e1 mem _ _ _ _ (FloatCompare Binary32 FloatOrderedLessEqual) [gec_value p;gec_zero p] _ Context eq_refl
   ltac:(cbn [lookup_bindings];rewrite Loaded,(K1 _ _ Zero);reflexivity) Next)
   as [f2 [e2 [condition [K2 [Cond [Compute Select]]]]]].
 cbn [eval_floating_payload tc_word_binding ge_word_binding] in Compute;rewrite C in Compute;injection Compute as <-.
 destruct (ce_float_head cfg context f2 e2 mem _ _ _ _ (FloatSelect Binary32) [gec_condition p;gec_zero p;gec_value p] _ Context eq_refl
   ltac:(cbn [lookup_bindings];rewrite Cond,(K2 _ _ (K1 _ _ Zero)),(K2 _ _ Loaded);reflexivity) Select)
   as [f3 [e3 [value [K3 [Value [Choose Store]]]]]].
 assert (Is:value=ge_word_binding (ge_relu_word w)).
 { unfold ge_relu_word;rewrite C;destruct test;cbn [eval_floating_payload ge_word_binding tc_word_binding] in Choose;
   injection Choose as <-;reflexivity. }
 subst value.
 destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [rest [local [written [_ [I End]]]]].
 destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
 unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
 unfold lookup_runtime_view in I;rewrite (K3 _ _ (K2 _ _ (K1 _ _ Output))) in I;cbn [bind_execution] in I.
 unfold lookup_binding in I;rewrite Value in I;cbn [bind_execution] in I.
 cbn [lookup_scalars] in I;rewrite (K3 _ _ (K2 _ _ (K1 _ _ Index))) in I;cbn [bind_execution] in I.
 cbn [ge_word_binding bind_execution] in I.
 match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>destruct (eval_runtime_memref_store a b c d e f g) eqn:Actual end;cbn [bind_execution] in I;try discriminate;injection I as _ <-;exact Actual.
Qed.

Corollary ge_consumer_caller_bytes : forall body loop p cfg context fuel env memory after i input output,
 ge_decoded_consumer body=Some (loop,p) -> check_execution_context Index64 context=Returned tt ->
 env (sl_induction loop)=Some (ScalarBinding (Bits Index i)) -> env (gec_zero p)=Some (ge_word_binding 0) ->
 env (gec_input p)=Some (FloatingMemrefBinding Binary32 input) ->
 env (sl_view loop)=Some (FloatingMemrefBinding Binary32 output) ->
 view_element output=Store32 -> view_offset output=0%Z -> view_strides output=[1%Z] ->
 eval_region_in_context fuel Index64 cfg context YieldExit []
   (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop)) env memory=Returned ([],after) ->
 exists allocation,memory (view_allocation output)=Some allocation /\
 after=subgroup_output_memory memory (view_allocation output) allocation
   (write_bytes (allocation_cells allocation) (4*i)
     (encode_integer (config_byte_order cfg) Store32 (ge_relu_word (tc_load_word cfg context memory input i)))).
Proof.
 intros body loop p cfg ctx fuel env mem after i input output Checked C I Z In Out Width Offset Strides Run.
 pose proof (ge_consumer_store _ _ _ _ _ _ _ _ _ _ _ _ Checked C I Z In Out Run) as Store.
 destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Store)
   as [raw [allocation [Value [_ [Found Write]]]]];injection Value as <-;eauto.
Qed.

From Kcert.Analyses.samefusion Require Import SameIndexMemory.
Theorem ge_consumer_of_anchor_store : forall body loop p cfg context fuel env before intermediate memory after i input output w,
 ge_decoded_consumer body=Some (loop,p) -> check_execution_context Index64 context=Returned tt ->
 env (sl_induction loop)=Some (ScalarBinding (Bits Index i)) -> env (gec_zero p)=Some (ge_word_binding 0) ->
 env (gec_input p)=Some (FloatingMemrefBinding Binary32 input) ->
 env (sl_view loop)=Some (FloatingMemrefBinding Binary32 output) ->
 eval_runtime_memref_store Index64 cfg (execution_access_context context) before (FloatingMemrefBinding Binary32 input)
   [Bits Index i] (ge_word_binding w)=Returned intermediate ->
 index_cells_agree Index64 input [Bits Index i] intermediate memory ->
 eval_region_in_context fuel Index64 cfg context YieldExit []
   (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop)) env memory=Returned ([],after) ->
 eval_runtime_memref_store Index64 cfg (execution_access_context context) memory (FloatingMemrefBinding Binary32 output)
   [Bits Index i] (ge_word_binding (ge_relu_word w))=Returned after.
Proof.
 intros body loop p cfg ctx fuel env before intermediate mem after i input output w Checked Context Index Zero Input Output Store Cells Run.
 pose proof (ge_consumer_store _ _ _ _ _ _ _ _ _ _ _ _ Checked Context Index Zero Input Output Run) as Publish.
 destruct (ge_consumer_checked _ _ _ Checked) as [_ [Shape _]];rewrite Shape in Run.
 cbn [ge_consumer_body ge_relu_suffix store_region fold_right] in Run.
 destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [Head _]]]]].
 destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Head)
   as [v [indices [value [View [Indices [Read _]]]]]].
 unfold lookup_runtime_view in View;rewrite Input in View;injection View as <-.
 cbn [lookup_scalars] in Indices;rewrite Index in Indices;injection Indices as <-.
 pose proof (runtime_store_load_roundtrip Index64 cfg (execution_access_context ctx) before mem (FloatingMemrefBinding Binary32 input) input [Bits Scalar.Index i] _ intermediate value eq_refl Store Cells Read) as Eq.
 rewrite Eq in Read;unfold tc_load_word in Publish;rewrite Read in Publish;exact Publish.
Qed.
