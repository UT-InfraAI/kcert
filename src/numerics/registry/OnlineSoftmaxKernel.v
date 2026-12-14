(** * [attention.online_softmax]: accepted slice, schedule and kernel (#1686).
    [online_softmax_kernel] is the whole decision of the registry entry. It

    + validates the requested tree ([online_softmax_validate]);
    + binds the source slice at the requested rows and width ([os_bind] of core/OnlineSoftmaxSource.v) and
      requires that the request names the kind and the exponential the slice computes;
    + turns the tree into the warp schedule [(steps, lanes, rows2 warps, 2^k = width2 lanes)];
    + checks that the maximum and sum buffers are internal and unread outside the slice;
    + checks the launch arguments ([os_caller_check]);
    + prints the kernel ([os_kernel_text]).

    [online_softmax_kernel_refines] relates the words of that schedule (ShuffleRow.v) to the words of the
    source slice, evaluated from its decoded expressions with [eval_floating]
    ([online_source_output]). On every finite row both satisfy their envelopes against the exact row
    function, with the candidate's envelope inside the source's, and they differ by at most the sum. On a row
    of [-inf] the two words are equal. The relation of the printed text to the schedule's words, and of the
    decoded expressions to the execution of the stage bodies, is not proved here. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz Strings.String Lists.List Bool.Bool.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions Scalar ExecutionOutcome RuntimeBinding RuntimeTypes
 FloatingValue FloatingResult FloatingCompute FloatingSoftware FloatingOps FloatingExpGuarded
 FloatingApproxSoftware PipelineProgram.
From Kcert.Spec.numerics Require Import HalfProductFma FloatingExpInput FloatingApproxRounding FloatingExpApproximation PolicySums
 PolicyOperations PolicySelection PolicyBracket PolicySoftmax PolicySoftmaxWords PolicyTransport.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Core Require Import WgmmaRnaGroupNormSource WgmmaStridedReductionFusion OnlineSoftmaxSource OnlineSoftmaxPlan OnlineSoftmaxNwpEmission SubgraphRegistry.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail OnlineSoftmax ThreePass LogTail SpecialRows
 ShuffleRow SourceTails.
From Kcert.Numerics.registry Require Import OnlineSoftmaxRegisteredPass.
Import ListNotations.
Open Scope Z_scope.

(** ** The decision *)
Definition online_kernel_kind kind := match kind with
  | SoftmaxRows=>OsSoftmax | LogSumExpRows=>OsLse | LogSoftmaxRows=>OsLogSoftmax end.
Definition online_kernel_exp e := match e with
  | DeclaredExpApprox=>SoftwareFP32ExpApproxV1 | DeclaredExpSoftware=>SoftwareFP32ExpV2 end.
Definition online_exp_matches e algorithm := match e,algorithm with
  | DeclaredExpApprox,SoftwareFP32ExpApproxV1 | DeclaredExpSoftware,SoftwareFP32ExpV2=>true | _,_=>false end.
Definition online_kernel_schedule tree width : option os_schedule :=
  match find (fun k=>Nat.eqb (2^k) (tree_width2 tree)) (seq 0 6) with
  | Some k=>
    let s:={|os_steps:=tree_steps tree;os_lanes:=tree_lanes tree;os_warps:=tree_rows2 tree;os_rounds:=k|} in
    if os_scheduleb width s then Some s else None
  | None=>None end.

(** Retained native launches have no source component; their recorded reads and writes must avoid the dropped
    buffers. *)
Definition online_native_buffers (call:pipeline_stage_call) :=
  flat_map (fun position=>match nth_error (psc_args call) position with
    | Some (StageBufferArg buffer)=>[buffer] | _=>[] end) (psc_reads call++psc_writes call).
Definition online_native_dead prog dropped calls :=
  forallb (fun call=>forallb (fun used=>forallb (fun buffer=>buffers_disjointb prog buffer used) dropped)
    (online_native_buffers call)) calls.

Definition online_kernel_header tree : string :=
  ("      // kcert.online_softmax_tree = ["++WgmmaTf32GemmPrinter.wg_n (tree_steps tree)++", "++
   WgmmaTf32GemmPrinter.wg_n (tree_lanes tree)++", "++WgmmaTf32GemmPrinter.wg_n (tree_rows2 tree)++", "++
   WgmmaTf32GemmPrinter.wg_n (tree_width2 tree)++", "++WgmmaTf32GemmPrinter.wg_n (tree_kappa tree)++"]"++
   NormalizedPrinter.normalized_newline++
   "      // kcert.theorem = Kcert.Numerics.registry.OnlineSoftmaxKernel.online_softmax_kernel_refines"++
   NormalizedPrinter.normalized_newline)%string.

Inductive online_kernel_result :=
  | OnlineKernel (plan:os_plan) (schedule:os_schedule) (text:string)
  | OnlineKernelRefused (reason:string).

Definition online_softmax_kernel target prog slice (retained:list (source_pipeline_component target))
    (natives:list pipeline_stage_call) (q:online_softmax_request) values entries : online_kernel_result :=
  match online_softmax_validate q with
  | OnlineRefused reason=>OnlineKernelRefused (online_softmax_refusal_name reason)
  | OnlineAccepted tree=>
    let width:=Z.to_nat (request_width q) in
    match os_bind target slice (Z.to_nat (request_rows q)) width with
    | None=>OnlineKernelRefused "source-slice"
    | Some plan=>
      if negb (os_kind_eqb (os_tail_kind (os_tail_form plan)) (online_kernel_kind (request_kind q)))
      then OnlineKernelRefused "kind"
      else if negb (online_exp_matches (request_exp q) (os_exponential plan)) then OnlineKernelRefused "exp-profile"
      else match online_kernel_schedule tree width with
      | None=>OnlineKernelRefused "schedule"
      | Some schedule=>
        if negb (program_subgraph_liveness_check target prog (os_discarded plan) retained &&
                 online_native_dead prog (os_discarded plan) natives) then OnlineKernelRefused "live_intermediate"
        else if negb (os_caller_check target plan retained values entries) then OnlineKernelRefused "caller"
        else match os_nwp_emit target (online_kernel_header tree) plan schedule with
        | Some text => OnlineKernel plan schedule text
        | None => OnlineKernelRefused "nwp-emission"
        end
      end
    end
  end.

(** ** Words of the decoded source *)
Definition online_environment plan fold M v leaf : option runtime_binding := match leaf with
  | OsFold=>option_map three_word fold
  | OsElement buffer=>if Nat.eqb buffer (os_input plan) then Some (three_word v) else None
  | OsRow buffer=>if Nat.eqb buffer (os_maximum plan) then option_map three_word M else None end.
Definition online_word (b:option runtime_binding) : option Z := match b with
  | Some (FloatingBinding (FloatBits Binary32 w))=>Some w | _=>None end.
Definition online_source_eval iw plan fold M v e := online_word (os_eval iw (online_environment plan fold M v) e).
(** The fold of one row: the seed expression, then the step at each element. *)
Fixpoint online_source_fold iw plan M (x:nat->Z) seed step n : option Z := match n with
  | O=>online_source_eval iw plan None None 0 seed
  | S n=>match online_source_fold iw plan M x seed step n with
    | Some acc=>online_source_eval iw plan (Some acc) M (x n) step | None=>None end end.
Definition online_source_output iw plan maximum total value W x i : option Z :=
  match online_source_fold iw plan None x (os_row_seed maximum) (os_row_step maximum) W with
  | Some M=>match online_source_fold iw plan (Some M) x (os_row_seed total) (os_row_step total) W with
    | Some sum=>online_source_eval iw plan (Some sum) (Some M) (x i) value | None=>None end
  | None=>None end.

(** Evaluation of the listed operations on valid words. *)
Lemma online_apply_binary : forall iw operation x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 os_apply iw (FloatBinary Binary32 NearestEven operation) [three_word x;three_word y]=
  Some (three_word (policy_binary operation x y)) /\ floating_raw_valid Binary32 (policy_binary operation x y).
Proof.
 intros iw operation x y X Y.
 destruct (floating_compute_binary_total Binary32 NearestEven operation x y X Y) as [r Computed].
 assert (Value:policy_binary operation x y=r) by (unfold policy_binary;rewrite Computed;reflexivity).
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Computed) as Valid;rewrite Value;split;[|exact Valid].
 unfold os_apply,eval_floating;cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
 rewrite !three_word_check by assumption;cbn [andb eval_floating_payload three_word].
 rewrite Computed;cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (three_word r);rewrite three_word_check by exact Valid;reflexivity.
Qed.
Lemma online_apply_unary : forall iw algorithm x r,floating_raw_valid Binary32 x ->
 floating_software_compute algorithm x=Some r ->
 os_apply iw (FloatSoftwareUnary algorithm) [three_word x]=Some (three_word r) /\ floating_raw_valid Binary32 r.
Proof.
 intros iw algorithm x r X Computed.
 pose proof (floating_software_valid algorithm _ _ Computed) as Valid;split;[|exact Valid].
 unfold os_apply,eval_floating;cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
 rewrite three_word_check by assumption;cbn [andb eval_floating_payload three_word].
 rewrite Computed;cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (three_word r);rewrite three_word_check by exact Valid;reflexivity.
Qed.
Lemma online_apply_exp : forall iw e x,floating_raw_valid Binary32 x ->
 os_apply iw (FloatSoftwareUnary (online_kernel_exp e)) [three_word x]=Some (three_word (online_softmax_exp_word e x)) /\
 floating_raw_valid Binary32 (online_softmax_exp_word e x).
Proof.
 intros iw [] x X;apply online_apply_unary;try exact X;[exact (policy_exp_some x X)|exact (software_exp_some x X)].
Qed.
Lemma online_apply_log : forall iw x,floating_raw_valid Binary32 x ->
 os_apply iw (FloatSoftwareUnary SoftwareFP32LogApproxV1) [three_word x]=Some (three_word (policy_log x)) /\
 floating_raw_valid Binary32 (policy_log x).
Proof.
 intros iw x X;apply online_apply_unary;[exact X|].
 destruct (floating_software_defined SoftwareFP32LogApproxV1 x X) as [r [Computed _]].
 cbn [floating_software_compute] in Computed|-*;unfold policy_log;rewrite Computed;reflexivity.
Qed.
Lemma online_apply_divide : forall iw (approximate:bool) x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 os_apply iw (if approximate then FloatSoftwareBinary SoftwareFP32DivApproxV1
   else FloatBinary Binary32 NearestEven ComputeDivide) [three_word x;three_word y]=
  Some (three_word (tail_divide approximate x y)) /\ floating_raw_valid Binary32 (tail_divide approximate x y).
Proof.
 intros iw [] x y X Y;[|exact (online_apply_binary iw ComputeDivide x y X Y)].
 destruct (fp32_div_approx_defined x y X Y) as [r [Computed Valid]].
 cbn [tail_divide];unfold tail_approx_divide;rewrite Computed;split;[|exact Valid].
 unfold os_apply,eval_floating;cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
 rewrite !three_word_check by assumption;cbn [andb eval_floating_payload three_word].
 change (floating_software_binary_compute SoftwareFP32DivApproxV1 x y) with (fp32_div_approx x y);rewrite Computed;cbn [floating_raw_outcome bind_execution floating_operation_result].
 fold (three_word r);rewrite three_word_check by exact Valid;reflexivity.
Qed.
Lemma online_apply_constant : forall iw raw,floating_raw_valid Binary32 raw ->
 os_apply iw (FloatConstant Binary32 raw) []=Some (three_word raw).
Proof.
 intros iw raw Valid;unfold os_apply,eval_floating;cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
 rewrite ?(proj2 (floating_raw_validb_spec _ _) Valid);cbn [andb eval_floating_payload bind_execution floating_operation_result].
 fold (three_word raw);rewrite three_word_check by exact Valid;reflexivity.
Qed.
Definition online_bit (b:bool) := ScalarBinding (Bits (Integer W1) (if b then 1 else 0)).
Lemma online_bit_check : forall iw b,runtime_binding_check iw (ScalarType (Integer W1)) (online_bit b)=true.
Proof. intros [] [];vm_compute;reflexivity. Qed.
Lemma online_apply_compare : forall iw predicate x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 os_apply iw (FloatCompare Binary32 predicate) [three_word x;three_word y]=Some (online_bit (policy_compare predicate x y)).
Proof.
 intros iw predicate x y X Y.
 destruct (floating_compute_compare_total Binary32 predicate x y X Y) as [b Computed].
 unfold policy_compare;rewrite Computed.
 unfold os_apply,eval_floating;cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
 rewrite !three_word_check by assumption;cbn [andb eval_floating_payload three_word].
 rewrite Computed;cbn [bind_execution floating_operation_result].
 replace (ScalarBinding (make_bits iw (Integer W1) (if b then 1 else 0))) with (online_bit b) by (destruct b,iw;reflexivity).
 rewrite online_bit_check;reflexivity.
Qed.
Lemma online_apply_select : forall iw b x y,floating_raw_valid Binary32 x -> floating_raw_valid Binary32 y ->
 os_apply iw (FloatSelect Binary32) [online_bit b;three_word x;three_word y]=Some (three_word (if b then x else y)).
Proof.
 intros iw b x y X Y.
 unfold os_apply,eval_floating;cbn [floating_operation_check floating_operation_operands].
 cbn [runtime_arguments_check];rewrite online_bit_check,!three_word_check by assumption;cbn [andb eval_floating_payload online_bit].
 destruct b;cbn [Z.eqb bind_execution floating_operation_result];rewrite three_word_check by assumption;reflexivity.
Qed.

(** ** The maximum *)
Definition online_max_step form acc v := match form with
  | OsMaxPropagating=>policy_max_step acc v
  | OsMaxGreater=>if policy_compare FloatOrderedGreater v acc then v else acc
  | OsMaxKeep=>if policy_compare FloatOrderedLessEqual v acc then acc else v
  | OsMaxLess=>if policy_compare FloatOrderedLess acc v then v else acc end.
Fixpoint online_max_fold form seed n (x:nat->Z) := match n with
  | O=>seed | S n=>online_max_step form (online_max_fold form seed n x) (x n) end.
Lemma online_max_step_valid : forall form acc v,floating_raw_valid Binary32 acc -> floating_raw_valid Binary32 v ->
 floating_raw_valid Binary32 (online_max_step form acc v).
Proof.
 intros [] acc v A V;unfold online_max_step,policy_max_step;
  repeat match goal with |- context[if ?c then _ else _]=>destruct c end;assumption.
Qed.

Lemma online_eval_max : forall iw plan form acc M v,floating_raw_valid Binary32 acc -> floating_raw_valid Binary32 v ->
 online_source_eval iw plan (Some acc) M v (os_max_expr form (os_input plan))=Some (online_max_step form acc v).
Proof.
 intros iw plan form acc M v A V;unfold online_source_eval,os_max_expr,os_select,os_compare.
 destruct form;cbn [os_eval online_environment option_map];rewrite Nat.eqb_refl;
  rewrite ?online_apply_compare,?online_apply_select by assumption;try reflexivity.
 cbn;rewrite ?online_apply_select by (assumption||(destruct (policy_compare FloatOrderedGreater v acc);assumption)).
 unfold online_max_step,policy_max_step;cbn;destruct (policy_compare FloatUnordered v v),(policy_compare FloatOrderedGreater v acc);reflexivity.
Qed.

Local Open Scope R_scope.
Lemma online_max_step_finite : forall form acc v,policy_finite acc -> policy_finite v ->
 policy_finite (online_max_step form acc v) /\
 fp32_word_real (online_max_step form acc v)=Rmax (fp32_word_real acc) (fp32_word_real v).
Proof.
 intros form acc v A V;destruct form;cbn [online_max_step];[apply policy_max_step_finite;assumption| | | ];
  rewrite policy_compare_finite by assumption;
  match goal with |- context[Rcompare ?a ?b]=>destruct (Rcompare_spec a b) end;cbn;
  (split;[assumption|]);first [rewrite Rmax_left by lra;lra|rewrite Rmax_right by lra;lra].
Qed.
Lemma online_max_step_infinity : forall form v,policy_finite v -> online_max_step form policy_negative_infinity v=v.
Proof.
 intros form v V;destruct form;cbn [online_max_step];[apply policy_max_step_negative_infinity;exact V| | | ];
  rewrite ?policy_compare_above_negative_infinity,?policy_compare_below_negative_infinity by exact V;reflexivity.
Qed.
Theorem online_max_fold_exact : forall form seed W x,shuffle_seed seed -> (0<W)%nat -> row_finite W x ->
 row_maximum W x (online_max_fold form seed W x).
Proof.
 intros form seed W x Seed W0 Finite.
 assert (All:forall n,(n<=W)%nat -> let M:=online_max_fold form seed n x in
  (n=0%nat /\ M=seed) \/
  ((0<n)%nat /\ policy_finite M /\ (forall j,(j<n)%nat->fp32_word_real (x j)<=fp32_word_real M) /\
   exists j,(j<n)%nat /\ fp32_word_real (x j)=fp32_word_real M)).
 { induction n as [|n IH];intros N M;[left;split;reflexivity|right].
   pose proof (Finite n ltac:(lia)) as XF.
   specialize (IH ltac:(lia));cbv zeta in IH;unfold M;cbn [online_max_fold].
   set (acc:=online_max_fold form seed n x) in *.
   destruct IH as [[Zero Start]|[N0 [AF [Below [j [J Attained]]]]]].
   - subst n;split;[lia|].
     assert (First:policy_finite (online_max_step form acc (x 0%nat)) /\
       fp32_word_real (online_max_step form acc (x 0%nat))=fp32_word_real (x 0%nat)).
     { rewrite Start;destruct Seed as [->| ->];[rewrite online_max_step_infinity by exact XF;split;[exact XF|reflexivity]|].
       destruct (online_max_step_finite form shuffle_lowest (x 0%nat) (proj1 shuffle_lowest_finite) XF) as [F V].
       split;[exact F|rewrite V;apply Rmax_right;apply shuffle_lowest_below;exact XF]. }
     destruct First as [F V];split;[exact F|split].
     + intros k Kk;replace k with 0%nat by lia;lra.
     + exists 0%nat;split;[lia|lra].
   - destruct (online_max_step_finite form acc (x n) AF XF) as [F V].
     pose proof (Rmax_l (fp32_word_real acc) (fp32_word_real (x n)));pose proof (Rmax_r (fp32_word_real acc) (fp32_word_real (x n))).
     split;[lia|split;[exact F|split]].
     + intros k Kk;destruct (Nat.eq_dec k n) as [->|Other];[lra|pose proof (Below k ltac:(lia));lra].
     + destruct (Rle_dec (fp32_word_real acc) (fp32_word_real (x n))) as [Le|Gt].
       * exists n;split;[lia|rewrite V,Rmax_right by exact Le;reflexivity].
       * exists j;split;[lia|rewrite V,Rmax_left by lra;exact Attained]. }
 destruct (All W (le_n W)) as [[Zero _]|[_ Max]];[lia|exact Max].
Qed.

(** ** The source's words *)
Definition online_tail_word tail (E:Z->Z) v M S := match tail with
  | OsQuotient approximate=>tail_quotient approximate (E (policy_subtract v M)) S
  | OsReciprocal approximate exp_first=>tail_reciprocal approximate exp_first (E (policy_subtract v M)) S
  | OsLogSumExp _=>row_lse_output M S
  | OsLogShifted=>row_log_softmax_output v M S
  | OsLogTotal _=>tail_log_total v M S end.
Lemma online_add_commutative : forall x y,policy_add x y=policy_add y x.
Proof. intros x y;unfold policy_add,policy_binary;rewrite compute_add_commutative;reflexivity. Qed.

Ltac online_step := match goal with
  | |- context[os_apply ?iw (FloatBinary Binary32 NearestEven ?o) [three_word ?x;three_word ?y]]=>
    let A:=fresh "A" in let V:=fresh "V" in
    destruct (online_apply_binary iw o x y ltac:(assumption) ltac:(assumption)) as [A V];rewrite A;clear A
  | |- context[os_apply ?iw (FloatSoftwareUnary (online_kernel_exp ?e)) [three_word ?x]]=>
    let A:=fresh "A" in let V:=fresh "V" in
    destruct (online_apply_exp iw e x ltac:(assumption)) as [A V];rewrite A;clear A
  | |- context[os_apply ?iw (FloatSoftwareUnary SoftwareFP32LogApproxV1) [three_word ?x]]=>
    let A:=fresh "A" in let V:=fresh "V" in
    destruct (online_apply_log iw x ltac:(assumption)) as [A V];rewrite A;clear A end.

Lemma online_eval_sum : forall iw plan carry e acc M v,floating_raw_valid Binary32 acc -> floating_raw_valid Binary32 M ->
 floating_raw_valid Binary32 v ->
 online_source_eval iw plan (Some acc) (Some M) v (os_sum_expr carry (online_kernel_exp e) (os_input plan) (os_maximum plan))=
  Some (policy_add acc (online_softmax_exp_word e (policy_subtract v M))) /\
 floating_raw_valid Binary32 (policy_add acc (online_softmax_exp_word e (policy_subtract v M))).
Proof.
 intros iw plan carry e acc M v A Mv V.
 unfold online_source_eval,os_sum_expr,os_exp_expr,os_binary.
 destruct carry;cbn [os_eval online_environment option_map];rewrite !Nat.eqb_refl;cbn [option_map];
  repeat online_step;fold policy_subtract;(split;[|]).
 - reflexivity.
 - assumption.
 - cbn;f_equal;apply online_add_commutative.
 - change (policy_binary ComputeAdd (online_softmax_exp_word e (policy_binary ComputeSubtract v M)) acc) with
    (policy_add (online_softmax_exp_word e (policy_subtract v M)) acc) in *.
   rewrite online_add_commutative;assumption.
Qed.

Lemma online_one_valid : floating_raw_valid Binary32 os_one.
Proof. unfold floating_raw_valid,os_one;cbn;lia. Qed.
Lemma online_eval_tail : forall iw plan tail e S M v,floating_raw_valid Binary32 S -> floating_raw_valid Binary32 M ->
 floating_raw_valid Binary32 v ->
 online_source_eval iw plan (Some S) (Some M) v (os_tail_expr tail (online_kernel_exp e) (os_input plan) (os_maximum plan))=
  Some (online_tail_word tail (online_softmax_exp_word e) v M S).
Proof.
 intros iw plan tail e S M v Sv Mv V;pose proof online_one_valid as One.
 unfold online_source_eval,os_tail_expr,os_exp_expr,os_lse_expr,os_log_expr,os_word,os_binary.
 destruct tail as [approximate|approximate exp_first|max_first| |max_first];cbn [online_tail_word].
 - replace (os_divide approximate) with (OsBinary (if approximate then FloatSoftwareBinary SoftwareFP32DivApproxV1
     else FloatBinary Binary32 NearestEven ComputeDivide) : os_source->os_source->os_source) by (destruct approximate;reflexivity).
   cbn [os_eval online_environment option_map];rewrite !Nat.eqb_refl;cbn [option_map].
   repeat online_step.
   rewrite (proj1 (online_apply_divide iw approximate _ S ltac:(eassumption) Sv));reflexivity.
 - replace (os_divide approximate) with (OsBinary (if approximate then FloatSoftwareBinary SoftwareFP32DivApproxV1
     else FloatBinary Binary32 NearestEven ComputeDivide) : os_source->os_source->os_source) by (destruct approximate;reflexivity).
   destruct (online_apply_divide iw approximate os_one S One Sv) as [Divide DivideValid].
   destruct exp_first;cbn [os_eval online_environment option_map];rewrite !Nat.eqb_refl;cbn [option_map];
    rewrite (online_apply_constant iw os_one One),Divide;repeat online_step;reflexivity.
 - destruct max_first;cbn [os_eval online_environment option_map];rewrite ?Nat.eqb_refl;cbn [option_map];
    repeat online_step;cbn [online_word three_word];apply f_equal;first [apply online_add_commutative|reflexivity].
 - cbn [os_eval online_environment option_map];rewrite !Nat.eqb_refl;cbn [option_map];repeat online_step;reflexivity.
 - destruct max_first;cbn [os_eval online_environment option_map];rewrite !Nat.eqb_refl;cbn [option_map];
    repeat online_step;cbn [online_word three_word];apply f_equal;unfold tail_log_total,row_lse_output;
    first [reflexivity|rewrite (online_add_commutative (policy_log S) M);reflexivity].
Qed.

Definition online_valid_row W (x:nat->Z) := forall i,(i<W)%nat->floating_raw_valid Binary32 (x i).
Theorem online_source_words : forall iw plan maximum total value e W x i,
 online_valid_row W x -> (i<W)%nat -> shuffle_seed (os_seed plan) ->
 os_row_seed maximum=os_word (os_seed plan) -> os_row_step maximum=os_max_expr (os_max plan) (os_input plan) ->
 os_row_seed total=os_word 0 ->
 os_row_step total=os_sum_expr (os_carry_first plan) (online_kernel_exp e) (os_input plan) (os_maximum plan) ->
 value=os_tail_expr (os_tail_form plan) (online_kernel_exp e) (os_input plan) (os_maximum plan) ->
 let M:=online_max_fold (os_max plan) (os_seed plan) W x in
 online_source_output iw plan maximum total value W x i=
  Some (online_tail_word (os_tail_form plan) (online_softmax_exp_word e) (x i) M
   (three_total_at (online_softmax_exp_word e) W x M)).
Proof.
 intros iw plan maximum total value e W x i Valid I Seed MaxSeed MaxStep SumSeed SumStep Value M.
 assert (SeedValid:floating_raw_valid Binary32 (os_seed plan)).
 { destruct Seed as [->| ->];unfold floating_raw_valid,policy_negative_infinity,shuffle_lowest;cbn;lia. }
 assert (Max:forall n,(n<=W)%nat->
  online_source_fold iw plan None x (os_row_seed maximum) (os_row_step maximum) n=
   Some (online_max_fold (os_max plan) (os_seed plan) n x) /\
  floating_raw_valid Binary32 (online_max_fold (os_max plan) (os_seed plan) n x)).
 { induction n as [|n IH];intros N;cbn [online_source_fold online_max_fold].
   - rewrite MaxSeed;unfold online_source_eval,os_word;cbn [os_eval].
     rewrite (online_apply_constant iw _ SeedValid);split;[reflexivity|exact SeedValid].
   - destruct (IH ltac:(lia)) as [-> AV];rewrite MaxStep.
     split;[apply online_eval_max;[exact AV|apply Valid;lia]|apply online_max_step_valid;[exact AV|apply Valid;lia]]. }
 destruct (Max W (le_n W)) as [MaxWord MValid];fold M in MaxWord,MValid.
 assert (Sum:forall n,(n<=W)%nat->
  online_source_fold iw plan (Some M) x (os_row_seed total) (os_row_step total) n=
   Some (policy_fold_add 0%Z n (three_term (online_softmax_exp_word e) x M)) /\
  floating_raw_valid Binary32 (policy_fold_add 0%Z n (three_term (online_softmax_exp_word e) x M))).
 { assert (ZeroValid:floating_raw_valid Binary32 0%Z) by (unfold floating_raw_valid;cbn;lia).
   induction n as [|n IH];intros N;cbn [online_source_fold policy_fold_add].
   - rewrite SumSeed;unfold online_source_eval,os_word;cbn [os_eval].
     rewrite (online_apply_constant iw _ ZeroValid);split;[reflexivity|exact ZeroValid].
   - destruct (IH ltac:(lia)) as [-> AV];rewrite SumStep.
     apply online_eval_sum;[exact AV|exact MValid|apply Valid;lia]. }
 destruct (Sum W (le_n W)) as [SumWord SValid].
 unfold online_source_output;rewrite MaxWord,SumWord,Value.
 apply online_eval_tail;[exact SValid|exact MValid|apply Valid;exact I].
Qed.

(** ** The kernel's words *)
(** Every softmax source gets [exp~ (x - M) * (1 / S)]; the logarithmic tails keep the source's form. *)
Definition online_kernel_tail tail := match tail with
  | OsQuotient _ | OsReciprocal _ _=>OsReciprocal false true | other=>other end.
(** The word that a thread of lane [lane] computes for element [i]. *)
Definition online_kernel_word plan s x lane i :=
 let T:=os_steps s in let L:=os_lanes s in let R:=os_warps s in let k:=os_rounds s in
 online_tail_word (online_kernel_tail (os_tail_form plan)) policy_exp (x i)
  (shuffle_maximum (os_seed plan) T L R k x lane) (shuffle_total (os_seed plan) T L R k x lane).

(** The relation of a kernel word [c] and a source word [r] on a finite row, with maximum and sum words
    [(Mc, Sc)] and [(Mr, Sr)] and loads [cc], [cr]. *)
Definition online_kernel_comparison tail eps W x i kappa cc cr Mc Sc Mr Sr c r : Prop :=
 match tail with
 | OsQuotient _ | OsReciprocal _ _=>
  let rc:=row_relative policy_exp_relative cc in let ac:=row_absolute policy_exp_relative cc in
  let rr:=tail_relative eps cr in let ar:=tail_absolute eps cr in
  rc<=rr /\ ac<=ar /\ policy_finite c /\ policy_finite r /\
  Rabs (fp32_word_real c-row_exact W x i)<=rc*row_exact W x i+ac /\
  Rabs (fp32_word_real r-row_exact W x i)<=rr*row_exact W x i+ar /\
  Rabs (fp32_word_real c-fp32_word_real r)<=(rc+rr)*row_exact W x i+(ac+ar)
 | OsLogSumExp _=>row_log_comparison false W x i Mc Sc Mr Sr kappa cc cr /\
   c=row_log_output false (x i) Mc Sc /\ r=row_log_output false (x i) Mr Sr
 | OsLogShifted=>row_log_comparison true W x i Mc Sc Mr Sr kappa cc cr /\
   c=row_log_output true (x i) Mc Sc /\ r=row_log_output true (x i) Mr Sr
 | OsLogTotal _=>
  Rabs (fp32_word_real (x i)-fp32_word_real Mr)<=85070591730234615865843651857942052864 ->
  let y:=policy_log_softmax W (policy_row_values x) i in let l:=policy_lse W (policy_row_values x) in
  let bound:=fun load=>fp32_u*Rabs y+(1+fp32_u)*(fp32_u*Rabs l+(1+fp32_u)*row_log_error kappa load) in
  bound cc<=bound cr /\ policy_finite c /\ policy_finite r /\
  Rabs (fp32_word_real c-y)<=bound cc /\ Rabs (fp32_word_real r-y)<=bound cr /\
  Rabs (fp32_word_real c-fp32_word_real r)<=bound cc+bound cr end.

Lemma online_maximum_same : forall W x M N,row_maximum W x M -> row_maximum W x N -> fp32_word_real M=fp32_word_real N.
Proof.
 intros W x M N [_ [BM [i [I AM]]]] [_ [BN [j [J AN]]]];pose proof (BM j J);pose proof (BN i I);lra.
Qed.

Theorem online_kernel_comparison_holds : forall tail e W x i kappa cc cr Mc Sc Mr Sr,
 let eps:=online_softmax_exp_epsilon e in let E:=online_softmax_exp_word e in
 row_finite W x -> (i<W)%nat -> INR W<=1099511627776 -> cc<=cr ->
 row_sum_budget W x Mc Sc kappa cc -> row_sum_budget W x Mr Sr kappa cr ->
 online_kernel_comparison tail eps W x i kappa cc cr Mc Sc Mr Sr
  (online_tail_word (online_kernel_tail tail) policy_exp (x i) Mc Sc) (online_tail_word tail E (x i) Mr Sr).
Proof.
 intros tail e W x i kappa cc cr Mc Sc Mr Sr eps E Finite I Width Order Cand Ref.
 pose proof policy_u_range as U.
 pose proof Ref as [_ [_ [K0 [Load _]]]].
 assert (Contract:softmax_exp_contract E eps) by apply online_softmax_exp_contract.
 assert (Eps:0<=policy_exp_relative<=eps).
 { unfold eps;destruct e;cbn;unfold policy_exp_relative,software_exp_relative;lra. }
 destruct (online_softmax_relative_monotone policy_exp_relative eps cc cr Eps ltac:(lra)) as [RelOrder AbsOrder].
 assert (Softmax:forall r,(policy_finite r /\
   Rabs (fp32_word_real r-row_exact W x i)<=tail_relative eps cr*row_exact W x i+tail_absolute eps cr) ->
  let rc:=row_relative policy_exp_relative cc in let ac:=row_absolute policy_exp_relative cc in
  let rr:=tail_relative eps cr in let ar:=tail_absolute eps cr in let c:=row_output policy_exp x Mc Sc i in
  rc<=rr /\ ac<=ar /\ policy_finite c /\ policy_finite r /\
  Rabs (fp32_word_real c-row_exact W x i)<=rc*row_exact W x i+ac /\
  Rabs (fp32_word_real r-row_exact W x i)<=rr*row_exact W x i+ar /\
  Rabs (fp32_word_real c-fp32_word_real r)<=(rc+rr)*row_exact W x i+(ac+ar)).
 { intros r [RF RB] rc ac rr ar c.
   destruct (row_sum_budget_softmax policy_exp policy_exp_relative W x Mc Sc kappa cc i approx_exp_contract Finite I Cand)
    as [CF CB].
   fold c in CF,CB.
   assert (Abs0:0<=row_absolute eps cr).
   { unfold row_absolute.
     assert (0<=(1+fp32_u)^2*(1+eps)/(1-cr)) by (apply row_le_div;[lra|rewrite Rmult_0_l;cbn [pow];nra]).
     assert (0<=fp32_u/((1-fp32_u)*(27182/10000))) by (unfold Rdiv;apply Rmult_le_pos;[lra|left;apply Rinv_0_lt_compat;nra]).
     pose proof (Rmult_le_pos _ _ H H0);lra. }
   split;[unfold rc,rr,tail_relative;lra|split;[unfold ac,ar,tail_absolute;lra|]].
   split;[exact CF|split;[exact RF|split;[exact CB|split;[exact RB|]]]].
   pose proof (policy_abs_sub_triangle (fp32_word_real c) (row_exact W x i) (fp32_word_real r)) as Tri.
   rewrite (Rabs_minus_sym (row_exact W x i)) in Tri.
   change (Rabs (fp32_word_real r-row_exact W x i)<=rr*row_exact W x i+ar) in RB.
   change (Rabs (fp32_word_real c-row_exact W x i)<=rc*row_exact W x i+ac) in CB.
   rewrite Rmult_plus_distr_r;lra. }
 destruct (tail_softmax_bound E eps W x Mr Sr kappa cr i Contract Finite I Ref Width) as [Quotient Reciprocal].
 destruct tail as [approximate|approximate exp_first|max_first| |max_first];
  cbn beta iota delta [online_kernel_comparison online_kernel_tail online_tail_word].
 - exact (Softmax _ (Quotient approximate)).
 - exact (Softmax _ (Reciprocal approximate exp_first)).
 - split;[exact (row_log_refines false W x i Mc Sc Mr Sr kappa cc cr Finite I Cand Ref Order)|split;reflexivity].
 - split;[exact (row_log_refines true W x i Mc Sc Mr Sr kappa cc cr Finite I Cand Ref Order)|split;reflexivity].
 - intros Range y l bound.
   destruct (tail_log_total_bound W x Mr Sr kappa cr i Finite I Ref Range) as [RF RB].
   rewrite <-(online_maximum_same W x Mc Mr (proj1 Cand) (proj1 Ref)) in Range.
   destruct (tail_log_total_bound W x Mc Sc kappa cc i Finite I Cand Range) as [CF CB].
   assert (Log:row_log_error kappa cc<=row_log_error kappa cr).
   { unfold row_log_error;assert (/(1-cc)<=/(1-cr)) by (apply Rinv_le_contravar;lra);nra. }
   split;[unfold bound;apply Rplus_le_compat_l,Rmult_le_compat_l;[lra|apply Rplus_le_compat_l,Rmult_le_compat_l;lra]|].
   split;[exact CF|split;[exact RF|split;[exact CB|split;[exact RB|]]]].
   pose proof (policy_abs_sub_triangle (fp32_word_real (tail_log_total (x i) Mc Sc)) y (fp32_word_real (tail_log_total (x i) Mr Sr))) as Tri.
   rewrite (Rabs_minus_sym y) in Tri.
   change (Rabs (fp32_word_real (tail_log_total (x i) Mr Sr)-y)<=bound cr) in RB.
   change (Rabs (fp32_word_real (tail_log_total (x i) Mc Sc)-y)<=bound cc) in CB;lra.
Qed.

(** ** Rows of [-inf] *)
Lemma online_negative_infinity_source : forall form e seed W x,shuffle_seed seed -> (0<W)%nat ->
 special_negative_infinity_row W x ->
 online_max_fold form seed W x=seed /\
 three_total_at (online_softmax_exp_word e) W x seed=shuffle_infinite_total seed.
Proof.
 intros form e seed W x Seed W0 All.
 assert (Step:online_max_step form seed policy_negative_infinity=seed).
 { destruct Seed as [->| ->];destruct form;vm_compute;reflexivity. }
 assert (Term:forall j,(j<W)%nat->three_term (online_softmax_exp_word e) x seed j=shuffle_infinite_total seed).
 { intros j J;unfold three_term;rewrite All by exact J.
   destruct Seed as [->| ->];destruct e;vm_compute;reflexivity. }
 split.
 - assert (Fold:forall n,(n<=W)%nat->online_max_fold form seed n x=seed);[|apply Fold;lia].
   induction n as [|n IH];intros N;cbn [online_max_fold];[reflexivity|].
   rewrite IH by lia;rewrite All by lia;exact Step.
 - unfold three_total_at;destruct Seed as [->| ->].
   + apply (special_add_nan W _ W0);exact Term.
   + apply (special_add_zero W);exact Term.
Qed.
(** The common result: NaN, except that a logsumexp from [-FLT_MAX] gives [-inf]. *)
Definition online_infinite_word tail seed := match tail with
  | OsLogSumExp _=>if Z.eqb seed shuffle_lowest then policy_negative_infinity else special_nan | _=>special_nan end.
Lemma online_infinite_words : forall tail e seed,shuffle_seed seed ->
 online_tail_word tail (online_softmax_exp_word e) policy_negative_infinity seed (shuffle_infinite_total seed)=
  online_infinite_word tail seed /\
 online_tail_word (online_kernel_tail tail) policy_exp policy_negative_infinity seed (shuffle_infinite_total seed)=
  online_infinite_word tail seed.
Proof.
 intros tail e seed [->| ->];destruct tail as [[]|[] []|[]| |[]],e;split;vm_compute;reflexivity.
Qed.

(** ** The accepted kernel *)
Definition online_kernel_facts target prog slice retained natives q values entries plan s text tree : Prop :=
 online_softmax_validate q=OnlineAccepted tree /\
 os_accepted target slice (Z.to_nat (request_rows q)) (Z.to_nat (request_width q)) plan /\
 os_tail_kind (os_tail_form plan)=online_kernel_kind (request_kind q) /\
 os_exponential plan=online_kernel_exp (request_exp q) /\
 os_steps s=tree_steps tree /\ os_lanes s=tree_lanes tree /\ os_warps s=tree_rows2 tree /\
 (2^os_rounds s)%nat=tree_width2 tree /\ os_scheduleb (Z.to_nat (request_width q)) s=true /\
 program_subgraph_liveness_check target prog (os_discarded plan) retained=true /\
 online_native_dead prog (os_discarded plan) natives=true /\
 os_caller_check target plan retained values entries=true /\
 os_nwp_emit target (online_kernel_header tree) plan s=Some text.
Theorem online_softmax_kernel_sound : forall target prog slice retained natives q values entries plan s text,
 online_softmax_kernel target prog slice retained natives q values entries=OnlineKernel plan s text ->
 exists tree,online_kernel_facts target prog slice retained natives q values entries plan s text tree.
Proof.
 intros target prog slice retained natives q values entries plan s text Accepted;unfold online_softmax_kernel in Accepted.
 destruct (online_softmax_validate q) as [tree|] eqn:Tree;[|discriminate].
 cbv zeta in Accepted.
 destruct (os_bind target slice (Z.to_nat (request_rows q)) (Z.to_nat (request_width q))) as [bound|] eqn:Bound;[|discriminate].
 destruct (os_kind_eqb (os_tail_kind (os_tail_form bound)) (online_kernel_kind (request_kind q))) eqn:Kind;cbn [negb] in Accepted;[|discriminate].
 destruct (online_exp_matches (request_exp q) (os_exponential bound)) eqn:Exp;cbn [negb] in Accepted;[|discriminate].
 destruct (online_kernel_schedule tree (Z.to_nat (request_width q))) as [schedule|] eqn:Schedule;[|discriminate].
 destruct (program_subgraph_liveness_check target prog (os_discarded bound) retained) eqn:Live;cbn [andb negb] in Accepted;[|discriminate].
 destruct (online_native_dead prog (os_discarded bound) natives) eqn:Native;cbn [andb negb] in Accepted;[|discriminate].
 destruct (os_caller_check target bound retained values entries) eqn:Caller;cbn [negb] in Accepted;[|discriminate].
 destruct (os_nwp_emit target (online_kernel_header tree) bound schedule) as [emitted|] eqn:Emitted;[|discriminate].
 injection Accepted as <- <- <-.
 unfold online_kernel_schedule in Schedule.
 destruct (find (fun k=>Nat.eqb (2^k) (tree_width2 tree)) (seq 0 6)) as [k|] eqn:Rounds;[|discriminate].
 apply find_some in Rounds as [_ Rounds];apply Nat.eqb_eq in Rounds.
 match type of Schedule with (if ?c then _ else _)=_=>destruct c eqn:Fits;[|discriminate] end.
 injection Schedule as <-.
 exists tree;unfold online_kernel_facts;cbn [os_steps os_lanes os_warps os_rounds].
 repeat (split;[first [reflexivity|assumption|apply os_bind_sound;assumption
  |destruct (os_tail_kind (os_tail_form bound)),(request_kind q);cbn in Kind|-*;first [reflexivity|discriminate]
  |destruct (request_exp q),(os_exponential bound);cbn in Exp|-*;first [reflexivity|discriminate]]|]).
 exact Emitted.
Qed.

Theorem online_softmax_kernel_refines : forall target prog slice retained natives q values entries plan s text,
 online_softmax_kernel target prog slice retained natives q values entries=OnlineKernel plan s text ->
 let T:=os_steps s in let L:=os_lanes s in let R:=os_warps s in let k:=os_rounds s in
 let W:=online_width T L R (2^k) in
 let E:=online_softmax_exp_word (request_exp q) in let eps:=online_softmax_exp_epsilon (request_exp q) in
 Z.of_nat W=request_width q /\ os_width plan=W /\
 exists tree maximum total value,
  online_kernel_facts target prog slice retained natives q values entries plan s text tree /\
  (exists first second rest normalize activity,slice=first::second::rest /\
    os_fold_stage target first (os_rows plan) W=Some maximum /\ os_fold_stage target second (os_rows plan) W=Some total /\
    rest=match normalize with Some stage=>[stage] | None=>[] end /\
    os_result target normalize (os_rows plan) W total=Some (value,os_output plan,os_sum plan,activity)) /\
  let kappa:=tree_kappa tree in
  forall iw x i lane,online_valid_row W x -> (i<W)%nat -> (lane<2^k)%nat ->
  let c:=online_kernel_word plan s x lane i in
  let Mr:=online_max_fold (os_max plan) (os_seed plan) W x in
  exists r,online_source_output iw plan maximum total value W x i=Some r /\
   (row_finite W x -> online_kernel_comparison (os_tail_form plan) eps W x i (INR kappa)
     (online_load T L R (2^k) kappa) (three_load eps W kappa)
     (shuffle_maximum (os_seed plan) T L R k x lane) (shuffle_total (os_seed plan) T L R k x lane)
     Mr (three_total_at E W x Mr) c r) /\
   (special_negative_infinity_row W x ->
     c=online_infinite_word (os_tail_form plan) (os_seed plan) /\ r=online_infinite_word (os_tail_form plan) (os_seed plan)).
Proof.
 intros target prog slice retained natives q values entries plan s text Accepted T L R k W E eps.
 destruct (online_softmax_kernel_sound _ _ _ _ _ _ _ _ _ _ _ Accepted) as [tree Facts].
 pose proof Facts as [Tree [Source [Kind [Exp [St [Sl [Sr [Sw [Fits _]]]]]]]]].
 destruct (online_softmax_validate_sound q tree Tree) as [Width [_ [T0 [L0 [R0 [W0 [LT [RW [Kappa [Load [Ref Env]]]]]]]]]]].
 rewrite <-St,<-Sl,<-Sr,<-Sw in *;fold T L R k in Width,T0,L0,R0,W0,LT,RW,Kappa,Load,Ref,Env.
 fold W in Width,Kappa,Ref,Env;fold eps in Ref,Env.
 assert (WNat:Z.to_nat (request_width q)=W) by (rewrite <-Width;apply Nat2Z.id).
 rewrite WNat in Source.
 destruct Source as (first & second & normalize & maximum & total & value & activity & Slice & Rows & WidthPlan & _ & W1 &
  FirstStage & SecondStage & _ & MaxSeed & Seed & MaxStep & _ & SumSeed & SumStep & _ & Result & Value & _).
 split;[exact Width|split;[exact WidthPlan|]].
 exists tree,maximum,total,value;split;[exact Facts|split].
 { exists first,second,(match normalize with Some stage=>[stage] | None=>[] end),normalize,activity.
   rewrite Rows;repeat split;assumption. }
 intros kappa iw x i lane Valid I Lane c Mr.
 assert (SeedFact:shuffle_seed (os_seed plan)) by (destruct Seed as [->| ->];[left|right];reflexivity).
 rewrite Exp in SumStep,Value.
 exists (online_tail_word (os_tail_form plan) E (x i) Mr (three_total_at E W x Mr)).
 split;[exact (online_source_words iw plan maximum total value (request_exp q) W x i Valid I SeedFact MaxSeed MaxStep
  SumSeed SumStep Value)|split].
 - intros Finite.
   assert (WCount:INR W<=1099511627776).
   { rewrite INR_IZR_INZ;apply IZR_le.
     assert (Split:Z.of_nat W=(Z.of_nat (L*T)*Z.of_nat (R*2^k))%Z).
     { unfold W,online_width,online_columns;rewrite <-Nat2Z.inj_mul;f_equal;ring. }
     rewrite Split;change 1099511627776%Z with (1048576*1048576)%Z;apply Z.mul_le_mono_nonneg;lia. }
   apply (online_kernel_comparison_holds (os_tail_form plan) (request_exp q) W x i (INR kappa) _ _ _ _ _ _ Finite I WCount Env).
   + exact (shuffle_sum_budget (os_seed plan) T L R k kappa x lane SeedFact Lane T0 L0 R0 LT RW Kappa Load Finite).
   + exact (three_sum_budget_at E eps W kappa x Mr (online_softmax_exp_contract (request_exp q)) W1 Kappa Ref Finite
      (online_max_fold_exact (os_max plan) (os_seed plan) W x SeedFact W1 Finite)).
 - intros All.
   destruct (online_negative_infinity_source (os_max plan) (request_exp q) (os_seed plan) W x SeedFact W1 All) as [SM SS].
   destruct (shuffle_negative_infinity_row (os_seed plan) T L R k x lane SeedFact Lane T0 L0 R0 All) as [CM CS].
   destruct (online_infinite_words (os_tail_form plan) (request_exp q) (os_seed plan) SeedFact) as [Source Kernel].
   unfold c,online_kernel_word;fold T L R k;rewrite CM,CS,(All i I);split;[exact Kernel|].
   unfold Mr;rewrite SM;unfold E;rewrite SS;exact Source.
Qed.

(** What the emitted geometry and the registered launch check give at every later launch: the block and
    shared memory fit, the active rows stay inside the buffers and are the rows the source stages visit,
    the input is readable, the output is writable and does not overlap it, and no retained stage or native
    launch uses the dropped buffers. The printed row-loop literal [Z.to_nat (os_inner plan)] is exact. *)
Theorem online_softmax_kernel_launch : forall target prog slice retained natives q values entries plan s text,
 online_softmax_kernel target prog slice retained natives q values entries=OnlineKernel plan s text ->
 (os_block s<=1024)%nat /\ (os_shared_bytes s<=256)%nat /\
 (Z.to_nat (os_inner plan)<=os_rows plan)%nat /\ Z.of_nat (Z.to_nat (os_inner plan))=os_inner plan /\
 (forall call position buffer scratch,In call natives -> In position (psc_reads call) \/ In position (psc_writes call) ->
   nth_error (psc_args call) position=Some (StageBufferArg buffer) -> In scratch (os_discarded plan) ->
   buffers_disjointb prog scratch buffer=true) /\
 forall values' entries',os_caller_check target plan retained values' entries'=true ->
 (exists outer,wgn_bound_index values' (os_outer plan)=Some outer /\
   (0<=outer*os_inner plan<=Z.of_nat (os_rows plan))%Z /\
   forall argument factor,In (argument,factor) (os_activities plan) ->
    exists bound,wgn_bound_index values' argument=Some bound /\
     (bound*factor=outer*os_inner plan*Z.of_nat (os_width plan))%Z) /\
 (exists input output,
   wgn_view_bytes entries' values' (os_input plan) (os_rows plan*os_width plan)=Some input /\
   wgn_view_bytes entries' values' (os_output plan) (os_output_words plan)=Some output /\
   wgn_ranges_separate output input=true) /\
 os_permitted allocation_readable entries' values' (os_input plan)=true /\
 os_permitted allocation_writable entries' values' (os_output plan)=true /\
 (forall scratch stage binding,In scratch (os_discarded plan) -> In stage retained ->
   In binding (pipeline_arguments _ stage) -> gr_dead_binding values' entries' scratch binding=true).
Proof.
 intros target prog slice retained natives q values entries plan s text Accepted.
 destruct (online_softmax_kernel_sound _ _ _ _ _ _ _ _ _ _ _ Accepted) as [tree Facts].
 destruct Facts as [_ [Source [_ [_ [_ [_ [_ [_ [Fits [_ [Native _]]]]]]]]]]].
 destruct (os_schedule_fits _ _ Fits) as [Block [Shared _]].
 assert (Inner:(1<=os_inner plan<=Z.of_nat (os_rows plan))%Z).
 { destruct Source as (first & second & normalize & maximum & total & value & activity & _ & Rows & _ & _ & _ & First &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ->).
   rewrite Rows;exact (os_fold_stage_inner _ _ _ _ _ First). }
 split;[exact Block|split;[exact Shared|split;[lia|split;[apply Z2Nat.id;lia|split]]]].
 { intros call position buffer scratch Call Used Argument Dropped.
   unfold online_native_dead in Native;rewrite forallb_forall in Native;specialize (Native _ Call).
   rewrite forallb_forall in Native;specialize (Native buffer);rewrite forallb_forall in Native;apply Native;[|exact Dropped].
   apply in_flat_map;exists position;split;[apply in_or_app;exact Used|rewrite Argument;left;reflexivity]. }
 intros values' entries' Checked.
 split;[exact (os_caller_active_rows _ _ _ _ _ Checked)|split;[exact (os_caller_separate _ _ _ _ _ Checked)|]].
 destruct (os_caller_access _ _ _ _ _ Checked) as [Readable Writable].
 split;[exact Readable|split;[exact Writable|]].
 intros scratch stage binding Private Retained Used.
 exact (os_caller_scratch_dead _ _ _ _ _ _ _ _ Checked Private Retained Used).
Qed.
