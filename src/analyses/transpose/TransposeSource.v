(** * The accepted decoded transpose source (#470) and its execution.

    root constants (zero, one, P, C*P, the unit 1, C, +0.0);
    for r < rows { batch = r / P; pixel = r % P; base = batch * (C*P); wbase = pixel * 1; obase = r * C;
      for c < C {
        v = for t < 1 iter_args(acc = +0.0) {
          rowv = c * P; local = rowv + wbase; addr = base + local; x = input[addr]; yield x }
        outidx = obase + c; output[outidx] = v } }

    Row [r = b*P + p] of the output is pixel [p] of image [b]; column [c] is channel [c]: the source writes the
    NHWC word [(b*P + p)*C + c] from the NCHW word [(b*C + c)*P + p], bitwise (nothing is computed on the word).

    The rounded form ([tt_rounded]) follows the load with the seven-instruction [tf32-rna/v1] graph of the TF32
    templates ([tc_rna_template]: bitcast, magnitude, NaN test, add half a unit, keep mask, NaN select, bitcast)
    and yields the rounded word: the source writes [tf32_rna_word] of the NCHW word, the rounded NHWC layout of
    the TF32 convolutions in one exact stage.

    The decomposition reuses [warp_fold_syntax] and the Conv1d identities [tc_ids] (#366): the row prefix is
    exactly [tc_row_template] with [OC = P], [TERMS = 1] and [LOUT = C], so [tc_row_prefix] evaluates it. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory TransposeTiles.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl StructuredEquality.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue SubgroupCallerViews
 SubgroupContractInputs SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch
 WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourcePrefix
 Tf32SourceKernel Tf32SourceEvent Tf32SourceValues.
Import ListNotations.
Open Scope nat_scope.

(** The shape [tt_shape] and the transposed index [tt_input_index] are those of spec/machine/TransposeTiles.v. *)

(** ** Template *)
Definition tt_body_template syntax ids :=
  [ScalarInstruction (tid_rowv ids) (tc_index_op Mul) [wf_column syntax;tid_oc ids];
   ScalarInstruction (tid_local ids) (tc_index_op Add) [tid_rowv ids;tid_wbase ids];
   ScalarInstruction (tid_addr ids) (tc_index_op Add) [tid_base ids;tid_local ids];
   LoadInstruction (tid_x ids) (tid_input ids) [tid_addr ids]].
(** The rounded form: the [tf32-rna/v1] graph on the loaded word, after the load. *)
Definition tt_rna_template ids :=
  tc_rna_template ids (tid_x ids) (tid_xb ids) (tid_xm ids) (tid_xn ids) (tid_xa ids) (tid_xk ids) (tid_xs ids) (tid_xr ids).
Definition tt_body_template_of (rounded:bool) syntax ids :=
  tt_body_template syntax ids ++ (if rounded then tt_rna_template ids else []).
Definition tt_yield_of (rounded:bool) ids := if rounded then tid_xr ids else tid_x ids.
(** Proposal: identities by position ([tid_oc] is [P], [tid_terms] the unit, [tid_lout] is [C]); the fields the
    template does not use are 0. *)
Definition tt_propose syntax : tc_ids :=
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  {|tid_oc:=tc_operand (row_at 0) 1;tid_len:=0;tid_bstride:=tc_operand (row_at 2) 1;
    tid_lout:=tc_operand (row_at 4) 1;tid_terms:=tc_operand (row_at 3) 1;tid_kw:=0;
    tid_mag:=tc_operand (at_ 5) 1;tid_inf:=tc_operand (at_ 6) 1;tid_half:=tc_operand (at_ 7) 1;
    tid_keep:=tc_operand (at_ 8) 1;tid_nan:=tc_operand (at_ 9) 1;
    tid_input:=tc_view (at_ 3);tid_weight:=0;
    tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 2);
    tid_wbase:=tc_result (row_at 3);tid_obase:=tc_result (row_at 4);
    tid_ic:=0;tid_tap:=0;tid_rowv:=tc_result (at_ 0);tid_col:=0;
    tid_local:=tc_result (at_ 1);tid_addr:=tc_result (at_ 2);tid_x:=tc_result (at_ 3);tid_widx:=0;
    tid_w:=0;tid_wb:=0;tid_wm:=0;tid_wn:=0;tid_wa:=0;tid_wk:=0;tid_ws:=0;tid_wr:=0;
    tid_xb:=tc_result (at_ 4);tid_xm:=tc_result (at_ 5);tid_xn:=tc_result (at_ 6);tid_xa:=tc_result (at_ 7);
    tid_xk:=tc_result (at_ 8);tid_xs:=tc_result (at_ 9);tid_xr:=tc_result (at_ 10);tid_next:=0;
    tid_outidx:=tc_result (nth 0 (wf_tail syntax) (UnsupportedInstruction EmptyString))|}.
Definition tt_source_shape syntax ids : option tt_shape :=
  let root:=wf_root syntax in
  match tc_root_constant root (tid_oc ids) Index,tc_root_constant root (tid_lout ids) Index with
  | Some pixels,Some channels=>
    if (0<?pixels)%Z && (0<?channels)%Z then
      Some {|tt_channels:=Z.to_nat channels;tt_pixels:=Z.to_nat pixels;tt_rounded:=Nat.eqb (List.length (wf_body syntax)) 11|}
    else None
  | _,_=>None end.
Definition tt_root_ids ids := [tid_oc ids;tid_bstride ids;tid_lout ids;tid_terms ids].
Definition tt_body_results ids := [tid_rowv ids;tid_local ids;tid_addr ids;tid_x ids].
Definition tt_rna_ids ids := [tid_xb ids;tid_xm ids;tid_xn ids;tid_xa ids;tid_xk ids;tid_xs ids;tid_xr ids;
  tid_mag ids;tid_inf ids;tid_half ids;tid_keep ids;tid_nan ids].
(** The [tf32-rna/v1] constants of the rounded form, as the TF32 templates check them. *)
Definition tt_rna_constantsb root ids :=
  tc_constant_is root (tid_mag ids) (Integer W32) 2147483647 &&
  tc_constant_is root (tid_inf ids) (Integer W32) 2139095040 &&
  tc_constant_is root (tid_half ids) (Integer W32) 4096 &&
  tc_constant_is root (tid_keep ids) (Integer W32) 4294959104 &&
  tc_constant_is root (tid_nan ids) (Integer W32) 2143289344.
Definition tt_source_checkb syntax ids s :=
  let root:=wf_root syntax in
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (tt_body_template_of (tt_rounded s) syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (tc_row_template syntax ids) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax))
    [ScalarInstruction (tid_outidx ids) (tc_index_op Add) [tid_obase ids;wf_column syntax]] &&
  Nat.eqb (wf_index syntax) (tid_outidx ids) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [tt_yield_of (tt_rounded s) ids] &&
  tc_nat_listb (wf_results syntax) [wf_value syntax] &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  Nat.eqb (wf_count syntax) (wf_one syntax) &&
  tc_constant_is root (tid_oc ids) Index (tc_fast_z (tt_pixels s)) &&
  tc_constant_is root (tid_bstride ids) Index (tc_fast_z (tt_channels s*tt_pixels s)) &&
  tc_constant_is root (tid_terms ids) Index 1 &&
  tc_constant_is root (tid_lout ids) Index (tc_fast_z (tt_channels s)) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (tt_channels s)) &&
  (if tt_rounded s then tt_rna_constantsb root ids else true) &&
  tc_distinctb (tt_root_ids ids++tc_row_results ids++tt_body_results ids++(if tt_rounded s then tt_rna_ids ids else [])++
    [tid_outidx ids;tid_input ids;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
     nth 0 (wf_arguments syntax) 0;wf_value syntax;wf_rows syntax;wf_zero syntax;wf_one syntax]) &&
  tt_shape_validb s && tc_root_constantsb root.

Record tt_source_facts syntax ids s : Prop := {
  ttf_body:map tc_erase (wf_body syntax)=tt_body_template_of (tt_rounded s) syntax ids;
  ttf_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax ids;
  ttf_column:wf_column_prefix syntax=[];
  ttf_tail:map tc_erase (wf_tail syntax)=[ScalarInstruction (tid_outidx ids) (tc_index_op Add) [tid_obase ids;wf_column syntax]];
  ttf_index:wf_index syntax=tid_outidx ids;
  ttf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  ttf_yields:wf_yields syntax=[tt_yield_of (tt_rounded s) ids];
  ttf_results:wf_results syntax=[wf_value syntax];
  ttf_types:wf_types syntax=[FloatingType Binary32];
  ttf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  ttf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  ttf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  ttf_count:wf_count syntax=wf_one syntax;
  ttf_pixels:tc_constant_is (wf_root syntax) (tid_oc ids) Index (Z.of_nat (tt_pixels s))=true;
  ttf_bstride:tc_constant_is (wf_root syntax) (tid_bstride ids) Index (Z.of_nat (tt_channels s*tt_pixels s))=true;
  ttf_unit:tc_constant_is (wf_root syntax) (tid_terms ids) Index 1=true;
  ttf_lout:tc_constant_is (wf_root syntax) (tid_lout ids) Index (Z.of_nat (tt_channels s))=true;
  ttf_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tt_channels s))=true;
  ttf_rna:tt_rounded s=true -> tt_rna_constantsb (wf_root syntax) ids=true;
  ttf_shape:tt_shape_validb s=true;
  ttf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem tt_source_checkb_sound : forall syntax ids s,tt_source_checkb syntax ids s=true -> tt_source_facts syntax ids s.
Proof.
  intros syntax ids s Checked;unfold tt_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[Body Row] Column] Tail] Index] Arguments] Yields] Results] Types] Initial]
    Zero] One] Count] Pixels] Bstride] Unit] Lout] Columns] Rna] Distinct] Shape] RootConstants].
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec _ _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,Count.
  constructor;try assumption.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
  - intros Rounded;rewrite Rounded in Rna;exact Rna.
Qed.

Open Scope Z_scope.

(** ** One iteration of the fold body: the loaded input word, memory unchanged. *)
Section Iteration.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable ids:tc_ids.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

(** Peel one instruction and keep every known binding of the environment (as in [tc_iteration]). *)
Ltac tt_transport B :=
  match type of B with bind_fresh ?env _ _=Returned ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>apply (tc_fresh_keep _ _ _ _ _ _ B) in H end
  end.
Ltac tt_scalar_head E Run Run' V B :=
  let o:=fresh "o" in let O:=fresh "O" in let Rs:=fresh "Rs" in
  destruct (tc_erase_scalar_inv _ _ _ _ E) as [o [-> [O Rs]]];cbn in O,Rs;
  let f:=fresh "f" in let e:=fresh "e" in let m:=fresh "m" in let I:=fresh "I" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]];clear Run;
  let vs:=fresh "vs" in let v:=fresh "v" in let L:=fresh "L" in
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;
  cbn [lookup_scalars] in L;
  repeat match goal with H:?env ?x=Some (ScalarBinding _) |- _=>
    match type of L with context[?env x] =>rewrite H in L end end;
  cbn [bind_execution] in L;injection L as <-;
  first [apply (tc_eval_binary _ _ (match scalar_instruction o with Binary c=>c | _=>Add end)) in V;
    [|rewrite O;reflexivity|rewrite O;cbn;tauto]|idtac];
  try rewrite O in V;rewrite Rs in V;cbn [tc_binary_value] in V.
Ltac tt_finish_scalar V B H :=
  subst;pose proof (tc_fresh _ _ _ _ B) as H;tt_transport B;clear B.

Theorem tt_iteration : forall rounded syntax fuel env memory types returned final pixels base wbase j xview,
  map tc_erase (wf_body syntax)=tt_body_template_of rounded syntax ids -> wf_yields syntax=[tt_yield_of rounded ids] ->
  (rounded=true -> tc_word_constants ids env) ->
  env (tid_oc ids)=Some (ScalarBinding (Bits Index pixels)) ->
  env (tid_base ids)=Some (ScalarBinding (Bits Index base)) -> env (tid_wbase ids)=Some (ScalarBinding (Bits Index wbase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  0<=pixels -> 0<=base -> 0<=wbase -> 0<=j ->
  base+(j*pixels+wbase)<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region syntax) env memory=Returned (returned,final) ->
  returned=[FloatingBinding (FloatBits Binary32 (let word:=tc_load_word cfg context memory xview (base+(j*pixels+wbase)) in
    if rounded then tf32_rna_word word else word))] /\
  final=memory /\ floating_raw_valid Binary32 (tc_load_word cfg context memory xview (base+(j*pixels+wbase))).
Proof.
  intros rounded syntax fuel env memory types returned final pixels base wbase j xview Body Yields Constants
    Hpix Hbase Hwbase Hj Hx P0 B0 W0 J0 AddressBound Run.
  unfold wf_fold_region in Run;rewrite Yields in Run.
  unfold tt_body_template_of,tt_body_template in Body.
  destruct (wf_body syntax) as [|i0 [|i1 [|i2 [|i3 rest]]]];cbn [map app] in Body;try discriminate.
  injection Body as E0 E1 E2 E3 Rest.
  cbn [fold_right] in Run.
  assert (JP:0<=j*pixels) by nia.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  tt_scalar_head E0 Run Run1 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia).
  pose proof (tc_keeps_fresh _ _ _ _ B) as K1;tt_finish_scalar V B Hrowv.
  tt_scalar_head E1 Run1 Run2 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia).
  pose proof (tc_keeps_fresh _ _ _ _ B) as K2;tt_finish_scalar V B Hlocal.
  tt_scalar_head E2 Run2 Run3 V B.
  rewrite tc_index_value in V by (change (scalar_half Index64 Index) with 9223372036854775808;nia).
  pose proof (tc_keeps_fresh _ _ _ _ B) as K3;tt_finish_scalar V B Haddr.
  apply tc_erase_load_inv in E3;subst i3.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run3) as [f4 [e4 [m4 [_ [I Run4]]]]];clear Run3.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]];clear I.
  unfold lookup_runtime_view in Lv;rewrite Hx in Lv;injection Lv as <-.
  cbn [lookup_scalars] in Li;rewrite Haddr in Li;cbn [bind_execution] in Li;injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> ValidX];clear Ld.
  pose proof (tc_fresh _ _ _ _ B) as Hxv;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
  set (word:=tc_load_word cfg context memory xview (base+(j*pixels+wbase))) in *.
  (* the rounded form: the seven-instruction graph, then the yield of its result *)
  assert (Rounding:exists f5 e5,(if rounded then e5 (tid_xr ids)=Some (FloatingBinding (FloatBits Binary32 (tf32_rna_word word)))
      else e5 (tid_x ids)=Some (FloatingBinding (FloatBits Binary32 word))) /\
    eval_region_in_context f5 Index64 cfg context YieldExit types (RegionEnd YieldExit [tt_yield_of rounded ids]) e5 memory=
      Returned (returned,final)).
  { destruct rounded.
    - unfold tt_rna_template,tc_rna_template in Rest.
      destruct rest as [|j0 [|j1 [|j2 [|j3 [|j4 [|j5 [|j6 [|j7 rest']]]]]]]];cbn [map] in Rest;try discriminate.
      injection Rest as F0 F1 F2 F3 F4 F5 F6.
      cbn [fold_right] in Run4.
      pose proof (Constants eq_refl) as Cs.
      assert (Ck:tc_keeps env e4).
      { intros id b X;apply K4,K3,K2,K1,X. }
      destruct (tc_rna_steps cfg context ids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        F0 F1 F2 F3 F4 F5 F6 (tc_word_constants_keep _ _ _ Cs Ck) Hxv ValidX Run4) as [f5 [e5 [_ [Hr Run5]]]].
      exists f5,e5;split;[exact Hr|exact Run5].
    - destruct rest;[|discriminate].
      exists f4,e4;split;[exact Hxv|exact Run4]. }
  clear Run4.
  destruct Rounding as [f5 [e5 [Hy Run5]]].
  destruct f5 as [|f6];cbn [eval_region_in_context] in Run5;rewrite Context in Run5;cbn [bind_execution exit_eqb] in Run5;
    [discriminate|].
  unfold tt_yield_of in Run5.
  destruct rounded;cbn [lookup_bindings] in Run5;rewrite Hy in Run5;cbn [bind_execution] in Run5;
  unfold check_runtime_region_result,check_typed_region_result in Run5;cbn [bind_execution] in Run5;
  (destruct (runtime_arguments_check _ _ _);[|discriminate]);
  injection Run5 as <- <-;
  (split;[reflexivity|split;[reflexivity|exact ValidX]]).
Qed.
End Iteration.

(** ** One output event: the column region copies the input word and stores it at [obase + j]. *)
Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:tc_ids.
Variable s:tt_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tt_source_facts syntax ids s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let pixels:=Z.of_nat (tt_pixels s).

Definition tt_event_word memory xview base wbase j := tt_value s (tc_load_word cfg context memory xview (base+(j*pixels+wbase))).

Theorem tt_event_store : forall parent fuel memory after base wbase obase j xview oview,
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_oc ids)=Some (ScalarBinding (Bits Index pixels)) ->
  parent (tid_base ids)=Some (ScalarBinding (Bits Index base)) -> parent (tid_wbase ids)=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase ids)=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  (tt_rounded s=true -> tc_word_constants ids parent) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j ->
  base+(j*pixels+wbase)<scalar_half Index64 Index -> obase+j<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (tt_event_word memory xview base wbase j))).
Proof.
  intros parent fuel memory after base wbase obase j xview oview Hzero Hone Hpix Hbase Hwbase Hobase
    Hj Hinit Hx Hout Words Element Offset Strides B0 W0 O0 J0 AddressBound OutputBound Run.
  assert (P0:0<=pixels) by (unfold pixels;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (ttf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite (ttf_count _ _ _ Facts) in Fold.
  assert (OneRange:0<=1<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 1 _ _ Hzero Hone Hone OneRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (ttf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (ttf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  set (word:=tt_event_word memory xview base wbase j).
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<1 -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding ((fun _ _=>word) index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [_ [_ Keep]].
    destruct (tt_iteration cfg context ids Context (tt_rounded s) syntax _ env memory _ returned next pixels base wbase j xview
      (ttf_body _ _ _ Facts) (ttf_yields _ _ _ Facts) (fun R=>tc_word_constants_keep _ _ _ (Words R) Keep)
      (Keep _ _ Hpix) (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj)
      (Keep _ _ Hx) P0 B0 W0 J0 ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) Body)
      as [Returned [Same _]].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (WordValid:floating_raw_valid Binary32 word).
  { unfold word,tt_event_word,tt_value;destruct (tt_rounded s);[apply tf32_rna_word_valid|];apply tc_load_word_valid. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ 1 (fun _ _=>word) memory 0 0 out state
    (fun index acc _=>WordValid) BodyHyp SeedValid Loop) as [Out State].
  subst state;cbn in Out.
  rewrite (ttf_results _ _ _ Facts) in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (wf_value syntax) _) as [bound|r| |r|r] eqn:BindSum;cbn [bind_execution] in Results;try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  unfold wf_after_fold in After.
  pose proof (ttf_tail _ _ _ Facts) as Tail.
  destruct (wf_tail syntax) as [|tail0 [|]];cbn [map] in Tail;try discriminate.
  injection Tail as Tail0.
  destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
  cbn [fold_right] in After.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Store]]]]];clear After.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
  cbn [lookup_scalars] in L;rewrite (K1 _ _ Hobase),(K1 _ _ Hj) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [I End]]]]];clear Store.
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
  unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite (K2 _ _ (K1 _ _ Hout)) in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite (K2 _ _ Hsum) in I;cbn [bind_execution] in I.
  rewrite (ttf_index _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
  unfold tc_word_binding in I;cbn [bind_execution] in I.
  match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;
    cbn [bind_execution] in I;try discriminate.
  injection I as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]].
  injection Binding as <-.
  exists allocation;split;[exact Present|rewrite Final;reflexivity].
Qed.
End Event.

(** ** The complete source kernel *)
Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:tc_ids.
Variable s:tt_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tt_source_facts syntax ids s.
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (tid_input ids)=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [tid_input ids]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let pixels:=Z.of_nat (tt_pixels s).
Let lout:=Z.of_nat (tt_channels s).
Let bstride:=Z.of_nat (tt_channels s*tt_pixels s).

(** The source word of output element [idx = r*C + j]. *)
Definition tt_source_word snapshot xview (idx:nat) : Z :=
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  tt_event_word s cfg context snapshot xview (r/pixels*bstride) (r mod pixels*1) j.
Definition tt_source_payload snapshot xview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (tt_source_word snapshot xview idx).
(** Size bound: every index the source computes stays below [2^62]. *)
Definition tt_source_sizes rows := rows*bstride+pixels+rows*lout+bstride+lout<4611686018427387904.

Theorem tt_source_event_writes : forall env root snapshot schema values entries output_view xview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> tt_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) lout (tt_source_payload snapshot xview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view xview rows events memory final Contract Noalias Parameters Output
    Context Hx Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  pose proof (ttf_shape _ _ _ Facts) as Shape;unfold tt_shape_validb in Shape;apply Bool.andb_true_iff in Shape as [C0 P0].
  apply Nat.ltb_lt in C0,P0.
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (ttf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (ttf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<4611686018427387904 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (Lout0:0<lout) by (unfold lout;lia).
  assert (Pix0:0<pixels) by (unfold pixels;lia).
  assert (Bs:bstride=lout*pixels) by (unfold bstride,lout,pixels;apply Nat2Z.inj_mul).
  assert (Bs0:0<=bstride) by (rewrite Bs;apply Z.mul_nonneg_nonneg;lia).
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (ttf_zero _ _ _ Facts));reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (ttf_one _ _ _ Facts));reflexivity).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold tt_source_sizes in Sizes.
    assert (RL0:0<=row*lout) by (apply Z.mul_nonneg_nonneg;lia).
    assert (RB:row*bstride<=rows*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RLB:row*lout<=rows*lout) by (apply Z.mul_le_mono_nonneg_r;lia).
    assert (RowSmall:row*bstride+pixels*1+row*lout<scalar_half Index64 Index)
      by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (ScalarBinding (Bits Index row))).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered),Small by lia;reflexivity. }
    destruct (tc_row_prefix syntax ids context entered rowenv row pixels bstride 1 lout Context (ttf_row _ _ _ Facts) Hrow
      (KE _ _ ltac:(rewrite (Constant _ _ _ (ttf_pixels _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (ttf_bstride _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (ttf_unit _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (ttf_lout _ _ _ Facts)),Small by lia;reflexivity))
      ltac:(lia) Pix0 Bs0 ltac:(lia) Lout0 RowSmall RowEnv) as [KR [Hbase [Hwbase Hobase]]].
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
    set (parent:=wf_event_env event) in *.
    assert (Kept:tc_keeps root parent) by (intros id value Known;apply KC,KR,KE,Known).
    assert (Hj:parent (wf_column syntax)=Some (ScalarBinding (Bits Index column))).
    { rewrite (bind_fresh_lookup _ _ _ _ Capture),Small by lia;reflexivity. }
    assert (ParentParameters:parameter_environment parameters values parent)
      by (eapply parameter_environment_preserved;[intros id value Known;exact (Kept _ _ Known)|exact RootParameters]).
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParameters OutputView)
      as [actual [ParentView [Width [Offset Strides]]]].
    assert (SameOutput:actual=output_view).
    { destruct OutputAt as [ty At].
      destruct (ParentParameters _ _ _ At) as [binding [Value Known]].
      rewrite ParentView in Known;injection Known as <-.
      unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
    subst actual.
    assert (InputsApart:forall id view,In id [tid_input ids] -> env id=Some (FloatingMemrefBinding Binary32 view) ->
      view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    destruct (ttf_initial _ _ _ Facts) as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context (ttf_root _ _ _ Facts) Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    assert (WordConstants:tt_rounded s=true -> tc_word_constants ids parent).
    { intros R;pose proof (ttf_rna _ _ _ Facts R) as Rna;unfold tt_rna_constantsb in Rna.
      repeat rewrite Bool.andb_true_iff in Rna;destruct Rna as [[[[M Nf] Hh] Kp] Nn].
      constructor;apply Kept;[rewrite (Constant _ _ _ M)|rewrite (Constant _ _ _ Nf)|rewrite (Constant _ _ _ Hh)|
        rewrite (Constant _ _ _ Kp)|rewrite (Constant _ _ _ Nn)];rewrite tc_make_word_small by lia;reflexivity. }
    assert (Qb:0<=row/pixels*bstride) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos;lia|lia]).
    assert (Mt:0<=row mod pixels*1) by (pose proof (Z.mod_pos_bound row pixels Pix0);lia).
    assert (QB:row/pixels*bstride<=row*lout).
    { rewrite Bs.
      assert (D:pixels*(row/pixels)<=row) by (apply Z.mul_div_le;lia).
      replace (row/pixels*(lout*pixels)) with (lout*(pixels*(row/pixels))) by ring.
      rewrite (Z.mul_comm row lout);apply Z.mul_le_mono_nonneg_l;[lia|exact D]. }
    assert (MP:row mod pixels<pixels) by (apply Z.mod_pos_bound;lia).
    assert (OB:row*lout+column<rows*lout).
    { assert (row*lout+lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows lout ltac:(lia) ltac:(lia));lia);lia. }
    assert (CP:column*pixels<=bstride) by (rewrite Bs;apply Z.mul_le_mono_nonneg_r;lia).
    destruct (tt_event_store syntax ids s cfg context Facts Context parent (wf_event_fuel event) (wf_event_before event)
      (wf_event_after event) (row/pixels*bstride) (row mod pixels*1) (row*lout) column xview output_view
      (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ ltac:(rewrite (Constant _ _ _ (ttf_pixels _ _ _ Facts)),Small by lia;reflexivity))
      (KC _ _ Hbase) (KC _ _ Hwbase) (KC _ _ Hobase) Hj
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) ParentView WordConstants Width Offset Strides
      Qb Mt RL0 ltac:(lia)
      ltac:(fold pixels;change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) lout (tt_source_payload snapshot xview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      f_equal;f_equal.
      unfold tt_source_payload,tt_source_word;rewrite Z2Nat.id by lia.
      replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
      unfold tt_event_word;f_equal;apply (f_equal (tt_value s));apply tc_load_word_frame;exact FrameX. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*C] replaced by its
    declared source word. *)
Theorem tt_source_kernel_bytes : forall env schema values entries output_view xview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> tt_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (tt_source_payload (listed_memory entries) xview) (seq 0 (Z.to_nat (rows*lout)))
      (allocation_cells allocation))).
Proof using Facts InputView OutputView ReadViews OutputAt.
  intros env schema values entries output_view xview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Rows RowsNonnegative Sizes Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ (ttf_root _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (ttf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (ttf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  pose proof (ttf_shape _ _ _ Facts) as Shape;unfold tt_shape_validb in Shape;apply Bool.andb_true_iff in Shape as [C0 P0].
  apply Nat.ltb_lt in C0,P0.
  assert (Lout0:0<lout) by (unfold lout;lia).
  unfold tt_source_sizes in Sizes.
  assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
  assert (0<=rows*lout) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=pixels) by (unfold pixels;lia).
  assert (0<=bstride) by (unfold bstride;lia).
  assert (LoutSmall:lout<4611686018427387904) by lia.
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (ttf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (ttf_one _ _ _ Facts));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index lout))).
  { rewrite (Constant _ _ _ (ttf_columns _ _ _ Facts));unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;fold lout;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia));lia. }
  assert (ColumnsHalf:0<=lout<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,(ttf_row _ _ _ Facts);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (tt_source_event_writes env root (listed_memory entries) schema values entries output_view xview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold tt_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.

(** The source word is the input word at the transposed index ([tf32-rna/v1] of it for a rounded shape). *)
Theorem tt_source_word_index : forall snapshot xview idx,
  tt_source_word snapshot xview idx=tt_value s (tc_load_word cfg context snapshot xview (Z.of_nat (tt_input_index s idx))).
Proof.
  intros snapshot xview idx;unfold tt_source_word,tt_event_word,tt_input_index;cbv zeta.
  f_equal;f_equal.
  repeat (rewrite Nat2Z.inj_add || rewrite Nat2Z.inj_mul || rewrite Nat2Z.inj_div || rewrite Nat2Z.inj_mod).
  unfold lout,pixels,bstride;rewrite Nat2Z.inj_mul;ring.
Qed.
End Kernel.
