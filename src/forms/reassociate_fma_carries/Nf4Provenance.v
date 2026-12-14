(** * Premised FP32 operand provenance for NF4-style dequantization folds.
    When every trailing FMA multiplies a premised FP32 activation load by
    the FP32 product of a [FloatSelect]-tree over unit-interval FP32 constants
    and a premised FP32 scale load, every observed term word pair is finite
    with product norm at most [2^(Bs + Bx + 298)]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Lra Reals.Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingCompute FloatingNumericalBudget
  FloatingOps RuntimeBinding RuntimeTypes RuntimeMemory ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref AccessEvents KernelArguments LaunchContext.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge FloatingUnits HalfDotScalar.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame RegionComparison.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax FoldSteps Observer Provenance.
Import ListNotations.
Open Scope Z_scope.

(** ** Static check *)
Definition unit_f32_wordb (raw:Z) : bool :=
  match floating_finite_units Binary32 raw with
  | Some u => Z.leb (Z.abs u) (2^149)
  | None => false end.

Definition nf4_const_word (instrs:list structured_instruction) (id:nat) : option Z :=
  match fma_defining instrs id with
  | Some (FloatConstant Binary32 raw, []) => Some raw
  | _ => None end.

Fixpoint nf4_select_treeb (fuel:nat) (root_instrs term_instrs:list structured_instruction) (id:nat) : bool :=
  match fuel with
  | O => false
  | S fuel' =>
      match nf4_const_word root_instrs id with
      | Some raw => unit_f32_wordb raw
      | None =>
          match nf4_const_word term_instrs id with
          | Some raw => unit_f32_wordb raw
          | None =>
              match fma_defined_byb term_instrs id (FloatSelect Binary32) with
              | Some [_; yes; no] =>
                  nf4_select_treeb fuel' root_instrs term_instrs yes &&
                  nf4_select_treeb fuel' root_instrs term_instrs no
              | _ => false
              end
          end
      end
  end.

Fixpoint nf4_load_view (instrs:list structured_instruction) (id:nat) : option nat :=
  match instrs with
  | [] => None
  | LoadInstruction result view [_] :: rest =>
      if Nat.eqb result id then Some view else nf4_load_view rest id
  | _ :: rest => nf4_load_view rest id
  end.

Definition nf4_load_view_in_block_or_term (shape:fma_source_shape) (id:nat) : option nat :=
  match nf4_load_view (shape_block_prefix shape) id with
  | Some v => Some v
  | None => nf4_load_view (shape_term_prefix shape) id
  end.

Definition nf4_opt_nat_eqb (o:option nat) (v:nat) : bool :=
  match o with Some x => Nat.eqb x v | None => false end.

Fixpoint nf4_find_premise (params:list parameter) (premises:list value_premise) (view:nat) : option value_premise :=
  match premises with
  | [] => None
  | p :: rest =>
      match nth_error params (premise_argument p) with
      | Some (id, FloatingMemrefType Binary32 _) =>
          if Nat.eqb id view then Some p else nf4_find_premise params rest view
      | _ => nf4_find_premise params rest view
      end
  end.

Definition nf4_pair_okb (shape:fma_source_shape) (scale_view act_view:nat) (l r:nat) : bool :=
  nf4_opt_nat_eqb (nf4_load_view (shape_term_prefix shape) l) act_view &&
  match fma_defined_byb (shape_term_prefix shape) r fma_multiply with
  | Some [sel; sc] =>
      nf4_select_treeb 32 (shape_prefix shape) (shape_term_prefix shape) sel &&
      nf4_opt_nat_eqb (nf4_load_view_in_block_or_term shape sc) scale_view
  | _ => false
  end.

Definition nf4_provenanceb (params:list parameter) (premises:list value_premise) (shape:fma_source_shape) : option (Z * Z) :=
  match shape_term_fmas shape with
  | [] => None
  | (_, l0, r0) :: _ =>
      match nf4_load_view (shape_term_prefix shape) l0,
            fma_defined_byb (shape_term_prefix shape) r0 fma_multiply with
      | Some act_view, Some [_; sc0] =>
          match nf4_load_view_in_block_or_term shape sc0 with
          | Some scale_view =>
              match nf4_find_premise params premises scale_view,
                    nf4_find_premise params premises act_view with
              | Some ps, Some px =>
                  let Bs := premise_magnitude_power ps in
                  let Bx := premise_magnitude_power px in
                  if (0 <=? Bs) && (Bs <=? 64) && (0 <=? Bx) && (Bx <=? 64) && (Bs + Bx <=? 106) &&
                     forallb (fun '(_, l, r) => nf4_pair_okb shape scale_view act_view l r) (shape_term_fmas shape)
                  then Some (Bs, Bx) else None
              | _, _ => None
              end
          | None => None
          end
      | _, _ => None
      end
  end.

(** ** Numeric lemmas *)
Lemma unit_f32_word_real : forall raw u,
  floating_finite_units Binary32 raw = Some u ->
  Z.abs u <= 2^149 ->
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 raw)) <= 1)%R.
Proof.
  intros raw u Hu Hle.
  destruct (finite_units_reference Binary32 raw u Hu) as [_ Real].
  rewrite Real;change (floating_unit_exponent Binary32) with (-149).
  rewrite Rabs_mult,<- abs_IZR,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
  apply Rle_trans with (bpow radix2 149 * bpow radix2 (-149))%R.
  - apply Rmult_le_compat_r;[apply bpow_ge_0|].
    rewrite <- (IZR_Zpower radix2 149) by lia;apply IZR_le;exact Hle.
  - rewrite <- bpow_plus;change (149 + -149) with 0;cbn [bpow];lra.
Qed.

Lemma premised_f32_word_real : forall B raw u,
  0 <= B ->
  floating_finite_units Binary32 raw = Some u ->
  Z.abs u < 2^(B + 149) ->
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 raw)) <= bpow radix2 B)%R.
Proof.
  intros B raw u HB Hu Hlt.
  destruct (finite_units_reference Binary32 raw u Hu) as [_ Real].
  rewrite Real;change (floating_unit_exponent Binary32) with (-149).
  rewrite Rabs_mult,<- abs_IZR,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
  apply Rle_trans with (bpow radix2 (B + 149) * bpow radix2 (-149))%R.
  - apply Rmult_le_compat_r;[apply bpow_ge_0|].
    rewrite <- (IZR_Zpower radix2 (B + 149)) by lia;apply IZR_le;cbn [radix_val radix2];lia.
  - rewrite <- bpow_plus;replace (B + 149 + -149) with B by lia;lra.
Qed.

Theorem fp32_unit_scaled_product : forall B x y product ux uy,
  0 <= B <= 64 ->
  floating_finite_units Binary32 x = Some ux -> Z.abs ux <= 2^149 ->
  floating_finite_units Binary32 y = Some uy -> Z.abs uy < 2^(B + 149) ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply x y = Some product ->
  exists up, floating_finite_units Binary32 product = Some up /\ Z.abs up <= 2^(B + 149).
Proof.
  intros B x y product ux uy HB Hx Hux Hy Huy Prod.
  pose proof (unit_f32_word_real x ux Hx Hux) as Rx.
  pose proof (premised_f32_word_real B y uy (proj1 HB) Hy Huy) as Ry.
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Prod.
  pose proof (floating_binary_valid _ _ _ _ _ _ Prod) as Valid.
  apply floating_binary_decoded in Prod.
  set (X := reference_from_bits Binary32 x) in *;set (Y := reference_from_bits Binary32 y) in *.
  assert (Exact : (Rabs (reference_real Binary32 X * reference_real Binary32 Y) <= bpow radix2 B)%R).
  { rewrite Rabs_mult;replace (bpow radix2 B) with (1 * bpow radix2 B)%R by ring.
    apply Rmult_le_compat;try apply Rabs_pos;assumption. }
  pose proof (fp32_round_bound _ _ Exact ltac:(lia)) as Round.
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive Binary32) (reference_precision_bounded Binary32)
    (fun _ _ => reference_nan Binary32) (reference_mode NearestEven) X Y) as C.
  rewrite Rlt_bool_true in C.
  - destruct C as [Real [Fin _]].
    assert (FinX : reference_finite Binary32 X = true) by exact (proj1 (finite_units_reference _ _ _ Hx)).
    assert (FinY : reference_finite Binary32 Y = true) by exact (proj1 (finite_units_reference _ _ _ Hy)).
    assert (FinP : reference_finite Binary32 (reference_from_bits Binary32 product) = true).
    { rewrite Prod;unfold reference_binary,reference_finite in *;rewrite Fin,FinX,FinY;reflexivity. }
    destruct (finite_units_complete Binary32 product Valid FinP) as [up Hup].
    exists up;split;[exact Hup|].
    apply (finite_units_magnitude product up B ltac:(lia) Hup).
    rewrite Prod;unfold reference_real at 1;unfold reference_binary;rewrite Real;exact Round.
  - eapply Rle_lt_trans;[exact Round|apply bpow_lt;change (reference_emax Binary32) with 128;lia].
Qed.

(** ** Dynamic soundness for loads, selects, and products *)
Lemma nf4_load_view_in : forall instrs id view,
  nf4_load_view instrs id = Some view ->
  exists idx, In (LoadInstruction id view [idx]) instrs.
Proof.
  induction instrs as [|instr rest IH];intros id view H;cbn in H;[discriminate|].
  destruct instr;try (destruct (IH _ _ H) as [idx Hi];exists idx;right;exact Hi).
  destruct indices as [|idx [|]];try (destruct (IH _ _ H) as [i Hi];exists i;right;exact Hi).
  destruct (Nat.eqb result id) eqn:E.
  - apply Nat.eqb_eq in E;inversion H;subst;exists idx;left;reflexivity.
  - destruct (IH _ _ H) as [i Hi];exists i;right;exact Hi.
Qed.

Lemma load_instruction_step : forall iw cfg context fuel run r view idx env memory next state,
  eval_instruction_in_context iw cfg context fuel run (LoadInstruction r view [idx]) env memory = Returned (next, state) ->
  exists view_val idx_val loaded,
    env view = Some view_val /\
    lookup_scalars env [idx] = Returned [idx_val] /\
    eval_runtime_memref_load iw cfg (execution_access_context context) memory view_val [idx_val] = Returned loaded /\
    next r = Some loaded /\ state = memory.
Proof.
  intros iw cfg context fuel run r view idx env memory next state H.
  unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_runtime_view env view) as [v0| | | |] eqn:V;cbn [bind_execution] in H;try discriminate.
  assert (Hv0 : env view = Some v0).
  { unfold lookup_runtime_view in V;destruct (env view) as [[|mv| |f mv]|] eqn:Ev;try discriminate;inversion V;reflexivity. }
  destruct (lookup_scalars env [idx]) as [args| | | |] eqn:L;cbn [bind_execution] in H;try discriminate.
  assert (Hargs : exists idx_val, args = [idx_val]).
  { cbn [lookup_scalars] in L;destruct (env idx) as [[iv| | |]|];try discriminate;inversion L;eexists;reflexivity. }
  destruct Hargs as [idx_val ->].
  destruct (eval_runtime_memref_load iw cfg (execution_access_context context) memory v0 [idx_val]) as [loaded| | | |] eqn:Ld;
    cbn [bind_execution] in H;try discriminate.
  unfold bind_fresh in H;destruct (env r);cbn [bind_execution] in H;[discriminate|].
  inversion H;subst;exists v0,idx_val,loaded;repeat split;try assumption.
  cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.

Lemma prefix_load_binding : forall instrs fuel iw cfg context env memory remaining local final r view idx,
  forallb readonly_instructionb instrs = true ->
  eval_instruction_prefix fuel iw cfg context instrs env memory = Returned (remaining, (local, final)) ->
  In (LoadInstruction r view [idx]) instrs ->
  exists view_val idx_val loaded,
    local view = Some view_val /\
    eval_runtime_memref_load iw cfg (execution_access_context context) memory view_val [idx_val] = Returned loaded /\
    local r = Some loaded.
Proof.
  induction instrs as [|instr following IH];intros fuel iw cfg context env memory remaining local final r view idx Ro E I;[destruct I|].
  cbn [forallb] in Ro;apply andb_true_iff in Ro as [RoI RoF].
  cbn [eval_instruction_prefix] in E.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in E;try discriminate.
  destruct fuel as [|rest];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context) instr env memory)
    as [[next state]| | | |] eqn:Estep;cbn [bind_execution] in E;try discriminate.
  pose proof (readonly_instruction_memory _ _ _ _ _ _ _ _ _ _ RoI
    (fun ex ts body e m vs s Hr He => readonly_region_memory _ _ _ _ _ _ _ _ _ _ _ Hr He) Estep) as SameM;subst state.
  destruct I as [->|I];[|eapply IH;eassumption].
  destruct (load_instruction_step _ _ _ _ _ _ _ _ _ _ _ _ Estep) as [vv [iv [ld [Hv [_ [Hld [Hr _]]]]]]].
  assert (P : existing_bindings_preserved next local) by (intros id held H;eapply instruction_prefix_preserves_existing;eassumption).
  exists vv,iv,ld;repeat split;[apply P;eapply structured_instruction_preserves_existing;eassumption|exact Hld|apply P;exact Hr].
Qed.

Lemma nf4_find_premise_spec : forall params premises view p,
  nf4_find_premise params premises view = Some p ->
  In p premises /\ exists constraints, nth_error params (premise_argument p) = Some (view, FloatingMemrefType Binary32 constraints).
Proof.
  intros params;induction premises as [|p rest IH];intros view found H;cbn in H;[discriminate|].
  destruct (nth_error params (premise_argument p)) as [[id [| | |f c]]|] eqn:Nth;
    try (destruct (IH _ _ H) as [Hi Hn];split;[right;exact Hi|exact Hn]).
  destruct f;try (destruct (IH _ _ H) as [Hi Hn];split;[right;exact Hi|exact Hn]).
  destruct (Nat.eqb id view) eqn:E.
  - apply Nat.eqb_eq in E;inversion H;subst;split;[left;reflexivity|exists c;exact Nth].
  - destruct (IH _ _ H) as [Hi Hn];split;[right;exact Hi|exact Hn].
Qed.

Lemma premised_load_word : forall iw cfg context memory values params arguments premises env r view p w,
  attach_arguments params values = Returned arguments ->
  NoDup (map fst params) ->
  value_premises_valid iw cfg (execution_access_context context) memory values premises ->
  In p premises ->
  (exists constraints, nth_error params (premise_argument p) = Some (view, FloatingMemrefType Binary32 constraints)) ->
  existing_bindings_preserved (argument_environment arguments) env ->
  (exists vv iv ld, env view = Some vv /\
    eval_runtime_memref_load iw cfg (execution_access_context context) memory vv [iv] = Returned ld /\
    env r = Some ld) ->
  env r = Some (fp32_binding w) ->
  exists u, floating_finite_units Binary32 w = Some u /\ Z.abs u < 2^(premise_magnitude_power p + 149).
Proof.
  intros iw cfg context memory values params arguments premises env r view p w
    Attach Distinct Valid InP [constraints Nth] Pres [vv [iv [ld [Hv [Hld Hr]]]]] Hw.
  unfold value_premises_valid in Valid;rewrite Forall_forall in Valid;destruct (Valid p InP) as [mview [ArgView WordOk]].
  unfold argument_view in ArgView.
  destruct (nth_error values (premise_argument p)) as [argval|] eqn:NthVal;[|discriminate].
  assert (ArgBind : argument_environment arguments view = Some argval).
  { clear Valid WordOk ArgView Pres Hv Hld Hr Hw.
    revert values arguments Attach Distinct Nth NthVal;generalize (premise_argument p) as pos.
    induction params as [|[hd ty] rest IH];intros pos values arguments Attach Distinct Nth NthVal;
      [destruct pos;discriminate|].
    destruct values as [|val more];cbn in Attach;[discriminate|].
    destruct (attach_arguments rest more) as [tail| | | |] eqn:Tail;cbn [bind_execution] in Attach;try discriminate.
    injection Attach as <-;inversion Distinct as [|? ? Abs Rest];subst.
    destruct pos as [|pos];cbn in Nth,NthVal.
    - injection Nth as <- _;injection NthVal as <-;unfold argument_environment;cbn;rewrite Nat.eqb_refl;reflexivity.
    - unfold argument_environment in *;cbn.
      destruct (Nat.eqb view hd) eqn:E.
      + apply Nat.eqb_eq in E;subst;exfalso;apply Abs;apply nth_error_In in Nth;apply in_map_iff;
        exists (hd, FloatingMemrefType Binary32 constraints);split;[reflexivity|exact Nth].
      + exact (IH pos more tail Tail Rest Nth NthVal). }
  pose proof (Pres _ _ ArgBind) as EnvV;rewrite EnvV in Hv;injection Hv as <-.
  rewrite Hw in Hr;injection Hr as <-.
  assert (Harg : argval = FloatingMemrefBinding Binary32 mview).
  { destruct argval as [|mv| |f mv];try discriminate;injection ArgView as <-.
    - unfold eval_runtime_memref_load,erase_access,traced_runtime_memref_load in Hld.
      destruct (runtime_view_check _);[|discriminate];cbn in Hld.
      destruct (traced_memref_load _ _ _ _ _ _) as [[val ev]| | | |];cbn in Hld;discriminate.
    - destruct f;try reflexivity;
      (unfold eval_runtime_memref_load,erase_access,traced_runtime_memref_load in Hld;
       destruct (runtime_view_check _);[|discriminate];cbn in Hld;
       destruct (traced_memref_load _ _ _ _ _ _) as [[val ev]| | | |];cbn in Hld;try discriminate;
       destruct val as [|];discriminate). }
  subst argval.
  destruct iv as [it iv|it].
  - destruct it.
    + unfold eval_runtime_memref_load,erase_access,traced_runtime_memref_load in Hld.
      destruct (runtime_view_check _);[|discriminate];cbn in Hld.
      unfold traced_memref_load in Hld;destruct (eval_memref_load _ _ _ _ _ _) as [ld0| | | |] eqn:Em;try discriminate;
      destruct (memref_load_success _ _ _ _ _ _ _ Em) as [off [Res _]];unfold resolve_memref_access in Res;cbn in Res;discriminate.
    + assert (PW : premise_word iw cfg (execution_access_context context) memory mview iv = Some w)
        by (unfold premise_word;rewrite Hld;reflexivity).
      specialize (WordOk iv w PW);unfold value_premise_wordb in WordOk.
      destruct (floating_finite_units Binary32 w) as [u|] eqn:Hu;[|discriminate].
      apply Z.ltb_lt in WordOk;exists u;split;[reflexivity|exact WordOk].
  - unfold eval_runtime_memref_load,erase_access,traced_runtime_memref_load in Hld.
    destruct (runtime_view_check _);[|discriminate];cbn in Hld.
    unfold traced_memref_load in Hld;destruct (eval_memref_load _ _ _ _ _ _) as [ld0| | | |] eqn:Em;try discriminate;
    destruct (memref_load_success _ _ _ _ _ _ _ Em) as [off [Res _]];unfold resolve_memref_access in Res;cbn in Res;discriminate.
Qed.

Lemma nf4_const_word_in : forall instrs id raw,
  nf4_const_word instrs id = Some raw ->
  In (FloatingInstruction id (FloatConstant Binary32 raw) []) instrs.
Proof.
  intros instrs id raw H;unfold nf4_const_word in H.
  destruct (fma_defining instrs id) as [[op args]|] eqn:D;[|discriminate].
  destruct op;try discriminate;destruct format;try discriminate;destruct args;try discriminate.
  injection H as <-;exact (fma_defining_in _ _ _ _ D).
Qed.

Lemma nf4_const_eval : forall hw iw raw val,
  eval_floating_in hw iw (FloatConstant Binary32 raw) [] = Returned val ->
  val = fp32_binding raw.
Proof.
  intros hw iw raw val H;unfold eval_floating_in in H;cbn [eval_floating_hardware] in H.
  unfold eval_floating,eval_floating_payload in H;cbn in H.
  destruct (floating_raw_validb Binary32 raw);cbn in H;[|discriminate].
  inversion H;reflexivity.
Qed.

Lemma nf4_select_eval : forall hw iw cond yes no val,
  eval_floating_in hw iw (FloatSelect Binary32) [cond; yes; no] = Returned val ->
  val = yes \/ val = no \/ val = FloatingBinding (FloatPoison Binary32).
Proof.
  intros hw iw cond yes no val H;unfold eval_floating_in in H;cbn [eval_floating_hardware] in H.
  apply eval_floating_payload_returned in H.
  destruct cond as [[cw cv|cw]| | |];cbn [eval_floating_payload] in H;inversion H;subst;
    try (right;right;reflexivity);destruct (cv =? 0);[right;left;reflexivity|left;reflexivity].
Qed.

Lemma lookup_triple : forall env a b c values,
  lookup_bindings env [a; b; c] = Returned values ->
  exists va vb vc, env a = Some va /\ env b = Some vb /\ env c = Some vc /\ values = [va; vb; vc].
Proof.
  intros env a b c values L;cbn in L.
  destruct (env a) as [va|];[|discriminate].
  destruct (env b) as [vb|];cbn in L;[|discriminate].
  destruct (env c) as [vc|];cbn in L;[|discriminate].
  inversion L;subst;exists va,vb,vc;repeat split.
Qed.

Lemma nf4_select_tree_bound : forall fuel iw cfg context root_fuel term_fuel root_instrs term_instrs
    arg_env root_env term_env after_term m0 r1 m2 r3 m3 m4 id w,
  nf4_select_treeb fuel root_instrs term_instrs id = true ->
  eval_instruction_prefix root_fuel iw cfg context root_instrs arg_env m0 = Returned (r1, (root_env, m2)) ->
  existing_bindings_preserved root_env term_env ->
  eval_instruction_prefix term_fuel iw cfg context term_instrs term_env m3 = Returned (r3, (after_term, m4)) ->
  after_term id = Some (fp32_binding w) ->
  exists u, floating_finite_units Binary32 w = Some u /\ Z.abs u <= 2^149.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context root_fuel term_fuel root_instrs term_instrs
    arg_env root_env term_env after_term m0 r1 m2 r3 m3 m4 id w Check Root Pres Term Hw;cbn [nf4_select_treeb] in Check;[discriminate|].
  destruct (nf4_const_word root_instrs id) as [raw|] eqn:CR.
  - apply nf4_const_word_in in CR.
    destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Root CR) as [vs [val [Lv [Ev Br]]]].
    cbn in Lv;inversion Lv;subst vs.
    apply nf4_const_eval in Ev;subst val.
    pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Term _ _ (Pres _ _ Br)) as Hw'.
    rewrite Hw in Hw';injection Hw' as <-.
    unfold unit_f32_wordb in Check;destruct (floating_finite_units Binary32 w) as [u|];[|discriminate].
    apply Z.leb_le in Check;exists u;split;[reflexivity|exact Check].
  - destruct (nf4_const_word term_instrs id) as [raw|] eqn:CT.
    + apply nf4_const_word_in in CT.
      destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Term CT) as [vs [val [Lv [Ev Bt]]]].
      cbn in Lv;inversion Lv;subst vs.
      apply nf4_const_eval in Ev;subst val.
      rewrite Hw in Bt;injection Bt as <-.
      unfold unit_f32_wordb in Check;destruct (floating_finite_units Binary32 w) as [u|];[|discriminate].
      apply Z.leb_le in Check;exists u;split;[reflexivity|exact Check].
    + destruct (fma_defined_byb term_instrs id (FloatSelect Binary32)) as [[|cond [|yes [|no [|]]]]|] eqn:DS;try discriminate.
      apply andb_true_iff in Check as [Cyes Cno].
      apply fma_defined_by_in in DS.
      destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Term DS) as [vs [val [Lv [Ev Bt]]]].
      destruct (lookup_triple _ _ _ _ _ Lv) as [vc [vy [vn [Hc [Hy [Hn ->]]]]]].
      rewrite Hw in Bt;injection Bt as <-.
      destruct (nf4_select_eval _ _ _ _ _ _ Ev) as [<-|[<-|Hp]].
      * eapply IH;[exact Cyes|exact Root|exact Pres|exact Term|exact Hy].
      * eapply IH;[exact Cno|exact Root|exact Pres|exact Term|exact Hn].
      * unfold fp32_binding in Hp;discriminate.
Qed.

Lemma nf4_multiply_eval : forall hw iw x y w,
  eval_floating_in hw iw fma_multiply [x; y] = Returned (fp32_binding w) ->
  exists wx wy, x = fp32_binding wx /\ y = fp32_binding wy /\
    floating_compute_binary Binary32 NearestEven ComputeMultiply wx wy = Some w.
Proof.
  intros hw iw x y w H;unfold fma_multiply,eval_floating_in in H;cbn [eval_floating_hardware] in H.
  pose proof H as Htyp;unfold eval_floating in Htyp.
  destruct (floating_operation_check _ && runtime_arguments_check iw (floating_operation_operands _) [x; y]) eqn:Chk;[|discriminate].
  apply andb_true_iff in Chk as [_ Args];cbn [floating_operation_operands runtime_arguments_check] in Args.
  apply andb_true_iff in Args as [Ax Args];apply andb_true_iff in Args as [Ay _].
  apply eval_floating_payload_returned in H.
  destruct x as [| |[fx wx|fx]|];cbn in Ax,H;try (unfold fp32_binding in H;discriminate).
  destruct y as [| |[fy wy|fy]|];cbn in Ay,H;try (unfold fp32_binding in H;discriminate).
  apply andb_true_iff in Ax as [Fx _];apply floating_format_eqb_spec in Fx;subst fx.
  apply andb_true_iff in Ay as [Fy _];apply floating_format_eqb_spec in Fy;subst fy.
  cbn [floating_raw_outcome] in H.
  destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply wx wy) as [prod|] eqn:P;try discriminate.
  inversion H;subst;exists wx,wy;repeat split;exact P.
Qed.

Theorem observed_block_nf4_provenance : forall iw cfg context root_fuel fuel shape params premises values arguments
    root_env setup_env memory r0 m0 b terms Bs Bx,
  nf4_provenanceb params premises shape = Some (Bs, Bx) ->
  forallb readonly_instructionb (shape_block_prefix shape) = true ->
  forallb readonly_instructionb (shape_term_prefix shape) = true ->
  attach_arguments params values = Returned arguments ->
  NoDup (map fst params) ->
  value_premises_valid iw cfg (execution_access_context context) memory values premises ->
  eval_instruction_prefix root_fuel iw cfg context (shape_prefix shape) (argument_environment arguments) memory = Returned (r0, (root_env, m0)) ->
  existing_bindings_preserved root_env setup_env ->
  fma_observe_block iw cfg context fuel shape setup_env memory b = Returned terms ->
  0 <= Bs <= 64 /\ 0 <= Bx <= 64 /\ Bs + Bx <= 106 /\
  forall x y, In (x, y) terms -> forall a c, x = fp32_binding a -> y = fp32_binding c ->
    term_finiteb (a, c) = true /\ Z.abs (term_product (a, c)) <= 2^(Bs + Bx + 298).
Proof.
  intros iw cfg context root_fuel fuel shape params premises values arguments
    root_env setup_env memory r0 m0 b terms Bs Bx Check RoB RoT Attach Distinct Valid Root Pres Observe.
  unfold nf4_provenanceb in Check.
  destruct (shape_term_fmas shape) as [|[[n0 l0] r0'] fmas_rest] eqn:HF;[discriminate|].
  destruct (nf4_load_view (shape_term_prefix shape) l0) as [act_view|];[|discriminate].
  destruct (fma_defined_byb (shape_term_prefix shape) r0' fma_multiply) as [[|sel0 [|sc0 [|]]]|];try discriminate.
  destruct (nf4_load_view_in_block_or_term shape sc0) as [scale_view|];[|discriminate].
  destruct (nf4_find_premise params premises scale_view) as [ps|] eqn:Fps;[|discriminate].
  destruct (nf4_find_premise params premises act_view) as [px|] eqn:Fpx;[|discriminate].
  destruct (((0 <=? premise_magnitude_power ps) && (premise_magnitude_power ps <=? 64) &&
    (0 <=? premise_magnitude_power px) && (premise_magnitude_power px <=? 64) &&
    (premise_magnitude_power ps + premise_magnitude_power px <=? 106)) &&
    forallb (fun '(_, l, r) => nf4_pair_okb shape scale_view act_view l r) ((n0, l0, r0') :: fmas_rest)) eqn:Cond;[|discriminate].
  injection Check as <- <-.
  repeat rewrite andb_true_iff in Cond.
  destruct Cond as [[[[[Bs0 Bs64] Bx0] Bx64] Bsum] AllPairs].
  apply Z.leb_le in Bs0,Bs64,Bx0,Bx64,Bsum.
  split;[lia|];split;[lia|];split;[lia|].
  intros x0 y0 I wa wc -> ->.
  destruct (nf4_find_premise_spec _ _ _ _ Fps) as [InPs NthPs].
  destruct (nf4_find_premise_spec _ _ _ _ Fpx) as [InPx NthPx].
  unfold fma_observe_block in Observe.
  destruct (bind_runtime_values _ _ _) as [local| | | |] eqn:BindB;cbn [bind_execution] in Observe;try discriminate.
  destruct (eval_instruction_prefix _ _ _ _ _ local memory) as [[r1 [after_block m1]]| | | |] eqn:Block;
    cbn [bind_execution] in Observe;try discriminate.
  destruct (fma_loop_bounds iw after_block (shape_sub shape)) as [[[lower upper] step]| | | |];
    cbn [bind_execution] in Observe;try discriminate.
  destruct (fma_collect_in _ _ _ _ _ _ _ Observe I) as [sub [part [Sub In]]].
  destruct (observe_sub_term _ _ _ _ _ _ _ _ _ _ _ Sub In) as [term_env [r2 [after_term [m2 [next [l [r [InF [BindT [Term [Hx Hy]]]]]]]]]]].
  rewrite HF in InF;rewrite forallb_forall in AllPairs;specialize (AllPairs _ InF);cbn in AllPairs.
  unfold nf4_pair_okb in AllPairs;apply andb_true_iff in AllPairs as [ActOk MulOk].
  destruct (nf4_load_view (shape_term_prefix shape) l) as [av|] eqn:LdA;[|discriminate].
  cbn [nf4_opt_nat_eqb] in ActOk;apply Nat.eqb_eq in ActOk;subst av.
  destruct (fma_defined_byb (shape_term_prefix shape) r fma_multiply) as [[|sel [|sc [|]]]|] eqn:DM;try discriminate.
  apply andb_true_iff in MulOk as [SelOk ScOk].
  assert (PresRootTerm : existing_bindings_preserved root_env term_env).
  { intros id v Hv;eapply bind_runtime_values_preserves_existing;[exact BindT|].
    eapply instruction_prefix_preserves_existing;[exact Block|].
    eapply bind_runtime_values_preserves_existing;[exact BindB|exact (Pres _ _ Hv)]. }
  assert (PresArgAfter : existing_bindings_preserved (argument_environment arguments) after_term).
  { intros id v Hv;eapply instruction_prefix_preserves_existing;[exact Term|].
    apply PresRootTerm;eapply instruction_prefix_preserves_existing;[exact Root|exact Hv]. }
  (* Activation load bound *)
  destruct (nf4_load_view_in _ _ _ LdA) as [idxA InLdA].
  pose proof (prefix_load_binding _ _ _ _ _ _ _ _ _ _ _ _ _ RoT Term InLdA) as LoadA.
  destruct (premised_load_word _ _ _ _ _ _ _ _ _ _ _ _ _ Attach Distinct Valid InPx NthPx PresArgAfter LoadA Hx)
    as [ua [Hua Bua]].
  (* Multiply decomposition *)
  apply fma_defined_by_in in DM.
  destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Term DM) as [vs [val [Lv [Ev Bt]]]].
  destruct (lookup_pair _ _ _ _ Lv) as [vsel [vsc [Hsel [Hsc ->]]]].
  rewrite Hy in Bt;injection Bt as <-.
  destruct (nf4_multiply_eval _ _ _ _ _ Ev) as [wsel [wsc [-> [-> Prod]]]].
  (* Select tree bound *)
  destruct (nf4_select_tree_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SelOk Root PresRootTerm Term Hsel)
    as [usel [Husel Busel]].
  (* Scale load bound *)
  assert (LoadSc : exists vv iv ld, after_term scale_view = Some vv /\
    eval_runtime_memref_load iw cfg (execution_access_context context) memory vv [iv] = Returned ld /\
    after_term sc = Some ld).
  { unfold nf4_load_view_in_block_or_term in ScOk.
    destruct (nf4_load_view (shape_block_prefix shape) sc) as [sv|] eqn:LdSB.
    - cbn [nf4_opt_nat_eqb] in ScOk;apply Nat.eqb_eq in ScOk;subst sv.
      destruct (nf4_load_view_in _ _ _ LdSB) as [idxS InLdS].
      destruct (prefix_load_binding _ _ _ _ _ _ _ _ _ _ _ _ _ RoB Block InLdS) as [vv [iv [ld [Hv [Hld Hr]]]]].
      exists vv,iv,ld;split;
        [eapply instruction_prefix_preserves_existing;[exact Term|eapply bind_runtime_values_preserves_existing;[exact BindT|exact Hv]]
        |split;[exact Hld|eapply instruction_prefix_preserves_existing;[exact Term|eapply bind_runtime_values_preserves_existing;[exact BindT|exact Hr]]]].
    - destruct (nf4_load_view (shape_term_prefix shape) sc) as [sv|] eqn:LdST;[|discriminate].
      cbn [nf4_opt_nat_eqb] in ScOk;apply Nat.eqb_eq in ScOk;subst sv.
      destruct (nf4_load_view_in _ _ _ LdST) as [idxS InLdS].
      exact (prefix_load_binding _ _ _ _ _ _ _ _ _ _ _ _ _ RoT Term InLdS). }
  destruct (premised_load_word _ _ _ _ _ _ _ _ _ _ _ _ _ Attach Distinct Valid InPs NthPs PresArgAfter LoadSc Hsc)
    as [usc [Husc Busc]].
  (* Product bound *)
  destruct (fp32_unit_scaled_product (premise_magnitude_power ps) wsel wsc wc usel usc ltac:(lia) Husel Busel Husc Busc Prod)
    as [uc [Huc Buc]].
  split.
  - unfold term_finiteb;cbn [fst snd];rewrite Hua,Huc;reflexivity.
  - unfold term_product;cbn [fst snd];rewrite Hua,Huc,Z.abs_mul.
    replace (2^(premise_magnitude_power ps + premise_magnitude_power px + 298))
      with (2^(premise_magnitude_power px + 149) * 2^(premise_magnitude_power ps + 149))
      by (rewrite <- Z.pow_add_r by lia;f_equal;lia).
    apply Z.mul_le_mono_nonneg;try apply Z.abs_nonneg;lia.
Qed.

