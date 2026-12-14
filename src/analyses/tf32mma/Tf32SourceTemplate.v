(** The accepted decoded TF32 Conv1d source (#366).

    root constants;
    for r < rows { batch = r / OC; channel = r % OC; base = batch * (IC*L);
      wbase = channel * TERMS; obase = r * LOUT;
      for j < LOUT {
        sum = for t < TERMS iter_args(acc = +0.0) {
          ic = t / KW; tap = t % KW; rowv = ic * L; col = j + tap; local = rowv + col;
          addr = base + local; x = input[addr]; widx = wbase + t; w = weight[widx];
          wr = tf32-rna/v1(w); xr = tf32-rna/v1(x);   (* bitcast, andi, cmpi ugt, addi, andi, select, bitcast *)
          next = fma(wr, xr, acc) }
        outidx = obase + j; output[outidx] = sum } }

    The decomposition reuses [warp_fold_syntax]; this module proposes the
    identities and checks every instruction exactly (scalar properties are
    erased: they only affect schema validation). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

Record tc_ids := {
  tid_oc:nat;tid_len:nat;tid_bstride:nat;tid_lout:nat;tid_terms:nat;tid_kw:nat;
  tid_mag:nat;tid_inf:nat;tid_half:nat;tid_keep:nat;tid_nan:nat;
  tid_input:nat;tid_weight:nat;
  tid_batch:nat;tid_channel:nat;tid_base:nat;tid_wbase:nat;tid_obase:nat;
  tid_ic:nat;tid_tap:nat;tid_rowv:nat;tid_col:nat;tid_local:nat;tid_addr:nat;tid_x:nat;tid_widx:nat;tid_w:nat;
  tid_wb:nat;tid_wm:nat;tid_wn:nat;tid_wa:nat;tid_wk:nat;tid_ws:nat;tid_wr:nat;
  tid_xb:nat;tid_xm:nat;tid_xn:nat;tid_xa:nat;tid_xk:nat;tid_xs:nat;tid_xr:nat;
  tid_next:nat;tid_outidx:nat}.

Definition tc_op opcode operands result : scalar_operation :=
  {|scalar_instruction:=opcode;scalar_operands:=operands;scalar_result:=result;scalar_properties:=[]|}.
Definition tc_index_op opcode := tc_op (Binary opcode) [Index;Index] Index.
Definition tc_word_op opcode := tc_op (Binary opcode) [Integer W32;Integer W32] (Integer W32).
Definition tc_ugt := tc_op (Compare UGt) [Integer W32;Integer W32] (Integer W1).
Definition tc_select := tc_op Select [Integer W1;Integer W32;Integer W32] (Integer W32).
Definition tc_erase instruction := match instruction with
  | ScalarInstruction result operation operands=>ScalarInstruction result
      (tc_op (scalar_instruction operation) (scalar_operands operation) (scalar_result operation)) operands
  | other=>other end.

Definition tc_rna_template ids loaded b m n a k sl r :=
  [FloatingInstruction b (FloatBitcast false Binary32) [loaded];
   ScalarInstruction m (tc_word_op And) [b;tid_mag ids];
   ScalarInstruction n tc_ugt [m;tid_inf ids];
   ScalarInstruction a (tc_word_op Add) [b;tid_half ids];
   ScalarInstruction k (tc_word_op And) [a;tid_keep ids];
   ScalarInstruction sl tc_select [n;tid_nan ids;k];
   FloatingInstruction r (FloatBitcast true Binary32) [sl]].
Definition tc_body_template syntax ids :=
  [ScalarInstruction (tid_ic ids) (tc_index_op DivU) [wf_induction syntax;tid_kw ids];
   ScalarInstruction (tid_tap ids) (tc_index_op RemU) [wf_induction syntax;tid_kw ids];
   ScalarInstruction (tid_rowv ids) (tc_index_op Mul) [tid_ic ids;tid_len ids];
   ScalarInstruction (tid_col ids) (tc_index_op Add) [wf_column syntax;tid_tap ids];
   ScalarInstruction (tid_local ids) (tc_index_op Add) [tid_rowv ids;tid_col ids];
   ScalarInstruction (tid_addr ids) (tc_index_op Add) [tid_base ids;tid_local ids];
   LoadInstruction (tid_x ids) (tid_input ids) [tid_addr ids];
   ScalarInstruction (tid_widx ids) (tc_index_op Add) [tid_wbase ids;wf_induction syntax];
   LoadInstruction (tid_w ids) (tid_weight ids) [tid_widx ids]]++
  tc_rna_template ids (tid_w ids) (tid_wb ids) (tid_wm ids) (tid_wn ids) (tid_wa ids) (tid_wk ids) (tid_ws ids) (tid_wr ids)++
  tc_rna_template ids (tid_x ids) (tid_xb ids) (tid_xm ids) (tid_xn ids) (tid_xa ids) (tid_xk ids) (tid_xs ids) (tid_xr ids)++
  [FloatingInstruction (tid_next ids) (FloatFMA Binary32 NearestEven) [tid_wr ids;tid_xr ids;nth 0 (wf_arguments syntax) 0]].
Definition tc_row_template syntax ids :=
  [ScalarInstruction (tid_batch ids) (tc_index_op DivU) [wf_row syntax;tid_oc ids];
   ScalarInstruction (tid_channel ids) (tc_index_op RemU) [wf_row syntax;tid_oc ids];
   ScalarInstruction (tid_base ids) (tc_index_op Mul) [tid_batch ids;tid_bstride ids];
   ScalarInstruction (tid_wbase ids) (tc_index_op Mul) [tid_channel ids;tid_terms ids];
   ScalarInstruction (tid_obase ids) (tc_index_op Mul) [wf_row syntax;tid_lout ids]].

(** Proposal: identities by position. *)
Definition tc_result instruction := match instruction with
  | ScalarInstruction result _ _ | FloatingInstruction result _ _ | LoadInstruction result _ _=>result | _=>0 end.
Definition tc_operand instruction position := match instruction with
  | ScalarInstruction _ _ operands | FloatingInstruction _ _ operands | LoadInstruction _ _ operands=>nth position operands 0
  | _=>0 end.
Definition tc_view instruction := match instruction with LoadInstruction _ view _=>view | _=>0 end.
Definition tc_propose syntax : tc_ids :=
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  {|tid_oc:=tc_operand (row_at 0) 1;tid_len:=tc_operand (at_ 2) 1;tid_bstride:=tc_operand (row_at 2) 1;
    tid_lout:=tc_operand (row_at 4) 1;tid_terms:=tc_operand (row_at 3) 1;tid_kw:=tc_operand (at_ 0) 1;
    tid_mag:=tc_operand (at_ 10) 1;tid_inf:=tc_operand (at_ 11) 1;tid_half:=tc_operand (at_ 12) 1;
    tid_keep:=tc_operand (at_ 13) 1;tid_nan:=tc_operand (at_ 14) 1;
    tid_input:=tc_view (at_ 6);tid_weight:=tc_view (at_ 8);
    tid_batch:=tc_result (row_at 0);tid_channel:=tc_result (row_at 1);tid_base:=tc_result (row_at 2);
    tid_wbase:=tc_result (row_at 3);tid_obase:=tc_result (row_at 4);
    tid_ic:=tc_result (at_ 0);tid_tap:=tc_result (at_ 1);tid_rowv:=tc_result (at_ 2);tid_col:=tc_result (at_ 3);
    tid_local:=tc_result (at_ 4);tid_addr:=tc_result (at_ 5);tid_x:=tc_result (at_ 6);tid_widx:=tc_result (at_ 7);
    tid_w:=tc_result (at_ 8);
    tid_wb:=tc_result (at_ 9);tid_wm:=tc_result (at_ 10);tid_wn:=tc_result (at_ 11);tid_wa:=tc_result (at_ 12);
    tid_wk:=tc_result (at_ 13);tid_ws:=tc_result (at_ 14);tid_wr:=tc_result (at_ 15);
    tid_xb:=tc_result (at_ 16);tid_xm:=tc_result (at_ 17);tid_xn:=tc_result (at_ 18);tid_xa:=tc_result (at_ 19);
    tid_xk:=tc_result (at_ 20);tid_xs:=tc_result (at_ 21);tid_xr:=tc_result (at_ 22);
    tid_next:=tc_result (at_ 23);
    tid_outidx:=tc_result (nth 0 (wf_tail syntax) (UnsupportedInstruction EmptyString))|}.

(** Root constants. *)
Fixpoint tc_root_constant (root:list structured_instruction) id ty : option Z := match root with
  | []=>None
  | ScalarInstruction result operation []::rest=>
    if Nat.eqb result id then
      match scalar_instruction operation,scalar_result operation,ty with
      | Constant value,Index,Index=>Some value
      | Constant value,Integer W32,Integer W32=>Some value
      | _,_,_=>None end
    else tc_root_constant rest id ty
  | _::rest=>tc_root_constant rest id ty end.
Fixpoint tc_root_float_zero (root:list structured_instruction) id : bool := match root with
  | []=>false
  | FloatingInstruction result (FloatConstant Binary32 0) []::rest=>Nat.eqb result id || tc_root_float_zero rest id
  | _::rest=>tc_root_float_zero rest id end.
Definition tc_constant_is root id ty value := match tc_root_constant root id ty with Some v=>Z.eqb v value | None=>false end.
(** Every root instruction is a constant; [tc_root_binding] gives its binding. *)
Definition tc_root_binding instruction : option (nat*runtime_binding) := match instruction with
  | ScalarInstruction id operation []=>match scalar_instruction operation with
    | Constant z=>Some (id,ScalarBinding (make_bits Index64 (scalar_result operation) z)) | _=>None end
  | FloatingInstruction id (FloatConstant format raw) []=>Some (id,FloatingBinding (FloatBits format raw))
  | _=>None end.
Definition tc_root_constantsb (root:list structured_instruction) :=
  forallb (fun instruction=>match tc_root_binding instruction with Some _=>true | None=>false end) root.

(** The shape the source declares. *)
Definition tc_source_shape syntax ids : option tc_shape :=
  let root:=wf_root syntax in
  match tc_root_constant root (tid_oc ids) Index,tc_root_constant root (tid_len ids) Index,
    tc_root_constant root (tid_terms ids) Index,tc_root_constant root (tid_kw ids) Index with
  | Some oc,Some len,Some terms,Some kw=>
    if (0<?kw)%Z && (terms mod kw=?0)%Z && (0<=?oc)%Z && (0<=?len)%Z && (0<=?terms)%Z then
      Some {|tc_out_channels:=Z.to_nat oc;tc_in_channels:=Z.to_nat (terms/kw);tc_kernel:=Z.to_nat kw;
        tc_length:=Z.to_nat len;tc_tile:=64|}
    else None
  | _,_,_,_=>None end.

(** A conversion to [Z] whose extraction recursion depth is logarithmic: [Z.of_nat]
    recurses once per unit, which exhausts the native stack for the original Conv1d sizes. *)
Fixpoint tc_zbits (fuel n:nat) : Z := match fuel with
  | O=>0%Z
  | S rest=>match n with O=>0%Z | S _=>(2*tc_zbits rest (n/2)+Z.of_nat (n mod 2))%Z end end.
Definition tc_fast_z (n:nat) : Z := tc_zbits n n.
Lemma tc_zbits_spec : forall fuel n,n<=fuel -> tc_zbits fuel n=Z.of_nat n.
Proof.
  induction fuel as [|fuel IH];intros n Bound;[assert (n=0) by lia;subst;reflexivity|].
  destruct n as [|m];[reflexivity|].
  cbn [tc_zbits];rewrite IH by (pose proof (Nat.div_lt (S m) 2 ltac:(lia) ltac:(lia));lia).
  pose proof (Nat.div_mod_eq (S m) 2) as E;pose proof (Nat.mod_upper_bound (S m) 2 ltac:(lia)).
  rewrite E at 3;rewrite Nat2Z.inj_add,Nat2Z.inj_mul;reflexivity.
Qed.
Lemma tc_fast_z_spec : forall n,tc_fast_z n=Z.of_nat n.
Proof. intros n;apply tc_zbits_spec;lia. Qed.

Definition tc_instructions_equalb (first second:list structured_instruction) :=
  if list_eq_dec structured_instruction_eq_dec first second then true else false.
Lemma tc_instructions_equalb_spec : forall first second,tc_instructions_equalb first second=true <-> first=second.
Proof. intros;unfold tc_instructions_equalb;destruct (list_eq_dec _ first second);intuition discriminate. Qed.

Definition tc_wf_inb id ids := existsb (Nat.eqb id) ids.
Definition tc_nat_listb (a b:list nat) := if list_eq_dec Nat.eq_dec a b then true else false.
(** Every identity the proofs distinguish is distinct. *)
Definition tc_distinctb (ids:list nat) :=
  let fix go l := match l with []=>true | id::rest=>negb (tc_wf_inb id rest) && go rest end in go ids.
Definition tc_body_results ids :=
  [tid_ic ids;tid_tap ids;tid_rowv ids;tid_col ids;tid_local ids;tid_addr ids;tid_x ids;tid_widx ids;tid_w ids;
   tid_wb ids;tid_wm ids;tid_wn ids;tid_wa ids;tid_wk ids;tid_ws ids;tid_wr ids;
   tid_xb ids;tid_xm ids;tid_xn ids;tid_xa ids;tid_xk ids;tid_xs ids;tid_xr ids;tid_next ids].
Definition tc_row_results ids := [tid_batch ids;tid_channel ids;tid_base ids;tid_wbase ids;tid_obase ids].
Definition tc_root_ids ids := [tid_oc ids;tid_len ids;tid_bstride ids;tid_lout ids;tid_terms ids;tid_kw ids;
  tid_mag ids;tid_inf ids;tid_half ids;tid_keep ids;tid_nan ids].

Definition tc_source_checkb syntax ids s :=
  let root:=wf_root syntax in
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (tc_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (tc_row_template syntax ids) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax))
    [ScalarInstruction (tid_outidx ids) (tc_index_op Add) [tid_obase ids;wf_column syntax]] &&
  Nat.eqb (wf_index syntax) (tid_outidx ids) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [tid_next ids] &&
  tc_nat_listb (wf_results syntax) [wf_value syntax] &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (tid_oc ids) Index (tc_fast_z (tc_out_channels s)) &&
  tc_constant_is root (tid_len ids) Index (tc_fast_z (tc_length s)) &&
  tc_constant_is root (tid_bstride ids) Index (tc_fast_z (tc_in_channels s*tc_length s)) &&
  tc_constant_is root (tid_lout ids) Index (tc_fast_z (tc_out_length s)) &&
  tc_constant_is root (wf_columns syntax) Index (tc_fast_z (tc_out_length s)) &&
  Nat.eqb (wf_count syntax) (tid_terms ids) &&
  tc_constant_is root (tid_terms ids) Index (tc_fast_z (tc_terms s)) &&
  tc_constant_is root (tid_kw ids) Index (tc_fast_z (tc_kernel s)) &&
  tc_constant_is root (tid_mag ids) (Integer W32) 2147483647 &&
  tc_constant_is root (tid_inf ids) (Integer W32) 2139095040 &&
  tc_constant_is root (tid_half ids) (Integer W32) 4096 &&
  tc_constant_is root (tid_keep ids) (Integer W32) 4294959104 &&
  tc_constant_is root (tid_nan ids) (Integer W32) 2143289344 &&
  tc_distinctb (tc_root_ids ids++tc_row_results ids++tc_body_results ids++
    [tid_outidx ids;tid_input ids;tid_weight ids;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
     nth 0 (wf_arguments syntax) 0;wf_value syntax;wf_rows syntax;wf_zero syntax;wf_one syntax]) &&
  tc_shape_validb s && tc_root_constantsb root.
