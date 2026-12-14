(** * The closed-form step of one RNN layer (M10 interface).

    One layer, [dirs] directions, [NG] gates (4 LSTM, 3 GRU), hidden size [H],
    batch [B], [S] split-K slices of [KS = H/S] words, [T] steps. The words of
    the step are FP32 bit patterns (Z), in the FP32 order of REQUEST.md:

    - partial [q] of gate row [n] and batch row [b]: the k-ascending FMA chain
      from +0 over the slice, [fma(W[d][n][q*KS+k], h[d][b][q*KS+k], acc)]
      (the [gemm_splitk_t] partial chain, W the left operand);
    - gh: [((+0 + p_0) + p_1) + ... + p_{S-1}], then [+ b_hh[d][n]] (its reduce,
      tail ['bias']);
    - per gate a straight-line gate body from (gh, gx) to its activation
      (LSTM: [sigmoid(gh + gx)] / [tanh(gh + gx)]; GRU r, z: [sigmoid(gh + gx)],
      n: the identity on gh), and a straight-line cell body from the gate
      activations (and the gx words, the c and h words it names) to h' (and c').

    The gate and cell bodies are the source's own instruction lists
    ([lower.unary_body] with the [fp32-exp-approx/v1] [math.exp], the cell
    family's [arith.*f] operations), and their words are defined by evaluating
    those lists with the IR's instruction semantics ([eval_floating_in hw]), so
    any program that runs the same lists computes the same words: no numerics.

    Layouts (flat word indices): W_hh [dirs, N, H]; b_hh [dirs, N]; gx
    [T, B, dirs*N] (the hoisted projection, b_ih included); out [T, B, dirs*H];
    h0, c0, cn [dirs, B, H]; N = NG*H. Direction 0 runs step g at time g,
    direction 1 at time T-1-g. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingCompute FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Spec.target Require Import HardwareArithmetic.
Import ListNotations.
Open Scope nat_scope.

Record rnn_dims := {
  rn_gates:nat; rn_hidden:nat; rn_batch:nat; rn_slices:nat; rn_steps:nat; rn_dirs:nat}.

Section Layout.
Variable dims:rnn_dims.
Local Notation H:=(rn_hidden dims).
Local Notation B:=(rn_batch dims).
Definition rn_ks := H/rn_slices dims.
Definition rn_rows := rn_gates dims*H.
Definition rn_w_index dir n k := (dir*rn_rows+n)*H+k.
Definition rn_bias_index dir n := dir*rn_rows+n.
Definition rn_gx_index t b dir n := ((t*B+b)*rn_dirs dims+dir)*rn_rows+n.
Definition rn_out_index t b dir j := ((t*B+b)*rn_dirs dims+dir)*H+j.
Definition rn_state_index dir b j := (dir*B+b)*H+j.
Definition rn_time dir g := if Nat.eqb dir 0 then g else rn_steps dims-1-g.
End Layout.

(** ** Straight-line bodies on bindings *)

Definition rs_update (env:runtime_environment) id value : runtime_environment :=
  fun n=>if Nat.eqb n id then Some value else env n.
Definition rs_word_binding (w:Z) := FloatingBinding (FloatBits Binary32 w).
Definition rs_bind (inputs:list (nat*Z)) : runtime_environment :=
  fold_left (fun env entry=>rs_update env (fst entry) (rs_word_binding (snd entry))) inputs (fun _=>None).
Definition rs_word (env:runtime_environment) id : Z :=
  match env id with Some (FloatingBinding (FloatBits Binary32 w))=>w | _=>0%Z end.

(** A body is a list of floating instructions; each binds its result. *)
Fixpoint rs_eval hw (env:runtime_environment) (body:list structured_instruction) : option runtime_environment :=
  match body with
  | []=>Some env
  | FloatingInstruction id op operands::rest=>
    match lookup_bindings env operands with
    | Returned args=>match eval_floating_in hw Index64 op args with
      | Returned value=>rs_eval hw (rs_update env id value) rest | _=>None end
    | _=>None end
  | _::_=>None end.
(** The word a body leaves in [out], from the input words. *)
Definition rs_body_word hw body inputs out : Z :=
  match rs_eval hw (rs_bind inputs) body with Some env=>rs_word env out | None=>0%Z end.

(** ** The cell *)

(** A gate body: from its gh word (and its gx word, when it reads one) to its
    activation [rg_out] (GRU n: no body, [rg_out = rg_gh]). *)
Record rnn_gate := {rg_body:list structured_instruction; rg_gh:nat; rg_gx:option nat; rg_out:nat}.
(** The cell body: inputs the gate activations [rc_acts] (one per gate, in gate
    order), the gx words of the gates in [rc_gx] ((gate, id): GRU's n), the c
    word (LSTM) and the h word (GRU) of its (dir, b, j); outputs h' and c'. *)
Record rnn_cell := {
  rc_gates:list rnn_gate; rc_body:list structured_instruction;
  rc_acts:list nat; rc_gx:list (nat*nat); rc_c:option nat; rc_h:option nat;
  rc_hout:nat; rc_cout:option nat}.

Definition rs_opt (id:option nat) (w:Z) := match id with Some i=>[(i,w)] | None=>[] end.
Definition rn_gate_inputs gate gh gx := (rg_gh gate,gh)::rs_opt (rg_gx gate) gx.
Definition rn_gate_word hw gate gh gx := rs_body_word hw (rg_body gate) (rn_gate_inputs gate gh gx) (rg_out gate).
(** [gxs gate] is the gx word of [gate] at the cell's coordinates. *)
Definition rn_cell_inputs cell (acts:list Z) (gxs:nat->Z) c h :=
  combine (rc_acts cell) acts++map (fun entry=>(snd entry,gxs (fst entry))) (rc_gx cell)++rs_opt (rc_c cell) c++rs_opt (rc_h cell) h.
Definition rn_cell_h hw cell acts gxs c h := rs_body_word hw (rc_body cell) (rn_cell_inputs cell acts gxs c h) (rc_hout cell).
Definition rn_cell_c hw cell acts gxs c h :=
  match rc_cout cell with Some out=>rs_body_word hw (rc_body cell) (rn_cell_inputs cell acts gxs c h) out | None=>c end.
Definition rn_default_gate := {|rg_body:=[];rg_gh:=0;rg_gx:=None;rg_out:=0|}.

(** ** The step *)

(** A state: the word of (dir, b, j). *)
Definition rn_state := nat->nat->nat->Z.

Section Step.
Variable hw:fp32_hardware_functions.
Variable dims:rnn_dims.
Variable cell:rnn_cell.
Variables w bias gx:nat->Z.   (* the caller words of W_hh, b_hh, gx at flat indices *)
Local Notation H:=(rn_hidden dims).
Local Notation KS:=(rn_ks dims).

Definition rn_partial (h:rn_state) dir n b q : Z :=
  fold_left (fun acc k=>gt_fma_word (w (rn_w_index dims dir n (q*KS+k))) (h dir b (q*KS+k)) acc) (seq 0 KS) 0%Z.
Definition rn_gh (h:rn_state) dir n b : Z :=
  gt_binary_word ComputeAdd
    (fold_left (fun acc q=>gt_binary_word ComputeAdd acc (rn_partial h dir n b q)) (seq 0 (rn_slices dims)) 0%Z)
    (bias (rn_bias_index dims dir n)).
(** The gx word of [gate] at step [g]. *)
Definition rn_gx g dir b j gate : Z := gx (rn_gx_index dims (rn_time dims dir g) b dir (gate*H+j)).
Definition rn_act (h:rn_state) g dir b j gate : Z :=
  rn_gate_word hw (nth gate (rc_gates cell) rn_default_gate) (rn_gh h dir (gate*H+j) b) (rn_gx g dir b j gate).
Definition rn_acts h g dir b j := map (rn_act h g dir b j) (seq 0 (rn_gates dims)).
(** Step [g] (0-based) from state (h, c): the next state; h' is also the out
    word at time [rn_time dir g]. *)
Definition rn_step g (h c:rn_state) : rn_state*rn_state :=
  (fun dir b j=>rn_cell_h hw cell (rn_acts h g dir b j) (rn_gx g dir b j) (c dir b j) (h dir b j),
   fun dir b j=>rn_cell_c hw cell (rn_acts h g dir b j) (rn_gx g dir b j) (c dir b j) (h dir b j)).
(** The state after [g] steps from (h0, c0). *)
Fixpoint rn_run g (h0 c0:rn_state) : rn_state*rn_state :=
  match g with O=>(h0,c0) | S p=>let '(h,c):=rn_run p h0 c0 in rn_step p h c end.
End Step.

(** The initial state from the caller words of h0 and c0. *)
Definition rn_initial dims (words:nat->Z) : rn_state := fun dir b j=>words (rn_state_index dims dir b j).
