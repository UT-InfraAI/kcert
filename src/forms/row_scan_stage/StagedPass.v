(** * The registered row-scan staging pass.
    The proposal names the source's row loop and gives the rows per workgroup
    and the chunks per tile. The pass accepts only the canonical serial row scan
    over flat FP32 views with a checked contract, builds the staged candidate,
    certifies its owned preparation and checks that the candidate decodes to
    the proved form. Every accepted proposal is an exact execution step. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Strings.String Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes FloatingBits FloatingValue FloatingMode FloatingCompute
  FloatingOps StructuredIR NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref StaticAttributions LaunchContext.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses Require Import base.ContractArguments execution.StructuredEquality.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation
  NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedValues StagedContract SerialScan SerialFinal
  StagedMatch StagedInitial StagedCandidate StagedStage.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition row_scan_entry_name:string:="loop.stage_row_scans".

Definition row_scan_parameters (parameters:pass_parameters) : option (nat*nat) :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [4%nat],[rows_per_block;chunks],[]=>
      if (1<=?rows_per_block) && (rows_per_block<=?16) && (1<=?chunks) && (chunks<=?8) && (rows_per_block*chunks<=?64)
      then Some (Z.to_nat rows_per_block,Z.to_nat chunks) else None
  | _,_,_=>None end.

Definition parameter_eqb (first second:nat*runtime_type) := Nat.eqb (fst first) (fst second) && runtime_type_eqb (snd first) (snd second).
Lemma parameter_eqb_spec : forall first second,parameter_eqb first second=true <-> first=second.
Proof.
  intros [a x] [b y];unfold parameter_eqb;cbn;rewrite Bool.andb_true_iff,Nat.eqb_eq,runtime_type_eqb_spec.
  split;[intros [-> ->];reflexivity|intros Same;injection Same;auto].
Qed.
Definition parameters_equalb := list_equalb parameter_eqb.
Lemma parameters_equalb_spec : forall first second,parameters_equalb first second=true <-> first=second.
Proof. apply list_equalb_spec,parameter_eqb_spec. Qed.

Definition scan_capacity (parameters:list (nat*runtime_type)) : option Z :=
  match parameters with
  | (_,FloatingMemrefType _ constraints)::_=>match constraint_extents constraints with [Some capacity]=>Some capacity | _=>None end
  | _=>None end.
Definition scan_limit (schema:input_contract_schema) : option Z :=
  match find_scalar_requirement (contract_scalars schema) 2 with Some requirement=>Some (scalar_upper requirement) | None=>None end.

Definition attribution_eqb (first second:static_attribution) :=
  Nat.eqb (attribution_identity first) (attribution_identity second) &&
  match attribution_kind_id first,attribution_kind_id second with
  | WorkgroupAttribution,WorkgroupAttribution=>true | PrivateAttribution,PrivateAttribution=>true | _,_=>false end &&
  storage_eqb (attribution_element first) (attribution_element second) &&
  match attribution_format first,attribution_format second with
  | Some lhs_format,Some rhs_format=>floating_format_eqb lhs_format rhs_format | None,None=>true | _,_=>false end &&
  Z.eqb (attribution_offset first) (attribution_offset second) &&
  list_equalb Z.eqb (attribution_extents first) (attribution_extents second) &&
  list_equalb Z.eqb (attribution_strides first) (attribution_strides second).
Lemma attribution_eqb_spec : forall first second,attribution_eqb first second=true <-> first=second.
Proof.
  intros [i k e f o x t] [i' k' e' f' o' x' t'];unfold attribution_eqb;cbn [attribution_identity attribution_kind_id attribution_element
    attribution_format attribution_offset attribution_extents attribution_strides].
  rewrite !Bool.andb_true_iff,Nat.eqb_eq,storage_eqb_spec,Z.eqb_eq,!(list_equalb_spec _ Z.eqb Z.eqb_eq).
  split.
  - intros [[[[[[I K] E] F] O] X] T];subst i' e' o' x' t'.
    destruct k,k';try discriminate;(destruct f as [[| | | |]|],f' as [[| | | |]|];try discriminate);reflexivity.
  - intros Same;injection Same as <- <- <- <- <- <- <-.
    split;[split;[split;[split;[split;[split;[reflexivity|destruct k;reflexivity]|reflexivity]|destruct f as [[| | | |]|];reflexivity]|
      reflexivity]|reflexivity]|reflexivity].
Qed.
Definition staged_declarations_check (declarations:list static_attribution) shape :=
  list_equalb attribution_eqb declarations (staged_declarations shape).
Lemma staged_declarations_check_sound : forall declarations shape,
  staged_declarations_check declarations shape=true -> declarations=staged_declarations shape.
Proof. intros declarations shape Check;exact (proj1 (list_equalb_spec _ attribution_eqb attribution_eqb_spec _ _) Check). Qed.

(** A masked scan reads forward and stages whole mask words: its chunks come in fours. *)
Definition masked_check (shape:staged_shape) :=
  if shape_masked shape then negb (shape_reverse shape) && Nat.eqb (4*(shape_chunks shape/4)) (shape_chunks shape) else true.
Lemma masked_check_sound : forall shape,masked_check shape=true ->
  (shape_masked shape=true -> shape_reverse shape=false) /\ (shape_masked shape=true -> (4*(shape_chunks shape/4)=shape_chunks shape)%nat).
Proof.
  intros shape Check;unfold masked_check in Check;split;intros Masked;rewrite Masked in Check;
    apply Bool.andb_true_iff in Check as [Forward Chunks];[apply Bool.negb_true_iff in Forward;exact Forward|apply Nat.eqb_eq in Chunks;exact Chunks].
Qed.

(** The launch has one workgroup per group of rows, and at least one. *)
Definition row_scan_groups limit rows_per_block := Z.max 1 ((limit+Z.of_nat rows_per_block-1)/Z.of_nat rows_per_block).

Definition row_scan_arithmetic (shape:staged_shape) capacity limit :=
  let R:=shape_rows_per_block shape in let W:=s_width shape in let C:=shape_columns shape in
  let groups:=row_scan_groups limit R in
  (0<?C) && (C mod W=?0) && (0<=?limit) && (limit<=?groups*Z.of_nat R) &&
  ((groups*Z.of_nat R+1)*(C+W+64)<?2^62) && (limit*C<=?capacity) && (4*capacity<?2^63) && (C*C<?2^62).

Lemma row_scan_groups_positive : forall limit rows_per_block,0<row_scan_groups limit rows_per_block.
Proof. intros;unfold row_scan_groups;lia. Qed.

Lemma row_scan_parameters_sound : forall parameters rows_per_block chunks,
  row_scan_parameters parameters=Some (rows_per_block,chunks) ->
  (1<=rows_per_block<=16)%nat /\ (1<=chunks<=8)%nat /\ (rows_per_block*chunks<=64)%nat.
Proof.
  intros parameters rows_per_block chunks Parsed;unfold row_scan_parameters in Parsed.
  destruct (parameter_sites parameters) as [|[|[|[|[|[|site]]]]] [|]];try discriminate.
  destruct (parameter_integers parameters) as [|r [|k [|]]];try discriminate.
  destruct (parameter_strings parameters);[|discriminate].
  destruct (_ && _) eqn:Check;[|discriminate];injection Parsed as <- <-.
  rewrite !Bool.andb_true_iff,!Z.leb_le in Check;lia.
Qed.

(** The parsed proposal with its range facts. *)
Definition row_scan_checked (parameters:pass_parameters) : option {pair:nat*nat|
  (1<=fst pair<=16)%nat /\ (1<=snd pair<=8)%nat /\ (fst pair*snd pair<=64)%nat}.
Proof.
  destruct (row_scan_parameters parameters) as [[rows_per_block chunks]|] eqn:Params;[|exact None].
  exact (Some (exist _ (rows_per_block,chunks) (row_scan_parameters_sound _ _ _ Params))).
Defined.

Lemma row_scan_checked_malformed : forall parameters,row_scan_parameters parameters=None -> row_scan_checked parameters=None.
Proof.
  intros parameters Malformed;unfold row_scan_checked.
  generalize (row_scan_parameters_sound parameters);rewrite Malformed;reflexivity.
Qed.

Lemma row_scan_arithmetic_sound : forall shape capacity limit,row_scan_arithmetic shape capacity limit=true ->
  let R:=shape_rows_per_block shape in let W:=s_width shape in let C:=shape_columns shape in
  let groups:=row_scan_groups limit R in let tiles:=Z.to_nat (C/W) in
  (0<W -> (1<=tiles)%nat /\ C=Z.of_nat tiles*W) /\ 0<=limit<=groups*Z.of_nat R /\
  (groups*Z.of_nat R+1)*(C+W+64)<2^62 /\ limit*C<=capacity /\ 4*capacity<2^63 /\ C*C<2^62.
Proof.
  intros shape capacity limit Check;unfold row_scan_arithmetic in Check;cbv zeta in *.
  rewrite !Bool.andb_true_iff,?Z.ltb_lt,?Z.leb_le,?Z.eqb_eq in Check.
  destruct Check as [[[[[[[Columns Divides] Lower] Upper] Grid] Capacity] Bound] Square].
  split;[|split;[lia|split;[exact Grid|split;[exact Capacity|split;[exact Bound|exact Square]]]]].
  intros Width;pose proof (Z.div_mod (shape_columns shape) (s_width shape) ltac:(lia)) as Split;rewrite Divides,Z.add_0_r in Split.
  assert (Positive:0<shape_columns shape/s_width shape) by (apply Z.div_str_pos;split;[lia|];
    destruct (Z_le_gt_dec (s_width shape) (shape_columns shape));[lia|];
    rewrite Z.div_small in Split by lia;lia).
  split;[lia|rewrite Z2Nat.id by lia;lia].
Qed.

Definition prepare_row_scan_exact_step target (session:source_session target) source
  (checked:checked_execution_stage target source (session_selector _ session) (session_schema _ session)) (parameters:pass_parameters) :
  option (@exact_execution_step target session source checked).
Proof.
  destruct (row_scan_checked parameters) as [[[rows_per_block chunks] [Members [Chunks Pairs]]]|];[|exact None].
  cbn [fst snd] in Members,Chunks,Pairs.
  destruct checked as [previous|original original_selector previous shape owned];[|exact None].
  destruct previous as [serial|launched];[|exact None].
  destruct (serial_match rows_per_block chunks (decoded_body (decoded_function_region (source_stage_kernel _ _ _ _ (SerialSourceStage serial)))))
    as [sshape|] eqn:Match;[|exact None].
  destruct (serial_match_sound _ _ _ _ Match) as [Body [Rows_eq Chunks_eq]].
  destruct (masked_check sshape) eqn:Masked_ok;[|exact None].
  destruct (masked_check_sound _ Masked_ok) as [Masked_forward Masked_chunks].
  destruct (scan_capacity (decoded_function_parameters (source_stage_kernel _ _ _ _ (SerialSourceStage serial)))) as [capacity|];[|exact None].
  destruct (parameters_equalb (decoded_function_parameters (source_stage_kernel _ _ _ _ (SerialSourceStage serial))) (scan_signature (shape_masked sshape) capacity))
    eqn:Signature;[|exact None].
  apply parameters_equalb_spec in Signature.
  destruct (scan_limit (session_schema _ session)) as [limit|];[|exact None].
  destruct (scan_schema_ok (shape_masked sshape) (session_schema _ session) capacity limit) eqn:Schema;[|exact None].
  destruct (index_width_eqb (source_contract_index target) Index64) eqn:Index;[|exact None].
  apply index_width_eqb_spec in Index.
  destruct (Z.eqb (config_alignment (source_contract_memory target) Store32) 4) eqn:Alignment;[|exact None].
  apply Z.eqb_eq in Alignment.
  destruct (binary_parts (shape_operation sshape)) as [[mode code]|] eqn:Parts;[|exact None].
  apply binary_parts_sound in Parts.
  destruct (floating_raw_validb Binary32 (shape_initial_bits sshape)) eqn:Initial;[|exact None].
  pose proof (valid_raw_ok _ (proj1 (floating_raw_validb_spec _ _) Initial)) as Initial_ok.
  destruct (row_scan_arithmetic sshape capacity limit) eqn:Arithmetic;[|exact None].
  pose proof (row_scan_arithmetic_sound _ _ _ Arithmetic) as Facts;cbv zeta in Facts.
  destruct Facts as [Tiling [Limit [Grid [Capacity [Bound Square]]]]].
  destruct (Tiling ltac:(unfold s_width;rewrite Chunks_eq;lia)) as [Tiles Columns].
  destruct (source_scan_primitive (shape_exclusive sshape) (shape_reverse sshape) (shape_masked sshape) source) as [primitive|];[|exact None].
  destruct (source_view_types source) as [[[input_type output_type] mask_type]|];[|exact None].
  destruct (if shape_masked sshape then source_element_primitives source else Some (primitive,primitive)) as [[weight product]|];
    [|exact None].
  set (layout:={|staged_rows_per_block:=rows_per_block;staged_chunks:=chunks;staged_columns:=shape_columns sshape;
    staged_input_type:=input_type;staged_output_type:=output_type;staged_initial_bits:=shape_initial_bits sshape;
    staged_operation:=primitive;staged_operation_acc:=sr_acc_of sshape;staged_operation_value:=sr_value_of sshape;
    staged_exclusive:=shape_exclusive sshape;staged_reverse:=shape_reverse sshape;
    staged_masked:=shape_masked sshape;staged_mask_type:=mask_type;staged_weight:=weight;staged_weight_byte:=sr_byte_of sshape;
    staged_product:=product;staged_product_x:=sr_x_of sshape;staged_product_weight:=sr_weight_of sshape|}).
  set (groups:=row_scan_groups limit (shape_rows_per_block sshape)).
  destruct (staged_module layout source (staged_launch groups)) as [candidate|];[|exact None].
  destruct (certify_owned_source_preparation target candidate (session_selector _ session) (staged_launch groups)) as [prepared|];
    [|exact None].
  destruct (structured_region_equalb (decoded_body (decoded_function_region (owned_preparation_kernel _ _ _ _ prepared))) (s_staged_body sshape))
    eqn:Candidate_body;[|exact None].
  apply structured_region_equalb_spec in Candidate_body.
  destruct (parameters_equalb (decoded_function_parameters (owned_preparation_kernel _ _ _ _ prepared))
    (scan_signature (shape_masked sshape) capacity)) eqn:Candidate_signature;[|exact None].
  apply parameters_equalb_spec in Candidate_signature.
  destruct (staged_declarations_check (decoded_function_attributions (owned_preparation_kernel _ _ _ _ prepared)) sshape)
    eqn:Declarations;[|exact None].
  apply staged_declarations_check_sound in Declarations.
  rewrite <-Rows_eq in Members,Pairs;rewrite <-Chunks_eq in Chunks,Pairs.
  pose (stage:=staged_owned target source (session_selector _ session) (session_schema _ session) serial sshape capacity limit groups
    (Z.to_nat (shape_columns sshape/s_width sshape)) mode code candidate prepared Signature Candidate_body Candidate_signature Declarations
    Schema Index Alignment (row_scan_groups_positive _ _) Members Chunks Pairs Tiles Columns Limit Grid Capacity Bound Parts Initial_ok
    Masked_forward Masked_chunks).
  refine (Some {|exact_execution_source:=candidate;
    exact_execution_checked:=OwnedExecutionStage source (session_selector _ session) (SerialSourceStage serial) (staged_launch groups) stage;
    exact_execution_parameters:=_;
    exact_execution_refinement:=staged_refines target source (session_selector _ session) (session_schema _ session) serial sshape
      capacity limit groups (Z.to_nat (shape_columns sshape/s_width sshape)) mode code candidate prepared Body Signature Candidate_body
      Candidate_signature Declarations Schema Index Alignment (row_scan_groups_positive _ _) Members Chunks Pairs Tiles Columns Limit Grid
      Capacity Bound Parts Initial_ok Square Masked_forward Masked_chunks|}).
  cbn [execution_stage_parameters];unfold source_stage_parameters;rewrite Signature;symmetry;exact Candidate_signature.
Defined.

Theorem row_scan_refuses_malformed : forall target session source checked parameters,
  row_scan_parameters parameters=None -> prepare_row_scan_exact_step target session source checked parameters=None.
Proof.
  intros target session source checked parameters Malformed;unfold prepare_row_scan_exact_step.
  rewrite (row_scan_checked_malformed _ Malformed);reflexivity.
Qed.
