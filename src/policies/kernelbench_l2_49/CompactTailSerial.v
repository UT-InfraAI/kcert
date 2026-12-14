(** Actual decoded serial channel activation and NCDHW publication. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding ExecutionOutcome FloatingBits FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution CompactChannelMemory CompactChannelFootprint.
Import ListNotations.
Local Open Scope Z_scope.

Definition l49_root_index_values root (final:runtime_environment) :=
  forall identity word,In (ScalarInstruction identity (tc_op (Constant word) [] Index) []) root ->
    final identity=Some (ScalarBinding (Bits Index word)).

Theorem l49_serial_axis_values : forall root coordinate code odd half rest prefix cfg context fuel initial memory remaining final state value,
  0<=value<64 ->
  l49_root_index_values root final ->
  vcr_axis root coordinate code=Some ((odd,half),rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  final coordinate=Some (ScalarBinding (Bits Index value)) ->
  (exists used,code=used++rest) /\
  final odd=Some (ScalarBinding (make_bits Index64 (Integer W1) (if (value mod 2 =? 1) then 1 else 0))) /\
  final half=Some (ScalarBinding (Bits Index (value/2))).
Proof.
  intros root coordinate code odd half rest prefix cfg context fuel initial memory remaining final state value
    Range Constants Checked Run Value.
  unfold vcr_axis,vcr_bind in Checked.
  destruct (vcr_ix_const root RemU coordinate 2 code) as [[parity c1]|] eqn:Parity;[|discriminate].
  assert (RemRange:0<=tc_binary_value RemU value 2<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    cbn [tc_binary_value]. pose proof (Z.mod_pos_bound value 2 ltac:(lia));lia. }
  destruct (vcr_checked_ix_const_value root RemU coordinate 2 code parity c1 prefix cfg context fuel initial memory
    remaining final state value Constants Parity Run Value ltac:(now right;right;right;left) RemRange)
    as [[u1 First] Mod].
  assert (Step1:eval_instruction_prefix fuel Index64 cfg context ((prefix++u1)++c1) initial memory
    =Returned (remaining,(final,state))) by (rewrite <-app_assoc,<-First;exact Run).
  destruct (vcr_k root 1 c1) as [[one c2]|] eqn:One;[|discriminate].
  apply vcr_k_checked in One as [-> One].
  destruct (vcr_eq parity one c1) as [[chosen c3]|] eqn:Choose;[|discriminate].
  destruct (vcr_checked_eq_value parity one c1 chosen c3 (prefix++u1) cfg context fuel initial memory
    remaining final state (value mod 2) 1 Choose Step1 Mod (Constants _ _ One)) as [[u2 Second] Choice].
  assert (Step2:eval_instruction_prefix fuel Index64 cfg context (((prefix++u1)++u2)++c3) initial memory
    =Returned (remaining,(final,state))) by (rewrite <-app_assoc,<-Second;exact Step1).
  destruct (vcr_ix_const root DivU coordinate 2 c3) as [[quotient after]|] eqn:Half;[|discriminate].
  cbn [vcr_return] in Checked. injection Checked as <- <- <-.
  assert (DivRange:0<=tc_binary_value DivU value 2<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808. cbn [tc_binary_value].
    split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
  destruct (vcr_checked_ix_const_value root DivU coordinate 2 c3 quotient after ((prefix++u1)++u2) cfg context fuel
    initial memory remaining final state value Constants Half Step2 Value ltac:(now right;right;left) DivRange)
    as [[u3 Third] HalfWord].
  split;[exists (u1++u2++u3);rewrite First,Second,Third;now repeat rewrite <-app_assoc|].
  split;assumption.
Qed.

Section AddressExecution.
Variable cfg:byte_memory_config.
Variable program:list structured_instruction.
Variable final:runtime_environment.
Variable root:list structured_instruction.
Hypothesis execution:exists fuel context initial memory remaining state,
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)).
Hypothesis constants:l49_root_index_values root final.

Definition l49_index_value identity value := final identity=Some (ScalarBinding (Bits Index value)).
Definition l49_parity_value identity value :=
  final identity=Some (ScalarBinding (make_bits Index64 (Integer W1) (if (value mod 2 =? 1) then 1 else 0))).

Lemma l49_run_index : forall op left right code result rest x y,
  (exists prefix,program=prefix++code) ->
  vcr_index op left right code=Some (result,rest) ->
  l49_index_value left x -> l49_index_value right y ->
  In op [Add;Mul;DivU;RemU;And] ->
  0<=tc_binary_value op x y<scalar_half Index64 Index ->
  (exists prefix,program=prefix++rest) /\ l49_index_value result (tc_binary_value op x y).
Proof.
  intros op left right code result rest x y [prefix Before] Checked Left Right Supported Range.
  destruct execution as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Before in Run.
  destruct (vcr_checked_index_value op left right code result rest prefix cfg context fuel
    initial memory remaining final state x y Checked Run Left Right Supported Range)
    as [Consumed Value].
  split;[exact (vcr_program_suffix program code rest (ex_intro _ prefix Before) Consumed)|exact Value].
Qed.

Lemma l49_run_constant_index : forall op left right code result rest x,
  (exists prefix,program=prefix++code) ->
  vcr_ix_const root op left right code=Some (result,rest) ->
  l49_index_value left x ->
  In op [Add;Mul;DivU;RemU;And] ->
  0<=tc_binary_value op x right<scalar_half Index64 Index ->
  (exists prefix,program=prefix++rest) /\ l49_index_value result (tc_binary_value op x right).
Proof.
  intros op left right code result rest x [prefix Before] Checked Left Supported Range.
  destruct execution as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Before in Run.
  destruct (vcr_checked_ix_const_value root op left right code result rest prefix cfg context fuel
    initial memory remaining final state x constants Checked Run Left Supported Range)
    as [Consumed Value].
  split;[exact (vcr_program_suffix program code rest (ex_intro _ prefix Before) Consumed)|exact Value].
Qed.

Lemma l49_run_axis : forall coordinate code odd half rest value,
  (exists prefix,program=prefix++code) ->
  0<=value<64 ->
  vcr_axis root coordinate code=Some ((odd,half),rest) ->
  l49_index_value coordinate value ->
  (exists prefix,program=prefix++rest) /\ l49_parity_value odd value /\ l49_index_value half (value/2).
Proof.
  intros coordinate code odd half rest value [prefix Before] Range Checked Coordinate.
  destruct execution as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Before in Run.
  destruct (l49_serial_axis_values root coordinate code odd half rest prefix cfg context fuel
    initial memory remaining final state value Range constants Checked Run Coordinate)
    as [Consumed [Odd Half]].
  split;[exact (vcr_program_suffix program code rest (ex_intro _ prefix Before) Consumed)|now split].
Qed.

Local Ltac l49_address_range d h w := cbn [tc_binary_value]; fold d h w;
  change (scalar_half Index64 Index) with 9223372036854775808; nia.

Theorem l49_decoded_addresses : forall b p code addresses rest batch pixel,
  (exists prefix,program=prefix++code) ->
  0<=batch<16 -> 0<=pixel<131072 ->
  l49_index_value b batch -> l49_index_value p pixel ->
  vcr_addresses root b p code=Some (addresses,rest) ->
  let d:=pixel/4096 in let h:=(pixel/64) mod 64 in let w:=pixel mod 64 in
  (exists prefix,program=prefix++rest) /\
  l49_parity_value (vcr_parity_d addresses) d /\
  l49_parity_value (vcr_parity_h addresses) h /\
  l49_parity_value (vcr_parity_w addresses) w /\
  l49_index_value (vcr_input_pixel addresses) ((((batch*16+d/2)*32+h/2)*32+w/2)*64) /\
  l49_index_value (vcr_output_pixel addresses) (batch*8388608+pixel).
Proof.
  intros b p code addresses rest batch pixel Prefix B P Batch Pixel Checked d h w.
  assert (D:0<=d<32).
  { unfold d. split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia. }
  assert (H:0<=h<64) by (unfold h;apply Z.mod_pos_bound;lia).
  assert (W:0<=w<64) by (unfold w;apply Z.mod_pos_bound;lia).
  assert (DHalf:0<=d/2<16) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (HHalf:0<=h/2<32) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (WHalf:0<=w/2<32) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  assert (Row:0<=pixel/64<2048) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  unfold vcr_addresses,vcr_bind in Checked.
  destruct (vcr_ix_const root DivU p 4096 code) as [[depth c1]|] eqn:Depth;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ Prefix Depth Pixel ltac:(now right;right;left)
    ltac:(l49_address_range d h w)) as [P1 DV].
  destruct (vcr_ix_const root DivU p 64 c1) as [[row c2]|] eqn:RowIndex;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P1 RowIndex Pixel ltac:(now right;right;left)
    ltac:(l49_address_range d h w)) as [P2 RV].
  destruct (vcr_ix_const root RemU row 64 c2) as [[height c3]|] eqn:Height;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P2 Height RV ltac:(now right;right;right;left)
    ltac:(l49_address_range d h w)) as [P3 HV].
  destruct (vcr_ix_const root RemU p 64 c3) as [[width c4]|] eqn:Width;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P3 Width Pixel ltac:(now right;right;right;left)
    ltac:(l49_address_range d h w)) as [P4 WV].
  destruct (vcr_axis root depth c4) as [[[do' dh] c5]|] eqn:DStep;[|discriminate].
  destruct (l49_run_axis _ _ _ _ _ d P4 ltac:(lia) DStep DV) as [P5 [DParity DH]].
  destruct (vcr_axis root height c5) as [[[ho hh] c6]|] eqn:HStep;[|discriminate].
  destruct (l49_run_axis _ _ _ _ _ h P5 H HStep HV) as [P6 [HParity HH]].
  destruct (vcr_axis root width c6) as [[[wo wh] c7]|] eqn:WStep;[|discriminate].
  destruct (l49_run_axis _ _ _ _ _ w P6 W WStep WV) as [P7 [WParity WH]].
  cbn [fst snd] in Checked.
  destruct (vcr_ix_const root Mul b 16 c7) as [[bd c8]|] eqn:BD;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P7 BD Batch ltac:(now right;left)
    ltac:(l49_address_range d h w)) as [P8 BDV].
  destruct (vcr_index Add bd dh c8) as [[at_depth c9]|] eqn:AtDepth;[|discriminate].
  destruct (l49_run_index _ _ _ _ _ _ _ _ P8 AtDepth BDV DH ltac:(now left)
    ltac:(l49_address_range d h w)) as [P9 ADV].
  destruct (vcr_ix_const root Mul at_depth 32 c9) as [[depth_plane c10]|] eqn:DepthPlane;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P9 DepthPlane ADV ltac:(now right;left)
    ltac:(l49_address_range d h w)) as [P10 DPV].
  destruct (vcr_index Add depth_plane hh c10) as [[at_height c11]|] eqn:AtHeight;[|discriminate].
  destruct (l49_run_index _ _ _ _ _ _ _ _ P10 AtHeight DPV HH ltac:(now left)
    ltac:(l49_address_range d h w)) as [P11 AHV].
  destruct (vcr_ix_const root Mul at_height 32 c11) as [[height_row c12]|] eqn:HeightRow;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P11 HeightRow AHV ltac:(now right;left)
    ltac:(l49_address_range d h w)) as [P12 HRV].
  destruct (vcr_index Add height_row wh c12) as [[at_width c13]|] eqn:AtWidth;[|discriminate].
  destruct (l49_run_index _ _ _ _ _ _ _ _ P12 AtWidth HRV WH ltac:(now left)
    ltac:(l49_address_range d h w)) as [P13 AWV].
  destruct (vcr_ix_const root Mul at_width 64 c13) as [[packed c14]|] eqn:Packed;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P13 Packed AWV ltac:(now right;left)
    ltac:(l49_address_range d h w)) as [P14 PV].
  destruct (vcr_ix_const root Mul b 8388608 c14) as [[outside_batch c15]|] eqn:OutsideBatch;[|discriminate].
  destruct (l49_run_constant_index _ _ _ _ _ _ _ P14 OutsideBatch Batch ltac:(now right;left)
    ltac:(l49_address_range d h w)) as [P15 OBV].
  destruct (vcr_index Add outside_batch p c15) as [[outside after]|] eqn:Outside;[|discriminate].
  destruct (l49_run_index _ _ _ _ _ _ _ _ P15 Outside OBV Pixel ltac:(now left)
    ltac:(l49_address_range d h w)) as [P16 OV].
  cbn [vcr_return] in Checked. injection Checked as <- <-.
  cbn [vcr_parity_d vcr_parity_h vcr_parity_w vcr_input_pixel vcr_output_pixel fst snd].
  repeat split;assumption.
Qed.
End AddressExecution.

Definition l49_serial_output_write cfg context fuel initial memory remaining final state output_view index word rest :=
  exists written_prefix step env before allocation,
  eval_instruction_prefix fuel Index64 cfg context written_prefix initial memory=Returned (S step,(env,before)) /\
  before (view_allocation output_view)=Some allocation /\
  eval_instruction_prefix step Index64 cfg context rest env
    (subgroup_output_memory before (view_allocation output_view) allocation
      (write_bytes (allocation_cells allocation) (4*index) (encode_integer (config_byte_order cfg) Store32 word)))
    =Returned (remaining,(final,state)).

Definition l49_matched_store final output index word instruction :=
  exists address data,
    instruction=StoreInstruction output data [address] /\
    l49_index_value final address index /\ vcr_read_word final data word.

Definition l49_store_index batch pixel channel := (Z.of_nat batch*64+Z.of_nat channel)*131072+pixel.

Theorem l49_serial_channel_store : forall root output outside denominator channel term code rest
    prefix fuel cfg context initial memory remaining final state
    output_view batch pixel term_word total_word,
  (batch<16)%nat -> (channel<64)%nat -> 0<=pixel<131072 ->
  vcr_channel_store root output outside denominator channel term code=Some (tt,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (prefix++code) initial memory=Returned (remaining,(final,state)) ->
  (forall identity word,In (ScalarInstruction identity (tc_op (Constant word) [] Index) []) root ->
    final identity=Some (ScalarBinding (Bits Index word))) ->
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) []) root ->
    vcr_read_word final identity word) ->
  vcr_read_word final term term_word -> vcr_read_word final denominator total_word ->
  final output=Some (FloatingMemrefBinding Binary32 output_view) ->
  final outside=Some (ScalarBinding (Bits Index (Z.of_nat batch*8388608+pixel))) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] ->
  let index:=(Z.of_nat batch*64+Z.of_nat channel)*131072+pixel in
  exists consumed word instruction,
  code=consumed++rest /\
  vcr_stores code=instruction::vcr_stores rest /\
  l49_matched_store final output index word instruction /\
  vcr_activation_word (config_hardware cfg) term_word total_word=Some word /\
  l49_serial_output_write cfg context fuel initial memory remaining final state output_view index word rest.
Proof.
  intros root output outside denominator channel term code rest prefix fuel cfg context initial memory remaining final state
    output_view batch pixel term_word total_word Batch Channel Pixel Checked Run
    IndexConstants FloatConstants Term Total Output Outside Width Offset Stride index.
  set (program:=prefix++code).
  assert (Execution:exists f ctx env cells n bytes,
    eval_instruction_prefix f Index64 cfg ctx program env cells=Returned (n,(final,bytes))).
  { exists fuel,context,initial,memory,remaining,state. exact Run. }
  unfold vcr_channel_store,vcr_bind in Checked.
  destruct (vcr_channel_activation root denominator term code) as [[stored tail]|] eqn:Activate;[|discriminate].
  destruct (vcr_checked_channel_activation cfg program final root term denominator code stored tail
    term_word total_word Execution FloatConstants ltac:(exists prefix;reflexivity) Activate Term Total)
    as (arithmetic & word & Computed & Word & Stored).
  assert (Tail:eval_instruction_prefix fuel Index64 cfg context ((prefix++arithmetic)++tail) initial memory
    =Returned (remaining,(final,state))).
  { rewrite <-app_assoc,<-Computed. exact Run. }
  destruct (vcr_ix_const root Add outside (Z.of_nat channel*131072) tail) as [[address write]|] eqn:Address;[|discriminate].
  assert (Range:0<=tc_binary_value Add (Z.of_nat batch*8388608+pixel) (Z.of_nat channel*131072)<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    cbn [tc_binary_value]. lia. }
  destruct (vcr_checked_ix_const_value root Add outside (Z.of_nat channel*131072) tail address write
    (prefix++arithmetic) cfg context fuel initial memory remaining final state _ IndexConstants Address Tail Outside
    ltac:(now left) Range) as ([indices More] & Index).
  set (writes:=((prefix++arithmetic)++indices)%list).
  assert (Write:eval_instruction_prefix fuel Index64 cfg context (writes++write) initial memory
    =Returned (remaining,(final,state))).
  { unfold writes. rewrite <-app_assoc,<-More. exact Tail. }
  replace (tc_binary_value Add (Z.of_nat batch*8388608+pixel) (Z.of_nat channel*131072)) with index in Index
    by (unfold index;cbn [tc_binary_value];ring).
  destruct (vcr_checked_fp32_store output address stored write rest writes cfg context fuel initial memory
    remaining final state output_view index word Checked Write Output Index (proj1 Stored) Width Offset Stride)
    as (step & env & before & allocation & Earlier & Present & Finish).
  assert (Store:write=StoreInstruction output stored [address]::rest).
  { unfold vcr_store,vcr_bind in Checked.
    destruct (vcr_instruction (fun _=>StoreInstruction output stored [address]) write) as [[id suffix]|] eqn:One;[|discriminate].
    cbn [vcr_return] in Checked. injection Checked as <-.
    apply vcr_instruction_checked in One as [instruction [-> [_ Normalized]]].
    now apply vcr_normalize_store in Normalized as ->. }
  exists (arithmetic++indices++[StoreInstruction output stored [address]]),word,(StoreInstruction output stored [address]).
  split.
  { rewrite Computed,More,Store; repeat rewrite <-app_assoc; reflexivity. }
  split.
  { rewrite (vcr_readonly_activation _ _ _ _ _ _ Activate),(vcr_readonly_ix_const _ _ _ _ _ _ _ Address),Store.
    reflexivity. }
  split;[exists address,stored;now split;[|split]|].
  split;[exact Word|].
  exists writes,step,env,before,allocation. now split;[|split].
Qed.
