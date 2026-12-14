(** * One symbolic scalar operation means its concrete result
    [sy_scalar_sound]: if [sy_scalar] accepts arguments that mean some
    bindings, then those bindings are scalars, the concrete operation returns,
    and the symbolic result means the concrete result in the grown table. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  FloatingBits FloatingBitcast FloatingTransportTotality FloatingArithmeticTotality StaticTypes Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage Memref.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun warpsymbolic.SymbolicMeaning.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Section Scalar.
Variables (cfg:byte_memory_config) (owner:access_context) (snapshot:byte_memory) (entry:runtime_environment) (atoms:nat->Z)
  (block group width groups:Z).
Local Notation means:=(sy_means cfg owner snapshot entry atoms block group width groups).
Local Notation denote:=(sy_denote cfg owner snapshot entry atoms).
Local Notation good:=(sy_good cfg owner snapshot entry atoms).

(** ** Constants and typed arguments *)
Lemma sy_means_const : forall table ty bits binding,means table (SyConst ty bits) binding ->
  binding=ScalarBinding (Bits ty bits) /\ value_wfb Index64 (Bits ty bits)=true.
Proof.
  intros table ty bits binding [Raw _];cbn [sy_raw sy_tree_of sy_denote] in Raw.
  destruct (value_wfb Index64 (Bits ty bits)) eqn:Wf;[injection Raw as <-;auto|discriminate].
Qed.
Lemma sy_const_means : forall table ty bits,value_wfb Index64 (Bits ty bits)=true -> means table (SyConst ty bits) (ScalarBinding (Bits ty bits)).
Proof.
  intros table ty bits Wf;split;[cbn [sy_raw sy_tree_of sy_denote];rewrite Wf;reflexivity|].
  cbn [sy_type defined_runtime_value];split;[reflexivity|apply value_wfb_spec;exact Wf].
Qed.
Lemma sy_constants_means : forall table args values bindings,sy_constants args=Some values -> Forall2 (means table) args bindings ->
  bindings=map ScalarBinding values /\ forallb (value_wfb Index64) values=true.
Proof.
  intros table args;induction args as [|arg args IH];intros values bindings Constants Means;inversion Means as [|? binding ? rest Head Tail];subst.
  - cbn in Constants;injection Constants as <-;auto.
  - destruct arg;try discriminate;cbn [sy_constants] in Constants.
    destruct (sy_constants args) as [tail|] eqn:Tail_constants;[|discriminate];cbn [option_map] in Constants;injection Constants as <-.
    destruct (sy_means_const _ _ _ _ Head) as [-> Wf];destruct (IH _ _ eq_refl Tail) as [-> All];cbn [map forallb];rewrite Wf,All;auto.
Qed.

Lemma sy_typed_defined : forall table types args bindings,sy_typed types args=true -> Forall2 (means table) args bindings ->
  Forall2 (defined_runtime_value Index64) types bindings.
Proof.
  intros table types args bindings Typed Means;revert types Typed;induction Means as [|arg binding args bindings Head Tail IH];
    intros [|ty types] Typed;try discriminate;constructor.
  - cbn [sy_typed] in Typed;apply Bool.andb_true_iff in Typed as [[Same Plain]%Bool.andb_true_iff _].
    apply (sy_means_typed _ _ _ _ _ _ _ _ _ _ _ _ _ Head Same);destruct arg;try exact I;discriminate.
  - cbn [sy_typed] in Typed;apply Bool.andb_true_iff in Typed as [_ Rest];exact (IH _ Rest).
Qed.
Lemma sy_defined_scalars : forall types bindings,Forall2 (defined_runtime_value Index64) (map ScalarType types) bindings ->
  exists values,bindings=map ScalarBinding values /\ scalar_arguments_check Index64 types values=true /\ Forall nonpoison_scalar values.
Proof.
  induction types as [|ty types IH];intros bindings Defined;inversion Defined as [|? binding ? rest Head Tail];subst;[exists [];auto|].
  destruct binding as [[actual bits|actual]| | |];cbn in Head;try contradiction.
  destruct Head as [-> Wf];destruct (IH _ Tail) as [values [-> [Check Nonpoison]]].
  exists (Bits ty bits::values);split;[reflexivity|split;[|constructor;[exists ty,bits;reflexivity|exact Nonpoison]]].
  cbn [scalar_arguments_check value_type];rewrite Check,(proj2 (value_wfb_spec Index64 (Bits ty bits)) Wf),(proj2 (scalar_type_eqb_spec _ _) eq_refl);reflexivity.
Qed.

(** ** Index arithmetic modulo 2^64 *)
Lemma sy_index_bits : forall value,sy_index value=ScalarBinding (Bits Index (value mod modulus)).
Proof. intros value;reflexivity. Qed.
Lemma sy_means_index_value : forall table node offset binding,means table (SyIndex node offset) binding ->
  exists tree value,PositiveMap.find node (sy_trees table)=Some tree /\ denote tree=Some (ScalarBinding (Bits Index value)) /\
    binding=ScalarBinding (Bits Index ((value+offset) mod modulus)).
Proof.
  intros table node offset binding Means;destruct (sy_means_index _ _ _ _ _ _ _ _ _ _ _ _ _ Means) as [tree [value [Found [Denote ->]]]].
  exists tree,value;auto.
Qed.
Lemma sy_shift_means : forall table node tree value offset,PositiveMap.find node (sy_trees table)=Some tree ->
  denote tree=Some (ScalarBinding (Bits Index value)) -> means table (sy_shift node offset) (ScalarBinding (Bits Index ((value+offset) mod modulus))).
Proof. intros;rewrite <-sy_index_bits;eapply sy_index_means;eassumption. Qed.

(** ** Total operations *)
Definition sy_args_of (args:list sy_value) (values:list scalar_value) := Forall2 (fun arg value=>forall ty bits,arg=SyConst ty bits -> value=Bits ty bits) args values.
Lemma sy_args_of_means : forall table args values,Forall2 (means table) args (map ScalarBinding values) -> sy_args_of args values.
Proof.
  intros table args values Means;remember (map ScalarBinding values) as bindings eqn:Bindings;revert values Bindings.
  induction Means as [|arg binding args bindings Head Tail IH];intros [|value values] Bindings;try discriminate;constructor.
  - injection Bindings as -> _;intros ty bits ->;destruct (sy_means_const _ _ _ _ Head) as [Same _];congruence.
  - injection Bindings as _ ->;exact (IH _ eq_refl).
Qed.
Lemma sy_total_returns : forall operation args values,sy_total operation args=true -> sy_args_of args values ->
  scalar_arguments_check Index64 (scalar_operands operation) values=true -> Forall nonpoison_scalar values ->
  exists bits,eval_scalar Index64 operation values=Returned (make_bits Index64 (scalar_result operation) bits).
Proof.
  intros operation args values Total Args Check Nonpoison;unfold sy_total in Total;apply Bool.orb_true_iff in Total as [Total|Total].
  - exact (scalar_total_check_sound _ _ _ Total Check Nonpoison).
  - apply Bool.andb_true_iff in Total as [Valid Divide].
    destruct (scalar_instruction operation) as [|[]| | | |] eqn:Opcode;try discriminate;
      (destruct args as [|first [|[ty divisor| | | | | | | | | |] [|]]];try discriminate);
      inversion Args as [|? x ? rest _ Rest];subst;inversion Rest as [|? y ? tail Second Tail];subst;inversion Tail;subst;
      rewrite (Second _ _ eq_refl) in *;apply Bool.negb_true_iff in Divide;
      inversion Nonpoison as [|? ? [xt [xb ->]] _];subst;
      first [exists (xb/divisor);unfold eval_scalar;rewrite Valid,Check;unfold eval_scalar_payload;rewrite Opcode;
          cbn [payload_of eval_binary_payload];rewrite Divide;reflexivity
        |exists (xb mod divisor);unfold eval_scalar;rewrite Valid,Check;unfold eval_scalar_payload;rewrite Opcode;
          cbn [payload_of eval_binary_payload];rewrite Divide;reflexivity].
Qed.

Lemma sy_result_means : forall next node result bits,
  (exists tree,PositiveMap.find node (sy_trees next)=Some tree /\ denote tree=Some (ScalarBinding (make_bits Index64 result bits))) ->
  means next (match result with Index=>SyIndex node 0 | Integer w=>SyScalar node (Integer w) end) (ScalarBinding (make_bits Index64 result bits)).
Proof.
  intros next node result bits [tree [Found Denote]];destruct result as [w|].
  - split;[cbn [sy_raw sy_tree_of];rewrite Found;exact Denote|].
    cbn [sy_type defined_runtime_value make_bits];split;[reflexivity|apply normalize_bits_range].
  - change (SyIndex node 0) with (sy_shift node 0);unfold make_bits in *.
    pose proof (sy_shift_means next node tree _ 0 Found Denote) as Means;rewrite Z.add_0_r in Means.
    unfold normalize_bits in *;change (scalar_modulus Index64 Index) with 18446744073709551616 in *.
    rewrite Z.mod_mod in Means by lia;exact Means.
Qed.

Lemma sy_scalar_node_sound : forall table operation args next value bindings,
  validate_scalar_operation Index64 operation=true -> sy_typed (map ScalarType (scalar_operands operation)) args=true ->
  good table -> Forall2 (means table) args bindings -> sy_scalar_node table operation args=Some (next,value) ->
  exists values result,bindings=map ScalarBinding values /\ eval_scalar Index64 operation values=Returned result /\
    good next /\ sy_extends table next /\ means next value (ScalarBinding result).
Proof.
  intros table operation args next value bindings Valid Typed Good Means Node;unfold sy_scalar_node in Node.
  destruct (sy_total operation args && forallb sy_plainb args) eqn:Check;[|discriminate];apply Bool.andb_true_iff in Check as [Total Plain].
  destruct (sy_defined_scalars _ _ (sy_typed_defined _ _ _ _ Typed Means)) as [values [-> [Args Nonpoison]]].
  destruct (sy_total_returns _ _ _ Total (sy_args_of_means _ _ _ Means) Args Nonpoison) as [bits Eval].
  destruct (sy_means_trees _ _ _ _ _ _ _ _ _ _ _ _ Means Plain) as [trees [Trees Denotes]].
  destruct (sy_node true table (DefScalar operation args)) as [[grown node]|] eqn:Grown;[|discriminate];cbn [option_map] in Node;injection Node as <- <-.
  assert (Tree:sy_definition_tree table (DefScalar operation args)=Some (TreeScalar operation trees)) by (cbn [sy_definition_tree];rewrite Trees;reflexivity).
  assert (Value:denote (TreeScalar operation trees)=Some (ScalarBinding (make_bits Index64 (scalar_result operation) bits))).
  { rewrite sy_denote_scalar,Denotes,sy_scalars_map,Eval;reflexivity. }
  assert (Defined:true=true -> forall tree,sy_definition_tree table (DefScalar operation args)=Some tree -> exists binding,denote tree=Some binding)
    by (intros _ tree Same;rewrite Tree in Same;injection Same as <-;eexists;exact Value).
  destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Grown Defined) as [Good' [Extends [tree [binding [Same [Found _]]]]]].
  rewrite Tree in Same;injection Same as <-.
  exists values,(make_bits Index64 (scalar_result operation) bits);split;[reflexivity|split;[exact Eval|split;[exact Good'|split;[exact Extends|]]]].
  apply sy_result_means;exists (TreeScalar operation trees);auto.
Qed.

(** ** Index arithmetic and the position of the group *)
Record sy_placed geo table : Prop := {
  placed_width:geo_width geo=width;
  placed_groups:geo_groups geo=groups;
  placed_range:sy_native geo=true -> 0<=block*groups /\ 0<=group /\ block*groups+group<modulus;
  placed_row:PositiveMap.find (geo_row geo) (sy_trees table)=Some (TreeAtom 0);
  placed_column:PositiveMap.find (geo_column geo) (sy_trees table)=Some (TreeAtom 1);
  placed_atoms:if geo_fold geo then 0<geo_columns geo -> atoms 0=(block*groups+group)/geo_columns geo /\ atoms 1=(block*groups+group) mod geo_columns geo
    else atoms 0=block*groups+group;
  placed_active:sy_native geo=true -> exists limit,means table (geo_limit geo) (ScalarBinding (Bits Index limit)) /\ geo_active geo=(block*groups+group<?limit) }.
Lemma sy_placed_extends : forall geo first second,sy_extends first second -> sy_placed geo first -> sy_placed geo second.
Proof.
  intros geo first second Extends Placed;constructor;try apply Placed.
  - exact (Extends _ _ (placed_row _ _ Placed)).
  - exact (Extends _ _ (placed_column _ _ Placed)).
  - intros NotSource;destruct (placed_active _ _ Placed NotSource) as [limit [Means Active]];exists limit;split;[|exact Active].
    eapply sy_means_extends;eassumption.
Qed.

Lemma sy_mod_shift : forall v x y,((v+x) mod modulus+y) mod modulus=(v+(x+y) mod modulus) mod modulus.
Proof. intros;rewrite Zplus_mod_idemp_l,Zplus_mod_idemp_r;f_equal;lia. Qed.
Lemma sy_mod_sub : forall v x y,((v+x) mod modulus-y) mod modulus=(v+(x-y) mod modulus) mod modulus.
Proof. intros;rewrite Zminus_mod_idemp_l,Zplus_mod_idemp_r;f_equal;lia. Qed.
Lemma sy_mod_add : forall a x b y,((a+x) mod modulus+(b+y) mod modulus) mod modulus=((a+b) mod modulus+(x+y) mod modulus) mod modulus.
Proof. intros;rewrite <-Zplus_mod,<-Zplus_mod;f_equal;lia. Qed.
Lemma sy_mod_mul : forall v x y,((v+x) mod modulus*y) mod modulus=((v*y) mod modulus+(x*y) mod modulus) mod modulus.
Proof. intros;rewrite Zmult_mod_idemp_l,<-Zplus_mod;f_equal;lia. Qed.

Lemma sy_index_eval : forall operation code x y,validate_scalar_operation Index64 operation=true -> scalar_instruction operation=Binary code ->
  sy_index_operation operation=true -> 0<=x<modulus -> 0<=y<modulus ->
  eval_scalar Index64 operation [Bits Index x;Bits Index y]=
    bind_execution (eval_binary_payload Index64 Index code (PayloadBits x) (PayloadBits y)) (fun p=>Returned (pack_scalar Index64 Index p)).
Proof.
  intros operation code x y Valid Instruction IndexOp X Y;unfold sy_index_operation in IndexOp.
  destruct (scalar_operands operation) as [|[[]|] [|[[]|] [|]]] eqn:Operands;try discriminate;destruct (scalar_result operation) eqn:Result;try discriminate.
  assert (Wx:value_wfb Index64 (Bits Index x)=true) by (apply value_wfb_spec;exact X).
  assert (Wy:value_wfb Index64 (Bits Index y)=true) by (apply value_wfb_spec;exact Y).
  unfold eval_scalar;rewrite Valid,Operands;cbn [scalar_arguments_check value_type scalar_type_eqb];rewrite Wx,Wy;cbn [andb].
  unfold eval_scalar_payload;rewrite Instruction,Result;reflexivity.
Qed.


Lemma sy_scale_sound : forall table node offset factor next value tree v,good table -> PositiveMap.find node (sy_trees table)=Some tree ->
  denote tree=Some (ScalarBinding (Bits Index v)) -> sy_scale table node offset factor=Some (next,value) ->
  good next /\ sy_extends table next /\ means next value (ScalarBinding (Bits Index (((v+offset) mod modulus*factor) mod modulus))).
Proof.
  intros table node offset factor next value tree v Good Found Denote Scale;unfold sy_scale in Scale.
  destruct (factor=?1) eqn:One.
  - injection Scale as <- <-;apply Z.eqb_eq in One;subst factor;rewrite Z.mul_1_r,Z.mod_mod by lia.
    split;[exact Good|split;[apply sy_extends_refl|eapply sy_shift_means;eassumption]].
  - destruct (sy_node true table (DefScale node factor)) as [[grown scaled]|] eqn:Grown;[|discriminate];cbn [option_map] in Scale;injection Scale as <- <-.
    assert (Tree:sy_definition_tree table (DefScale node factor)=Some (TreeScale tree factor)) by (cbn [sy_definition_tree];rewrite Found;reflexivity).
    assert (Value:denote (TreeScale tree factor)=Some (ScalarBinding (Bits Index ((v*factor) mod modulus)))) by (cbn [sy_denote];rewrite Denote;reflexivity).
    assert (Defined:true=true -> forall tree',sy_definition_tree table (DefScale node factor)=Some tree' -> exists binding,denote tree'=Some binding)
      by (intros _ tree' Same;rewrite Tree in Same;injection Same as <-;eexists;exact Value).
    destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Grown Defined) as [Good' [Extends [tree' [binding [Same [Found' _]]]]]].
    rewrite Tree in Same;injection Same as <-.
    split;[exact Good'|split;[exact Extends|]].
    replace (((v+offset) mod modulus*factor) mod modulus) with (((v*factor) mod modulus+offset*factor) mod modulus)
      by (rewrite Zmult_mod_idemp_l,Zplus_mod_idemp_l;f_equal;lia).
    eapply sy_shift_means;eassumption.
Qed.

Ltac sy_value_is e := match goal with |- context[ScalarBinding (Bits Index ?old)]=>
  replace old with e by (rewrite ?Zplus_mod_idemp_l,?Zplus_mod_idemp_r,?Zminus_mod_idemp_l,?Zmult_mod_idemp_l;f_equal;lia) end.
Lemma sy_binary_sound : forall geo table operation code first second x y next value,
  sy_placed geo table -> good table -> validate_scalar_operation Index64 operation=true -> scalar_instruction operation=Binary code ->
  sy_index_operation operation=true -> means table first (ScalarBinding (Bits Index x)) -> means table second (ScalarBinding (Bits Index y)) ->
  0<=x<modulus -> 0<=y<modulus -> sy_binary geo table code first second=Some (next,value) ->
  exists result,eval_scalar Index64 operation [Bits Index x;Bits Index y]=Returned result /\ good next /\ sy_extends table next /\
    means next value (ScalarBinding result).
Proof.
  intros geo table operation code first second x y next value Placed Good Valid Instruction IndexOp First Second X Y Binary.
  rewrite (sy_index_eval _ _ _ _ Valid Instruction IndexOp X Y).
  unfold sy_binary in Binary;destruct code;destruct first;try discriminate;destruct second;try discriminate.
  all:cbn [eval_binary_payload bind_execution pack_scalar];unfold make_bits,normalize_bits;try change (scalar_modulus Index64 Index) with modulus.
  - (* constant + index *)
    injection Binary as <- <-;destruct (sy_means_index_value _ _ _ _ Second) as [tree [v [Found [Denote Same]]]];injection Same as ->.
    destruct (sy_means_const _ _ _ _ First) as [Same _];injection Same as <- ->.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    sy_value_is ((v+(offset+bits)) mod modulus);eapply sy_shift_means;eassumption.
  - (* index + constant *)
    injection Binary as <- <-;destruct (sy_means_index_value _ _ _ _ First) as [tree [v [Found [Denote Same]]]];injection Same as ->.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    sy_value_is ((v+(offset+bits)) mod modulus);eapply sy_shift_means;eassumption.
  - (* index + index *)
    destruct (sy_node true table (DefAdd node node0)) as [[grown added]|] eqn:Grown;[|discriminate];injection Binary as <- <-.
    destruct (sy_means_index_value _ _ _ _ First) as [ta [va [FoundA [DenoteA Same]]]];injection Same as ->.
    destruct (sy_means_index_value _ _ _ _ Second) as [tb [vb [FoundB [DenoteB Same]]]];injection Same as ->.
    assert (Tree:sy_definition_tree table (DefAdd node node0)=Some (TreeAdd ta tb)) by (cbn [sy_definition_tree];rewrite FoundA,FoundB;reflexivity).
    assert (Value:denote (TreeAdd ta tb)=Some (ScalarBinding (Bits Index ((va+vb) mod modulus)))) by (cbn [sy_denote];rewrite DenoteA,DenoteB;reflexivity).
    assert (Defined:true=true -> forall tree,sy_definition_tree table (DefAdd node node0)=Some tree -> exists binding,denote tree=Some binding)
      by (intros _ tree Same;rewrite Tree in Same;injection Same as <-;eexists;exact Value).
    destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Grown Defined) as [Good' [Extends [tree [binding [Same [Found _]]]]]].
    rewrite Tree in Same;injection Same as <-.
    eexists;split;[reflexivity|split;[exact Good'|split;[exact Extends|]]].
    replace (((va+offset) mod modulus+(vb+offset0) mod modulus) mod modulus) with (((va+vb) mod modulus+(offset+offset0)) mod modulus)
      by (rewrite <-Zplus_mod,Zplus_mod_idemp_l;f_equal;lia).
    eapply sy_shift_means;eassumption.
  - (* the output, or the row *)
    destruct (sy_native geo) eqn:Native;[|discriminate].
    injection Binary as <- <-;destruct First as [RawA _];destruct Second as [RawB _];cbn [sy_raw] in RawA,RawB.
    injection RawA as <-;injection RawB as <-;destruct (placed_range _ _ Placed Native) as [R1 [R2 R3]].
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    rewrite Z.mod_small by lia;pose proof (placed_atoms _ _ Placed) as Atoms;destruct (geo_fold geo).
    + split;[reflexivity|cbn [sy_type defined_runtime_value];split;[reflexivity|cbn;lia]].
    + change (SyIndex (geo_row geo) 0) with (sy_shift (geo_row geo) 0).
      replace (block*groups+group) with (((atoms 0 mod modulus)+0) mod modulus) by (rewrite Z.add_0_r,Z.mod_mod,Atoms,Z.mod_small by lia;reflexivity).
      eapply sy_shift_means;[exact (placed_row _ _ Placed)|reflexivity].
  - (* index - constant *)
    injection Binary as <- <-;destruct (sy_means_index_value _ _ _ _ First) as [tree [v [Found [Denote Same]]]];injection Same as ->.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    sy_value_is ((v+(offset-bits)) mod modulus);eapply sy_shift_means;eassumption.
  - (* constant * index *)
    destruct (sy_means_index_value _ _ _ _ Second) as [tree [v [Found [Denote Same]]]];injection Same as ->.
    destruct (sy_means_const _ _ _ _ First) as [Same _];injection Same as <- ->.
    destruct (sy_scale_sound _ _ _ _ _ _ _ _ Good Found Denote Binary) as [Good' [Extends Means]].
    eexists;split;[reflexivity|split;[exact Good'|split;[exact Extends|]]];rewrite Z.mul_comm;exact Means.
  - (* index * constant *)
    destruct (sy_means_index_value _ _ _ _ First) as [tree [v [Found [Denote Same]]]];injection Same as ->.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    destruct (sy_scale_sound _ _ _ _ _ _ _ _ Good Found Denote Binary) as [Good' [Extends Means]].
    eexists;split;[reflexivity|split;[exact Good'|split;[exact Extends|]]];exact Means.
  - (* the first group of the block *)
    destruct (sy_native geo && (bits=?geo_groups geo)) eqn:Groups;[|discriminate];injection Binary as <- <-;apply Bool.andb_true_iff in Groups as [Native Groups];apply Z.eqb_eq in Groups;rewrite (placed_groups _ _ Placed) in Groups;subst bits.
    destruct First as [RawA _];cbn [sy_raw] in RawA;injection RawA as <-.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    destruct (placed_range _ _ Placed Native) as [R1 [R2 R3]].
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    rewrite Z.mod_small by lia;split;[reflexivity|cbn [sy_type defined_runtime_value];split;[reflexivity|cbn;lia]].
  - (* the group of a thread *)
    destruct (sy_native geo && (bits=?geo_width geo)) eqn:Width;[|discriminate];injection Binary as <- <-;apply Bool.andb_true_iff in Width as [Native Width];apply Z.eqb_eq in Width;rewrite (placed_width _ _ Placed) in Width;subst bits.
    destruct First as [RawA [Lane _]];cbn [sy_raw] in RawA;injection RawA as <-.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    destruct (placed_range _ _ Placed Native) as [R1 [R2 R3]].
    rewrite (proj2 (Z.eqb_neq width 0)) by lia;cbn [bind_execution pack_scalar];unfold make_bits,normalize_bits;try change (scalar_modulus Index64 Index) with modulus.
    rewrite Z.div_add_l,(Z.div_small lane width),Z.add_0_r,Z.mod_small by lia.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    split;[reflexivity|cbn [sy_type defined_runtime_value];split;[reflexivity|cbn;lia]].
  - (* the row of an output *)
    destruct (sy_native geo && geo_fold geo && (0<?bits) && (bits=?geo_columns geo)) eqn:Columns;[|discriminate];injection Binary as <- <-.
    apply Bool.andb_true_iff in Columns as [Columns Same];apply Bool.andb_true_iff in Columns as [Columns Positive];apply Bool.andb_true_iff in Columns as [Native Fold].
    apply Z.eqb_eq in Same;apply Z.ltb_lt in Positive;subst bits.
    destruct First as [RawA _];cbn [sy_raw] in RawA;injection RawA as <-.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    destruct (placed_range _ _ Placed Native) as [R1 [R2 R3]];pose proof (placed_atoms _ _ Placed) as Atoms;rewrite Fold in Atoms;destruct (Atoms Positive) as [Row _].
    rewrite (proj2 (Z.eqb_neq (geo_columns geo) 0)) by lia;cbn [bind_execution pack_scalar];unfold make_bits,normalize_bits;try change (scalar_modulus Index64 Index) with modulus.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    change (SyIndex (geo_row geo) 0) with (sy_shift (geo_row geo) 0);unfold sy_output.
    replace (((block*groups+group)/geo_columns geo) mod modulus) with (((atoms 0 mod modulus)+0) mod modulus) by (rewrite Z.add_0_r,Z.mod_mod,Row by lia;reflexivity).
    eapply sy_shift_means;[exact (placed_row _ _ Placed)|reflexivity].
  - (* the lane of a thread *)
    destruct (sy_native geo && (bits=?geo_width geo)) eqn:Width;[|discriminate];injection Binary as <- <-;apply Bool.andb_true_iff in Width as [Native Width];apply Z.eqb_eq in Width;rewrite (placed_width _ _ Placed) in Width;subst bits.
    destruct First as [RawA [Lane _]];cbn [sy_raw] in RawA;injection RawA as <-.
    destruct (sy_means_const _ _ _ _ Second) as [Same Wf];injection Same as <- ->.
    rewrite (proj2 (Z.eqb_neq width 0)) by lia;cbn [bind_execution pack_scalar];unfold make_bits,normalize_bits;try change (scalar_modulus Index64 Index) with modulus.
    rewrite Z.add_comm,Z.mod_add,(Z.mod_small lane width),Z.mod_small by lia.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    apply sy_const_means;apply value_wfb_spec;cbn;lia.
  - (* the column of an output *)
    destruct (sy_native geo && geo_fold geo && (0<?bits) && (bits=?geo_columns geo)) eqn:Columns;[|discriminate];injection Binary as <- <-.
    apply Bool.andb_true_iff in Columns as [Columns Same];apply Bool.andb_true_iff in Columns as [Columns Positive];apply Bool.andb_true_iff in Columns as [Native Fold].
    apply Z.eqb_eq in Same;apply Z.ltb_lt in Positive;subst bits.
    destruct First as [RawA _];cbn [sy_raw] in RawA;injection RawA as <-.
    destruct (sy_means_const _ _ _ _ Second) as [Same _];injection Same as <- ->.
    destruct (placed_range _ _ Placed Native) as [R1 [R2 R3]];pose proof (placed_atoms _ _ Placed) as Atoms;rewrite Fold in Atoms;destruct (Atoms Positive) as [_ Column].
    rewrite (proj2 (Z.eqb_neq (geo_columns geo) 0)) by lia;cbn [bind_execution pack_scalar];unfold make_bits,normalize_bits;try change (scalar_modulus Index64 Index) with modulus.
    eexists;split;[reflexivity|split;[exact Good|split;[apply sy_extends_refl|]]].
    change (SyIndex (geo_column geo) 0) with (sy_shift (geo_column geo) 0);unfold sy_output.
    replace (((block*groups+group) mod geo_columns geo) mod modulus) with (((atoms 1 mod modulus)+0) mod modulus) by (rewrite Z.add_0_r,Z.mod_mod,Column by lia;reflexivity).
    eapply sy_shift_means;[exact (placed_column _ _ Placed)|reflexivity].
Qed.

Lemma sy_index_arguments : forall operation first second,sy_index_operation operation=true ->
  scalar_arguments_check Index64 (scalar_operands operation) [first;second]=true -> Forall nonpoison_scalar [first;second] ->
  exists x y,first=Bits Index x /\ second=Bits Index y /\ 0<=x<modulus /\ 0<=y<modulus.
Proof.
  intros operation first second IndexOp Check Nonpoison;unfold sy_index_operation in IndexOp.
  destruct (scalar_operands operation) as [|[[]|] [|[[]|] [|]]];try discriminate.
  inversion Nonpoison as [|? ? [ta [x ->]] Rest];inversion Rest as [|? ? [tb [y ->]] _];subst.
  apply scalar_arguments_check_sound in Check;inversion Check as [|? ? ? ? [A WA] Tail];inversion Tail as [|? ? ? ? [B WB] _];subst.
  cbn [value_type] in A,B;subst;exists x,y;cbn in WA,WB;auto.
Qed.

Lemma sy_group_value_means : forall geo table binding,sy_placed geo table -> sy_native geo=true -> means table (sy_group_value geo) binding ->
  binding=ScalarBinding (Bits Index (block*groups+group)).
Proof.
  intros geo table binding Placed Native Means;destruct (placed_range _ _ Placed Native) as [R1 [R2 R3]];pose proof (placed_atoms _ _ Placed) as Atoms.
  unfold sy_group_value in Means;destruct (geo_fold geo).
  - destruct Means as [Raw _];cbn [sy_raw] in Raw;injection Raw as <-;reflexivity.
  - change (SyIndex (geo_row geo) 0) with (sy_shift (geo_row geo) 0) in Means.
    assert (Row:means table (sy_shift (geo_row geo) 0) (ScalarBinding (Bits Index (((atoms 0 mod modulus)+0) mod modulus))))
      by (eapply sy_shift_means;[exact (placed_row _ _ Placed)|reflexivity]).
    rewrite (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ Means Row),Z.add_0_r,Z.mod_mod,Atoms,Z.mod_small by lia;reflexivity.
Qed.

Lemma sy_scalar_sound : forall geo table operation args next value bindings,
  sy_placed geo table -> good table -> Forall2 (means table) args bindings -> sy_scalar geo table operation args=Some (next,value) ->
  exists values result,bindings=map ScalarBinding values /\ eval_scalar Index64 operation values=Returned result /\
    good next /\ sy_extends table next /\ means next value (ScalarBinding result).
Proof.
  intros geo table operation args next value bindings Placed Good Means Scalar;unfold sy_scalar in Scalar.
  destruct (sy_constants args) as [constants|] eqn:Constants.
  - destruct (sy_constants_means _ _ _ _ Constants Means) as [-> Wf].
    destruct (eval_scalar Index64 operation constants) as [[ty bits|ty]|r| |r|r] eqn:Eval;try discriminate;injection Scalar as <- <-.
    exists constants,(Bits ty bits);split;[reflexivity|split;[exact Eval|split;[exact Good|split;[apply sy_extends_refl|]]]].
    apply sy_const_means;apply value_wfb_spec;exact (proj2 (eval_scalar_return_typed _ _ _ _ Eval)).
  - destruct (validate_scalar_operation Index64 operation && sy_typed (map ScalarType (scalar_operands operation)) args) eqn:Check;[|discriminate].
    pose proof Check as Check';apply Bool.andb_true_iff in Check' as [Valid Typed].
    assert (Node:sy_scalar_node table operation args=Some (next,value) -> exists values result,bindings=map ScalarBinding values /\
      eval_scalar Index64 operation values=Returned result /\ good next /\ sy_extends table next /\ means next value (ScalarBinding result))
      by (intros Node;exact (sy_scalar_node_sound _ _ _ _ _ _ Valid Typed Good Means Node)).
    destruct (sy_defined_scalars _ _ (sy_typed_defined _ _ _ _ Typed Means)) as [values [Bindings [Args Nonpoison]]].
    destruct (scalar_instruction operation) as [literal|opcode|predicate|cast| |unknown] eqn:Instruction;try exact (Node Scalar).
    + destruct args as [|first [|second [|]]];try exact (Node Scalar).
      destruct (sy_index_operation operation) eqn:IndexOp;[|exact (Node Scalar)].
      destruct (sy_binary geo table opcode first second) as [[grown result]|] eqn:Binary;[|exact (Node Scalar)];injection Scalar as <- <-.
      subst bindings;destruct values as [|a [|b [|c values]]];cbn [map] in Means;
        inversion Means as [|? ? ? ? MeansA Rest];inversion Rest as [|? ? ? ? MeansB Rest'];inversion Rest'.
      destruct (sy_index_arguments _ _ _ IndexOp Args Nonpoison) as [xv [yv [-> [-> [X Y]]]]].
      destruct (sy_binary_sound _ _ _ _ _ _ _ _ _ _ Placed Good Valid Instruction IndexOp MeansA MeansB X Y Binary) as [result' [Eval [Good' [Extends Result]]]].
      exists [Bits Index xv;Bits Index yv],result';auto.
    + destruct args as [|first [|second [|]]];destruct predicate;try exact (Node Scalar).
      destruct (sy_native geo && sy_value_eqb first (sy_group_value geo) && sy_value_eqb second (geo_limit geo)) eqn:Group;[|exact (Node Scalar)].
      injection Scalar as <- <-;apply Bool.andb_true_iff in Group as [Group Limit];apply Bool.andb_true_iff in Group as [NotSource GroupValue].
      apply sy_value_eqb_spec in GroupValue;apply sy_value_eqb_spec in Limit;subst first second.
      subst bindings;destruct values as [|a [|b [|c values]]];cbn [map] in Means;
        inversion Means as [|? ? ? ? MeansA Rest];inversion Rest as [|? ? ? ? MeansB Rest'];inversion Rest'.
      injection (sy_group_value_means _ _ _ Placed NotSource MeansA) as ->.
      destruct (placed_active _ _ Placed NotSource) as [limit [MeansL Active]].
      injection (sy_means_unique _ _ _ _ _ _ _ _ _ _ _ _ _ MeansB MeansL) as ->.
      exists [Bits Index (block*groups+group);Bits Index limit],(Bits (Integer W1) (if block*groups+group<?limit then 1 else 0)).
      split;[reflexivity|split;[|split;[exact Good|split;[apply sy_extends_refl|]]]].
      * destruct (validate_scalar_operation_sound _ _ Valid) as [Shape _];rewrite Instruction in Shape;destruct Shape as [t [Operands Result]].
        unfold eval_scalar;rewrite Valid,Args;unfold eval_scalar_payload;rewrite Instruction;cbn [payload_of eval_compare_payload compare_bits value_type].
        cbn [bind_execution pack_scalar];rewrite Result;unfold make_bits,normalize_bits;f_equal;f_equal;destruct (_<?_);reflexivity.
      * rewrite Active;unfold sy_flag;destruct (_<?_);apply sy_const_means;reflexivity.
    + destruct args as [|[ty bits| | | | | | | | | |] [|yes [|no [|]]]];try exact (Node Scalar).
      injection Scalar as <- <-.
      subst bindings;destruct values as [|p [|a [|b [|c values]]]];cbn [map] in Means;
        inversion Means as [|? ? ? ? MeansP Rest];inversion Rest as [|? ? ? ? MeansA Rest'];inversion Rest' as [|? ? ? ? MeansB Rest''];inversion Rest''.
      destruct (sy_means_const _ _ _ _ MeansP) as [Same _];injection Same as ->.
      destruct (validate_scalar_operation_sound _ _ Valid) as [Shape _];rewrite Instruction in Shape;cbn [scalar_shape] in Shape.
      pose proof Args as Args';rewrite Shape in Args';apply scalar_arguments_check_sound in Args'.
      inversion Args' as [|? ? ? ? _ Tail];inversion Tail as [|? ? ? ? [TA WA] Tail'];inversion Tail' as [|? ? ? ? [TB WB] _];subst.
      inversion Nonpoison as [|? ? _ NP];inversion NP as [|? ? [ta [za ->]] NP'];inversion NP' as [|? ? [tb [zb ->]] _];subst.
      cbn [value_type] in TA,TB;subst ta tb.
      exists [Bits ty bits;Bits (scalar_result operation) za;Bits (scalar_result operation) zb].
      exists (if bits=?0 then Bits (scalar_result operation) zb else Bits (scalar_result operation) za).
      split;[reflexivity|split;[|split;[exact Good|split;[apply sy_extends_refl|]]]].
      * unfold eval_scalar;rewrite Valid,Args;unfold eval_scalar_payload;rewrite Instruction;cbn [payload_of eval_select_payload bind_execution pack_scalar].
        destruct (bits=?0);cbn [pack_scalar];unfold make_bits;[rewrite (normalize_bits_small _ _ zb WB)|rewrite (normalize_bits_small _ _ za WA)];reflexivity.
      * destruct (bits=?0);assumption.
Qed.

(** ** Floating operations *)
Lemma sy_floating_sound : forall table operation args next value bindings,
  good table -> Forall2 (means table) args bindings -> sy_floating table operation args=Some (next,value) ->
  exists result,eval_floating_in (config_hardware cfg) Index64 operation bindings=Returned result /\
    good next /\ sy_extends table next /\ means next value result.
Proof.
  intros table operation args next value bindings Good Means Floating;unfold sy_floating in Floating.
  destruct (sy_typed (floating_operation_operands operation) args) eqn:Typed;[|discriminate].
  pose proof (sy_typed_defined _ _ _ _ Typed Means) as Defined.
  assert (Node:sy_float_node table operation args=Some (next,value) -> exists result,eval_floating_in (config_hardware cfg) Index64 operation bindings=Returned result /\
    good next /\ sy_extends table next /\ means next value result).
  { intros Node;unfold sy_float_node in Node.
    destruct (floating_scalar_total_check operation && forallb sy_plainb args) eqn:Check;[|discriminate];apply Bool.andb_true_iff in Check as [Total Plain].
    destruct (floating_scalar_total (config_hardware cfg) _ _ _ Total Defined) as [result [Eval Result]].
    destruct (sy_means_trees _ _ _ _ _ _ _ _ _ _ _ _ Means Plain) as [trees [Trees Denotes]].
    assert (Tree:sy_definition_tree table (DefFloat operation args)=Some (TreeFloat operation trees)) by (cbn [sy_definition_tree];rewrite Trees;reflexivity).
    assert (Value:denote (TreeFloat operation trees)=Some result) by (rewrite sy_denote_float,Denotes,Eval;reflexivity).
    assert (Defined':true=true -> forall tree,sy_definition_tree table (DefFloat operation args)=Some tree -> exists binding,denote tree=Some binding)
      by (intros _ tree Same;rewrite Tree in Same;injection Same as <-;eexists;exact Value).
    destruct (sy_node true table (DefFloat operation args)) as [[grown node]|] eqn:Grown;[|discriminate].
    destruct (sy_node_sound _ _ _ _ _ _ _ _ _ _ Good Grown Defined') as [Good' [Extends [tree [binding [Same [Found _]]]]]].
    rewrite Tree in Same;injection Same as <-.
    destruct (floating_operation_result operation) as [ty|constraints|format|format constraints] eqn:ResultType;try discriminate;
      [destruct ty as [w|];[|discriminate]|];injection Node as <- <-;
      (exists result;split;[exact Eval|split;[exact Good'|split;[exact Extends|]]]);
      (split;[cbn [sy_raw sy_tree_of];rewrite Found;exact Value|cbn [sy_type];exact Result]). }
  destruct operation;try exact (Node Floating).
  - destruct args as [|[ty bits| | | | | | | | | |] [|yes [|no [|]]]];try exact (Node Floating);injection Floating as <- <-.
    inversion Means as [|? bindC ? ? MeansC Rest];inversion Rest as [|? bindY ? ? MeansY Rest'];inversion Rest' as [|? bindN ? ? MeansN Rest''];inversion Rest'';subst.
    destruct (sy_means_const _ _ _ _ MeansC) as [-> _].
    inversion Defined as [|? ? ? ? DC DRest];inversion DRest as [|? ? ? ? DY DRest'];inversion DRest' as [|? ? ? ? DN _];subst.
    cbn [defined_runtime_value] in DC;destruct DC as [-> _].
    exists (if bits=?0 then bindN else bindY);split;[|split;[exact Good|split;[apply sy_extends_refl|destruct (bits=?0);assumption]]].
    rewrite eval_floating_in_non_hardware by reflexivity;apply floating_select_exact.
    + apply defined_runtime_arguments_checked;exact Defined.
    + apply defined_runtime_value_checked;destruct (bits=?0);assumption.
  - destruct to_floating.
    + destruct args as [|[| | | |node actual| | | | | |] [|]];try exact (Node Floating).
      destruct (floating_format_eqb format actual) eqn:Same;[|discriminate];apply floating_format_eqb_spec in Same;subst actual;injection Floating as <- <-.
      inversion Means as [|? word ? ? MeansW Rest];inversion Rest;subst.
      destruct MeansW as [Raw Typed'];cbn [sy_raw sy_tree_of] in Raw.
      destruct (PositiveMap.find node (sy_trees table)) as [tree|] eqn:Found;[|discriminate];cbn [option_map sy_denote] in Raw.
      destruct (denote tree) as [[| |[actual raw|]|]|] eqn:Denote;try discriminate.
      destruct (floating_format_eqb actual format) eqn:Same;[|discriminate];apply floating_format_eqb_spec in Same;subst actual;injection Raw as <-.
      cbn [sy_type defined_runtime_value floating_bitcast_to_integer] in Typed';destruct Typed' as [_ Wf].
      exists (floating_bitcast_from_integer format raw);split;[|split;[exact Good|split;[apply sy_extends_refl|]]].
      * rewrite eval_floating_in_non_hardware by reflexivity;unfold eval_floating.
        rewrite (defined_runtime_arguments_checked _ _ _ Defined);cbn [floating_operation_check andb eval_floating_payload bind_execution floating_operation_result].
        cbn [floating_bitcast_to_integer bind_execution];rewrite (floating_bitcast_from_integer_checked _ _ _ Wf);reflexivity.
      * split;[cbn [sy_raw sy_tree_of];rewrite Found;exact Denote|].
        cbn [sy_type defined_runtime_value floating_bitcast_from_integer];split;[reflexivity|].
        unfold floating_raw_valid;rewrite <-(floating_bitcast_capacity Index64);exact Wf.
    + destruct args as [|[| | |node actual| | | | | | |] [|]];try exact (Node Floating);injection Floating as <- <-.
      inversion Means as [|? float ? ? MeansF Rest];inversion Rest;subst.
      inversion Defined as [|? ? ? ? DF _];subst;destruct float as [| |[actual' raw|]|];cbn [defined_runtime_value] in DF;try contradiction.
      destruct DF as [-> Valid].
      cbn [sy_typed sy_type] in Typed;apply Bool.andb_true_iff in Typed as [Typed _];apply Bool.andb_true_iff in Typed as [Typed _].
      apply runtime_type_eqb_spec in Typed;injection Typed as ->.
      destruct MeansF as [Raw _];cbn [sy_raw sy_tree_of] in Raw.
      destruct (PositiveMap.find node (sy_trees table)) as [tree|] eqn:Found;[|discriminate].
      exists (floating_bitcast_to_integer format raw);split;[|split;[exact Good|split;[apply sy_extends_refl|]]].
      * rewrite eval_floating_in_non_hardware by reflexivity;unfold eval_floating.
        rewrite (defined_runtime_arguments_checked _ _ _ Defined);cbn [floating_operation_check andb eval_floating_payload bind_execution floating_operation_result].
        rewrite (floating_bitcast_to_integer_checked _ _ _ Valid);reflexivity.
      * split;[cbn [sy_raw sy_tree_of];rewrite Found;cbn [option_map sy_denote];rewrite Raw,(proj2 (floating_format_eqb_spec _ _) eq_refl);reflexivity|].
        cbn [sy_type defined_runtime_value floating_bitcast_to_integer];split;[reflexivity|].
        cbn [value_well_formed];rewrite (floating_bitcast_capacity Index64);exact Valid.
Qed.

End Scalar.
