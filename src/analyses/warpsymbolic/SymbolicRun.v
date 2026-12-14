(** * Symbolic execution of structured code and of 32 lanes in lockstep *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeTypes RuntimeBinding FloatingOps
  FloatingBitcast FloatingTransportTotality FloatingArithmeticTotality StaticTypes Structured StructuredIR WarpProgram.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding Memref LaunchContext.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable execution.StoreViewFrame.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** A group of [geo_width] lanes computes output group [block*geo_groups+thread/geo_width].
    With [geo_fold] the group is one output [row*columns+column]; otherwise it is one row. *)
Record sy_geometry := {
  geo_width:Z; geo_groups:Z; geo_columns:Z; geo_fold:bool;
  geo_row:positive; geo_column:positive; geo_limit:sy_value;
  geo_active:bool; geo_lane:Z; geo_output:nat; geo_loads:bool }.

Definition sy_index_operation operation := match scalar_operands operation,scalar_result operation with
  | [Index;Index],Index=>true | _,_=>false end.
Definition sy_word := scalar_modulus Index64 Index.
Definition sy_shift node offset := SyIndex node (offset mod sy_word).
Definition sy_scale table node offset factor := if factor=?1 then Some (table,sy_shift node offset) else
  option_map (fun '(next,scaled)=>(next,sy_shift scaled (offset*factor))) (sy_node true table (DefScale node factor)).
(** Rules for thread and group values hold only off a fold source, which never holds them. *)
Definition sy_native geo := negb (geo_fold geo && geo_loads geo).
Definition sy_binary geo table opcode first second : option (sy_table*sy_value) := match opcode,first,second with
  | Add,SyIndex node x,SyConst _ y | Add,SyConst _ y,SyIndex node x=>Some (table,sy_shift node (x+y))
  | Sub,SyIndex node x,SyConst _ y=>Some (table,sy_shift node (x-y))
  | Add,SyIndex a x,SyIndex b y=>option_map (fun '(next,node)=>(next,sy_shift node (x+y))) (sy_node true table (DefAdd a b))
  | Mul,SyIndex node x,SyConst _ y | Mul,SyConst _ y,SyIndex node x=>sy_scale table node x y
  | DivU,SyThread _,SyConst _ y=>if sy_native geo && (y=?geo_width geo) then Some (table,SyGroup) else None
  | RemU,SyThread lane,SyConst _ y=>if sy_native geo && (y=?geo_width geo) then Some (table,SyConst Index lane) else None
  | Mul,SyBlock,SyConst _ y=>if sy_native geo && (y=?geo_groups geo) then Some (table,SyBase) else None
  | Add,SyBase,SyGroup=>if sy_native geo then Some (table,if geo_fold geo then SyOutput else SyIndex (geo_row geo) 0) else None
  | DivU,SyOutput,SyConst _ y=>if sy_native geo && geo_fold geo && (0<?y) && (y=?geo_columns geo) then Some (table,SyIndex (geo_row geo) 0) else None
  | RemU,SyOutput,SyConst _ y=>if sy_native geo && geo_fold geo && (0<?y) && (y=?geo_columns geo) then Some (table,SyIndex (geo_column geo) 0) else None
  | _,_,_=>None end.
Definition sy_group_value geo := if geo_fold geo then SyOutput else SyIndex (geo_row geo) 0.
Definition sy_flag (value:bool) := SyConst (Integer W1) (if value then 1 else 0).

Fixpoint sy_constants values := match values with
  | []=>Some [] | SyConst ty bits::values=>option_map (cons (Bits ty bits)) (sy_constants values) | _=>None end.
(** A view never stands for a scalar or a floating value. *)
Definition sy_viewb value := match value with SyView _ _=>true | _=>false end.
Fixpoint sy_typed types values := match types,values with
  | [],[]=>true | ty::types,value::values=>runtime_type_eqb (sy_type value) ty && negb (sy_viewb value) && sy_typed types values | _,_=>false end.
(** Total operations, and unsigned division or remainder by a nonzero constant. *)
Definition sy_total operation arguments := scalar_total_check Index64 operation ||
  validate_scalar_operation Index64 operation && match scalar_instruction operation,arguments with
    | Binary DivU,[_;SyConst _ divisor] | Binary RemU,[_;SyConst _ divisor]=>negb (divisor=?0) | _,_=>false end.
Definition sy_scalar_node table operation arguments := if sy_total operation arguments && forallb sy_plainb arguments then
    option_map (fun '(next,node)=>(next,match scalar_result operation with Index=>SyIndex node 0 | ty=>SyScalar node ty end))
      (sy_node true table (DefScalar operation arguments)) else None.
Definition sy_scalar geo table operation arguments : option (sy_table*sy_value) := match sy_constants arguments with
  | Some values=>match eval_scalar Index64 operation values with Returned (Bits ty bits)=>Some (table,SyConst ty bits) | _=>None end
  | None=>if validate_scalar_operation Index64 operation && sy_typed (map ScalarType (scalar_operands operation)) arguments then
    match scalar_instruction operation,arguments with
    | Binary opcode,[first;second]=>if sy_index_operation operation then
        match sy_binary geo table opcode first second with Some result=>Some result | None=>sy_scalar_node table operation arguments end
        else sy_scalar_node table operation arguments
    | Compare ULt,[first;second]=>if sy_native geo && sy_value_eqb first (sy_group_value geo) && sy_value_eqb second (geo_limit geo)
        then Some (table,sy_flag (geo_active geo)) else sy_scalar_node table operation arguments
    | Select,[SyConst _ bits;yes;no]=>Some (table,if bits=?0 then no else yes)
    | _,_=>sy_scalar_node table operation arguments end else None end.

Definition sy_float_node table operation arguments := if floating_scalar_total_check operation && forallb sy_plainb arguments then
    match sy_node true table (DefFloat operation arguments),floating_operation_result operation with
    | Some (next,node),FloatingType format=>Some (next,SyFloat node format)
    | Some (next,node),ScalarType ty=>match ty with Index=>None | _=>Some (next,SyScalar node ty) end
    | _,_=>None end else None.
Definition sy_floating table operation arguments : option (sy_table*sy_value) :=
  if sy_typed (floating_operation_operands operation) arguments then match operation,arguments with
    | FloatSelect _,[SyConst _ bits;yes;no]=>Some (table,if bits=?0 then no else yes)
    | FloatBitcast false _,[SyFloat node format]=>Some (table,SyWord node format)
    | FloatBitcast true format,[SyWord node actual]=>if floating_format_eqb format actual then Some (table,SyFloat node format) else None
    | _,_=>sy_float_node table operation arguments end else None.

(** The key of a name, in logarithmic time: [Pos.of_succ_nat] is linear in the name, and fresh names are large.
    The fuel [n] is never the limit, since [n] halves at each step. *)
Fixpoint sy_pos_fuel (fuel n:nat) : positive := match fuel with
  | O=>1%positive
  | S fuel=>if Nat.eqb n 0 then 1%positive else if Nat.eqb (n mod 2) 0 then xO (sy_pos_fuel fuel (n/2)) else xI (sy_pos_fuel fuel (n/2)) end.
Definition sy_pos (n:nat) := sy_pos_fuel n n.
Definition sy_environment := PositiveMap.t sy_value.
Definition sy_get (env:sy_environment) id := PositiveMap.find (sy_pos id) env.
Definition sy_set (env:sy_environment) id value : sy_environment := PositiveMap.add (sy_pos id) value env.
Fixpoint sy_gets env ids := match ids with
  | []=>Some [] | id::ids=>match sy_get env id,sy_gets env ids with Some value,Some values=>Some (value::values) | _,_=>None end end.
(** A name that is already bound is refused. *)
Definition sy_bind (geo:sy_geometry) env id value := match sy_get env id with None=>Some (sy_set env id value) | Some _=>None end.
Fixpoint sy_binds geo env ids values := match ids,values with
  | [],[]=>Some env
  | id::ids,value::values=>match sy_bind geo env id value with Some next=>sy_binds geo next ids values | None=>None end
  | _,_=>None end.

Definition sy_loaded node element := match element with
  | FloatingType format=>Some (SyFloat node format) | ScalarType Index=>None | ScalarType ty=>Some (SyScalar node ty) | _=>None end.
(** Instructions that bind one value and do not write. *)
Definition sy_pure geo table env instruction : option (sy_table*(nat*sy_value)) := match instruction with
  | ScalarInstruction id operation operands=>match sy_gets env operands with
    | Some arguments=>option_map (fun '(next,value)=>(next,(id,value))) (sy_scalar geo table operation arguments) | None=>None end
  | FloatingInstruction id operation operands=>match sy_gets env operands with
    | Some arguments=>option_map (fun '(next,value)=>(next,(id,value))) (sy_floating table operation arguments) | None=>None end
  | LoadInstruction id view [index]=>match sy_get env view,sy_get env index with
    | Some (SyView parameter element),Some value=>if Nat.eqb parameter (geo_output geo) then None else
      if runtime_type_eqb (sy_type value) (ScalarType Index) && sy_plainb value then
        match sy_node (geo_loads geo) table (DefLoad parameter value) with
        | Some (next,node)=>option_map (fun value=>(next,(id,value))) (sy_loaded node element) | None=>None end else None
    | _,_=>None end
  | DimInstruction id view dimension=>match sy_get env view,sy_get env dimension with
    | Some (SyView parameter _),Some (SyConst Index bits)=>
      option_map (fun '(next,node)=>(next,(id,SyIndex node 0))) (sy_node (geo_loads geo) table (DefDim parameter bits))
    | _,_=>None end
  | GpuIdentityInstruction id operation []=>if geo_loads geo || negb (identity_declaration_check operation) then None else
    match identity_kind operation,identity_axis operation with
    | GpuBlockId,AxisX=>Some (table,(id,SyBlock)) | GpuThreadId,AxisX=>Some (table,(id,SyThread (geo_lane geo))) | _,_=>None end
  | _=>None end.

(** Writes to the output, newest first. *)
Definition sy_writes := list (sy_value*sy_value).
Definition sy_state := (sy_table*sy_writes)%type.
Definition sy_signed bits := signed_bits Index64 Index bits.
Section Loop.
Variable body:sy_state -> Z -> list sy_value -> option (sy_state*list sy_value).
Fixpoint sy_loop (count:nat) state iv upper step values := match count with
  | O=>if iv<?upper then None else Some (state,values)
  | S count=>if iv<?upper then if signed_index_rangeb Index64 (iv+step) then
      match body state iv values with Some (next,values)=>sy_loop count next (iv+step) upper step values | None=>None end else None
    else Some (state,values) end.
End Loop.

Fixpoint sy_region geo expected types (region:structured_region) (state:sy_state) env {struct region} : option (sy_state*list sy_value) := match region with
  | RegionEnd kind ids=>if exit_eqb kind expected then match sy_gets env ids with
    | Some values=>if sy_typed types values && forallb (fun value=>match value with SyView _ _=>false | _=>true end) values
      then Some (state,values) else None | None=>None end else None
  | RegionDo instruction next=>match sy_instruction geo instruction state env with
    | Some (after,local)=>sy_region geo expected types next after local | None=>None end end
with sy_instruction geo instruction (state:sy_state) env {struct instruction} : option (sy_state*sy_environment) := match instruction with
  | StoreInstruction view value [index]=>match sy_get env view,sy_get env value,sy_get env index with
    | Some (SyView parameter element),Some stored,Some place=>
      if Nat.eqb parameter (geo_output geo) && runtime_type_eqb (sy_type stored) element && sy_plainb stored && sy_plainb place &&
        runtime_type_eqb (sy_type place) (ScalarType Index) then Some ((fst state,(place,stored)::snd state),env) else None
    | _,_,_=>None end
  | IfInstruction condition results types yes no=>match sy_get env condition with
    | Some (SyConst (Integer W1) bits)=>
      match (if bits=?0 then sy_region geo YieldExit types no state env else sy_region geo YieldExit types yes state env) with
      | Some (after,values)=>option_map (pair after) (sy_binds geo env results values) | None=>None end
    | _=>None end
  | ForInstruction lower upper step induction arguments initial results types body=>
    match sy_get env lower,sy_get env upper,sy_get env step,sy_gets env initial with
    | Some (SyConst Index lo),Some (SyConst Index hi),Some (SyConst Index delta),Some values=>
      if (0 <? sy_signed delta) && sy_typed types values && Nat.eqb (List.length arguments) (List.length types) &&
        Nat.eqb (List.length results) (List.length types) && forallb (fun value=>match value with SyView _ _=>false | _=>true end) values then
        match sy_loop (fun state iv values=>match sy_binds geo env (induction::arguments) (SyConst Index (normalize_bits Index64 Index iv)::values) with
            | Some local=>sy_region geo YieldExit types body state local | None=>None end)
          (Z.to_nat (sy_signed hi-sy_signed lo)) state (sy_signed lo) (sy_signed hi) (sy_signed delta) values with
        | Some (after,values)=>option_map (pair after) (sy_binds geo env results values) | None=>None end else None
    | _,_,_,_=>None end
  | _=>match sy_pure geo (fst state) env instruction with
    | Some (next,(id,value))=>option_map (pair (next,snd state)) (sy_bind geo env id value) | None=>None end end.

(** ** Lanes in lockstep *)
Definition sy_at_lane geo lane := {|geo_width:=geo_width geo;geo_groups:=geo_groups geo;geo_columns:=geo_columns geo;geo_fold:=geo_fold geo;
  geo_row:=geo_row geo;geo_column:=geo_column geo;geo_limit:=geo_limit geo;geo_active:=geo_active geo;geo_lane:=Z.of_nat lane;
  geo_output:=geo_output geo;geo_loads:=geo_loads geo|}.
Definition sy_lane := (sy_environment*sy_writes)%type.
Fixpoint sy_each geo instruction table lane (lanes:list sy_lane) : option (sy_table*list sy_lane) := match lanes with
  | []=>Some (table,[])
  | (env,writes)::rest=>match sy_instruction (sy_at_lane geo lane) instruction (table,writes) env with
    | Some ((next,writes),env)=>option_map (fun '(last,rest)=>(last,(env,writes)::rest)) (sy_each geo instruction next (S lane) rest)
    | None=>None end end.
Definition sy_word_of exchange (lane:sy_lane) := match sy_get (fst lane) (wpx_word exchange) with
  | Some value=>if runtime_type_eqb (sy_type value) (ScalarType (Integer W32)) && sy_plainb value then Some value else None | None=>None end.
Fixpoint sy_words exchange lanes := match lanes with
  | []=>Some [] | lane::lanes=>match sy_word_of exchange lane,sy_words exchange lanes with
    | Some word,Some words=>Some (word::words) | _,_=>None end end.
Fixpoint sy_answers geo exchange (words:list sy_value) lane (lanes:list sy_lane) : option (list sy_lane) := match lanes with
  | []=>Some []
  | (env,writes)::rest=>match nth_error words (Nat.lxor lane (wpx_delta exchange)) with
    | Some word=>match sy_bind geo env (wpx_result exchange) word,sy_answers geo exchange words (S lane) rest with
      | Some env,Some rest=>Some ((env,writes)::rest) | _,_=>None end
    | None=>None end end.
(** The log holds, for every exchange, the words that the lanes sent. *)
Fixpoint sy_lockstep geo exchanges region table lanes : option (sy_table*list sy_lane*list (wp_exchange*list sy_value)) := match region with
  | RegionEnd ReturnExit []=>Some (table,lanes,[])
  | RegionEnd _ _=>None
  | RegionDo instruction next=>
    match match instruction with ScalarInstruction result _ _=>find (fun exchange=>Nat.eqb (wpx_result exchange) result) exchanges | _=>None end with
    | Some exchange=>match sy_words exchange lanes with
      | Some words=>match sy_answers geo exchange words 0 lanes with
        | Some lanes=>option_map (fun '(result,log)=>(result,(exchange,words)::log)) (sy_lockstep geo exchanges next table lanes) | None=>None end
      | None=>None end
    | None=>match sy_each geo instruction table 0 lanes with
      | Some (after,lanes)=>sy_lockstep geo exchanges next after lanes | None=>None end end end.

(** ** The source: [root; for row { prefix; for column { body; store } }] *)
Definition sy_straightb instruction := match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | LoadInstruction _ _ _ | DimInstruction _ _ _=>true | _=>false end.
Fixpoint sy_take (accept:structured_instruction->bool) region := match region with
  | RegionDo instruction next=>if accept instruction then let '(code,rest):=sy_take accept next in (instruction::code,rest) else ([],region)
  | _=>([],region) end.
Definition sy_columnb instruction := match instruction with ForInstruction _ _ _ _ _ _ _ _ _=>true | _=>sy_straightb instruction end.
Record sy_source := { src_root:list structured_instruction; src_zero:nat; src_rows:nat; src_one:nat; src_row:nat; src_prefix:list structured_instruction;
  src_low:nat; src_columns:nat; src_step:nat; src_column:nat; src_body:list structured_instruction; src_view:nat; src_value:nat; src_index:nat }.
Definition sy_parse region := let '(root,rest):=sy_take sy_straightb region in match rest with
  | RegionDo (ForInstruction zero rows one row [] [] [] [] body) (RegionEnd ReturnExit [])=>
    let '(prefix,rest):=sy_take sy_straightb body in match rest with
    | RegionDo (ForInstruction low columns step column [] [] [] [] body) (RegionEnd YieldExit [])=>
      let '(body,rest):=sy_take sy_columnb body in match rest with
      | RegionDo (StoreInstruction view value [index]) (RegionEnd YieldExit [])=>
        Some {|src_root:=root;src_zero:=zero;src_rows:=rows;src_one:=one;src_row:=row;src_prefix:=prefix;src_low:=low;src_columns:=columns;src_step:=step;
          src_column:=column;src_body:=body;src_view:=view;src_value:=value;src_index:=index|}
      | _=>None end
    | _=>None end
  | _=>None end.

(** Source code that ran: every instruction whose operands are known is evaluated; the others are kept in order. *)
Fixpoint sy_known geo code table env : sy_table*sy_environment*list structured_instruction := match code with
  | []=>(table,env,[])
  | instruction::code=>match sy_instruction geo instruction (table,[]) env with
    | Some ((next,[]),local)=>sy_known geo code next local
    | _=>let '(result,later):=sy_known geo code table env in (result,instruction::later) end end.
(** The column body, evaluated for each column. A row first evaluates, once, every body instruction
    whose operands are known without the column ([sy_known] in [sy_cells_of]); each column runs the rest. *)
Fixpoint sy_body geo code table env : option (sy_table*sy_environment) := match code with
  | []=>Some (table,env)
  | instruction::code=>match sy_instruction geo instruction (table,[]) env with
    | Some ((next,[]),local)=>sy_body geo code next local | _=>None end end.
(** The column body stores nothing: its one store follows it. *)
Definition sy_store_freeb (code:list structured_instruction) :=
  forallb (fun instruction=>match instruction_store_views instruction with []=>true | _=>false end) code.
(** The stored index and value of one column. *)
Definition sy_stored geo source code table env : option (sy_table*(sy_value*sy_value)) := match sy_body geo code table env with
  | Some (next,local)=>match sy_get local (src_index source),sy_get local (src_value source) with
    | Some index,Some value=>Some (next,(index,value)) | _,_=>None end
  | None=>None end.
Fixpoint sy_columns geo source code env base count first table (cells:PositiveMap.t (sy_value*sy_value)) := match count with
  | O=>Some (table,cells)
  | S count=>match sy_binary geo table Add base (SyConst Index first) with
    | Some (table,place)=>match sy_stored geo source code table (sy_set env (src_column source) (SyConst Index first)) with
      | Some (next,(index,value))=>if sy_value_eqb index place then
          sy_columns geo source code env base count (first+1) next (PositiveMap.add (Z.to_pos (first+1)) (index,value) cells) else None
      | None=>None end
    | None=>None end end.

(** Every write is one unused cell. *)
Definition sy_offset base value := match base,value with
  | SyIndex a x,SyIndex b y=>if Pos.eqb a b then Some ((y-x) mod sy_word) else None | _,_=>None end.
Fixpoint sy_match base (writes:sy_writes) (cells:PositiveMap.t (sy_value*sy_value)) := match writes with
  | []=>Some cells
  | (index,value)::writes=>match sy_offset base index with
    | Some offset=>let key:=Z.to_pos (offset+1) in match PositiveMap.find key cells with
      | Some (expected,stored)=>if sy_value_eqb index expected && sy_value_eqb value stored
        then sy_match base writes (PositiveMap.remove key cells) else None
      | None=>None end
    | None=>None end end.

Fixpoint sy_parameters (parameters:list (nat*runtime_type)) table env := match parameters with
  | []=>Some (table,env)
  | (id,ty)::rest=>match ty with
    | ScalarType Index=>match sy_node true table (DefParameter id) with
      | Some (next,node)=>sy_parameters rest next (sy_set env id (SyIndex node 0)) | None=>None end
    | FloatingMemrefType format _=>sy_parameters rest table (sy_set env id (SyView id (FloatingType format)))
    | MemrefType constraints=>sy_parameters rest table (sy_set env id (SyView id (ScalarType (storage_type (constraint_element constraints)))))
    | _=>None end end.

(** The exchanges that a lockstep run met, in order, are the program's exchanges. *)
Fixpoint sy_same_results (log:list (wp_exchange*list sy_value)) (exchanges:list wp_exchange) := match log,exchanges with
  | [],[]=>true
  | (met,_)::log,exchange::exchanges=>Nat.eqb (wpx_result met) (wpx_result exchange) && sy_same_results log exchanges
  | _,_=>false end.
(** The geometry of a check, the limit of the active groups, and the stored cells. *)
Definition sy_geo fold width groups output row column limit columns active loads :=
  {|geo_width:=Z.of_nat width;geo_groups:=groups;geo_columns:=columns;geo_fold:=fold;geo_row:=row;geo_column:=column;
    geo_limit:=limit;geo_active:=active;geo_lane:=0;geo_output:=output;geo_loads:=loads|}.
Definition sy_limit_of (fold:bool) geo (table:sy_table) (rows:sy_value) (columns:Z) : option (sy_table*sy_value) :=
  if fold then match sy_constants [rows] with Some _=>match rows with SyConst ty bits=>Some (table,SyConst ty (bits*columns)) | _=>None end
    | None=>sy_binary geo table Mul rows (SyConst Index columns) end else Some (table,rows).
Definition sy_cells_of (fold:bool) geo source (table:sy_table) (env:sy_environment) (base:sy_value) (columns:Z)
  : option (sy_table*sy_value*PositiveMap.t (sy_value*sy_value)) :=
  if fold then match sy_binary geo table Add base (SyIndex (geo_column geo) 0) with
      | Some (table,place)=>match sy_stored geo source (src_body source) table (sy_set env (src_column source) (SyIndex (geo_column geo) 0)) with
        | Some (table,(index,value))=>if sy_value_eqb index place then Some (table,place,PositiveMap.add 1%positive (index,value) (PositiveMap.empty _)) else None
        | None=>None end
      | None=>None end
  else if sy_store_freeb (src_body source) then let '(table,env,rest):=sy_known geo (src_body source) table env in
    option_map (fun '(table,cells)=>(table,base,cells)) (sy_columns geo source rest env base (Z.to_nat columns) 0 table (PositiveMap.empty _))
  else None.

(** Stored cells hold plain values: the same at every block and group. *)
Definition sy_cells_plainb (cells:PositiveMap.t (sy_value*sy_value)) :=
  forallb (fun entry=>sy_plainb (fst (snd entry)) && sy_plainb (snd (snd entry))) (PositiveMap.elements cells).
(** The number of columns, or [None] if any step is refused. *)
Definition sy_checkb (fold:bool) width groups output parameters original exchanges native : option Z :=
  match sy_parse original,sy_node true sy_empty (DefAtom 0) with
  | Some source,Some (table,row)=>match sy_node true table (DefAtom 1) with
    | Some (table,column)=>match sy_parameters parameters table (PositiveMap.empty _) with
      | Some (table,entry)=>
        let start:=sy_geo fold width groups output row column SyBlock 0 false true in
        match sy_known start (src_root source) table entry with
        | (table,root,[])=>match sy_get root (src_zero source),sy_get root (src_one source),sy_get root (src_low source),sy_get root (src_step source),
            sy_get root (src_rows source),sy_get root (src_columns source),sy_get root (src_view source) with
          | Some (SyConst Index 0),Some (SyConst Index 1),Some (SyConst Index 0),Some (SyConst Index 1),Some rows,Some (SyConst Index columns),
            Some (SyView view _)=>
            match sy_limit_of fold start table rows columns with
            | Some (table,limit)=>
              let lanes:=repeat (entry,[]) width in
              match sy_lockstep (sy_geo fold width groups output row column limit columns false false) exchanges native table lanes with
              | Some (_,idle,idle_log)=>if Nat.eqb view output && sy_plainb limit && (0<?columns) && (columns<?2147483648) && forallb (fun lane=>match snd lane with []=>true | _=>false end) idle &&
                sy_same_results idle_log exchanges then
                let geo:=sy_geo fold width groups output row column limit columns true true in
                match sy_scale table row 0 columns with
                | Some (table,base)=>
                  match sy_known geo (src_prefix source) table (sy_set root (src_row source) (SyIndex row 0)) with
                  | (table,env,[])=>
                  match sy_cells_of fold geo source table env base columns with
                  | Some (table,first,cells)=>match sy_lockstep (sy_geo fold width groups output row column limit columns true false) exchanges native table lanes with
                    | Some (_,busy,busy_log)=>if sy_same_results busy_log exchanges && sy_cells_plainb cells then match sy_match first (flat_map snd busy) cells with
                      | Some unused=>if PositiveMap.is_empty unused then Some columns else None | None=>None end else None
                    | None=>None end
                  | None=>None end
                  | _=>None end
                | None=>None end else None
              | None=>None end
            | None=>None end
          | _,_,_,_,_,_,_=>None end
        | _=>None end
      | None=>None end
    | None=>None end
  | _,_=>None end.
