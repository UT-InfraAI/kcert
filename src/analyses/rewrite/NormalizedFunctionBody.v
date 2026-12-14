(** Replace the body of a normalized function, keeping every other field. *)
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.

Definition operand_function_body function body : normalized_function :=
  {|function_operation:=function_operation function;function_symbol:=function_symbol function;
    function_parameters:=function_parameters function;function_returns:=function_returns function;
    function_workgroup:=function_workgroup function;function_private:=function_private function;
    function_attributes:=function_attributes function;function_region_count:=function_region_count function;
    function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
    function_results:=function_results function;function_body:=body|}.
