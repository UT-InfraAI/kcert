"""Diagnostics for the approved FP16-input FP32-accumulator MMA premise.

The generic Rocq laws are in spec/target/MmaSingleNumerics.v. Hardware
conformance and complete compiler-pass correctness remain separate obligations.
"""
from dataclasses import dataclass
from runtime.numerics.dot_contract import finite_units,ceil_div
from runtime.numerics.mma_contract import HalfMmaParameters,error_budget as _error_budget,operand_supported

@dataclass(frozen=True)
class SingleMmaParameters(HalfMmaParameters):
    """Instruction shape and integer error parameters for a single-precision seed."""

A100_SINGLE_MMA=SingleMmaParameters(16,1<<23,1<<23,18)
A100_SINGLE_MMA_NAME="a100-mma-f32-f16-m16n8k16-envelope/v1"
PRODUCT_SCALE=1<<101
HALF_OUTPUT_SCALE=1<<125
MAXIMUM_SINGLE_UNITS=((1<<24)-1)<<253

def seed_supported(raw):
    finite_units(raw,"f32")
    exponent,fraction=(raw>>23)&255,raw&((1<<23)-1)
    return 0<exponent<255 or (exponent==0 and fraction==0)

def error_budget(norm,parameters=A100_SINGLE_MMA):
    return _error_budget(norm,parameters)

def decode_dot(left,right,accumulator=0,parameters=A100_SINGLE_MMA):
    """Return exact ideal and term norm in FP32 subnormal units, 2**-149."""
    if len(left)!=parameters.inner_dimension or len(right)!=parameters.inner_dimension:
        return None
    if not seed_supported(accumulator) or not all(operand_supported(raw) for raw in (*left,*right)):
        return None
    initial=finite_units(accumulator,"f32")
    products=[finite_units(a)*finite_units(b)*PRODUCT_SCALE for a,b in zip(left,right)]
    return initial+sum(products),abs(initial)+sum(map(abs,products))

def guard(left,right,accumulator=0,parameters=A100_SINGLE_MMA):
    decoded=decode_dot(left,right,accumulator,parameters)
    return decoded is not None and decoded[1]+error_budget(decoded[1],parameters)<=MAXIMUM_SINGLE_UNITS

def output_in_envelope(left,right,accumulator,actual,parameters=A100_SINGLE_MMA):
    """Scalar numerical relation. Check the supported-tile guard separately."""
    units=finite_units(actual,"f32");decoded=decode_dot(left,right,accumulator,parameters)
    return units is not None and decoded is not None and abs(units-decoded[0])<=error_budget(decoded[1],parameters)

def endpoint_budget(norm,source_error,rounding_error=0,parameters=A100_SINGLE_MMA):
    """FP16 unit distance from supplied source and conversion error premises."""
    for error in (source_error,rounding_error):
        if type(error) is not int or error<0:
            raise ValueError("invalid endpoint error")
    return ceil_div(source_error+error_budget(norm,parameters)+rounding_error,HALF_OUTPUT_SCALE)
