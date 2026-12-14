"""Diagnostics for a proposed instruction-level A100 FP16 MMA envelope.

The constants mirror spec/profiles/a100_v0/MmaNumerics.v. These checks do not
authorize compiler passes or establish hardware conformance for all inputs.
"""
from dataclasses import dataclass

from runtime.numerics.dot_contract import finite_units, ceil_div


@dataclass(frozen=True)
class HalfMmaParameters:
    inner_dimension: int
    denominator: int
    flush_noise: int
    rounding_allowances: int

    def __post_init__(self):
        for name in ("inner_dimension", "rounding_allowances"):
            value = getattr(self, name)
            if type(value) is not int or value < 0:
                raise ValueError(f"invalid {name}")
        if type(self.denominator) is not int or self.denominator <= 0:
            raise ValueError("invalid denominator")
        if type(self.flush_noise) is not int or self.flush_noise < 0:
            raise ValueError("invalid flush_noise")


A100_HALF_MMA = HalfMmaParameters(16, 1024, 1 << 34, 18)
A100_HALF_MMA_NAME = "a100-mma-f16-m16n8k16-envelope/v1"
PRODUCT_TO_HALF_UNITS = 1 << 24
MAXIMUM_PRODUCT_UNITS = 65504 << 48


def operand_supported(raw):
    """Accept normal FP16 and either signed zero; validate all storage bits."""
    finite_units(raw)  # Check the integer type and bit width first.
    exponent, fraction = (raw >> 10) & 31, raw & 1023
    return (exponent == 0 and fraction == 0) or 0 < exponent < 31


def error_budget(norm, parameters=A100_HALF_MMA):
    if type(norm) is not int or norm < 0:
        raise ValueError("invalid MMA norm")
    error = 0
    for _ in range(parameters.rounding_allowances):
        error += ceil_div(norm + error, parameters.denominator) + parameters.flush_noise
    return error


def decode_dot(left, right, accumulator=0, parameters=A100_HALF_MMA):
    """Return (exact ideal, absolute-product norm) in units of 2**-48."""
    if len(left) != parameters.inner_dimension or len(right) != parameters.inner_dimension:
        return None
    if not operand_supported(accumulator):
        return None
    if not all(operand_supported(raw) for raw in (*left, *right)):
        return None
    initial = finite_units(accumulator) * PRODUCT_TO_HALF_UNITS
    products = [finite_units(a) * finite_units(b) for a, b in zip(left, right)]
    return initial + sum(products), abs(initial) + sum(map(abs, products))


def guard(left, right, accumulator=0, parameters=A100_HALF_MMA):
    decoded = decode_dot(left, right, accumulator, parameters)
    return decoded is not None and decoded[1] + error_budget(decoded[1], parameters) <= MAXIMUM_PRODUCT_UNITS


def output_in_envelope(left, right, accumulator, actual, parameters=A100_HALF_MMA):
    """Check the numerical relation; the caller must check guard separately."""
    units = finite_units(actual)
    decoded = decode_dot(left, right, accumulator, parameters)
    return units is not None and decoded is not None and abs(
        PRODUCT_TO_HALF_UNITS * units - decoded[0]
    ) <= error_budget(decoded[1], parameters)


def endpoint_budget(norm, source_error, parameters=A100_HALF_MMA):
    """Candidate/source FP16 distance when both errors use the same ideal dot."""
    if type(source_error) is not int or source_error < 0:
        raise ValueError("invalid source error")
    return ceil_div(source_error + error_budget(norm, parameters), PRODUCT_TO_HALF_UNITS)
