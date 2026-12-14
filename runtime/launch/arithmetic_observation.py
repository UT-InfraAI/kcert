"""Finite native comparisons under an extracted, source-bound output policy.

Modeled pass refinement stays exact. This checker supplies finite native
observation evidence; it does not construct numerical execution coupling.
"""
from __future__ import annotations

from kcert.contract import ELEM_BYTES
from kcert.diagnostics import Rejected
from runtime.numerics.dot_contract import FLOATING_LAYOUT, is_nan


def matches(compiler, caller, predicted, actual: list[int], *, exact_bytes: bool = False,
            hardware_oracle=None, comparison=None) -> bool:
    """Compare one complete observation, retaining exact non-arithmetic bytes.

    For ``hardware-arithmetic-outputs/v1`` (#370) the model computes the
    hardware instruction functions with the consistency witnesses (the
    nearest FP32 2^t and 1/b), one member of the axiomatized family; the
    device computes another. Bytes outside the active output words, which no
    hardware site reaches, are compared bitwise. Every active output word is
    computed at or after a hardware site, so it is compared within the declared
    bound propagated through the rest of its expression: it is given to
    ``hardware_oracle(identity, offset, model_word, observed_word)``, which must
    return True. Without an oracle the comparison is refused. When
    ``comparison`` is a dictionary, the counts of bitwise-compared bytes and of
    bound-compared words are added to it.
    """
    if type(exact_bytes) is not bool:
        raise ValueError("exact_bytes must be a boolean")
    expected = predicted["bytes"]
    if len(actual) != len(expected) or any(type(value) is not int or not 0 <= value < 256 for value in actual):
        return False
    policy = compiler.description["native_observation"]
    if compiler.problem["native_observation"] != policy:
        raise Rejected("source-bound native observation policy changed")
    schema = policy["schema"]
    if exact_bytes:
        # No output classification is needed to impose the stronger byte
        # comparison. Keep the immutable source policy binding above, including
        # for sources whose arithmetic outputs cannot yet be classified.
        return all(reference is None or reference == observed
                   for reference, observed in zip(expected, actual))
    if schema == "unsupported-arithmetic-observation/v1":
        raise Rejected("native arithmetic observation is outside the checked source fragment")
    relaxed = []
    fmt = "f32"
    width = ELEM_BYTES[fmt]
    hardware = schema == "hardware-arithmetic-outputs/v1"
    if hardware:
        if policy.get("format") != "f32" or policy.get("value_check") != "declared-bound-oracle-required" \
                or policy.get("model") not in ("consistency-witnesses/v1", "hopper-unary-reference/v1"):
            raise Rejected("unsupported hardware arithmetic observation")
        if hardware_oracle is None or not callable(hardware_oracle):
            raise Rejected("hardware arithmetic outputs need an independent value oracle")
    if hardware or schema in ("arithmetic-nan-outputs/v1", "arithmetic-nan-outputs/v2", "arithmetic-nan-outputs/v3"):
        if schema == "arithmetic-nan-outputs/v3":
            fmt = policy["format"]
            if fmt not in FLOATING_LAYOUT:
                raise Rejected("unsupported arithmetic observation format")
            width = ELEM_BYTES[fmt]
        count = caller["arguments"][policy["count_argument"]]["integer"]
        if type(count) is not int or count < 0:
            raise Rejected("invalid arithmetic observation count")
        scale = policy["elements_per_count"] if schema != "arithmetic-nan-outputs/v1" else 1
        if type(scale) is not int or scale <= 0:
            raise Rejected("invalid arithmetic observation scale")
        for position in policy["output_arguments"]:
            argument = caller["arguments"][position]
            if argument.get("offset", 0) != 0 or argument.get("stride", 1) != 1:
                raise Rejected("arithmetic observations require identity descriptors")
            if argument["allocation"] == predicted["identity"]:
                relaxed.append((0, width * count * scale))
    elif schema != "exact-initialized-bytes/v1":
        raise Rejected("unknown native observation policy")
    start = predicted.get("start", 0)
    at = 0
    while at < len(expected):
        address = start + at
        arithmetic = any(lower <= address < upper for lower, upper in relaxed)
        if arithmetic:
            if address % width or at + width > len(expected) or not any(lower <= address and address + width <= upper for lower, upper in relaxed):
                raise Rejected("arithmetic observation window must contain complete floating cells")
            word = expected[at:at + width]
            if any(value is None for value in word):
                raise Rejected("arithmetic output is undefined in the reference observation")
            reference = int.from_bytes(bytes(word), "little")
            observed = int.from_bytes(bytes(actual[at:at + width]), "little")
            if hardware:
                if hardware_oracle(predicted["identity"], address, reference, observed) is not True:
                    return False
                if comparison is not None:
                    comparison["within_declared_bound_words"] = comparison.get("within_declared_bound_words", 0) + 1
                    comparison["bound_words_bitwise_equal_to_model"] = (
                        comparison.get("bound_words_bitwise_equal_to_model", 0)
                        + (reference == observed or (is_nan(reference, fmt) and is_nan(observed, fmt))))
            elif reference != observed and not (is_nan(reference, fmt) and is_nan(observed, fmt)):
                return False
            at += width
        else:
            if expected[at] is not None and expected[at] != actual[at]:
                return False
            if comparison is not None and expected[at] is not None:
                comparison["bitwise_bytes"] = comparison.get("bitwise_bytes", 0) + 1
            at += 1
    return True
