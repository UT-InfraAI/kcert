"""Finite output comparisons using the checked compiler's caller-bound budget."""
from __future__ import annotations
from kcert.diagnostics import Rejected
from runtime.launch.arithmetic_observation import matches as exact_matches
from kcert.contract import ELEM_BYTES
from runtime.numerics.dot_contract import result_admitted


_UNIT_EXPONENT = {'f8E5M2': -16, 'f8E4M3FN': -9, 'f16': -24, 'bf16': -133, 'f32': -149}


def prepare(compiler, caller):
    return _prepare(compiler.description, lambda: compiler.output_budgets(caller))


def prepare_stage(session, stage, caller):
    """Check a Session stage against the caller snapshot it receives at launch."""
    return _prepare(session.stage_description(stage), lambda: session.output_budgets(stage, caller))


def _prepare(description, budgets):
    evidence = description['numerical_evidence']
    refinement = evidence.get('refinement')
    if refinement == 'exact-source-stage':
        return None
    if refinement != 'numerical-source-stage' or not isinstance(evidence.get('execution'), dict):
        raise Rejected('numerical observation requires a checked execution receipt')
    response = budgets()
    expected = {'schema': 'kcert.checked-output-budgets/v1',
                'source_binding': description['source_identity'],
                'candidate_binding': description['identity'],
                'policy': description['numerical_contract']['profile']}
    if any(response.get(key) != value for key, value in expected.items()):
        raise Rejected('output budget source, candidate, or profile binding changed')
    cells = {}
    for slot in response['slots']:
        fmt = slot['format']
        if fmt not in _UNIT_EXPONENT or slot['unit_exponent'] != _UNIT_EXPONENT[fmt]:
            raise Rejected('unsupported output budget format or unit')
        if type(slot['allocation']) is not int or slot['allocation'] < 0:
            raise Rejected('invalid output budget allocation')
        fields = [slot[key] for key in ('offset', 'contribution_units', 'selected_limit_units')]
        if any(type(value) is not str or not value.isascii() or not value.isdigit() or str(int(value)) != value for value in fields):
            raise Rejected('invalid output budget integer')
        offset, contribution, limit = map(int, fields)
        width = ELEM_BYTES[fmt]
        if offset % width or contribution > limit:
            raise Rejected('output budget alignment or containment failed')
        identity = slot['allocation']
        if any((identity, address) in cells for address in range(offset, offset + width)):
            raise Rejected('overlapping output budget slots')
        cell = (offset, width, contribution, fmt)
        for address in range(offset, offset + width):
            cells[(identity, address)] = cell
    return cells


def matches(compiler, caller, predicted, actual, cells, *, exact_bytes=False, hardware_oracle=None,
            comparison=None):
    if cells is None:
        return exact_matches(compiler, caller, predicted, actual, exact_bytes=exact_bytes,
                             hardware_oracle=hardware_oracle, comparison=comparison)
    if exact_bytes:
        raise Rejected('exact-byte native validation requires an exact source stage')
    expected = predicted['bytes']
    if len(actual) != len(expected) or any(type(value) is not int or not 0 <= value < 256 for value in actual):
        return False
    start, identity, at = predicted.get('start', 0), predicted['identity'], 0
    while at < len(expected):
        address = start + at
        cell = cells.get((identity, address))
        if cell is None:
            if expected[at] is not None and expected[at] != actual[at]:
                return False
            at += 1
            continue
        offset, width, contribution, fmt = cell
        if address != offset or at + width > len(expected):
            raise Rejected('numerical observation window must contain complete output cells')
        word = expected[at:at + width]
        if any(value is None for value in word):
            raise Rejected('numerical output is undefined in the source observation')
        reference = int.from_bytes(bytes(word), 'little')
        observed = int.from_bytes(bytes(actual[at:at + width]), 'little')
        if not result_admitted(reference, observed, contribution, fmt):
            return False
        at += width
    return True


def models_match(compiler, caller, source, candidate, cells):
    """Compare the complete modeled observation using the checked contribution."""
    if cells is None:
        return candidate == source
    key = "windows" if "windows" in source else "allocations"
    if set(source) != set(candidate) or key not in candidate:
        return False
    if any(source[name] != candidate[name] for name in source if name != key):
        return False
    if len(source[key]) != len(candidate[key]):
        return False
    for reference, actual in zip(source[key], candidate[key]):
        if set(reference) != set(actual) or any(reference[name] != actual[name] for name in reference if name != "bytes"):
            return False
        if len(reference["bytes"]) != len(actual["bytes"]):
            return False
        # Exact framing preserves initializedness outside arithmetic output cells.
        values = []
        for at, (original, result) in enumerate(zip(reference["bytes"], actual["bytes"])):
            address = reference.get("start", 0) + at
            if (reference["identity"], address) not in cells and (original is None) != (result is None):
                return False
            if result is None:
                if original is not None:
                    return False
                values.append(0)
            else:
                values.append(result)
        if not matches(compiler, caller, reference, values, cells):
            return False
    return True
