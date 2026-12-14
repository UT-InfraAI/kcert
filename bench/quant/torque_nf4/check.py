"""Helpers for NF4 source inspection (decoupled from legacy Compiler)."""


def output_site(normalized):
    body = normalized.get('body', normalized) if isinstance(normalized, dict) else {}
    return [next(i for i, op in enumerate(body['operations']) if op['name'] == 'scf.for')]
