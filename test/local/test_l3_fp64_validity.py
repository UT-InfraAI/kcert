"""Level 3 model gate: validity by FP64 dominance (user decision 2026-11-29, #1470).

beam.fp64_valid admits a result beyond 1e-2 of its same-class torch reference when, on every seed, the guards are
intact, every searched group passed its check, and its output and returned-state errors against FP64 are each at
most max(1, same-class torch's own): fp32_vs_fp64 in strict, eager_tf32_vs_fp64 in tf32. beam.tier_rule then gives
('fp64', 'fp64'). The A100 and GH200 collectors mirror the rule; the cases below run through all three.

CPU only: synthetic confirmations, and the A100 rows of #1470's table from their stored receipts' errors.
"""
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import beam  # noqa: E402

RULES = {'beam': beam.tier_rule}
VALID = {'beam': beam.fp64_valid}


def seed(guards=True, state=None, **errors):
    c = {'guards_intact': guards, 'errors': errors}
    if state is not None:
        c['state_errors'] = state
    return c


def strict(fp64, torch, cls=5000.0, state=None, guards=True):
    """A strict seed beyond the loose tier from FP32 torch (cls > 100), with its FP64 errors."""
    return seed(guards, state, fp32=cls, compile_fp32=cls, fp64=fp64, fp32_vs_fp64=torch,
                eager_tf32_vs_fp64=1e9)


def tf32(fp64, torch, cls=5000.0, state=None, guards=True):
    return seed(guards, state, eager_tf32=cls, fp64=fp64, eager_tf32_vs_fp64=torch, fp32_vs_fp64=0.0)


PASSED, FAILED = {'passed': True}, {'passed': False}


def test_fp64_dominance_admits_a_result_no_further_from_fp64(impl='beam'):
    valid, rule = VALID[impl], RULES[impl]
    conf = [strict(8000.0, 9000.0), strict(7000.0, 11000.0)]
    assert valid(conf, 'strict')
    assert rule(conf, 'strict') == ('fp64', 'fp64')
    # one seed further from FP64 than torch: invalid
    assert not valid([strict(8000.0, 9000.0), strict(11001.0, 11000.0)], 'strict')
    assert rule([strict(8000.0, 9000.0), strict(11001.0, 11000.0)], 'strict') == (None, 'class')
    # equality holds
    assert valid([strict(9000.0, 9000.0)] * 2, 'strict')


def test_fp64_floor_is_the_tolerance(impl='beam'):
    valid = VALID[impl]
    # torch within 1e-4 of FP64: ours may differ by up to the tolerance itself
    assert valid([strict(0.9, 0.1)] * 2, 'strict')
    assert valid([strict(1.0, 0.0)] * 2, 'strict')
    assert not valid([strict(1.01, 0.1)] * 2, 'strict')
    assert valid([tf32(0.5, 0.2, state={'fp64': 0.9, 'eager_tf32_vs_fp64': 0.0})] * 2, 'tf32')
    assert not valid([tf32(0.5, 0.2, state={'fp64': 1.2, 'eager_tf32_vs_fp64': 0.0})] * 2, 'tf32')


def test_fp64_state_inequality(impl='beam'):
    valid = VALID[impl]
    ok = {'fp64': 2112.0, 'fp32_vs_fp64': 2743.0}
    worse = {'fp64': 2675.0, 'fp32_vs_fp64': 2180.0}           # GH200 #24 strict, seed 1234
    assert valid([strict(8605.0, 9960.0, state=ok)] * 2, 'strict')
    assert not valid([strict(8605.0, 9960.0, state=ok), strict(7565.0, 11414.0, state=worse)], 'strict')
    # the state reference is the track's: eager TF32's state in tf32, not FP32's
    s = {'fp64': 74.6, 'fp32_vs_fp64': 100.0, 'eager_tf32_vs_fp64': 46.4}     # A100 #20 TF32, seed 1907
    assert not valid([tf32(216.0, 197.5 * 2, state=s)] * 2, 'tf32')
    assert valid([tf32(216.0, 197.5 * 2, state=dict(s, eager_tf32_vs_fp64=80.0))] * 2, 'tf32')
    # absent state counts as 0 on both sides
    assert valid([strict(10.0, 20.0)] * 2, 'strict')
    assert not valid([strict(10.0, 20.0, state={'fp64': 3.0})] * 2, 'strict')


def test_fp64_guards_and_group_checks(impl='beam'):
    valid, rule = VALID[impl], RULES[impl]
    good = [strict(8000.0, 9000.0)] * 2
    assert not valid([strict(8000.0, 9000.0), strict(8000.0, 9000.0, guards=False)], 'strict')
    assert rule([strict(8000.0, 9000.0, guards=False)] * 2, 'strict') == (None, 'class')
    assert valid(good, 'strict', [PASSED, PASSED])
    assert not valid(good, 'strict', [PASSED, FAILED])
    assert rule(good, 'strict', [PASSED, FAILED]) == (None, 'class')
    assert rule(good, 'strict', [PASSED, PASSED]) == ('fp64', 'fp64')


def test_fp64_needs_finite_errors_and_both_references(impl='beam'):
    valid = VALID[impl]
    assert not valid([strict(math.nan, 9000.0)] * 2, 'strict')
    assert not valid([strict(math.inf, math.inf)] * 2, 'strict')
    assert not valid([strict(1.0, 2.0, state={'fp64': math.inf, 'fp32_vs_fp64': math.inf})] * 2, 'strict')
    no_ref = seed(fp32=5000.0, compile_fp32=5000.0, fp64=1.0)
    assert not valid([no_ref] * 2, 'strict')
    assert not valid([], 'strict')


def test_tier_rule_keeps_the_class_tiers(impl='beam'):
    rule = RULES[impl]
    # within the class tiers the FP64 rule never applies, however close to FP64 ours is
    assert rule([seed(fp32=0.5, compile_fp32=0.9, fp64=0.1, fp32_vs_fp64=50.0)] * 2, 'strict') == ('tight', 'class')
    assert rule([seed(fp32=50.0, compile_fp32=0.9, fp64=0.1, fp32_vs_fp64=50.0)] * 2, 'strict') == ('loose', 'class')
    # strict has no fp64_tight upgrade: tight stays within 1e-4 of the class reference
    assert rule([seed(fp32=50.0, compile_fp32=0.9, fp64=0.01, fp32_vs_fp64=50.0,
                      eager_tf32_vs_fp64=50.0)] * 2, 'strict') == ('loose', 'class')
    # the 2026-11-19 rule: a loose tf32 result within 1e-4 of FP64 and no further than torch TF32 is tight
    assert rule([seed(eager_tf32=13.0, fp64=0.01, eager_tf32_vs_fp64=12.0)] * 2, 'tf32') == ('tight', 'fp64')
    assert rule([seed(eager_tf32=13.0, fp64=2.0, eager_tf32_vs_fp64=12.0)] * 2, 'tf32') == ('loose', 'class')
    # beyond 1e-2 of the class: valid by FP64 dominance, never tight, even within 1e-4 of FP64
    assert rule([seed(eager_tf32=500.0, fp64=0.5, eager_tf32_vs_fp64=400.0)] * 2, 'tf32') == ('fp64', 'fp64')
    assert rule([seed(eager_tf32=500.0, fp64=450.0, eager_tf32_vs_fp64=400.0)] * 2, 'tf32') == (None, 'class')


def test_model_gate_passes_on_the_fp64_tier():
    conf = [strict(8000.0, 9000.0)] * 2
    assert beam.model_tier(conf, 'strict') == 'fp64'
    assert beam.model_gate(conf, 'strict')
    assert beam.model_gate(conf, 'strict', [PASSED])
    assert not beam.model_gate(conf, 'strict', [FAILED])
    assert not beam.model_gate([strict(9001.0, 9000.0)] * 2, 'strict')


def test_group_checks_from_the_search_or_the_saved_report():
    g1 = {'first': 0, 'count': 1, 'plan': {'kind': 'elementwise'}}
    g2 = {'first': 1, 'count': 2, 'plan': {'kind': 'gemm_tiles', 'bm': 64}}

    class Search:
        checks = {beam.engine.group_key(g1): {'passed': True}}
    assert beam.group_checks(Search(), {}, 'strict', [g1]) == [{'passed': True}]
    assert beam.group_checks(Search(), {}, 'strict', [g1, g2]) == [{'passed': True}, {'passed': False}]
    report = {'tracks': {'tf32': {'groups': [{'group': g1, 'check': {'passed': True}},
                                             {'group': g2, 'check': {'passed': False, 'error': 'x'}}]}}}
    assert [c['passed'] for c in beam.group_checks(None, report, 'tf32', [g1, g2])] == [True, False]
    assert beam.group_checks(None, {'tracks': {'tf32': {}}}, 'tf32', [g1]) is None


# The A100 rows of #1470's table, from their stored receipts (per seed 1907, 1234; errors over the 1e-4 tolerance):
# (track, model, ours vs FP64, torch vs FP64, ours vs class, state ours, state torch, expected tier)
ISSUE_ROWS = [
    ('strict', 24, (8604.881, 7565.136), (9960.498, 11413.948), (9526.6, 10761.1), (2112.144, 1878.887),
     (2742.968, 2400.310), 'fp64'),
    ('strict', 48, (25071.0, 94125.0), (11276.0, 58145.0), (11727.3, 10639.5), (0.0, 0.0), (0.0, 0.0), None),
    ('strict', 49, (23174.0, 18511.0), (12777.0, 18398.0), (15819.8, 4984.5), (0.0, 0.0), (0.0, 0.0), None),
    ('tf32', 10, (1440.0, 1428.0), (1636.0, 1468.0), (1504.5, 1606.8), (86.24, 77.09), (89.06, 89.25), 'fp64'),
    ('tf32', 24, (8557.954, 8793.252), (10729.98, 10936.552), (11137.9, 11010.0), (2338.035, 2994.326),
     (4582.202, 3390.912), 'fp64'),
    ('tf32', 48, (25071.0, 94125.0), (2.036e7, 5.888e7), (8.553e7, 1.289e7), (0.0, 0.0), (0.0, 0.0), 'fp64'),
    ('tf32', 49, (23174.0, 18511.0), (2.17e7, 3.862e6), (6.862e5, 2.778e6), (0.0, 0.0), (0.0, 0.0), 'fp64'),
    ('tf32', 20, (216.066, 266.896), (197.5, 189.7), (254.9, 232.3), (74.55, 63.21), (46.44, 46.66), None),
    ('tf32', 45, (835.602, 1812.495), (1105.0, 1747.0), (1161.4, 1150.6), (0.123, 0.1229), (0.0, 0.0), None),
]


def _row_confirmation(track, ours, torch, cls, s_ours, s_torch):
    ref = beam.FP64_REFERENCES[track]
    out = []
    for i in range(2):
        e = {'fp64': ours[i], ref: torch[i]}
        e.update({k: cls[i] for k in beam.CLASS_REFERENCES[track]})
        out.append(seed(state={'fp64': s_ours[i], ref: s_torch[i]}, **e))
    return out


def test_issue_1470_a100_rows():
    for row in ISSUE_ROWS:
        track, n, ours, torch, cls, s_ours, s_torch, expected = row
        conf = _row_confirmation(track, ours, torch, cls, s_ours, s_torch)
        assert RULES['beam'](conf, track, [PASSED])[0] == expected, (track, n)
