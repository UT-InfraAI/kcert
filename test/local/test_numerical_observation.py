"""Check caller-bound numerical observations and exact memory framing."""
import copy
import unittest
from runtime.launch import numerical_observation as m

class Compiler:

    def __init__(self, charge='1', limit='10', refinement='numerical-source-stage'):
        self.description = {'source_identity': 'source', 'identity': 'candidate', 'numerical_contract': {'profile': 'fp16-rounded-dot/v1'}, 'numerical_evidence': {'refinement': refinement, 'execution': {}}}
        self.answer = {'schema': 'kcert.checked-output-budgets/v1', 'source_binding': 'source', 'candidate_binding': 'candidate', 'policy': 'fp16-rounded-dot/v1', 'slots': [{'format': 'f16', 'allocation': 4, 'offset': '0', 'unit_exponent': -24, 'contribution_units': charge, 'selected_limit_units': limit}]}

    def output_budgets(self, caller):
        return copy.deepcopy(self.answer)

class Tests(unittest.TestCase):

    def check(self, source, actual, charge='1'):
        c = Compiler(charge)
        cells = m.prepare(c, {})
        return m.matches(c, {}, {'identity': 4, 'bytes': list(source.to_bytes(2, 'little')) + [42]}, list(actual.to_bytes(2, 'little')) + [42], cells)

    def test_contribution_is_used_instead_of_selected_limit(self):
        self.assertTrue(self.check(1, 2))
        self.assertFalse(self.check(1, 3))

    def test_zero_numerical_budget_permits_signed_zero(self):
        self.assertTrue(self.check(0, 32768, '0'))

    def test_exact_class_keeps_old_path(self):
        self.assertIsNone(m.prepare(Compiler(refinement='exact-source-stage'), {}))

    def test_nonfinite_classes_follow_relation(self):
        self.assertTrue(self.check(32257, 32272))
        self.assertTrue(self.check(31744, 31744))
        for first, second in ((31744, 64512), (0, 31744), (32257, 31744)):
            self.assertFalse(self.check(first, second))

    def test_fp32_budget_uses_smallest_subnormal_units(self):
        c = Compiler()
        c.answer['slots'][0].update(format='f32', unit_exponent=-149)
        cells = m.prepare(c, {})
        predicted = {'identity': 4, 'bytes': list(1 .to_bytes(4, 'little')) + [42]}
        self.assertTrue(m.matches(c, {}, predicted, list(2 .to_bytes(4, 'little')) + [42], cells))
        self.assertFalse(m.matches(c, {}, predicted, list(3 .to_bytes(4, 'little')) + [42], cells))

    def test_bfloat_budget_retains_format_instead_of_inferring_it_from_width(self):
        c = Compiler()
        c.answer["slots"][0].update(format="bf16", unit_exponent=-133)
        cells = m.prepare(c, {})
        predicted = {"identity": 4, "bytes": [0x7F, 0x00]}
        self.assertTrue(m.matches(c, {}, predicted, [0x80, 0x00], cells))
        predicted["bytes"] = [0xC0, 0x7F]
        self.assertTrue(m.matches(c, {}, predicted, [0x81, 0xFF], cells))
        self.assertFalse(m.matches(c, {}, predicted, [0x80, 0x7F], cells))
        c.answer["slots"][0]["unit_exponent"] = -24
        with self.assertRaises(m.Rejected):
            m.prepare(c, {})

    def test_e4m3fn_top_binade_is_finite_except_its_single_nan(self):
        c = Compiler()
        c.answer["slots"][0].update(format="f8E4M3FN", unit_exponent=-9)
        cells = m.prepare(c, {})
        predicted = {"identity": 4, "bytes": [0x7E, 42]}  # 448, a finite top-binade value
        self.assertTrue(m.matches(c, {}, predicted, [0x7E, 42], cells))
        self.assertFalse(m.matches(c, {}, predicted, [0x7F, 42], cells))  # NaN is not within a finite budget
        predicted["bytes"] = [0x7F, 42]
        self.assertTrue(m.matches(c, {}, predicted, [0xFF, 42], cells))   # both signs of the single NaN
        c.answer["slots"][0]["contribution_units"] = "10"
        cells = m.prepare(c, {})
        predicted["bytes"] = [0x01, 42]
        self.assertTrue(m.matches(c, {}, predicted, [0x0B, 42], cells))
        self.assertFalse(m.matches(c, {}, predicted, [0x0C, 42], cells))

    def test_fp8_dot_contract_layouts(self):
        from runtime.numerics.dot_contract import finite_units, is_nan
        self.assertEqual(finite_units(0x7E, "f8E4M3FN"), 448 << 9)
        self.assertEqual(finite_units(0x78, "f8E4M3FN"), 256 << 9)
        self.assertIsNone(finite_units(0x7F, "f8E4M3FN"))
        self.assertEqual([raw for raw in range(256) if is_nan(raw, "f8E4M3FN")], [0x7F, 0xFF])
        self.assertIsNone(finite_units(0x7C, "f8E5M2"))
        self.assertEqual(finite_units(0x7B, "f8E5M2"), 57344 << 16)
        self.assertEqual(sum(is_nan(raw, "f8E5M2") for raw in range(256)), 6)

    def test_frame_bytes_are_exact(self):
        c = Compiler()
        cells = m.prepare(c, {})
        self.assertFalse(m.matches(c, {}, {'identity': 4, 'bytes': [1, 0, 42]}, [2, 0, 43], cells))
        self.assertFalse(m.matches(c, {}, {'identity': 3, 'bytes': [1, 0]}, [2, 0], cells))

    def test_partial_windows_and_uninitialized_outputs_refuse(self):
        c = Compiler()
        cells = m.prepare(c, {})
        for predicted in ({'identity': 4, 'start': 1, 'bytes': [0]}, {'identity': 4, 'bytes': [None, None]}):
            with self.assertRaises(m.Rejected):
                m.matches(c, {}, predicted, [0] * len(predicted['bytes']), cells)

    def test_bound_source_profile_and_candidate_cannot_change(self):
        for key in ('schema', 'source_binding', 'candidate_binding', 'policy'):
            c = Compiler()
            c.answer[key] = 'forged'
            with self.assertRaises(m.Rejected):
                m.prepare(c, {})

    def test_negative_integer_excess_budget_wrong_units_and_overlap_refuse(self):
        for changes in ({'contribution_units': '11'}, {'contribution_units': '-1'}, {'offset': '1'}, {'unit_exponent': -48}):
            c = Compiler()
            c.answer['slots'][0].update(changes)
            with self.assertRaises(m.Rejected):
                m.prepare(c, {})
        c = Compiler()
        c.answer['slots'] *= 2
        with self.assertRaises(m.Rejected):
            m.prepare(c, {})

class ModelTests(unittest.TestCase):

    def observations(self, raw):
        return {'allocations': [{'identity': 4, 'bytes': list(raw.to_bytes(2, 'little')) + [42, None]}]}

    def test_approximate_model_uses_only_accumulated_contribution(self):
        c = Compiler()
        cells = m.prepare(c, {})
        self.assertTrue(m.models_match(c, {}, self.observations(1), self.observations(2), cells))
        self.assertFalse(m.models_match(c, {}, self.observations(1), self.observations(3), cells))

    def test_exact_model_keeps_byte_comparison(self):
        c = Compiler(refinement='exact-source-stage')
        cells = m.prepare(c, {})
        self.assertTrue(m.models_match(c, {}, self.observations(0), self.observations(0), cells))
        self.assertFalse(m.models_match(c, {}, self.observations(0), self.observations(32768), cells))

    def test_model_frame_and_initializedness_are_preserved(self):
        c = Compiler()
        cells = m.prepare(c, {})
        original = self.observations(1)
        for mutate in (lambda o: o['allocations'][0]['bytes'].__setitem__(2, 43), lambda o: o['allocations'][0]['bytes'].__setitem__(2, None), lambda o: o['allocations'][0]['bytes'].pop(), lambda o: o['allocations'][0]['bytes'].__setitem__(3, 0)):
            altered = self.observations(2)
            mutate(altered)
            self.assertFalse(m.models_match(c, {}, original, altered, cells))

    def test_model_observation_scope_is_bound(self):
        c = Compiler()
        cells = m.prepare(c, {})
        original = self.observations(1)
        for mutate in (lambda o: o['allocations'].clear(), lambda o: o['allocations'][0].update(identity=3), lambda o: o['allocations'][0].update(start=2), lambda o: o.update(observation_scope='forged')):
            altered = self.observations(2)
            mutate(altered)
            self.assertFalse(m.models_match(c, {}, original, altered, cells))

    def test_window_model_comparison_uses_complete_source_slots(self):
        c = Compiler()
        cells = m.prepare(c, {})
        source = {'windows': [{'identity': 4, 'start': 0, 'bytes': [1, 0]}], 'observation_scope': 'requested-windows', 'compared_initialized_bytes': 2}
        actual = copy.deepcopy(source)
        actual['windows'][0]['bytes'] = [2, 0]
        self.assertTrue(m.models_match(c, {}, source, actual, cells))
        actual['compared_initialized_bytes'] = 1
        self.assertFalse(m.models_match(c, {}, source, actual, cells))
if __name__ == '__main__':
    unittest.main()
