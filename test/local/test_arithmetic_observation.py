"""Finite numerical comparisons must retain exact framing and zero signs."""
from types import SimpleNamespace
import copy
import struct
import unittest
from kcert.diagnostics import Rejected
from runtime.launch.arithmetic_observation import matches

def words(*values):
    return list(struct.pack('<'+'I'*len(values),*values))

class ArithmeticObservationTests(unittest.TestCase):
    def setUp(self):
        policy={'schema':'arithmetic-nan-outputs/v1','count_argument':3,'output_arguments':[2]}
        self.c=SimpleNamespace(description={'native_observation':copy.deepcopy(policy)},
                               problem={'native_observation':copy.deepcopy(policy)})
        self.caller={'arguments':[{'allocation':0},{'allocation':1},{'allocation':2},{'integer':1}]}

    def test_nan_encodings_only_in_active_arithmetic_output(self):
        predicted={'identity':2,'bytes':words(0x7fc00000,0x7fa12345)}
        self.assertTrue(matches(self.c,self.caller,predicted,words(0xffa98765,0x7fa12345)))
        self.assertFalse(matches(self.c,self.caller,predicted,words(0xffa98765,0x7fc12345)))
        predicted['identity']=0
        self.assertFalse(matches(self.c,self.caller,predicted,words(0xffa98765,0x7fa12345)))

    def test_non_nan_results_and_signed_zero_stay_exact(self):
        for reference, actual in ((0,0x80000000),(0x3f800000,0x3f800001),(0x7fc00000,0x7f800000)):
            self.assertFalse(matches(self.c,self.caller,{'identity':2,'bytes':words(reference)},words(actual)))

    def test_complete_cells_required(self):
        with self.assertRaises(Rejected):
            matches(self.c,self.caller,{'identity':2,'start':1,'bytes':[0,0,0]},[0,0,0])
        with self.assertRaises(Rejected):
            matches(self.c,self.caller,{'identity':2,'bytes':[None]*4},words(0))

    def test_exact_transport_keeps_nan_payloads(self):
        policy={'schema':'exact-initialized-bytes/v1'}
        self.c.description['native_observation']=copy.deepcopy(policy)
        self.c.problem['native_observation']=copy.deepcopy(policy)
        self.assertFalse(matches(self.c,self.caller,{'identity':2,'bytes':words(0x7fa12345)},words(0x7fc12345)))

    def rectangular_policy(self):
        policy = {'schema':'arithmetic-nan-outputs/v2', 'count_argument':3,
                  'elements_per_count':4, 'output_arguments':[2]}
        self.c.description['native_observation'] = copy.deepcopy(policy)
        self.c.problem['native_observation'] = copy.deepcopy(policy)

    def test_rectangular_active_cells_and_framing(self):
        self.rectangular_policy()
        predicted = {'identity':2, 'bytes':words(*([0x7fc00000]*5))}
        actual = words(*([0xffa12345]*4), 0x7fc00000)
        self.assertTrue(matches(self.c, self.caller, predicted, actual))
        self.assertFalse(matches(self.c, self.caller, predicted, words(*([0xffa12345]*5))))
        predicted['identity'] = 1
        self.assertFalse(matches(self.c, self.caller, predicted, actual))
        predicted['identity'] = 2
        self.caller['arguments'][3]['integer'] = 0
        self.assertFalse(matches(self.c, self.caller, predicted, actual))

    def test_rectangular_window_uses_absolute_cell_positions(self):
        self.rectangular_policy()
        predicted = {'identity':2, 'start':12, 'bytes':words(0x7fc00000, 0x7fa12345)}
        self.assertTrue(matches(self.c, self.caller, predicted, words(0xffa54321, 0x7fa12345)))
        self.assertFalse(matches(self.c, self.caller, predicted, words(0xffa54321, 0x7fc00000)))
        with self.assertRaises(Rejected):
            matches(self.c, self.caller, {'identity':2,'start':13,'bytes':[0]*4}, [0]*4)

    def test_rectangular_non_nan_results_and_zero_signs_stay_exact(self):
        self.rectangular_policy()
        for reference, actual in ((0,0x80000000), (1,0), (0x3f800000,0x3f800001),
                                  (0x7fc00000,0x7f800000)):
            self.assertFalse(matches(self.c, self.caller,
                {'identity':2,'bytes':words(reference)}, words(actual)))

    def test_rectangular_invalid_extents_are_rejected(self):
        self.rectangular_policy()
        for scale in (0, -1, True, 1.5):
            self.c.description['native_observation']['elements_per_count'] = scale
            self.c.problem['native_observation']['elements_per_count'] = scale
            with self.assertRaises(Rejected):
                matches(self.c, self.caller, {'identity':2,'bytes':words(0)}, words(0))
        self.rectangular_policy()
        for count in (-1, True, 1.5):
            self.caller['arguments'][3]['integer'] = count
            with self.assertRaises(Rejected):
                matches(self.c, self.caller, {'identity':2,'bytes':words(0)}, words(0))

    def test_unknown_policy_and_non_bytes_rejected(self):
        self.assertFalse(matches(self.c,self.caller,{'identity':2,'bytes':words(0)},[256,0,0,0]))
        self.c.description['native_observation']['schema']='unknown'
        self.c.problem['native_observation']['schema']='unknown'
        with self.assertRaises(Rejected):
            matches(self.c,self.caller,{'identity':2,'bytes':words(0)},words(0))

class HalfObservationTests(unittest.TestCase):
    def setUp(self):
        policy={'schema':'arithmetic-nan-outputs/v3','format':'f16','count_argument':1,
                'elements_per_count':2,'output_arguments':[0]}
        self.c=SimpleNamespace(description={'native_observation':copy.deepcopy(policy)},
                               problem={'native_observation':copy.deepcopy(policy)})
        self.caller={'arguments':[{'allocation':0},{'integer':1}]}

    def test_active_half_nan_outcomes_and_exact_framing(self):
        predicted={'identity':0,'bytes':list(struct.pack('<3H',0x7e00,0x7d01,0xfd45))}
        self.assertTrue(matches(self.c,self.caller,predicted,list(struct.pack('<3H',0xfd12,0x7e33,0xfd45))))
        self.assertFalse(matches(self.c,self.caller,predicted,list(struct.pack('<3H',0xfd12,0x7e33,0x7e00))))
        self.caller['arguments'][1]['integer']=0
        self.assertFalse(matches(self.c,self.caller,predicted,list(struct.pack('<3H',0xfd12,0x7e33,0xfd45))))

    def test_half_non_nan_and_signed_zero_are_exact(self):
        for reference,actual in ((0,0x8000),(1,0),(0x3c00,0x3c01),(0x7e00,0x7c00)):
            self.assertFalse(matches(self.c,self.caller,{'identity':0,'bytes':list(struct.pack('<H',reference))},list(struct.pack('<H',actual))))

    def test_bfloat_nan_is_distinct_from_infinity_and_fp16_nan(self):
        for bindings in (self.c.description, self.c.problem):
            bindings["native_observation"]["format"] = "bf16"
        def observation(raw):
            return list(raw.to_bytes(2, "little"))
        predicted = {"identity": 0, "bytes": observation(0x7FC0)}
        self.assertTrue(matches(self.c, self.caller, predicted, observation(0xFF81)))
        self.assertFalse(matches(self.c, self.caller, predicted, observation(0x7F80)))
        self.assertFalse(matches(self.c, self.caller, predicted, observation(0x7E00)))

    def test_half_windows_and_unsupported_format_refuse(self):
        with self.assertRaises(Rejected):
            matches(self.c,self.caller,{'identity':0,'start':1,'bytes':[0]},[0])
        self.c.description['native_observation']['format']='f64'
        self.c.problem['native_observation']['format']='f64'
        with self.assertRaises(Rejected):
            matches(self.c,self.caller,{'identity':0,'bytes':[0,0]},[0,0])

class StrictByteObservationTests(unittest.TestCase):
    def setUp(self):
        policy={'schema':'unsupported-arithmetic-observation/v1'}
        self.compiler=SimpleNamespace(description={'native_observation':copy.deepcopy(policy)},
                                      problem={'native_observation':copy.deepcopy(policy)})

    def test_unclassified_source_compares_every_initialized_byte(self):
        for identity in (0,1):
            expected={'identity':identity,'start':4,'bytes':words(0x7fa12345,0x80000000)+[None,17]}
            actual=words(0x7fa12345,0x80000000)+[99,17]
            self.assertTrue(matches(self.compiler,{},expected,actual,exact_bytes=True))
            for at in (0,7,9):
                changed=actual.copy();changed[at]^=1
                self.assertFalse(matches(self.compiler,{},expected,changed,exact_bytes=True))
        with self.assertRaises(Rejected):matches(self.compiler,{},expected,actual)

    def test_binding_and_byte_validation_remain_required(self):
        expected={'identity':0,'bytes':[0]}
        self.assertFalse(matches(self.compiler,{},expected,[256],exact_bytes=True))
        self.compiler.description['native_observation']={'schema':'changed'}
        with self.assertRaises(Rejected):matches(self.compiler,{},expected,[0],exact_bytes=True)
