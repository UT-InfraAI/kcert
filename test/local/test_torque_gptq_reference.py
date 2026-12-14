"""Layout and rounding checks independent of the KDSL interpreter."""
import struct
import unittest
from bench.quant.torque_gptq.suite import Shape
from bench.quant.torque_gptq.reference import partial_bytes, output_bytes


class GptqReferenceTest(unittest.TestCase):
    def test_packed_rows_columns_and_tile_reset(self):
        shape=Shape(k=256,columns=2)
        words=[]
        for row in range(32):
            words.extend((0x76543210 if row<16 else 0xfedcba98,0x11111111))
        weights=struct.pack('<'+'I'*len(words),*words)
        partial=partial_bytes(shape,weights,struct.pack('<ee',1,2),
                              struct.pack('<ee',0,1),struct.pack('<'+'e'*256,*([1]*256)))
        self.assertEqual(struct.unpack('<ffff',partial),(448,128,1472,128))
        self.assertEqual(struct.unpack('<ff',output_bytes(shape,partial)),(1920,256))

    def test_serial_tile_addition_is_not_a_tree(self):
        shape=Shape(k=384,columns=1)
        partial=struct.pack('<fff',2**80,-2**80,1)
        self.assertEqual(output_bytes(shape,partial),struct.pack('<f',1))

    def test_fma_rounds_once(self):
        from bench.quant.torque_gptq.reference import _fma, f32
        left,right=1+2**-23,1+2**-10
        carry=-1.0
        self.assertNotEqual(_fma(left,right,carry),f32(f32(left*right)+carry))
        shape=Shape(k=128,columns=1)
        weights=struct.pack('<'+'I'*16,0x10,*([0]*15))
        activation=struct.pack('<'+'e'*128,-1,right,*([0]*126))
        actual=partial_bytes(shape,weights,struct.pack('<e',2**-23),
                             struct.pack('<e',-1),activation)
        self.assertEqual(actual,struct.pack('<f',_fma(left,right,carry)))

    def test_domain(self):
        for k,n in [(0,2),(129,2),(128,0),(True,2)]:
            with self.assertRaises(ValueError): Shape(k=k,columns=n)


if __name__=='__main__': unittest.main()
