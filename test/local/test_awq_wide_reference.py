"""Wide oracle group layout, storage rounding, and complete byte coverage."""
import math
from pathlib import Path
import struct
import tempfile
import unittest
from bench.quant.awq_dequantize.wide.suite import file_caller,finite_output,comparator,WORDS,SIZES,PACKED_COLUMNS,GROUP_SIZE
from bench.quant.awq_dequantize.suite import unpack_lanes
from runtime.launch.caller_buffers import buffer_bytes,CHUNK_BYTES


class WideAWQReferenceTests(unittest.TestCase):
    def test_independent_scalar_boundaries_and_complete_corruption_detection(self):
        with tempfile.TemporaryDirectory() as directory:
            caller=file_caller(directory,WORDS-1)
            out=finite_output(caller)
            for word in (0,1,511,512,513,65535,65536,65537,WORDS-2):
                zi=(word//(GROUP_SIZE*PACKED_COLUMNS))*PACKED_COLUMNS+word%PACKED_COLUMNS
                def read_input(i,offset,count):
                    e=caller['allocations'][i]
                    return buffer_bytes(e['buffer'],e['size'],offset,count)
                weights=unpack_lanes(int.from_bytes(read_input(0,word*4,4),'little'))
                zeros=unpack_lanes(int.from_bytes(read_input(1,zi*4,4),'little'))
                for lane in range(8):
                    scale=struct.unpack('<e',read_input(2,(zi*8+lane)*2,2))[0]
                    value=(weights[lane]-zeros[lane])*scale
                    try:expected=struct.pack('<e',value)
                    except OverflowError:expected=struct.pack('<e',math.copysign(math.inf,value))
                    self.assertEqual(out[word*16+lane*2:word*16+lane*2+2],expected)
            self.assertEqual(out[(WORDS-1)*16:SIZES[3]],bytes([0xa5])*16)
            self.assertEqual(out[SIZES[3]:],bytes([0xd3])*16)
            compare=comparator(caller)
            def reader(corrupt=None):
                def read(identity,start,count):
                    self.assertLessEqual(count,CHUNK_BYTES)
                    data=bytearray(out[start:start+count] if identity==3 else read_input(identity,start,count))
                    if corrupt and corrupt[0]==identity and start<=corrupt[1]<start+count:
                        data[corrupt[1]-start]^=1
                    return bytes(data)
                return read
            self.assertTrue(compare(reader(),caller)['passed'])
            for corruption in ((0,SIZES[0]-1),(1,SIZES[1]),(2,SIZES[2]-1),
                               (3,SIZES[3]-33),(3,SIZES[3]-1),(3,SIZES[3]+15)):
                with self.subTest(corruption=corruption),self.assertRaises(AssertionError):
                    compare(reader(corruption),caller)


if __name__=='__main__':unittest.main()
