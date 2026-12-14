"""Independent NumPy evaluation of the fixed separate-mul/add source trace."""
import copy
import numpy as np


def ordered(a,b,k=None):
    a=np.asarray(a,dtype=np.float32);b=np.asarray(b,dtype=np.float32)
    if k is None:k=len(b)
    if k==0:return np.zeros(a.shape[0],dtype=np.float32)
    # Explicit dtype and accumulate preserve the left-fold order. Row chunks
    # bound scratch size; this routine never substitutes pairwise np.sum/dot.
    products=np.multiply(a[:,:k],b[:k],dtype=np.float32)
    prefixed=np.concatenate((np.zeros((len(a),1),dtype=np.float32),products),axis=1)
    return np.add.accumulate(prefixed,axis=1,dtype=np.float32)[:,-1].copy()


def expected(shape,caller):
    result=copy.deepcopy(caller['allocations'])
    a=np.frombuffer(bytes(result[0]['bytes'][:shape.sizes[0]]),dtype='<f4').reshape(shape.m,shape.k)
    b=np.frombuffer(bytes(result[1]['bytes'][:shape.sizes[1]]),dtype='<f4')
    rows,k=(arg['integer']for arg in caller['arguments'][3:])
    predicted=ordered(a[:rows],b,k).astype('<f4').tobytes()
    result[2]['bytes'][:len(predicted)]=predicted
    return {'allocations':[{'identity':x['identity'],'bytes':x['bytes']}for x in result]}
