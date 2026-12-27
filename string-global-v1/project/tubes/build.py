"""Construct polynomial guesses. Verification does not require this step."""
from tube import *
import json
from multiprocessing import Pool
def predictblock(args):
    k,idx,N,seed=args
    a,b=edges(k)
    D=a+(b-a)*(2*idx+1)/(2*N)
    h=(b-a)/(2*N)
    z=[A(s) for s in seed]
    p=polynomial(z,k,D,h,12)
    return [[x.mid().str(39,radius=False) for x in row] for row in p]
if __name__=='__main__':
    res=[]
    for k in range(3):
        a,b=edges(k); N=pieces[k]
        args=[]
        z=convert(seeds[k],k)
        for index in range(16):
            D=b-(b-a)*(index+1)/16
            z,_=predict(z,k,D)
            for idx in range(N*(15-index)//16,N*(16-index)//16):
                args.append((k,idx,N,[x.mid().str(39,radius=False) for x in z]))
        with Pool(3) as pool:
            res.append(pool.map(predictblock,sorted(args)))
        print('branch',k,'segments',len(res[-1]),flush=True)
    Path('branch.json').write_text(json.dumps(res,separators=(',',':')))
