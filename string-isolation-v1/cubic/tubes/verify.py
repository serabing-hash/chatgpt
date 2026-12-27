"""Offline validation. Run python -B verify.py [workers] from this folder."""
from contacts import *
from monotone import monotone
import subprocess
from hashlib import sha256
def run(pair):
    k,i=pair
    c,h,p=block(k,i)
    assert h>0 and len(p)==16 and all(len(a)==13 for a in p)
    lip,err,dev=test(p,k,c,h,RADIUS,12,5)
    assert lip<A('1e-7') and err<A('2e-20') and dev<A('1e-8'),(k,i,lip,err,dev)
    count=rank_block(k,i)
    nc,depth=cellcheck(k,i)
    v,w,g,r=monotone(k,i)
    assert A('.024')<v and w<A('.034') and A('-.009')<g and r<A('-.005')
    return k,i,str(lip),str(err),str(dev),count,nc,depth,str(v),str(w),str(g),str(r)
if __name__=='__main__':
    if not __debug__ or __import__('os').environ.get('PYTHONOPTIMIZE'):raise RuntimeError('Enable assertions')
    workers=int(sys.argv[1]) if len(sys.argv)>1 else 3
    assert sha256(seedpath.read_bytes()).hexdigest()=='fbb7f548d14d49e2e2dfeabaa580aadb3d7b6f63cf6b1987f2a47ae8d6b4f677'
    subprocess.run([sys.executable,'-B',str(seedpath.with_name('events.py'))],check=True)
    assert event_glue()==202
    print('PASS 197 interval joins and 5 event matches',flush=True)
    with Pool(workers) as pool:
        for k,n in enumerate(pieces):
            out=pool.map(run,[(k,i) for i in range(n)],chunksize=1)
            _,ix,lips,errs,devs,ranks0,space,depth,v,w,g,r=zip(*out)
            assert list(ix)==list(range(n))
            assert sum(ranks0)==[840,2167,1344][k] and sum(space)==[1753,4400,3388][k]
            print('PASS regime',k+1,'tubes',n,'rank tests',sum(ranks0),'space cells',sum(space),'maximum depth',max(depth))
            print('upper bounds on contraction, residual and derivative error',*[x.str(10) for x in (max(map(A,lips)),max(map(A,errs)),max(map(A,devs)))])
            print('score derivative lower/upper, loss derivative lower/upper',*[x.str(10) for x in (min(map(A,v)),max(map(A,w)),min(map(A,g)),max(map(A,r)))],flush=True)
    print('PASS continuous five-level reference and full contact test, including all rank transitions')
    print('Global comparison to other profiles requires a separate argument.')
