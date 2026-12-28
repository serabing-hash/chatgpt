"""Trace actual requested ranks without changing the published enclosures.py."""
import sys,pathlib,collections,re
import enclosures as e
data=collections.defaultdict(lambda: [[],[]])
def callback(frame,event,arg):
 if frame.f_code is not e.main.__code__:return
 if event=='line' and frame.f_lineno in idx:
  loc=frame.f_locals
  data[(loc['den'],loc['m'])][idx[frame.f_lineno]].append(loc['j'])
 return callback
idx={i:(0 if 'brackets+=' in t else 1) for i,t in enumerate(pathlib.Path(e.__file__).read_text().splitlines(),1) if 'brackets+=' in t or 'low+=' in t}
assert len(idx)==2
sys.settrace(callback)
e.main()
sys.settrace(None)
assert len(data)==30 and e.calls==1112
for (den,m),(B,W) in data.items():
 print('trace',den,m,'brackets',B,'ratio',W)
 assert len(W)==1
for den in [16,32,64]:
 a=[x for (d,m),x in data.items() if d==den]
 assert sum(len(B) for B,W in a)==175
 print('denominator',den,'bracket max',max(max(B) for B,W in a),'ratio witness max',max(max(W) for B,W in a))
mx=max(max(B) for B,W in data.values())
w=max(max(W) for B,W in data.values())
print('max bracket',mx,'max witness',w)
assert (mx,w)==(16000000128,16000000112)
print('RANK TRACE PASS')
