"""Run from replay.sh inside an empty work tree. Abort at the first failed check."""
from pathlib import Path as P
import subprocess as sp, os, re, sys, concurrent.futures
if not __debug__: raise RuntimeError("Enable Python assertions")
from flint import __version__ as flint
assert flint=='0.9.0'
root=P.cwd()
dest=root/'fresh'
dest.mkdir()
def get(n):return P('logs',n).read_text()
def run(name,*args,lean=False):
 env=os.environ.copy()
 if lean:env['LEAN_PATH']=str(dest)+':'+env['LEAN_PATH']
 r=sp.run(args,cwd=dest if lean else root,env=env,stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
 P('logs',name).write_text(r.stdout)
 if r.returncode:raise RuntimeError((args[0:3],r.returncode,r.stdout[-1200:]))
 return r.stdout
def report(msg):
 print(msg,flush=True)
 with P('logs/summary.txt').open('a') as f:print(msg,file=f)
v=run('version.txt','lean','--version').strip()
assert '4.19.0,' in v
report(v+' | python-flint '+flint)
tests={'Audit4','Recheck','CheckAll','Audit60','Replay60'}
mods={f.stem for f in root.glob('*.lean')}-tests
assert len(mods)==60
for m in mods|tests:
 f=P(m+'.lean')
 (dest/f.name).write_bytes(f.read_bytes())
 if m in mods:assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial|sorryAx)\b',f.read_text()),m
def compile_one(m):
 run(m+'.build','lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean',lean=True)
order=[]
while set(order)!=mods:
 remaining=mods-set(order)
 wave=sorted(m for m in remaining if not set(re.findall(r'^import (\S+)',P(m+'.lean').read_text(),re.M))&remaining)
 assert wave
 with concurrent.futures.ThreadPoolExecutor(2) as ex:list(ex.map(compile_one,wave))
 order+=wave
 report('Compiled '+' '.join(wave))
report('1. Clean compilation PASS')
checked=set()
for m,n in [('Audit4',28),('CheckAll',31),('Audit60',100)]:
 s=run(m+'.txt','lean','-DwarningAsError=true',m+'.lean',lean=True)
 a=re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]",s)
 names=set(x for x,y in a)
 assert names==set(re.findall('^#print axioms (.*)$',P(m+'.lean').read_text(),re.M)) and len(names)==n
 assert all(set(y.split(', '))<={'propext','Classical.choice','Quot.sound'} for x,y in a)
 checked.update(names)
 report(m+' verified '+str(n))
assert len(checked)==159
for name in ['replay','kernel']:
 r=run(name+'.txt','lean','-DwarningAsError=true','--run','Replay60.lean',*order,lean=True)
 report(r.splitlines()[0])
 assert r.startswith('60 modules, 684 declarations, safe present 627, skipped 57') and 'ALL SAFE REPLAY PASS' in r
 dep={}
 for n,k,block in re.findall(r'^(Rate\.\S+) (\d+) project names\n((?:  [^\n]+\n)*)',r,re.M):
  dep[n]=set(block.split())
  assert len(dep[n])==int(k)
 assert set(re.findall(r'`(Rate\.[\w.]+)',P('Replay60.lean').read_text()))==set(dep)
 if name=='replay':first=dep
 else:assert dep==first
for n in ('remark63','full63','first63','even63','odd63'):
 d=dep['Rate.Variation.'+n]
 for x in ('minmax','nodalSides','gapLower','contactCt','localBound','singleMode','actualMinMax','stepRayleigh','upperMinMax','affineMass','affinePath','gluePath','aligned','bothWays','minmaxComparison'):
  assert 'Rate.Variation.'+x in d,(n,x)
 assert 'Rate.sturm' in d
 if n=='full63':assert all('Rate.Variation.'+x in d for x in ['charts','reflectedValues','literalBracket'])
 if n in ('remark63','full63'):
  for x in ('tightFrequencies','shiftedCheck','crossPanels','tightLayer','passLayer','traverse','realExplicit','minmaxOrder','layerMinMax','massMinMax'):
   assert 'Rate.'+x not in d,(n,x)
 report(n+' verified dependencies '+str(len(d)))
for n in ['jointEven','jointOdd']:
 d=dep['Rate.'+n]
 for x in ('sturm','exactPanels','tightLayer','shiftedCheck','contrastCheck','convertContrast','actualUnique'):assert 'Rate.'+x in d
 for x in ('minmaxOrder','massMinMax','layerMinMax'):assert 'Rate.'+x not in d
report('2. Axioms, replay and dependencies PASS')
for f,needle in [('negative','MUTATIONS PASS'),('mutate','7/7 negative controls rejected'),('enclosures',None),('rank_trace','RANK TRACE PASS'),('angle_test','ANGLE PASS 700 40'),('targets','TARGET PASS 160'),('independent','PASS 320 exact rational trials and 2880 inertia vs full matrix counts')]:
 s=run(f+'.txt',sys.executable,'-B',f+'.py',str(root))
 if needle:assert needle in s
 else:assert s==get('arb.txt')
 report(f+' PASS')
report('3. Negative controls and independent calculations PASS')
report('Release audit PASS')
