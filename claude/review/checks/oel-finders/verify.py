"""PR 179: are the finders' own certificates acceptable to Lean if only the host's evidence step changes?
usage: verify.py <source: F1|F2|ref> <encoding: plain|raw> <memory MB>. Rule A and the returned integers are unchanged."""
import sys,json,time,shutil
sys.path.insert(0,'.')
from tempfile import TemporaryDirectory
from oel import examiner as g, examfinders as f
from oel.examsandbox import Runner, ExamError
who,enc,mb=sys.argv[1],sys.argv[2],int(sys.argv[3])
rule,_=f.inputs()
if who=='ref': data=json.load(open(f.HERE/'reference.json'))
else: data=next(a['control']['data'] for a in json.load(open(f.HERE/'results.json'))['agents'] if a['id']==who)
def lit(x): return str(x) if enc=='plain' else (f"(Int.ofNat {x})" if x>=0 else f"(Int.negSucc {-x-1})")
body="["+",".join("["+",".join(map(lit,r))+"]" for r in data)+"]"
text=f"""import ExamAudit
set_option maxRecDepth 60000
set_option maxHeartbeats 0
def data0 : List (List Int) := {body}
theorem test0 : Submitted.check 14247 data0 = true := by decide +kernel
theorem bounded0 : ∀ x : Nat, ∃ b : Nat, ∀ t : Nat, SmallMachineSlow.run 14247 x t ≤ b :=
  fixed 14247 data0 test0
#print axioms test0
#print axioms bounded0
"""
with g.library() as bank, g.admit(bank,rule) as (folder,_):
    with TemporaryDirectory() as t:
        r=Runner(t,timeout=400,memory_mb=mb)
        for p in folder.glob('*.olean'): shutil.copyfile(p,r.cwd/p.name)
        for stage,run in (('check',lambda: g._audit(g._build(r,'Evidence',text),['test0','bounded0'])),('independent replay',lambda: g._replay(r,['Evidence']))):
            s=time.time()
            try: run(); print(who,enc,mb,stage,'ACCEPTED %.0fs'%(time.time()-s),flush=True)
            except ExamError as e: print(who,enc,mb,stage,e.status,str(e)[:90].replace('\n',' '),'%.0fs'%(time.time()-s),flush=True); break
