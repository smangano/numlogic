"""What does a proposer see after a failed draft? Breaks the checked price rule in five ordinary ways."""
import json,sys
sys.path.insert(0,'.')
from contextlib import ExitStack
from oel import examiner as gate, examprompts as P
from oel.examsandbox import ExamError
r=json.load(open('../claude/review/checks/oel-examiner/rule.json')); pf=r['proof']; L=pf.split('\n')
print('proof lines',len(L),'chars',len(pf),'longest line',max(map(len,L)))
def late(l): return '\n'.join(l)
cases={}
i=len(L)-2
cases['bad last step']=late(L[:-1]+[L[-1]+' foo'])
k=next(j for j in range(len(L)-1,0,-1) if 'omega' in L[j]); m=list(L); m[k]=m[k].replace('omega','rfl',1); cases[f'omega->rfl line {k+1}']=late(m)
cases['same error pushed to line 100+']='by\n'+'\n'.join('  -- note' for _ in range(100))+'\n'+'\n'.join(m[1:]) if L[0].strip()=='by' else None
cases['timeout']='by\n  intro c d h x\n  exact (by decide : ∃ b, ∀ t, run c x t ≤ b)'
cases['heartbeats']='by\n  intro c d h x\n  have : ∀ a b e f : Fin 64, (a.val*b.val+e.val*f.val) = (e.val*f.val+a.val*b.val) := by decide\n  exact ⟨0, fun t => by omega⟩'
with gate.library() as bank:
    for n,p in cases.items():
        if p is None: continue
        try:
            with ExitStack() as st: st.enter_context(gate.admit(bank,dict(check=r['check'],proof=p,obligations=[])))
            print('==',n,'ACCEPTED'); continue
        except ExamError as e: raw=str(e)[:2000]; stt=e.status
        out=P._draft(dict(rule=dict(check='c',proof='p',obligations=[]),status=stt,reason=raw),current=True)
        a=[x for x in raw.splitlines()]; b=out.get('compiler','').splitlines()
        print('==',n,stt,'| lines',len(a),'-> shown',len(b)); print('  RAW first:',a[0][:200] if a else ''); print('  SHOWN   :',(b[0][:200] if b else '(nothing)'))
