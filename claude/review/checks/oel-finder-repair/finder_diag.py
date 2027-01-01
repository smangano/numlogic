"""What does a proposer see after a failed finder, and after one JSON slip in a rule? Run from orbit-evolution-lab."""
import json,sys
sys.path.insert(0,'.')
from oel import examsearch as S, examprompts as P, examdriver as D
from oel.examsandbox import ExamError
src=open('examples/d2/examiner/PriceSearch.lean').read()
real=S.find
def spy(*a):
    try: return real(*a)
    except ExamError as e: spy.raw=str(e); raise
S.find=spy
B={'type mismatch':src.replace('return some [dest.map Int.ofNat,','return some [dest,'),
   'wrong argument':src.replace('key (col 0 b 0) (D 0 b) 0','key (col 0 b 0) 0',1),
   'missing instance':src.replace('let x := col q 0 1','let x := col q 0 1 + rows',1)}
for n,s in B.items():
    assert s!=src,n
    try: S.smoke(s.encode()); print('==',n,'FROZEN'); continue
    except ExamError as e: shown=P._diagnostics(str(e))
    print('==',n); print('LEAN SAYS\n'+spy.raw[:700]); print('MODEL SEES\n'+shown[:500])
r=json.load(open('../claude/review/checks/oel-examiner/rule.json'))
text=json.dumps(r,ensure_ascii=False); bad=text.replace('\\n','\n',1)   # one raw newline inside a string
obj=D._rule(text); print('== good rule parses:',obj is not None,'| one raw newline:',D._rule(bad))
t=P.rule(2,15000,previous=dict(rule=D._rule(bad),status='malformed',reason='No complete rule object.'))['input']
print('MODEL SEES ON TURN 2\n'+t.split('tokens.')[-1].strip())
