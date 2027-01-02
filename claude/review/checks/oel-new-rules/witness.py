"""Does Lean accept the witnesses found on simple machines? (not panel tables; the code whitelist is lifted locally)"""
import sys,json; sys.path.insert(0,'.')
from oel import examnovel as n, examiner as g
from oel.examsandbox import ExamError
g.evidence=lambda c:(c['code'],g.validate_data(c['data']))
name,codes=sys.argv[1],[int(x) for x in sys.argv[2:]]
a=next(x for x in n.check_frozen() if x['id']==name); w=json.load(open(f'/tmp/f180/w-{name}.json'))
with g.library() as bank, g.admit(bank,n.response(n.HERE/n._phases(a,'rule')[-1]['file'])) as ses:
    for c in codes:
        try: n._bounded(ses,dict(code=c,data=w[str(c)])); print(name,c,'Lean proved',flush=True)
        except ExamError as e: print(name,c,e.status,str(e)[:300],flush=True)
