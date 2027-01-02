"""Can the four checks be met at all? Run each frozen finder on simple scanners that are NOT on the panel."""
import sys,time; sys.path.insert(0,'.')
from oel import examnovel as n, examsearch as s, examiner as g
from oel.examsandbox import ExamError
import json
g.evidence=lambda c:(c['code'],g.validate_data(c['data']))
name=sys.argv[1]; a=next(x for x in n.check_frozen() if x['id']==name)
src=s.read_program(n.HERE/n._phases(a,'finder')[-1]['file'])
def code(rows): return sum((2*q+o)*6**i for i,(q,o) in enumerate(rows))
T={'zero':[(0,0)]*6,'halve (copy input)':[(0,0),(0,1)]*3,'keep last digit, shift by one (identity)':[(0,0),(1,0),(0,1),(1,1),(0,0),(1,0)],
 'erase even positions':[(1,0),(1,1),(0,0),(0,0),(0,0),(0,0)],'halve, flip after first 1':[(0,0),(1,1),(1,0),(1,0),(1,0),(1,0)],
 'two-digit delay and mask':[(0,0),(1,0),(2,1),(1,1),(0,0),(1,0)],'swap-like':[(0,0),(1,0),(2,1),(1,0),(0,0),(1,1)]}
t0=time.time(); out={}
with s.engine() as r:
    for k,rows in T.items():
        c=code(rows)
        try: d=s.find(r,src,c)['data']; print(name,k,c,'returned',len(d),'rows',flush=True); out[c]=d
        except ExamError as e: print(name,k,c,e.status,str(e)[:60].replace('\n',' '),flush=True)
        if time.time()-t0>90: break
json.dump(out,open(f'/tmp/f180/w-{name}.json','w'))
