"""Run one frozen finder on the six main tables. Public tables only, no proof step unless data comes back."""
import sys; sys.path.insert(0,'.')
from oel import examfinders as f, examsearch as s
from oel.examsandbox import ExamError
_,src=f.inputs(); k=sys.argv[1]
with s.engine() as r:
    for c in (5022,28935,13814,40338,13820,40554):
        try: d=s.find(r,src[k],c)['data']; print(k,c,len(d),f.finite(c,d),flush=True)
        except ExamError as e: print(k,c,e.status,str(e)[:60].replace('\n',' '),flush=True)
