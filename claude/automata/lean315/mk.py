import json
c={tuple(u):v for u,v in json.load(open('credit.json'))["c"]}
tab=[]
for q1 in range(3):
  for q2 in range(3):
    for a in range(5):
      for r in range(5):
        tab.append(c.get((q1,q2,a,r),1000))
rows=[",".join(map(str,tab[i:i+25])) for i in range(0,225,25)]
table="[\n  "+",\n  ".join(rows)+"]"
src=open('template.lean').read().replace("@@CREDIT@@",table)
open('SmallMachine315Price.lean','w').write(src)
