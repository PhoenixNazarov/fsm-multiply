"""One reset command per part; compound conditions as single inputs, like the functions of the source.
python 2_reduce.py from_1.json reset.json reduced.json"""
import json,sys
d=json.load(open(sys.argv[1])); a={x['id']:x for x in d['automata']}
def decl(x,i,k='env',to=None):
    if all(e['id']!=i for e in a[x]['events']): a[x]['events'].append({'id':i,'kind':k,**({'automaton':to} if to else {})})
# one reset command per part
en=next(s for s in a['A20']['states'] if s['id']==1)['enter']; en[:]=[e for e in en if not e.startswith('r_') or e in('r_A7','r_A0')]; print(en)
for t in a['A7']['transitions']:
    if t['event']=='r_A7': t['outputs']=['r_A71','r_A72']
decl('A7','r_A71','from','A71'); decl('A7','r_A72','from','A72')
for t in a['A0']['transitions']:
    if t['event']=='r_A0': t['outputs']=t['outputs']+['r_A3']+(['r_A8'] if t['from']==0 and 's_A8' not in t['outputs'] else [])
print([(t['from'],t['to'],t['outputs']) for t in a['A0']['transitions'] if t['event']=='r_A0'])
decl('A0','r_A3','from','A3'); decl('A0','r_A8','from','A8')
json.dump(d,open(sys.argv[2],'w'),ensure_ascii=False,indent=1)
# named compound conditions, as the functions of the source
P={'x721':[{'x280','x360'},{'x290','x370'},{'x300','x380'}],'x722':[{'x280','x390'},{'x290','x400'},{'x300','x410'}],'x5':[{'x500'},{'x510'},{'x520'}]}
import itertools
def neg(T): return [frozenset('!'+x for x in c) for c in itertools.product(*T)]
for x in d['automata']:
    # the order of transitions is their priority: only neighbours with the same target, event and outputs are joined
    runs=[]
    for t in x['transitions']:
        k=(t['from'],t['to'],t['event'],tuple(t['outputs']))
        mine=[r for r in runs if r[0][0]==k[0] and r[0][2]==k[2]]   # transitions of one state and one event compete
        if mine and mine[-1][0]==k: mine[-1][1].append(t)
        else: runs.append((k,[t]))
    out=[]
    for k,ts in runs:
        gs=[frozenset(t.get('guard') or []) for t in ts]
        for n,T in P.items():
            for terms,lit in (([frozenset(c) for c in T],n),(neg(T),'!'+n)):
                for base in {g-terms[0] for g in gs if terms[0]<=g}:
                    if all(base|c in gs for c in terms):
                        i=min(gs.index(base|c) for c in terms); full={base|c for c in terms}
                        gs=[(base|{lit}) if j==i else g for j,g in enumerate(gs) if j==i or g not in full]
        for g in gs: out.append({**ts[0],'guard':sorted(g)})
    if len(out)!=len(x['transitions']): print(x['id'],len(x['transitions']),'->',len(out))
    x['transitions']=out
    for g in {g for t in out for g in t['guard']}:
        if g.lstrip('!') in P: decl(x['id'],g.lstrip('!')); decl(x['id'],'!'+g.lstrip('!'))
left={g for x in d['automata'] for t in x['transitions'] for g in t['guard'] if g.lstrip('!') in('x360','x370','x380','x390','x400','x410','x500','x510','x520')}
print('left:',left)
json.dump(d,open(sys.argv[3],'w'),ensure_ascii=False,indent=1)
