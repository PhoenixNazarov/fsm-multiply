"""Quiet reset of the automata which sleep and are initialised on every entry. python 1_reset.py source.json out.json"""
import copy,json,sys
d=json.load(open(sys.argv[1])); A=lambda d:{a['id']:a for a in d['automata']}
def norm(d):
    """A8, A1, A15 are initialised by e0 on every entry, so their state while they sleep is never seen: reset it quietly when the parent leaves"""
    d=copy.deepcopy(d); a=A(d)
    def send(frm,parent,child):
        ev='s_'+child; n=0
        for t in a[parent]['transitions']:
            if t['from']==frm and t['to']!=frm: t['outputs']=t['outputs']+[ev]; n+=1
        a[parent]['events'].append({'id':ev,'kind':'from','automaton':child})
        a[child]['events'].append({'id':ev,'kind':'from','automaton':parent})
        for s in a[child]['states']: a[child]['transitions'].append({'from':s['id'],'to':a[child]['start'],'event':ev,'guard':[],'outputs':[]})
        return n
    # events of a parent are also delivered to what is nested in the child, so the innermost goes through its own parent
    print('A0 leaves 0:',send(0,'A0','A8'),'A0 leaves 1:',send(1,'A0','A1'),'A1 leaves 1:',send(1,'A1','A15'))
    return d
json.dump(norm(d),open(sys.argv[2],'w'),ensure_ascii=False)
