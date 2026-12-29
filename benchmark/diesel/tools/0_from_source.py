"""First transfer of the diesel generator -> model as in the source. python 0_from_source.py out.json"""
import os
"""builds the corrected JSON (existing engine, no new features). usage: fix.py out.json [outside]"""
import json,sys,itertools
OUT=len(sys.argv)>2 and sys.argv[2]=='outside'
js=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','systems','diesel_generator.json')))
A={a['id']:a for a in js['automata']}
def ev(a,i,kind='env',**k):
    d={'id':i,'kind':kind,**k}
    if all(e['id']!=i for e in A[a]['events']):A[a]['events'].append(d)
def T(f,t,e,g=(),o=()):return {'from':f,'to':t,'event':e,'guard':list(g),'outputs':list(o)}
def st(a,i):return next(s for s in A[a]['states'] if s['id']==i)
def find(a,f,t):return [x for x in A[a]['transitions'] if x['from']==f and x['to']==t]
def tr(a):return A[a]['transitions']
# events of the root
D={'e20':'Нажатие кнопки ПУСК','e10':'Нажатие кнопки ПОДГОТОВКА К ПУСКУ','e30':'Нажатие кнопки ОСТАНОВ','e60':'Нажатие кнопки РАЗБЛОКИРОВКА','e70':'Появление сигнала БЛОКИРОВКА ПУСКА из СУ ОКС','e80':'Снятие сигнала БЛОКИРОВКА ПУСКА из СУ ОКС','e180':'Импульс от датчика проворота ДПКВ','e220':'Истечение времени проворота','e260':'Истечение времени прокачки маслом','e261':'Истечение времени задержки контроля параметров'}
for k,d in D.items():ev('A20',k,description=d)
# y4: one input instead of two independent ones
for a in A.values():
    for e in a['events']:
        if e['id']=='y4!=0':e['id']='y4'
        if e['id']=='y4=0':e['id']='!y4'
    for t in a['transitions']:t['guard']=['y4' if g=='y4!=0' else '!y4' if g=='y4=0' else g for g in t['guard']]
ev('A1','y4',description='Выполняется экстренный останов (A4, не моделируется)')
# A1
en1=['z10_1','z20_1','z30_1','z400_1','z420_1','z430_1','z440_1','z460','z810_1']
for t in find('A1',0,1):t['outputs']=[]
st('A1',1)['enter']=en1
i=max(k for k,t in enumerate(tr('A1')) if t['from']==1 and t['to']==0)
tr('A1').insert(i+1,T(1,0,'*',['y4']))
ev('A1','z420_0',description='Снять питание с электромагнита стопа РЧВ')
for t in find('A1',1,0):t['outputs']=['z10_0','z30_0','z420_0','z430_0','z440_0','z810_0']
st('A1',3)['enter']=['z10_0','z30_0','z40_2','z400_0','z430_0','z440_0','z410','z700_1','z1300']
# A15
tr('A15').append(T(0,0,'e0',[],['z800_0']))
# A3
for t in find('A3',0,2):t['outputs']=[]
st('A3',0)['enter']=['z20_0','z110_0','z400_0']
st('A3',5)['enter']=['z480_0','z490_0','z740','z750']
def before(a,idx,new):tr(a)[idx:idx]=new
k=next(i for i,t in enumerate(tr('A3')) if t['event']=='e260')
before('A3',k,[T(5,0,'e260',['y4'],['z840_0'])])
# A0: e20 must not hide the "any event" conditions of state 2
k=next(i for i,t in enumerate(tr('A0')) if t['event']=='e20')
before('A0',k,[{**t,'event':'e20'} for t in tr('A0') if t['from']==2 and t['event']=='*'])
# A8: the same for e80
k=next(i for i,t in enumerate(tr('A8')) if t['event']=='e80')
before('A8',k,[{**t,'event':'e80'} for t in tr('A8') if t['from']==1 and t['event']=='*'])
# A7
if OUT:
    for i,d in(('y74=4','Аварийный перегрев воды (A74)'),('y77=3','Аварийное снижение давления в отсеке (A77)'),('y78=2','Аварийный уровень воды (A78)')):
        ev('A7',i,description=d);ev('A7','!'+i,description='НЕ: '+d)
    c1=[['x20','y71=4'],['x20','y74=4'],['y72=5'],['y77=3'],['y78=2']];c2=[['!x20','y71=4'],['!x20','y74=4']]
    n1=['y71!=4','!y74=4','y72!=5','!y77=3','!y78=2']
else: c1=[['x20','y71=4'],['y72=5']];c2=[['!x20','y71=4']];n1=['y71!=4','y72!=5']
A['A7']['transitions']=[T(0,2,'*',g) for g in c1]+[T(0,3,'*',g) for g in c2]+[T(0,4,'*',['x260'])]+[T(2,3,'*',g) for g in c2]+[T(2,0,'*',n1)]+[T(3,2,'*',g) for g in c1]+[T(3,4,'*',['x260']),T(3,0,'*',n1)]+[T(4,0,'*',['!x260'],['z280_0']),T(4,0,'e50',['!x260'],['z280_0']),T(4,4,'e50',[],['z280_1'])]
# A71
ev('A71','z1300',description='Добавить сообщение в очередь сообщений об авариях')
st('A71',2)['enter']=['z140_1','z1300']
s3=[T(3,4,'*',['x340'],['z1300']),T(3,0,'*',['!x330'])]
s4=[T(4,3,'*',['!x20','x330','!x340']),T(4,0,'*',['!x20','!x340'])]
A['A71']['transitions']=[T(0,2,'*',['x320']),T(0,3,'*',['x330'],['z1300','z700_1']),T(2,0,'*',['!x320'])]+s3+[{**t,'event':'e50'} for t in s3]+[T(3,3,'e50',[],['z150_1'])]+[T(4,3,'e60',['x330','!x340']),T(4,0,'e60',['!x340'])]+s4+[{**t,'event':'e50'} for t in s4]+[T(4,4,'e50',[],['z150_3'])]
# A72
ev('A72','z1300',description='Добавить сообщение в очередь сообщений об авариях')
for n in(280,290,300,360,370,380,390,400,410):ev('A72','!x%d'%n,description='Отрицание x%d'%n)
C=lambda p:[['x220','x%d'%s,'x%d'%q] for s,q in zip((280,290,300),p)]
N=lambda p:[['!x220']]+[['!x%d'%v for v in c] for c in itertools.product(*zip((280,290,300),p))]
P1,P2=(360,370,380),(390,400,410)
s4=[T(4,5,'*',g,['z1300']) for g in C(P2)]+[T(4,1,'*',g) for g in N(P1)]
A['A72']['transitions']=[T(0,3,'*',['x220']),T(1,0,'*',['!x220'])]+[T(1,4,'*',g,['z1300','z700_1']) for g in C(P1)]+[T(3,1,'e261')]+s4+[{**t,'event':'e50'} for t in s4]+[T(4,4,'e50',[],['z160_1'])]+[T(5,4,'e60',g) for g in C(P1)]+[T(5,1,'e60',g) for g in N(P2)]+[T(5,5,'e50',[],['z160_3'])]
# texts
tx={'z150_1':'Включить жёлтое табло ПЕРЕГРЕВ МАСЛА','z150_2':'Включить жёлтое мигающее табло ПЕРЕГРЕВ МАСЛА','z150_3':'Включить красное табло ПЕРЕГРЕВ МАСЛА','z150_4':'Включить красное мигающее табло ПЕРЕГРЕВ МАСЛА'}
tx.update({k.replace('150','160'):v.replace('ПЕРЕГРЕВ МАСЛА','ДАВЛЕНИЕ МАСЛА') for k,v in list(tx.items())});tx['z600']='Инициализация всех исполнительных механизмов'
for a in A.values():
    for e in a['events']:
        if e['id'] in tx:e['description']=tx[e['id']]
if len(sys.argv)>3: json.dump(js,open(sys.argv[3],'w'),ensure_ascii=False,indent=1)   # without e0/reset
# --- e0 on entering a state: one event per receiver (e0_A8 = "A8( 0, dg )"), before the actions of the state
KIDS={'A0':{0:['A8'],1:['A3','A1'],2:['A3'],3:['A3'],4:['A3'],5:['A3']},'A1':{1:['A15']},'A7':{q:['A71','A72'] for q in(0,2,3,4)}}
def link(sender,target,prefix,d):
    i=prefix+target
    ev(sender,i,'from',automaton=target,description=d+' '+target);ev(target,i,'from',automaton=sender,description=d)
    return i
for a,m in KIDS.items():
    for q,l in m.items():st(a,q)['enter']=[link(a,k,'e0_','Инициализация вложенного автомата') for k in l]+st(a,q)['enter']
for a in('A1','A8','A15'):
    A[a]['events']=[e for e in A[a]['events'] if e['id']!='e0']
    for t in tr(a):
        if t['event']=='e0':t['event']='e0_'+a
root=[link('A20',k,'e0_','Инициализация вложенного автомата') for k in('A71','A72','A7','A0')]
st('A20',2)['enter']=root+['z1100_1']
for a in('A71','A72'):   # the engine passes e0_A7 on to A71, A72 as well; they have already got their own e0
    ev(a,'e0_A7','from',automaton='A7',description='Инициализация A7 (не обрабатывается)')
    for s in A[a]['states']:tr(a).append(T(s['id'],s['id'],'e0_A7'))
# --- actions on entering are not repeated on loops: move them to the transitions that change the state
for a in A.values():
    for s in a['states']:
        if a['id']=='A20' and s['id']==1:continue
        for t in a['transitions']:
            if t['to']==s['id'] and t['from']!=s['id']:t['outputs']=t['outputs']+s['enter']
        s['enter']=[]
# --- z870: all controlled automata to state 0
R=['A71','A72','A7','A15','A1','A3','A8','A0']
st('A20',1)['enter']=['z600','z870']+[link('A20',k,'r_','Сброс (z870) автомата') for k in R]+['z1100_0']
for k in R:
    for s in A[k]['states']:
        if s['id']!=0 or k in('A7','A0','A71','A72'):tr(k).append(T(s['id'],0,'r_'+k))
for a in('A71','A72'):
    ev(a,'r_A7','from',automaton='A7',description='Сброс A7 (не обрабатывается)');tr(a).append(T(0,0,'r_A7'))
json.dump(js,open(sys.argv[1],'w'),ensure_ascii=False,indent=1)
