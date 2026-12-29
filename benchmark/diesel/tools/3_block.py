"""Blocks the button "stop" at the moment an alarm starts. python 3_block.py reduced.json out.json
In the source A3 starts the normal stop (0 -> 2 by e30) in the same step in which A0 goes to the alarm states 6 or 8.
A3 is not nested there and sleeps in the middle of the stop; after the alarm the next start is taken for a stop.
This CHANGES the behaviour in that situation, as the guard y2=0 does in the corrected slot machine."""
import json,sys
d=json.load(open(sys.argv[1])); a=next(x for x in d['automata'] if x['id']=='A3'); known={e['id'] for e in a['events']}
for e in ({'id':'y7!=2','kind':'state','automaton':'A7','state':2,'eq':False},{'id':'y7!=4','kind':'state','automaton':'A7','state':4,'eq':False},{'id':'!y4','kind':'env'}):
    if e['id'] not in known: a['events'].append(e)
n=0
for t in a['transitions']:
    if t['event']=='e30': t['guard']=t['guard']+['!y4','y7!=2','y7!=4']; n+=1
assert n==1; print('blocked transitions:',n)
json.dump(d,open(sys.argv[2],'w'),ensure_ascii=False)
