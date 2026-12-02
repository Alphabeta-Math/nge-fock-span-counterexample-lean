from fractions import Fraction as F
import json
# Weighted-degree <=2 polynomial space in u=p^(1), v=p^(2).
def add(*ps):
 out={}
 for p in ps:
  for k,a in p.items():out[k]=out.get(k,F(0))+a
 return {k:a for k,a in out.items() if a}
def scale(a,p):return {k:a*b for k,b in p.items() if a*b}
def deriv(p,i):
 out={}
 for k,a in p.items():
  if k[i]:
   l=list(k);l[i]-=1;out[tuple(l)]=a*k[i]
 return out
def times(p,q):
 out={}
 for (i,j),a in p.items():
  for (k,l),b in q.items():out[(i+k,j+l)]=out.get((i+k,j+l),F(0))+a*b
 return {k:a for k,a in out.items() if a}
u={(1,0):F(1)};H={(0,1):F(1)};E=add(times(u,u),scale(-1,H))
t=F(2);a=t+1/t;b=t*t+1+1/(t*t)
def Q1(p):return scale(a,add(deriv(p,0),times(u,deriv(p,1))))
def Q2(p):return add(scale(b,deriv(p,1)),scale(a*a/2,deriv(deriv(p,0),0)))
def Q11(p):return add(Q1(Q1(p)),scale(-1,Q2(p)))
def S(p):return add(p,scale(-1/t,times(u,Q1(p))),scale(1/(t*t),times(H,Q11(p))),times(E,Q2(p)))
def Sprime(p):return add(p,scale(-t,times(u,Q1(p))),scale(t**4,times(H,Q11(p))),scale(t*t,times(E,Q2(p))))
assert S(H)==scale(4,E)
assert Sprime(E)==scale(79,H)
assert S(Sprime(H))==add(H,scale(60,E))
assert Sprime(S(H))==scale(316,H)
def fmt(p):return {f'u^{i} v^{j}':str(a) for (i,j),a in sorted(p.items())}
r={'parameter':str(t),'Q1_H':fmt(Q1(H)),'Q1_E':fmt(Q1(E)),'Q2_H':fmt(Q2(H)),'Q2_E':fmt(Q2(E)),'Q11_H':fmt(Q11(H)),'Q11_E':fmt(Q11(E)),'Sigma_H':fmt(S(H)),'SigmaPrime_E':fmt(Sprime(E)),'Sigma_SigmaPrime_H':fmt(S(Sprime(H))),'SigmaPrime_Sigma_H':fmt(Sprime(S(H))),'identity_H':fmt(H),'all_assertions_passed':True}
print(json.dumps(r,indent=2))
