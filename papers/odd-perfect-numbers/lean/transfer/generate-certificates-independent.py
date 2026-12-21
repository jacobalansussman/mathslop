import pathlib,time
import sympy as s
root=pathlib.Path('.')
X,T,z,d=s.symbols('p T z d')
def lean(e):
 p=s.Poly(s.expand(e),X,T,z,d,domain=s.ZZ)
 terms=[]
 for powers,c in p.terms():
  fs=[str(int(c)) if c>=0 else '('+str(int(c))+')']
  for name,n in zip(['p','T','z','d'],powers):
   if n: fs.append(name if n==1 else name+'^'+str(n))
  terms.append('*'.join(fs))
 return ' + '.join(terms) or '0'
out=['import Mathlib.Tactic.Ring','namespace MultiplierTransferCertificates']
for a,k in [(2,1),(2,2),(4,1),(4,2),(4,3),(4,4)]:
 t=time.time()
 F=z*sum(X**i for i in range(a+1))+d
 G=T*X**k-1
 R=s.resultant(G,F,X)
 u,v,g=s.gcdex(G,F,X)
 assert s.cancel(g-1)==0
 A=s.cancel(u*R); B=s.cancel(v*R)
 assert s.expand(s.cancel(A*G+B*F-R))==0
 aa,bb,rr=lean(A),lean(B),lean(R)
 name=str(a)+str(k)
 out += [f'def RA{name} (p T z d : ℤ) : ℤ := {aa}',
         f'def RB{name} (p T z d : ℤ) : ℤ := {bb}',
         f'def RR{name} (T z d : ℤ) : ℤ := {rr}',
         f'set_option maxHeartbeats 2000000 in',
         f'theorem certificate{name} (p T z d : ℤ) :',
         f' RR{name} T z d = RA{name} p T z d*(T*p^{k}-1)+RB{name} p T z d*({lean(F)}) := by',
         f' unfold RR{name} RA{name} RB{name}',
         ' ring',f'#print axioms certificate{name}']
 print(a,k,'terms',len(s.Poly(A,X,T,z,d).terms()),len(s.Poly(B,X,T,z,d).terms()),'seconds',time.time()-t,flush=True)
out+=['end MultiplierTransferCertificates']
(root/'src/MultiplierTransferCertificatesV12.lean').write_text('\n'.join(out)+'\n')
