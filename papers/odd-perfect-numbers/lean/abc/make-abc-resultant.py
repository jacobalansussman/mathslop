import sympy as s
x,y,d,Y,Z=s.symbols('x y d Y Z')
field=s.QQ.frac_field(y,d)
def lean(v):
 return '('+str(s.expand(v)).replace('**','^')+')'
print('import ABCBasic\nnamespace OddPerfectABC\n')
for a in (2,4):
 for k in range(1,a+1):
  F=sum(x**i for i in range(a+1))+d
  G=y*x**k+1
  R=s.resultant(G,F,x)
  inv=s.invert(G,F,domain=field)
  UG=sum(s.cancel(c)*x**i[0] for i,c in s.Poly(inv*R,x).terms())
  UF=s.div(s.expand(R-UG*G),F,x)[0]
  assert s.expand(UG*G+UF*F-R)==0 and s.Poly(UG,x,y,d).domain==s.ZZ
  M=128*y**a*d**k
  lo=R.subs({y:Y+2,d:Z+1})-1
  hi=(M-R).subs({y:Y+2,d:Z+1})
  print(f'''
theorem cert{a}{k} {{x y d : ℤ}} (hy : 2≤y) (hd : 1≤d) :
    ∃ U V R : ℤ, U*{lean(G)}+V*{lean(F)}=R ∧ 0<R ∧ R≤128*y^{a}*d^{k} := by
  refine ⟨{lean(UG)},{lean(UF)},{lean(R)},by ring, ?_, ?_⟩
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : {lean(R)} = 1+{lean(lo)} := by dsimp [Y,Z]; ring
    rw [hh]
    have hn : 0≤{lean(lo)} := by positivity
    omega
  · let Y := y-2
    let Z := d-1
    have hY : 0≤Y := by dsimp [Y]; omega
    have hZ : 0≤Z := by dsimp [Z]; omega
    have hh : 128*y^{a}*d^{k} - {lean(R)} = {lean(hi)} := by dsimp [Y,Z]; ring
    have hn : 0≤{lean(hi)} := by positivity
    omega
''')
print('end OddPerfectABC')

