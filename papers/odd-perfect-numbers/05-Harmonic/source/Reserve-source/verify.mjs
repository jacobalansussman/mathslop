// Run with node verify.mjs. All certificate numbers are dyadic rationals.
// The finite prime examples are a regression test, never a proof by cutoff.
const check = (value, name) => { if (!value) throw Error(name) }
for (let index = 0; index < 15; ++index) {
  const [a,b,c,d,e,f,g,t,v,h,n,J,K,Z,j] =
    Array.from({length:15}, (_,i) => Number(i === index))
  const P=b+d+f, s=a+b+c+d+e+f+g, m=s+t, big=2*s+h+v
  const D=v-4*t-n, H=h-P, O=v+b-a-2*c-3*e-f-4*g
  const L=t+d+f+n-a-c, Lstar=2*L-d+J/2, T=J+K
  const W=2*v+3*b+6*d+8*f+6*n-8*a-2*c-2*e
  const Y=W-Z-2*T
  const delta=29*big-78*m-9*n
  check(delta===21*D+29*H+6*O+3*Lstar+W+f+4*g-1.5*J,'(7)')
  check(delta===21*D+29*H+6*O+6*L-3*d+Y+Z+2*T+f+4*g,'Delta')
  const R=21*c-9*(s-P)+13.5*t
  const identity = r => 237*D-25.5*O+583.5*L-105.75*W+29*r+
    369.75*b+78*d+264*f+186*g+288*n
  check(27*m===identity(R),'(17)')
  const B0=Z/4+D/2+3*n+O
  const Cstar=c-Y-J-B0, Mstar=3*c-4*Y-3*J-3*B0
  const G2=3*t-1.5*D-3.75*O-2*g-4*L+J+j-2*n
  const Rmax=27*Y+16.5*J-4.5*j+5.25*Z+20.25*D+37.875*O+9*g+18*L+72*n
  check(Rmax-R===3*(3*(s-P-G2/2)+D-Cstar-2*Mstar),'(16)')
  const rhs=1440.5*D+1812.375*O+1105.5*L+1047*Y+909.25*Z+
    267*J-130.5*j-211.5*K+78*d+264*f+447*g+4594.5*n
  check(rhs===identity(Rmax)+123.25*(3*Y+7*Z+5*D+6*O+18*n-3*b),'(18)')
  if (b+d+f+h+J+K+j===0) {
    const B1=B0-Z/4, C0=c-Y/2-B1, M0=3*c-2*Y-3*B1
    const r=13.5*Y+1.5*Z+17.25*D+37.875*O+9*g+18*L+72*n
    check(r-R===3*(3*(s-G2/2)+Z/2-C0-2*M0),'3-free R')
    check(identity(r)===737.25*D+1072.875*O+1105.5*L+285.75*W+447*g+2376*n-348*Z,
      '3-free certificate')
  }
}
const upper = [], lower = []
for (let i=0; i<6; ++i) {
  const [u,K,j,jp,ell,yp] = Array.from({length:6},(_,k)=>Number(i===k))
  const J=j+jp, L=u+K+j/2+jp/4+ell, d=u+j+jp+2*K, T=j+jp+K, Y=jp+yp
  upper.push(1105.5*L+1047*Y+267*J-130.5*j-211.5*K+78*d)
  lower.push(6*L-3*d+Y+2*T)
}
check(upper.join()==='1183.5,1050,767.25,1668.375,1105.5,1047','table')
check(lower.join()==='3,2,2,1.5,6,1','Delta table')
function compare(left,right,k) {
  check(left.length===right.length && left.every((v,i)=>v<=k*right[i]),'domination')
}
compare([...upper,1440.5,1812.375,909.25,264,447],[...lower,21,6,1,1,4],1134)
compare([737.25,1072.875,1105.5,285.75,447],[21,6,6,1,4],285.75)
check(42*78+1===113*29 && 42*9*27-4594.5>7*29*27 &&
  1134===42*27,'general conclusion')
check(127*78+12===342*29 && 127*9-1056===3*29 &&
  285.75*12===27*127 && 2376*12===27*1056,'3-free conclusion')
console.log('All coefficient certificates passed')

// F25 = F5[zeta] / (zeta^2-zeta+1). Conjugation is the fifth power.
let A=1, B=0
const log=Array(5), elements=new Set()
for(let n=0;n<24;n++) {
  elements.add(5*A+B)
  if (B===1) log[A]=n
  ;[A,B]=[(A-B+5)%5,(A+2*B)%5]
}
check(A===1&&B===0&&elements.size===24&&log.join()==='20,1,3,17,16','F25')
const bad=t=>Number(t!==1), hits=[[],[]]
for(let i=0;i<5;i++) for(let x=1;x<5;x++) for(let k=0;k<5;k++) for(let l=0;l<5;l++) {
  if ((log[i]-log[x])%4===0) continue
  const cost=bad(i)+3*(bad(x)+bad(k)+bad(l))
  if((log[i]+5-log[x]-log[k]-log[l])%24===0) hits[0].push(cost)
  if(i!==0 && (log[i]+1-5*log[x]-log[k]-5*log[l])%24===0) hits[1].push(cost)
}
check(hits[0].length===11&&hits[1].length===5&&Math.min(...hits[0])===7&&
  Math.min(...hits[1])===9,'residue table')
console.log('Residue cases and minima',hits.map(h=>[h.length,Math.min(...h)]))

// Sieve F(p) using its two roots modulo each split prime.
// Every product here is below 2^53. F(limit)<(limit+1)^2.
const limit=300000, F=x=>x*x+x+1
const composite=new Uint8Array(limit+1)
const rest=Array.from({length:limit+1},(_,p)=>F(p)), factors=new Map()
for(let q=2;q<=limit;++q) {
  if (composite[q]) continue
  for(let i=q*q;i<=limit;i+=q) composite[i]=1
  if (q%3===2) continue
  const roots=[1]
  if(q!==3) {
    let v=1
    for(let a=2;v===1;a++) {
      let b=a
      for(let k=(q-1)/3;k>0;k>>=1) {
        if(k%2) v=v*b%q
        b=b*b%q
      }
    }
    check(F(v)%q===0,'root')
    roots[0]=v
    roots.push(q-1-v)
  }
  for(const r of roots) for(let p=r;p<=limit;p+=q) {
    while(rest[p]%q===0) {
      if(!factors.has(p)) factors.set(p,[])
      factors.get(p).push(q)
      rest[p]/=q
    }
  }
}
const rows=new Map(), U=new Set(), V=new Set(), links=new Map()
for(let p=5;p<=limit;p++) {
  if(composite[p]) continue
  const fs=factors.get(p)||[]
  if(rest[p]>1) fs.push(rest[p])
  check(fs.reduce((x,y)=>x*y,1)===F(p),'sieve')
  if(fs.length>3) continue
  rows.set(p,fs)
  const L=fs.at(-1)
  if(fs.length===1) U.add(L)
  if(fs.length===2&&fs[0]===3) V.add(L)
  if(fs.length===3&&fs[0]!==3) continue
  if(!links.has(L)) links.set(L,[])
  links.get(L).push(p)
}
const weight=q=>q===3||U.has(q)?0:V.has(q)?1:2
for (const q of V) check(!U.has(q),'disjoint links')
for (const [p,fs] of rows) {
  if(fs.length===1 || (fs.length===2&&fs[0]===3)) continue
  check(fs.reduce((t,q)=>t+weight(q),0)>=2,'weight')
}
const counts=[0,0,0], extras=new Map()
for(const [L,ps] of links) {
  check(ps.length<=2,'shared link')
  if(ps.length<2) continue
  let [x,y]=ps
  if(y%3===2) [x,y]=[y,x]
  check(y%3===1,'second type')
  const q=rows.get(x).at(-2), r=rows.get(y).length===2 ? 1 : rows.get(y)[1]
  const H=Math.max(q,r), z=x-q
  check(weight(H)===2,'auxiliary weight')
  if(x%3===1) {
    ++counts[2]
    check((H-1-z)%2===0&&q>3&&r>1&&z===y-r&&F(z)===q*r&&z>0&&z<H&&z%6===0,'DD')
  } else {
    ++counts[Number(r>1)]
    check(x+y+1===L&&z===y-3*r&&F(z)===3*q*r&&z%6===4&&!links.has(H),'mixed')
    check([3,4].includes((z%H)%6),'excludes fourth-power auxiliary')
    if(!extras.has(H)) extras.set(H,[])
    extras.get(H).push(r===1?1:U.has(Math.min(q,r))?2:4)
    if(U.has(Math.min(q,r))) check(z>=3*Math.min(q,r)&&z<H,'refined')
  }
}
for(const choices of extras.values()) check(choices.length<=Math.min(...choices),'multiplicity')
check(rows.get(313).join()==='3,181,181'&&counts.every(n=>n>0),'sample')
console.log('Rows, CB/CD/DD links',rows.size,counts)
