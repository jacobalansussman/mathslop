// Run with node verify.mjs. No packages needed.
function check(ok,where) { if(!ok) throw Error(where) }
for (let index=0;index<20;index++) {
  const [s,t,om,b,m,ep,one,ds,dt,P,Q,H,e,j,B,U,V,W,arrows,h]=
     Array.from({length:20},(_,i)=>Number(i===index))
  const r=b+m
  const I3=om-3*s-5*t+2*b+4*m-one+ep
  const I4=2*b-ds-dt
  const I5=om-3*s-t+ep+2*ds+dt+P-H-e-B
  const Sweight=s-ds+B-ds-P+H+e
  check(I5===om-2*s-Sweight-(t-dt-ep),'outside count')
  const I6=B-j-arrows-U-W
  const I7=2*B-j+e+H+Q-s
  check(I7===I6+(e+H+arrows+Q-V)+(B+U+V+W-s),'arrows')
  const I8=2*om-7*s-2*t+7*b+2*m+one+2*ep
  check(I8===2*I5+I7+(j-ds/2+one)+H+e+3.5*I4+1.5*dt+2*(m-P-Q)+Q,'(8)')
  check(5*I3+2*I8===9*om-29*(s+t)+24*r-3*one+9*ep,'(1)')
  const F=om-5*s-t+2*m+2*b
  check(F===om-2*s-(3*s-2*h)-(t-dt)+2*(m-h)+I4+ds,'3-free count')
  check(2*(I3-ep)+F===3*om-11*(s+t)+10*r-4*b-2*one,'(2)')
}
console.log('Coefficient identities passed')

const F=x=>x*x+x+1n
let u=3n,y=1n
for(let i=0;i<250;i++) {
  const x=(u-1n)/2n
  check(F(x)===3n*y*y,'Pell identity')
  if (x>1n) {
    const a=3n*F(y)
    check((x+1n)**2n<a&&a<(x+2n)**2n,'Pell interval')
  }
  if (i===2) check(x===313n&&y===181n,'prime example')
  ;[u,y]=[7n*u+24n*y,2n*u+7n*y]
}
console.log('250 Pell solutions, including 313 -> 181')
check((3**5-1)/2===11**2 && (7**4-1)/6===20**2,'square examples')
// Sieve G(p) using its two roots modulo each split prime.
// Every product here is below 2^53. G(limit)<(limit+1)^2.
const limit=300000, G=x=>x*x+x+1
const composite=new Uint8Array(limit+1)
const rest=Array.from({length:limit+1},(_,p)=>G(p)), factors=new Map()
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
    check(G(v)%q===0,'root')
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
const seen=new Set()
let tested=0
for(let p=5;p<=limit;p++) {
  if(composite[p]||p%3!==2) continue
  const fs=factors.get(p)||[]
  if(rest[p]>1) fs.push(rest[p])
  if(fs.length>2) continue
  const q=fs.at(-1)
  check(q>p && fs[0]!==3 && (fs.length===1||q>fs[0]) && !seen.has(q),'triangular minor')
  seen.add(q)
  tested++
}
console.log('Distinct triangular pivots in sample',tested)
