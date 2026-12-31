// Finite regression checks. Run with node verify.mjs. No imports required.
// This does not test a limiting theorem by imposing it at finite height.
const counts = {sums:0, lifts:0, overshoots:0, sets:0, edges:0,
                jetMatrices:0, pivotRows:0, latePivots:0, descents:0}
function check(test) { if (!test) throw Error('check failed') }
const close = (a,b) => Math.abs(a-b) < 1e-7 * (1+Math.abs(a)+Math.abs(b))
const log = Math.log
function isPrime(n) {
  for (let d=2;d*d<=n;d++) if(n%d===0) return false
  return n>=2
}
const primes = Array.from({length:4000},(_,i)=>2*i+3).filter(isPrime)
function ord(x,r) {
  let y=x%r,d=1
  while(y!==1){y=(y*x)%r;d++}
  return d
}
function v(n,p){
  p=BigInt(p)
  let k=0
  check(n>0n)
  while(n%p===0n){k++; n/=p}
  return k
}
function sigma(x,a){
  x=BigInt(x)
  return (x**BigInt(a+1)-1n)/(x-1n)
}
function gcd(x,y){while(y!==0n) [x,y]=[y,x%y];return x}
function logBig(n){
  let a=n.toString()
  return log(+a.slice(0,14)) + Math.max(0,a.length-14)*log(10)
}
for(const r of [7,11,13,19,23,29,31,43,47,71,73]){
  const ell=primes.find(p=>(r-1)%p===0)
  const f=ell-1
  const table=new Map(), overs=new Map()
  for(const x of primes){
    if(x===r)continue
    const d=ord(x,r), t=v(BigInt(x)**BigInt(d)-1n,r)
    table.set(x,[d,t])
    for(const a of new Set([1,2,4,6,8,12,20,30,f,d-1,2*r-1])){
      if(!a)continue
      const z=v(sigma(x,a),r)
      check(z===((a+1)%d===0 ? (d===1?0:t)+v(BigInt(a+1),r) : 0))
      counts.sums++
      if(z>0)counts.lifts++
    }
    if(d===ell && BigInt(r)**BigInt(t)>BigInt(x)){
      const residue=x%r, old=overs.get(residue)??[]
      for(const [y,k] of old) check(BigInt(r)**BigInt(k)<=BigInt(x) && y<x)
      old.push([x,t])
      overs.set(residue,old)
      counts.overshoots++
    }
  }
  for(const list of overs.values()){
    let lengths=0,integral=0
    for(const [x,t] of list){
      const u=t*log(r),h=log(x)
      lengths+=u-h; integral+=(u*u-h*h)/2
    }
    check(lengths**2 <= 2*integral+1e-8)
  }
  // Components use the full exponent. The samples can have substantial leakage.
  const small=[...table.keys()].slice(0,60)
  for(let i=0;i<32;i++){
    const rows=small.filter(x=>(x+7*i)%11<7).map((x,k)=>{
      const [d,t]=table.get(x)
      const a=(i%2 && k===0)?1:((x+i)%5===0?4:f)
      const h=log(x),b=(a%2===0 && d>1 && (a+1)%d===0)?Math.min(h,t*log(r)):0
      const R=a*h-f*b
      check(R+1e-9>=a*(h-b))
      return {x,h,a,b,R,S:sigma(x,a)}
    })
    let U=1n,P=1n,R=0,B=0
    for(const y of rows){
      U*=BigInt(y.x)**BigInt(y.a); P*=y.S;R+=y.R;B+=y.b
    }
    const J=logBig(P/gcd(P,U))-v(P,r)*log(r)
    check(close(R+f*B,logBig(U)))
    let excess=0, debt=0, loss=logBig(P)-v(P,r)*log(r), Q=0
    let flow=0, telescope=0
    const active=z=>z.a===f&&z.b>0
    for(const y of rows){
      let received=0
      for(const x of rows){
        const m=v(x.S,y.x)
        if(!m)continue
        counts.edges++
        received+=m;loss-=m*y.h;debt+=m*(y.h-y.b)
        if(active(x)&&active(y)){
          flow+=m*y.h*log(x.h/y.h)
          x.out=(x.out||0)+m*y.h;y.inc=(y.inc||0)+m*y.h
        }
      }
      check(received===v(P,y.x))
      excess+=Math.max(0,received-y.a)*y.h
      if(active(y))Q+=Math.max(0,y.a-received-1)*y.h
    }
    for(const x of rows)telescope+=((x.out||0)-(x.inc||0))*log(x.h)
    check(close(flow,telescope))
    const L=logBig(U)
    check(flow<=(Q+(f+1)*R+2*log(1+L))*log(L)+1e-7)
    check(close(loss+excess,J)&&debt<=R+J+1e-7)
    counts.sets++
  }
  // Iteration of (9) lower bound with the adverse error at every step.
  for (let i=1;i<=20;i++){
    let rho=(f-1)/(2*f), s=1e9, C=3+i
    for(let j=1;j<=80;j++){
      s=rho*s-C
      check(close(s,rho**j*1e9-C*(1-rho**j)/(1-rho)))
      counts.descents++
    }
  }
}

// Truncated jets modulo 211, which admits primitive roots of orders 3,5,7.
const p=211, mod=a=>(a%p+p)%p
function pow(a,n){
  n=modExponent(n)
  let y=1
  while(n-- > 0)y=mod(a*y)
  return y
}
function modExponent(n){return ((n%(p-1))+(p-1))%(p-1)}
function product(a,b){
  const v=Array(a.length+b.length-1).fill(0)
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)
    v[i+j]=mod(v[i+j]+a[i]*b[j])
  return v
}
function binomial(b,n,d){
  const v=[pow(b,n)]
  for(let j=1;j<=d;j++)v.push(mod(v[j-1]*(n+1-j)*pow(j*b,-1)))
  return v
}
for(const ell of [3,5,7])for(const m of [1,2,3])for(const M of [2,3,4])
for(const [c,e] of [[1,1],[2,1],[1,2]]){
  const g=ell-1
  const alpha=Array.from({length:p-1},(_,i)=>1+i).find(x=>ord(x,p)===ell)
  const beta=pow(alpha,2)
  let phi=Array(ell).fill(0)
  for(let i=0;i<=g;i++)phi=phi.map((a,j)=>mod(a+binomial(alpha,i,g)[j]))
  check(phi[0]===0&&phi[1]!==0)
  let rows=[],P=[1],d=(g+1+m)*M+g
  for(let i=0;i<=M;i++){
    for(let j=0;i+j<=M;j++)for(let k=0;k<g;k++)
      rows.push([product(P,binomial(alpha,k,k)),binomial(beta,j-m*i,d)])
    P=product(P,phi)
  }
  check(rows.length===g*(M+1)*(M+2)/2)
  const cols=[]
  for(let i=0;i<=d;i++)for(let j=0;j<=d;j++)cols.push([i,j,c*i+e*j])
  cols.sort((a,b)=>a[2]-b[2])
  const piv=new Map()
  let weight=0
  for(const [i,j,u] of cols){
    const a=rows.map(([x,y])=>mod((x[i]||0)*y[j]))
    for(let l=0;l<a.length;l++)if(a[l]){
      if(!piv.has(l)){
        let inv=pow(a[l],-1)
        piv.set(l,a.map(z=>mod(z*inv)))
        weight+=u
        break
      }
      const b=piv.get(l),k=a[l]
      for(let t=l;t<a.length;t++)a[t]=mod(a[t]-k*b[t])
    }
    if(piv.size===rows.length)break
  }
  const minWeight=cols.slice(0,rows.length).reduce((s,a)=>s+a[2],0)
  check(piv.size===rows.length&&weight>=minWeight)
  counts.jetMatrices++
  counts.pivotRows+=piv.size
  if(weight>minWeight)counts.latePivots++
}
// Do not count negative determinant gains at primes dividing the derivative.
counts.derivatives=0
counts.largeDerivative=0
for(const x0 of primes.slice(0,200)){
  const x=BigInt(x0)
  for(const ell of [3,5,7,11,13]){
    const F=sigma(x,ell-1)
    let deriv=0n
    for(let i=1;i<ell;i++)deriv+=BigInt(i)*x**BigInt(i-1)
    const D=gcd(F,deriv)
    check(BigInt(ell)**BigInt(ell-2)%D===0n)
    const a=v(F,ell), b=v(deriv,ell)
    check(v(F/D,ell)===Math.max(0,a-b))
    if(a>0&&b>a)counts.largeDerivative++
    counts.derivatives++
  }
}
check(counts.largeDerivative>0)
console.log(counts)
