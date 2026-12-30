// Run with node verify.mjs. All calculations here are finite and exact.
// This does not check a height conjecture or an asymptotic estimate.
function check(ok,why) { if(!ok) throw Error(why) }
function prime(n) {
  if(n<2) return false
  for(let j=2;j*j<=n;j++) if(n%j===0) return false
  return true
}
function gcd(a,b) { return b?gcd(b,a%b):a }
function pow(a,k,p) {
  let z=1
  while(k) { if(k%2) z=z*a%p; a=a*a%p; k=Math.floor(k/2) }
  return z
}
function roots(g,q) {
  const a=[]
  for(let i=1;i<q;i++) if(pow(i,g,q)===1) a.push(i)
  check(a.length===g,'cyclic group')
  return a
}
let cosets=0, groups=0, cubePairs=0, primePairs=0, parity=0, second=0
for(let q=5;q<=3000;q+=2) if(prime(q)) {
  for(let l of [3,5,7,11,13,17,19,23]) if((q-1)%l===0) {
    const sub=roots(l,q)
    for(let g=l;(q-1)%g===0;g*=l) {
      const all=roots(g,q), remaining=new Set(all)
      for(let r of all) if(remaining.has(r)) {
        const block=sub.map(t=>r*t%q)
        for(let u of block) check(remaining.delete(u),'coset partition')
        const s=block.reduce((a,b)=>a+b,0)
        check(s%q===0 && s>0 && s<q*l && s%l!==0,'coset sum')
        check(block.some(t=>t%l!==1),'missing representative')
        ++cosets
      }
      check(remaining.size===0,'exhaustion')
      check(all.filter(t=>t>1 && t%l===1).length<=g-g/l-1,'capacity')
      ++groups
    }
  }
  if((q-1)%3!==0) continue
  const [one,y,x]=roots(3,q)
  check(one===1 && 1+x+y===q && 2*x>q && y*y+y+1>=q,'cube pair')
  ++cubePairs
  if(!(prime(x)&&prime(y)&&x%2&&y%2)) continue
  ++primePairs
  const residues=new Set()
  for(let z=3;z<=q;z+=2) if(z!==x && prime(z)) {
    check(!residues.has(z%x),'odd representative')
    residues.add(z%x); ++parity
  }
  for(let n=3;n<=q-1;n+=6) if((q-1)%n===0 && (x-1)%n===0) {
    check((y+1)%n===0 && gcd(y-1,n)===1,'second column')
    ++second
  }
}
check(second>0 && primePairs>0,'nonvacuous second-column sample')

// Check degree estimates for S_a(P) in F_101[T]. All tested degrees
// are below 101. Arrays list coefficients in increasing degree.
const mod=x=>(x%101+101)%101
function trim(a) { while(a.length && !a.at(-1)) a.pop(); return a }
function mul(a,b) {
  const c=Array(a.length+b.length-1).fill(0)
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++)
    c[i+j]=mod(c[i+j]+a[i]*b[j])
  return trim(c)
}
function diff(a) { return trim(a.slice(1).map((v,i)=>mod((i+1)*v))) }
function polyGcd(a,b) {
  while(b.length) {
    const r=a.slice(), inv=pow(b.at(-1),99,101)
    while(r.length>=b.length) {
      const k=r.length-b.length, c=mod(inv*r.at(-1))
      for(let j=0;j<b.length;j++) r[j+k]=mod(r[j+k]-c*b[j])
      trim(r)
    }
    a=b; b=r
  }
  return a
}
let polynomials=0, sharp=0
for(let b=1;b<=9;b++) for(let a=1;a<=10;a++) for(let j=0;j<12;j++) {
  let P=[1]
  for(let h=0;h<b;h++) P=mul(P,[100,1])
  P[0]=mod(P[0]+j-1)
  if(j>0) P[1]=mod(P[1]+2*j)
  let G=[1]
  for(let h=0;h<a;h++) { G=mul(P,G); G[0]=mod(1+G[0]) }
  if(!G[0]) continue
  const D=polyGcd(G,diff(G)), E=polyGcd(D,diff(D))
  const loss=D.length-1, repeatedRoots=D.length-E.length
  check(G.length===a*b+1 && loss<=b-1,'loss bound')
  check(a*b-loss-repeatedRoots>=(a-2)*b+2,'simple roots')
  if(b>1 && loss===b-1) ++sharp
  ++polynomials
}
check(sharp>0,'examples attaining the polynomial degree bound')
console.log({groups,cosets,cubePairs,primePairs,parity,second,polynomials,sharp})
