// Run with node verify.mjs. Exact calculations on finite samples.
function check(ok,label) { if(!ok) throw Error(label) }
function prime(n) {
  if(n<2) return false
  for(let j=2;j*j<=n;j++) if(n%j===0) return false
  return true
}
const abs=x=>x<0n?-x:x
function gcd(a,b) { return b?gcd(b,a%b):abs(a) }
function mul(a,b) {
  const c=Array(a.length+b.length-1).fill(0n)
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++) c[i+j]+=a[i]*b[j]
  return c
}
function value(f,t) { return f.reduceRight((x,a)=>x*t+a,0n) }
// v^deg(f) f((sX+b)/v) in ascending coefficient order.
function affine(f,s,b,v) {
  let g=[f.at(-1)], scale=1n
  for(let j=f.length-2;j>=0;--j) {
    g=mul(g,[b,s]); scale*=v; g[0]+=f[j]*scale
  }
  return g
}
function determinant(M) {
  let sign=1n, den=1n
  for(let j=0;j+1<M.length;j++) {
    const i=M.findIndex((row,i)=>i>=j && row[j]!==0n)
    if(i<0) return 0n
    if(i!==j) { [M[i],M[j]]=[M[j],M[i]]; sign=-sign }
    const pivot=M[j][j]
    for(let r=j+1;r<M.length;r++) for(let c=j+1;c<M.length;c++) {
      const a=M[r][c]*pivot-M[r][j]*M[j][c]
      check(a%den===0n,'exact elimination'); M[r][c]=a/den
    }
    den=pivot
  }
  return sign*M.at(-1).at(-1)
}
function res(f,g) {
  const n=f.length+g.length-2, M=[]
  for(let p of [f,g]) for(let j=0;j<=n-p.length;j++) {
    const row=Array(n).fill(0n)
    p.forEach((a,i)=>row[i+j]=a); M.push(row)
  }
  return determinant(M)
}
let circles=0, identities=0, common=0, nonunit=0
for(let a=2;a<=8;a+=2) for(let b=2;b<=8;b+=2) {
  const f=Array(a+1).fill(1n),g=Array(b+1).fill(1n)
  for(let d=1n;d<=3n;d++) for(let e=1n;e<=4n;e++) for(let k=-3n;k<=3n;k++) {
    const h=affine(g,e,k,d), R=res(f,h)
    const identity=e===d && k===0n
    check((R===0n)===(identity && gcd(BigInt(a+1),BigInt(b+1))>1n),
          'common root under positive affine substitution')
    if(identity) ++identities
    ++circles
    for(let j=2n;j<=12n;j++) {
      const m=gcd(value(f,j),value(h,j))
      check(R%m===0n,'common factor divides resultant')
      ++common
      if(m>1n) ++nonunit
    }
  }
}

const primes=Array.from({length:499},(_,i)=>i+2).filter(prime)
let hits=0, orders=0, joint=0
function rad(x) {
  let r=1n
  for(let d=2n;d*d<=x;++d) if(x%d===0n) {
    r*=d; while(x%d===0n) x/=d
  }
  return x>1n?r*x:r
}
for(let p of primes.filter(p=>p<48)) for(let n=2;n<=120;n++) {
  const P=BigInt(p), S=(P**BigInt(n)-1n)/(P-1n), groups=new Map()
  for(let q of primes) if(S%BigInt(q)===0n) {
    check(q!==p,'own label')
    let r=p%q,d=1
    while(r!==1) { r=r*p%q; ++d; check(d<=n,'finite order') }
    check(n%d===0 && (q-1)%d===0,'two order divisibilities')
    groups.set(d,(groups.get(d)??1n)*BigInt(q)); ++hits
  }
  for(const [d,m] of groups) {
    check((P**BigInt(d)-1n)%m===0n,'distinct factors of one order')
    ++orders
  }
}
for(let d=1n;d<=100n;d++) {
  let input=1n,bound=d,count=0
  for(const q of primes.map(BigInt)) if((q-1n)%d===0n) {
    input*=rad(q-1n)/gcd(rad(q-1n),input)
    bound*=(q-1n)/d; ++count
    check(bound%input===0n,'joint support divides shared integer times cofactors')
    ++joint
  }
}
let derivativeTests=0
function ord3(m) {
  check(m!==0n,'nonzero')
  let v=0
  while(m%3n===0n) { ++v; m/=3n }
  return v
}
for(let k=2;k<=25;k++) {
  const x=(3n**BigInt(k)-1n)/2n
  const v=ord3(x*x+x+1n), u=ord3(x*(2n*x+1n))
  check(v===1 && u===k,'large derivative loss')
  check(Math.max(0,v-u)===v-Math.min(v,u),'baseline truncation')
  ++derivativeTests
}
console.log({circles,identities,common,nonunit,hits,orders,joint,derivativeTests})
