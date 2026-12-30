// Run with Node.js (ES2022). Only built-in BigInt arithmetic is used.
const assert = (value,message) => { if (!value) throw Error(message) }
const primes = [], composite = new Uint8Array(1000001)
for (let p=2; p<=1000000; ++p) {
  if (composite[p]) continue
  primes.push(p)
  for (let q=p*p; q<=1000000; q+=p) composite[q]=1
}
assert(primes.length===78498 && primes.at(-1)===999983,'prime table')
const cutoff = 999983n ** 2n
function trial(n) {
  assert(n>0n,'positive integer required')
  const factors=[]
  for (const t of primes) {
    if (t*t>n) break
    const d=BigInt(t)
    while (n%d===0n) { factors.push(t); n/=d }
  }
  if (n>1n && n<cutoff) { factors.push(Number(n)); n=1n }
  return [factors,n]
}
function powmod(a,b,n) {
  let z=1n
  while (b) {
    if (b&1n) z=(z*a)%n
    a=(a*a)%n
    b>>=1n
  }
  return z
}
function certify(n,g) {
  const [factors,rest]=trial(n-1n)
  assert(rest===1n && powmod(g,n-1n,n)===1n,'incomplete order check')
  for (const t of new Set(factors)) {
    assert(powmod(g,(n-1n)/BigInt(t),n)!==1n,'order too small')
  }
}
const special = new Map([
  [149,2],[163,2],[251,14],[349,19],[353,3],[461,7],[523,6],
  [599,13],[647,10],[863,10],[941,2],[947,5],[342379,6]
])
const big = new Map()
for (const [p,g] of special) {
  const x=BigInt(p), n=(x**7n-1n)/(x-1n)
  certify(n,BigInt(g))
  assert(n%21n===1n,'forced Euler residue')
  if (p===863) {
    const half=(n+1n)/2n
    certify(half,15n)
    assert(half%21n===1n && half!==n,'second forced Euler residue')
  }
  big.set(p,n)
}
const hints = new Map([
  [376939231,[9478981]],[991,[85581973]],[631,[6032531]],
  [4733,[69655517,329422297]],[331,[2180921,604842197]],[52379047267,[6619231]],
  [3541,[42759529]],[17293,[591694601]],[173,[3144079]],
  [271,[9170197]],[347,[39577763]],[443,[34770289]],[541,[46574123]],
  [677,[33851273]],[751,[1930783]],[684757,[25253971]],
  [830833,[157920029]],[997,[176281309]],[157920029,[1172025763]]
])
const hintExponent = p => (p===52379047267 || p===157920029) ? 2 : 6
for (const [p,fs] of hints) {
  const x=BigInt(p)
  let n=(x**BigInt(hintExponent(p)+1)-1n)/(x-1n)
  for (const f of fs) {
    const [a,b]=trial(BigInt(f))
    assert(a.length===1 && a[0]===f && b===1n && n%BigInt(f)===0n,'bad factor for '+p)
    n/=BigInt(f)
  }
}
const rows=new Map()
function row(p,a) {
  const key=p+'-'+a
  if (rows.has(key)) return rows.get(key)
  const x=BigInt(p), D=x**BigInt(a), S=(D*x-1n)/(x-1n)
  // The Euler marker a=1 uses only the compulsory divisor (p+1)/2.
  const [list,rest]=trial(a===1 ? S/2n : S)
  let residual=rest
  if (a===hintExponent(p) && hints.has(p)) {
    for (const f of hints.get(p)) {
      if (list.includes(f)) continue
      assert(residual%BigInt(f)===0n,'factor not in residual')
      residual/=BigInt(f)
      list.push(f)
    }
  }
  rows.set(key,[D,S,list])
  return [D,S,list]
}
function verify(start,absent,minimum,t=0,u=0,cap3=t,cap7=u,largeEuler=false) {
  let calls=0,depth=0
  // need holds primes already forced, with lower bounds on incoming copies.
  // Values >1 are mandatory lower exponents, with capacities only at 3 and 7. The value 1 means any legal Euler exponent.
  function visit(need,assigned,euler,num,den) {
    ++calls
    depth=Math.max(depth,assigned.size)
    let current=0,best=Infinity,choices=[]
    let N=num,D=den
    for (const [p,k] of need) {
      if (absent.includes(p) || p<minimum) return
      if (assigned.has(p)) {
        if (p===3 && k>cap3 || p===7 && k>cap7) return
        continue
      }
      N*=BigInt(p+1)
      D*=BigInt(p)
      if (N>2n*D) return
      const allowed=[]
      for (const a of (p===3?[t]:p===7?[u]:[2,6,1])) {
        if (a===1 && ((largeEuler && p<=1000000) || euler || p%4!==1)) continue
        let viable=true
        for (const q of [3,7]) {
          const cap=q===3?cap3:cap7
          if ((need.get(q) || 0) < cap) continue
          let sum=1
          for (let i=0;i<a;++i) sum=(1+sum*(p%q))%q
          if (sum===0) viable=false
        }
        if (viable) allowed.push(a)
      }
      if (!allowed.length) return
      const score=p<=7 ? p : 1e14*allowed.length+1e13*(p%21!==1)+p
      if (score<best) {best=score; current=p; choices=allowed}
    }
    assert(current!==0,'unresolved assignment at '+start+' '+JSON.stringify([...assigned]))
    for (const a of choices) {
      if (minimum>7 && a===6 && big.has(current)) {
        const n=big.get(current)
        if (n%4n!==1n || euler || current===863) continue
        if (primes.some(t=>t>2 && t<minimum && (n+1n)%BigInt(t)===0n)) continue
      }
      const [d,s,list]=row(current,a)
      if (num*s>2n*den*d) continue
      const next=new Map(need)
      for (const t of list) next.set(t,(next.get(t)||0)+1)
      assigned.set(current,a)
      visit(next,assigned,euler || a===1,num*s,den*d)
      assigned.delete(current)
    }
  }
  visit(new Map(start.map(p=>[p,0])),new Map(),false,1n,1n)
  return [calls,depth]
}
for (const [start,absent] of [[[5],[3,7]]]) {
  console.log('present',start,'absent',absent,'calls and max depth',verify(start,absent,3))
}
let cases=0,total=0,longest=0
for (const p of primes) {
  if (p<11 || p>1000) continue
  const [n,d]=verify([p],[3,5,7],p)
  ++cases
  total+=n
  longest=Math.max(longest,d)
}
console.log('least-prime cases',cases,'calls',total,'max depth',longest)

for(const t of [2,6,8,20,48]) {
  const c=t<=6?t:Infinity
  console.log(t,0,verify([3],[7],3,t,0,c,0))
  for(const u of [2,6,8,20,26,62])
    console.log(t,u,verify([3,7],[],3,t,u,c,u<=20?u:Infinity))
  if(t===2||t===8||t===20)
    console.log(t,"20+",verify([3,7],[],3,t,20,c,Infinity))
}
console.log(0,6,verify([7],[3],3,0,6,0,6))
for(const [t,u] of [[2,48],[8,48],[20,48],[62,48],[26,48],[146,48],[6,146],[48,146]]) {
  const cap=[26,146,48].includes(t)?Infinity:t
  console.log('large Euler',t,u,verify([3,7],[],3,t,u,cap,Infinity,true))
}
const Q=6106505825833677713n
certify(Q,3n)
assert((7n**49n-1n)/6n%Q===0n,"Q must divide the order 49 sum")
assert(Q**100n>2n**100n*7n**2187n,"weight comparison")
console.log("All cases closed.")
