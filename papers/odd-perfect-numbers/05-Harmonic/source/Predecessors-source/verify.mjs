// Run with node verify.mjs. Finite algebra and counting checks only.
function check(ok,label) { if(!ok) throw Error(label) }
function prime(n) {
  if(n<2) return false
  for(let i=2;i*i<=n;++i) if(n%i===0) return false
  return true
}
const primes=Array.from({length:499},(_,i)=>i+2).filter(prime)
function val(n,p) {
  check(n!==0n,'zero')
  let a=0
  for(;n%p===0n;n/=p) ++a
  return a
}
function geometric(x,j) {
  let f=1n,g=0n
  for(let i=0;i<j;i++) {
    g=x*g+f
    f=x*f+1n
  }
  return [f,g]
}
function gcd(x,y) { return y ? gcd(y,x%y) : x }
let incidences=0, comparisons=0, simultaneous=0
for(const y of primes.filter(t=>t>2 && t<160)) for(let a=1;a<=12;a++) {
  const [F,G]=geometric(BigInt(y),a)
  for(const p of primes) {
    const l=BigInt(p)
    if(F%l!==0n) continue
    ++incidences
    const v=val(F,l), j=val(G,l)
    // Outside the primes of a+1 each root of S_a is simple mod p.
    check((a+1)%p===0 || j===0,'fixed bad primes')
    for(let e=-4;e<=6;e++) {
      // e is the valuation of the derivative of the input y.
      const ordinary=-e, replacement=v-j-e-1
      check(Math.max(ordinary,replacement)>=v-1-e-Math.min(j,v),
            'last slot after the one charge')
      ++comparisons
    }
    for(let b=2;b<=10;b+=2) {
      const [B]=geometric(BigInt(y),b)
      if(B%l!==0n) continue
      const m=(a+1)*(b+1)/gcd(a+1,b+1)-1
      const [M]=geometric(BigInt(y),m)
      check(M%F===0n && M%B===0n,'common geometric sum')
      if(val(M,l)===1) check(v===1 && val(B,l)===1,'common simple factor')
      ++simultaneous
    }
  }
}

// A finite failure of a tree if one drops the limiting size assumptions.
check([3,7,11,13,107].every(prime),'example labels')
check(geometric(3n,4)[0]===121n,'double output at 11')
for(const t of [7n,13n]) {
  check(geometric(t,2)[0]%3n===0n,'first layer')
  check(geometric(107n,2)[0]%t===0n,'diamond')
}

// Enumerate level counts and minimal missing copies. Nonminimal deficits
// and exponents larger than 2 in the interior only weaken the estimate.
let levelTests=0, tight=0
for(let h=1;h<=6;h++) for(let rootWeight=1;rootWeight<=9;rootWeight++) {
  const scale=2**(h-1)
  function advance(j,need,cost,interior,totalMissing) {
    if(j===h) {
      const bound=cost+need/2
      check(scale*rootWeight<=bound,'discounted boundary')
      // B_0=rootWeight, B_j=2*n_j. This tests the strengthened count
      // retaining all interior levels in (10), in units of one prime log.
      check(totalMissing>=rootWeight+interior-need/2,'interior levels')
      check(rootWeight+2*interior+need+totalMissing>=
            2*rootWeight+3*interior+need/2,'interior cost')
      if(scale*rootWeight===bound) ++tight
      ++levelTests
      return
    }
    for(let n=0;n<=6;n++) {
      const b=Math.max(0,need-n)
      advance(j+1,2*n,cost+b*2**(h-1-j),interior+(j+1<h?n:0),totalMissing+b)
    }
  }
  advance(0,rootWeight,0,0,0)
}

// Verify the three-cost combination including finite errors. All amounts
// are in arbitrary common integer units. No asymptotic inference in code.
let accounting=0
for(let root=0;root<=18;root++) for(let M=0;M<=20;M++)
for(let cut=0;cut<=5;cut++) for(let discard=0;discard<=5;discard++)
for(let extra=0;extra<=4;extra++) {
  if(M>root+extra) continue
  const other=Math.max(0,root-cut), targets=Math.max(0,M-discard)
  const L=root+other+targets
  check(2*root+M<=L+cut+discard,'joint inequality')
  check(3*M<=L+cut+discard+2*extra,'one-third combination')
  ++accounting
}
console.log({incidences,comparisons,simultaneous,levelTests,tight,accounting})
