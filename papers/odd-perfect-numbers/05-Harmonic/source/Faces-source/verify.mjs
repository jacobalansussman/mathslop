// Run with node verify.mjs. These are finite checks of steps, not of (F).
function check(ok, label) { if (!ok) throw Error(label) }
function gcd(a,b) { return b ? gcd(b,a%b) : Math.abs(a) }
function valuation(n,p) {
  check(n!==0,'zero input')
  let v=0
  while (n%p===0) { n/=p; ++v }
  return v
}
let triples=0, repeated=0, places=0
for (let u=1; u<=45; u++) for (let v=-45; v<=45; v++) {
  if (!v || gcd(u,v)!==1) continue
  for (let w=-18; w<=18; w++) {
    const s=u+v+w
    if (!w || !s || gcd(u*v,w)!==1) continue
    ++triples
    let gain=1, radical=1, rest=Math.abs(s)
    for (let p=2; p<=rest; p++) if (rest%p===0) {
      const a=valuation(s,p)
      const du=a-valuation(u,p), dv=a-valuation(v,p)
      check(Math.max(du,dv)===a,'numerator choice')
      gain*=p**Math.max(du,dv)
      radical*=p
      rest/=p**a
      ++places
    }
    check(gain===Math.abs(s) && gain%radical===0,'total gain')
    if (gain>radical) ++repeated
  }
}
check(gcd(7**2,1+2**4+3**4)===49,'a finite example need not obey an asymptotic exclusion')

// Synthetic division by X-1 and direct expansion check the orders of
// (X^d-1)^m (X^d+2)^k at 1. Coefficients are in increasing degree.
function multiply(a,b) {
  const c=Array(a.length+b.length-1).fill(0n)
  a.forEach((x,i)=>b.forEach((y,j)=>{ c[i+j]+=x*y }))
  return c
}
function orderAtOne(a) {
  let v=0
  while (a.reduce((x,y)=>x+y,0n)===0n) {
    const b = a.slice(1)
    for (let j=b.length-2; j>=0; --j) b[j]+=b[j+1]
    a=b
    ++v
  }
  return v
}
let lifts=0
for (let d=1;d<=18;d++) for (let m=1;m<=8;m++) for (let k=0;k<=4;k++) {
  let a=[1n]
  for (let i=0;i<m+k;i++)
    a=multiply(a,[i<m?-1n:2n,...Array(d-1).fill(0n),1n])
  check(orderAtOne(a)===m,'unramified lift')
  check((a.length-1)<=d*(k?2:1)*Math.max(m,k),'length versus distinct roots')
  check(Array(m*d).fill(0n).concat(1n).findIndex(x=>x!==0n)===m*d,'zero is different')
  ++lifts
}

// Balanced three-vertex example. Column sums equal a, row products
// M*lambda equal a*lambda. Enumerate superharmonic integer vectors.
const M=[[0,4,0],[0,0,4],[2,0,0]], a=[2,4,4], lambda=[2,1,1]
function valid(x) {
  return M.every((row,i)=>row.reduce((s,b,j)=>s+b*x[j],0)<=a[i]*x[i])
}
check(valid(lambda) && a.every((ai,i)=>M.reduce((s,row)=>s+row[i],0)===ai),'balance')
let accepted=0
for(let i=0;i<16;i++) for(let j=0;j<16;j++) for(let k=0;k<16;k++) {
  if(!valid([i,j,k])) continue
  check(i===2*j && j===k,'stationary test')
  ++accepted
}
check(accepted===8,'all proportional vectors')
console.log({triples,places,repeated,lifts,accepted})
