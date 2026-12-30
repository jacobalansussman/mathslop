// Run with node verify.mjs. No dependencies.
// Test the orbit upper bound and realization by explicit orbit matching.
// The small controls have T = sigma(N). No assumption of perfection.
function check(ok) { if (!ok) throw new Error("orbit check failed") }
function gcd(a,b) { while (b) [a,b]=[b,a%b]; return a }
function factor(n) {
  const a = new Map();
  for(let p=2;p<=n;p++) while(n%p===0){
    a.set(p,(a.get(p)||0)+1); n/=p
  }
  return a
}
function control(n) {
  const sums = [...factor(n)].map(([p,a])=>(p**(a+1)-1)/(p-1))
  const T = sums.reduce((a,b)=>a*b,1)
  const M = sums.reduce((a,b)=>a/gcd(a,b)*b,1)
  let R=1
  for (const [q,A] of factor(T)) {
    const b = factor(M).get(q)
    R *= q**b+(A-b)*(q-1)*q**(b-1)
  }
  const units = Array.from({length:T},(_,i)=>i).filter(i=>gcd(i,T)===1)
  const kernel = units.filter(i=>(i-1)%M===0)
  // Identify the K-orbits of the cyclic target by their smallest elements.
  const repr = Array.from({length:T},(_,i)=>Math.min(...kernel.map(u=>i*u%T)))
  check(new Set(repr).size===R)
  check(repr.filter((_,i)=>kernel.every(u=>i*u%T===i)).length===M)
  function move(i,u) {
    let out=0, scale=1
    for (const s of sums) {
      out+=scale*((i%s)*u%s); i=Math.floor(i/s); scale*=s
    }
    return out
  }
  // Gamma is abelian. Two transitive orbits agree iff stabilizers agree.
  function census(points,action) {
    const seen=new Set(), counts=new Map()
    for (const i of points) if (!seen.has(i)) {
      const fixed=[]
      for (const u of units) {
        const j=action(i,u)
        seen.add(j); if(i===j) fixed.push(u)
      }
      const key=fixed.join(",")
      counts.set(key,(counts.get(key)||0)+1)
    }
    return counts
  }
  const left=census(repr.keys(),move)
  const right=census(new Set(repr),(i,u)=>repr[i*u%T])
  for (const [type,count] of right) check((left.get(type)||0)>=count)
  if (n===945) check(T===1920 && M===120 && R===360)
  return R
}
for (let n=3;n<1000;n+=2) control(n)
console.log("499 controls passed. The rank at N=945 is",control(945))
