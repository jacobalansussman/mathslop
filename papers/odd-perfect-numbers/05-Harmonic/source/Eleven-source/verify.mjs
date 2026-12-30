// No imports. Run with node verify.mjs. All rows are local, not perfect.
function check(value) {
  if (!value) throw Error("finite check failed")
}
function gcd(a,b) {
  while (b) [a,b] = [b,a%b]
  return a
}
function factor(n) {
  const out = []
  for (let p=2n; p*p<=n; p+=p===2n?1n:2n) {
    if (n%p) continue
    let e=0n
    do { n/=p; e++ } while (!(n%p))
    out.push([p,e])
  }
  if (n>1n) out.push([n,1n])
  return out
}
function rad(n) {
  let r=1n
  for (const [p] of factor(n)) r*=p
  return r
}
function triple(a,b,c) {
  // Input signed and nonzero. Return canonical positive primitive triple.
  check(a && b && c && a+b+c===0n)
  const abs = x=>x<0n?-x:x
  const g = gcd(abs(a),abs(b))
  const [A,B,C] = [a,b,c].map(x=>abs(x)/g).sort((x,y)=>x>y?1:x<y?-1:0)
  check(A+B===C && gcd(A,B)===1n)
  const R = rad(A)*rad(B)*rad(C)
  check(R<=C**3n)
  return {A,B,C,R,g}
}
const primes=[]
for (let x=3n; x<110n; x+=2n) if (rad(x)===x && factor(x).length===1) primes.push(x)
const rows = new Map()
let singles=0,pairs=0,cancel=0,cuts=0,positiveK=0
for (const x of primes) for (const b of (x<20n?[2n,4n,6n,8n]:[2n,4n])) {
  const xn = x**(b+1n)
  const S = (xn-1n)/(x-1n)
  for (const [p,e] of factor(S)) {
    const w = S/(p**e), A=(x-1n)*w
    const t=triple(1n,A*p**e,-xn)
    check(t.g===1n && t.R<=x*A*p)
    singles++
    if (e===1n) {
      if (!rows.has(p)) rows.set(p,[])
      rows.get(p).push({x,A,xn,b})
    }
    // Swap roles to test (2) with x as supplier, p as largest prime.
    if (p<=x || p%4n!==1n || e!==1n) continue
    let pk=1n
    while ((p+1n)%(pk*x)===0n) pk*=x
    if (pk>x**b) continue
    const c = (x-1n)*w-1n
    check(c>0n && c%pk===0n)
    const t2=triple(xn/pk,c/pk,-(x-1n)*w*(p+1n)/pk)
    check(t2.g===1n && t2.R<=x*(c/pk)*(x-1n)*rad(w*(p+1n)/pk))
    cuts++
    if (pk>1n) positiveK++
  }
}
for (const [p,list] of rows) {
  for (const {x,A,xn,b} of list) for (const {x:y,A:B,xn:yn,b:c} of list) {
    if (x>=y) continue
    const diff = A>B ? A-B : B-A
    const {C,R,g} = triple(B*xn,-A*yn,A-B)
    check(C*g>=A*B*p && diff%g===0n && g*R<=x*y*A*B*diff)
    check(C*C<=(x**b*y**c)**3n)
    if (g>1n) cancel++
    pairs++
  }
}
check(cuts>0 && positiveK>0 && singles>0 && pairs>0 && cancel>0)
check(1+4+4*3/2===11)
check(2*6*2*(3/2)**5<200 && 200<2**10)
check(16<2**9 && (2**10+9)<2**20)
for (const a of [2,4]) {
  // 8E - (a+1)E - aE/4 controls log(3)+log(2)/4.
  check(8-(a+1)-a/4>=2)
  check(32*10-4*Math.log(12)-Math.log(2)>7*a*10)
}
check(32*9/2===144 && (4*2048+144)*1664===521*13*2048)
console.log(JSON.stringify({cuts,positiveK,singles,pairs,cancel}))
