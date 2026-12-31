// Run with node verify.mjs. All bounds below use nonnegative integer
// fixed point arithmetic. Rounded decimal output is for display only.
const S=10n**18n
function requireBound(cond,msg){if(!cond)throw Error(msg)}
function up(n,d){requireBound(n>=0n&&d>0n,'domain');return (n+d-1n)/d}
function mul(a,b){return up(a*b,S)}
function sq(a){return mul(a,a)}
function div(a,b){return up(S*a,b)}
function rootFloor(n){
  let y=n,x=(y+1n)/2n
  while(x<y){y=x;x=(x+n/x)/2n}
  requireBound(y*y<=n && (y+1n)**2n>n,'sqrt')
  return y
}
function logBand(a,b=1n){
  // 1 <= a/b <= 2. The omitted positive tail is < 1/S.
  requireBound(a>=b && a<=2n*b,'log')
  const x=up((a-b)*S,a+b),r=sq(x)
  let p=x,s=0n
  for(let i=1n;i<=41n;i+=2n){s+=up(2n*p,i);p=mul(p,r)}
  return s+1n
}
const log2=logBand(2n)
function logUp(a,b=1n){
  let k=0n
  while(a>2n*b){b*=2n;k++}
  return k*log2+logBand(a,b)
}
// For a/b<=10^9 the log upper error is below 10^-12.
// Each atanh power has error below 5/S by geometric contraction,
// the 21-term sum costs below 250/S per use and k<=30.
function logLo(a,b=1n){
  requireBound(a<=10n**9n*b,'log size')
  return logUp(a,b)-1000000n
}
function primeList(limit){
  const sieve=Array(limit+1).fill(true),pr=[]
  for(let i=2;i<=limit;i++)if(sieve[i]){
    for(let j=i*i;j<=limit;j+=i)sieve[j]=false
    if(i>2)pr.push(BigInt(i))
  }
  return pr
}
const primes=primeList(100000)

function max(a,b){return a>b?a:b}
function lg(n,d=1n){return n>=d?logUp(n,d):-logLo(d,n)}
function ll(n,d=1n){return n>=d?logLo(n,d):-logUp(d,n)}
function expLo(x){
  requireBound(x>=0n && x<=100n*S,'exp')
  let t=S,v=t
  for(let j=1n;j<=200n;j++){t=t*x/(j*S);v+=t}
  return v
}
function root(x,n){
  let a=0n,b=S
  while(b**n<x*S**(n-1n))b*=2n
  while(a+1n<b){const c=(a+b)/2n;if(c**n<x*S**(n-1n))a=c;else b=c}
  return b
}
function check(x,n,d,s){ requireBound(x*BigInt(d)<S*BigInt(n),s+' '+Number(x)/1e18) }
function report(v){console.log(v.map(x=>Number(x)/1e18))}
let D=S,C=S,F=S,w=0n,peak=0n,acc=0n,tau=0n,isum=0n
const N=100000n
for(const p of primes){
  const l=logUp(p), q=rootFloor(p*S*S),c=up(p*S,p-1n),a=sq(c),b=mul(a,c),e=sq(a)
  const dd=S+up(2n*a+div(4n*a+2n*b,q)+up(2n*b+e,p),p)
  const ff=S+up(2n*a+div(4n*b,q)+up(e,p)+4n*(a-S),p)
  const h=rootFloor(q*S)
  // sixth and fourth roots, downward
  const sixth=root(p*S,6n)-1n
  const cc=S+up(div(6n*a,sixth)+div(3n*b,h)+div(b,h*q/S)+up(e,p),p)
  D=up(mul(D,dd)*(p-1n)**2n,p*p)
  F=up(mul(F,ff)*(p-1n)**2n,p*p)
  C=mul(C,max(S,up(cc*(p-1n)**2n,p*p)))
  peak=max(peak,l-acc)
  acc+=logLo(p)/(p-1n)
  w+=up(l,p-1n)
  if(p>=149n)requireBound(logLo(p)-w>114n*S/100n,'prefix')
  if(p<=13n)tau+=up(up(l,p-1n)-logLo(p,p-1n),2n)
  if(p<=11n)isum+=up(l,p-1n)-logLo(p,p-1n)
}
report([D,F,C,peak,logLo(N)-w,tau,isum])
for(const v of [D,F])requireBound(logLo(24n*S,v)>14n*S/316n,'Euler tail')
check(C,134694,1000,'product')
check(peak,127,100,'left')
check(tau,386,1000,'volume')
check(isum,64,100,'small primes')
requireBound(logLo(N)-w>1266n*S/1000n,'mean')
let post=0n,pack=S,add=0n,ratio=0n
for(const p of primes.slice().reverse()){
  post+=up(logUp(p),p-1n)
  add=max(add,logUp(p)+post-logLo(N))
  if(p>=13n){
    pack=up(pack*(p-1n),p-2n)
    ratio=max(ratio,div(mul(pack,logUp(p)),logLo(N)))
  }
}
report([add,ratio])
check(add,22,10000,'ordinary pack')
check(ratio,100020,100000,'log pack')
let odds=0n
for(let n=1n;n<10001n;n+=2n)odds+=up(S*S,n*rootFloor(n*S*S))
check(odds+up(S*S,rootFloor(9999n*S*S)),169,100,'odd sum')
let margin=S, count=0
for(const P of primes.filter(p=>p>=17n && p<=148n))
for(const r of primes.filter(p=>p>=13n && p<=P && p%4n===1n && p!==17n)){
  const k=(P-1n)/(P===r?2n:1n)
  let E=lg(4n*r,k)-101n*S/100n,V=54n*S/10n,L=0n
  for(const p of primes){
    if(p>P)break
    const l=logUp(p)
    L+=l
    if(p===r)continue
    E+=up(l,p-1n)
    V+=up(sq(l)*(p-2n),(p-1n)**2n)
  }
  const j=up(E+root(sq(E)+V,2n),2n)
  const G=2n*S+up(92n*S,10n*k)+up(11n*(lg(40n,k)+L),10n)
  const diff=logLo(r)/2n-S/4n-up(j,4n)-up(logUp(G,S),k)
  if(diff<margin)margin=diff
  count++
}
console.log({count});report([margin])
requireBound(margin>197n*S/1000n,'small P')


function energy(B,shift=16n*S){
  const T=B+9n*S/100n
  const z=2n*B-shift+logLo(B,S)+49n*S/100n
  requireBound(z>0n&&z<2n*T,'threshold')
  let area=up(z*z,2n*T)
  if(z>T)area+=up(3n*z*z,4n*T)-z+up(T,4n)-z*z*logLo(z,T)/(2n*T*S)
  return T-z+up(56147n*area,100000n)+div(152n*S/100n,T)
}
let worst=[0n,0n],where=[0n,0n]
const step=S/20n
const smooth=[]
for(let i=0n;i<600n;i++)smooth.push(div(6700n*S,expLo(16n*S+i*step)))
for(let b=12n*S;b<40n*S;b+=step){
  const u=b+step
  const width=u+lg(91n*u,12n*S)-16n*S
  const energyPart=up(max(energy(b),energy(u)),4n)
  const L=91n*b/100n
  for(let a=0;a<=1;a++){
    const term=up(73n*(a?1n:13n)*L**8n,1000n*S**6n*expLo(a?3n*b/2n:2n*b))
    const subtract=a?(b/2n-logUp(13n))*3n/16n:0n
    let sum=0n
    for(let i=0;i<600 && BigInt(i)*step<width;i++){
      const end=width-BigInt(i)*step, dx=end>step?step:end
      sum+=mul(dx,root(smooth[i]+term,3n))
    }
    requireBound(width<600n*step,'quadrature length')
    const value=energyPart+up(3n*sum,4n)-subtract+127n*S/1000n
    if(value>worst[a]){worst[a]=value;where[a]=b}
  }
}
report(worst);report(where)
check(worst[0],124112,100000,'medium at r=13')
check(worst[1],91578,100000,'medium at upper endpoint')


// Coarser bounds for moderate B, final tail, and the kernel constants.
const c=56145n*S/100000n
for(const b of [5n*S,12n*S]){
  const T=b+13n*S/100n,A=b-186n*S/100n
  const V=T-A+up(56147n*A*A,200000n*T)+div(152n*S/100n,T)
  const overhead=div(b+343n*S/100n,expLo(b)-S)
  check(up(V,4n)+86n*S/1000n+div(26n*S,expLo(b)-S)+overhead,122,100,'13')
  check(up(V,4n)+172n*S/1000n+overhead,134,100,'above 13')
}
function L(z){
  requireBound(z>S,'survival')
  return S-c*(2n*z-mul(z,logUp(z,S))-S)/S
}
const T=402n*S/10n
let total=0n
// Convex integrand in u. Trapezoids give upper bounds.
for(let i=0n;i<=420n;i++){
  const z=(6107n+10n*i)*S*S/(100n*T)
  total+=(i===0n||i===420n?1n:2n)*L(z)
}
const far=up(total,20n)+div(281n*42n*74n*S/10000n,T*T/S)
const limit=42n*L(400n*S/201n)
report([far,limit])
check(far,423977,100000,'tail 40');check(limit,401996,100000,'tail limit')
const z=40n*S
const R=up(73n*(91n*z/100n)**8n,1000n*S**6n*expLo(3n*z/2n))
check(37n*root(R,3n),1,1000,'lower residual')
const low=up(9n*root(div(6700n*S,expLo(175n*S/10n)),3n)*101n,400n)
check(low,128,1000,'low')
requireBound(4n*11n*400n**2n*6701n*2500n*S<expLo(245n*S/10n)*100n*314n**2n/1000n,'upper')
check(div(425n*S/100n,392n*S/100n)+153n*S/1000n,125,100,'end')
