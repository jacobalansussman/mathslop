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
let full=S,two=S,free=S,mean=0n,bounded=S,small=up(log2,4n)
let left=2n*S,extra=0n,phi=1n,number=0
for(const p of primes){
  const l=logUp(p),q=rootFloor(p*S*S)
  const c=up(p*S,p-1n),c2=sq(c),c3=mul(c,c2),c4=sq(c2)
  if(p<=97n){
    const a=S+up(6n*c2+4n*c3+c4,p)
    full=up(mul(full,a)*(p-1n)**11n,p**11n)
  }
  if(p<=149n){
    requireBound(100n*left>179n*l,'small prime left limit')
    left=left*p/(p-1n)
    extra+=up(l,p*(p-1n))
  }
  if(p<=500n)small+=up(up(l,p-1n)-logLo(p,p-1n),2n)
  if(number++<21)phi*=p-1n
  const G=S+up(2n*c2+div(4n*c2+2n*c3,q)+up(2n*c3+c4,p),p)
  const F=S+up(2n*c2+div(4n*c3,q)+up(c4,p),p)
  two=up(mul(two,G)*(p-1n)**2n,p*p)
  free=up(mul(free,F)*(p-1n)**2n,p*p)
  // lower bound for F_p in the denominator of the mean
  const lo=p*S/(p-1n),lo2=lo*lo/S,lo3=lo*lo2/S,lo4=lo*lo3/S
  const Fl=S+(2n*lo2+4n*lo3*S/(q+1n)+lo4/p)/p
  mean+=up(div(mul(div(2n*c3,q)+up(c4,p),l),Fl),p)
  bounded=mul(bounded,S+up(c2-S,p))
}
function below(x,a,b,name){
  requireBound(x*BigInt(b)<BigInt(a)*S,name)
}
requireBound(phi>10n**27n,'totient')
below(full,16,1000,'full')
below(two,226,10,'two')
below(free,104,10,'free')
below(mean,216,100,'mean')
below(bounded,1774,1000,'bounded')
below(extra,403,1000,'extra')
below(small,182,100,'small')
const report={}
for(const [name,z] of Object.entries({full,two,free,mean,bounded,extra,small}))
  report[name]=Number(z)/Number(S)
console.log(report)
// Exponentials rounded down, with positive Taylor tails omitted.
function expLo(x){
  let t=S,v=t
  for(let j=1n;j<=120n;j++){t=t*x/(j*S);v+=t}
  return v
}
const N=1000000n
let H=0n
for(let i=1n;i<=N;i++)H+=S/i
const gammaLo=H-logUp(N)-S/N,gammaHi=H+N-logLo(N)
const cMin=56145n*S/100000n,cMax=56147n*S/100000n
requireBound(logLo(S,cMin)>gammaHi && logUp(S,cMax)<gammaLo,'Euler')
requireBound(100n*logLo(7n)>193n*S,'log 7')
requireBound(100n*logLo(179n,100n)>100n*gammaHi,'small product')
requireBound(1000n*logLo(182n*72n,100n*73n)>1000n*gammaHi,'Mertens')
requireBound(logLo(500n)>6n*S,'B')
requireBound(100n*logLo(2n*499n**2n,500n**2n)>68n*S,'lower endpoint')
const tail=rootFloor(100000n*S*S)
requireBound(14n*S*S<tail*logLo(25n*10n,226n),'two tail')
requireBound(14n*S*S<tail*logLo(11n*10n,104n),'free tail')
requireBound(3n*S<100000n*logLo(1800n,1774n),'pair tail')
below(mean+div(up(21n*(2n*logUp(100000n)+4n*S),10n),tail),235,100,'mean tail')
below(extra+up(150n*(logUp(149n)+S),149n**2n),445,1000,'extra tail')
requireBound(11n*18n**4n*((2000n+15n*235n)*16n+1500n*49n)<18700n*1000n*10n**4n,'integral')
for(const [z,h,cap] of [[9n,4n,112000n],[15n,1n,109000n]]){
  requireBound(135n*16n*(91n*z)**9n*100n*S <
    cap*10n*1000n*100n**9n*h*expLo(z*S),'full grid')
}
requireBound(9*(150+18700)+112000<300000,'moment')
const vals=[]
for(const [n,bound] of [[600n,308],[1000n,408],[1500n,5425],
                        [1682n,5924],[7000n,5600]]){
  let b=n*S/100n, t=n<=1682n?b-25n*S/10n:2n*b-1932n*S/100n
  // J=1-z+ c*(z^2/2 - (z^2 log z/2 -3 z^2/4+z-1/4))
  let area=up(t*t,2n*b)
  if(t>b)area+=up(3n*t*t,4n*b)-t+b/4n-t*t*logLo(t,b)/(2n*b*S)
  const total=b-t+mul(cMax,area)
  below(total,bound,n<=1000n?100:1000,'Dickman endpoint')
  vals.push(Number(total)/Number(S))
}
const zmin=2n*S-1932n*S/7000n
below(mul(cMax,S-logLo(zmin,S)),26,100,'density')
const pr=S-cMin*(3n*S-2n*log2)/S
below(50n*pr+up(26n*1932n**2n*S,100n**3n*140n),540,100,'long integral')
console.log(vals)
// Last numerical comparisons
for(const [B,a,b] of [[6n,4080n,4900n],[10n,5425n,6100n],[15n,5924n,6600n]]){
  const t=a*S/1000n+up(109n*cMax,100n*(B===6n?6n:10n))+445n*S/1000n
    +up(S,2n*(B===6n?6n:10n))+511n*S/5000n
  below(t,b,1000,'variance')
  const round=div(35n*S+2n*logUp(8000n*B)+2n*B*S,expLo(B*S)-S)
  const C=B===6n?1540n:(B===10n?1840n:1901n)
  const low=B===15n?22n:87n
  requireBound(100n*b<392n*(C-low-194n-1n),'dual')
  below(round+C*S/1000n,191,100,'interpolation')
}
const A=300000n
// c0^3 = 27/(8*32*.98)
const c03=up(27n*100n*S,8n*32n*98n)
requireBound(27n*4n*A*c03*1000n**3n <194n**3n*expLo(20n*S),'lower end')
// upper tail uses pi>3, sup_u a*u^(2/3)-b*u=4*a^3/(27*b^2)
requireBound(4n*c03*16n*A*1000n**3n < 9n*expLo(30n*S)*15n**2n,'upper end')
const coth=div(expLo(S)+S,expLo(S)-S)
below(up(coth*4n*500n,100n*499n),87,1000,'grid')
below(up(coth*500n,499n*100n),22,1000,'grid2')
below(up(div(coth,expLo(5n*S/2n))*500n,2n*499n),90,1000,'grid3')
requireBound(number===9591,'count')
console.log("All comparisons passed")
