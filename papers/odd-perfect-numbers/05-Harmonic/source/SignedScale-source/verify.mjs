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
const primes=primeList(1100)
let measure=0n
for(const p of primes)measure+=up(up(logUp(p),p-1n)-logLo(p,p-1n),2n)
requireBound(measure<198n*S/100n,'measure')
console.log(Number(measure)/Number(S))
// Exponentials rounded down, with positive Taylor tails omitted.
function expLo(x){
  let t=S,v=t
  for(let j=1n;j<=120n;j++){t=t*x/(j*S);v+=t}
  return v
}
// Signed transition bound with outward rounding.
const A=300000n,c03=up(27n*100n*S,8n*32n*98n)
requireBound(4n*c03*16n*16n*A*1000n**3n < 2n*9n*expLo(30n*S)*15n**2n,'upper')
const coth=div(expLo(S)+S,expLo(S)-S)
requireBound(up(2n*coth*1100n,1099n)<435n*S/100n,'grid')
requireBound(up(div(coth,expLo(5n*S/2n))*1100n,1099n)<18n*S/100n,'cutoff')
let thresholds=[]
for(const [n,C,g,cap] of [[7n,49n,174n,347n],[10n,61n,174n,371n],[15n,66n,44n,371n]]){
  const D=up((C*S/10n+up(31n*logUp(13n),12n)+up(log2,2n))*100n,392n)
  const costs=(g+196n)*S/1000n
  const round=div(36n*S+2n*logUp(16000n*n)+2n*n*S,expLo(n*S)-S)
  requireBound(D+costs+round<cap*S/100n,'transition')
  thresholds.push(Number(D+costs+round)/Number(S))
}
console.log(thresholds)
const Z=3n*logLo(13n)/2n-6n*S/100n
requireBound(Z>371n*S/100n,'scale')
requireBound(expLo(2n*Z)>1900n*S,'far radius')
requireBound(logUp(43n,42n)<24n*S/1000n,'near loss')
requireBound(4n*(75n*7n+41n)*S<700n*Z,'far fraction')
requireBound(div(49n*S,2n*(expLo(7n*S)-S))<23n*S/1000n,'far loss')
requireBound(225n*S/100n+log2+S/100n<5n*logLo(13n)/4n,'small P')
requireBound(75n*7n*S/100n+41n*S/100n+log2+S/100n<21n*S/2n,'largest r')
// Independent finite-field tests of the signed discriminant and frequency formulas.
// All residues use exact integer products below 2^53.
function prime(x){
  for(let i=2;i*i<=x;i++) if(x%i===0)return false
  return x>=2
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
function factors(a){
  const f=[]
  for(let i=2;i<=a;i++)if(a%i===0){f.push(i);a/=i;if(a%i===0)return []}
  return f
}
function pow(a,n,p){
  let t=1
  while(n){if(n%2)t=t*a%p;n=Math.floor(n/2);a=a*a%p}
  return t
}
let sets=0,modes=0
for(let m=13;m<=231;m+=2){
  const fs=factors(m)
  for(const r of fs.filter(r=>r>=13&&r%4===1)){
    let p=2*m+1
    while(!prime(p))p+=2*m
    requireBound(p<1000000,'residue size')
    let g=2
    while(pow(g,m,p)!==1||fs.some(d=>pow(g,m/d,p)===1))g++
    const us=Array.from({length:m-1},(_,i)=>i+1).filter(i=>gcd(i,m)===1)
    for(const sign of [-1,1]){
      const roots=us.map(i=>{
        const chi=pow(i,(r-1)/2,r)===1?1:-1
        return (p+sign*chi*pow(g,i,p))%p
      })
      let cross=1,discA=1,discPhi=1
      for(const a of roots)for(const b of roots){
        cross=cross*((a+b)%p)%p
        if(a===b)continue
        discA=discA*((a+p-b)%p)%p
        discPhi=discPhi*((a*a%p+p-b*b%p)%p)%p
      }
      const t=roots.length
      requireBound(cross===pow(2,t,p)*pow(r,t/2,p)%p,'resultant')
      requireBound(discA*pow(r,t/2,p)%p===discPhi,'discriminant')
      for(let j=1;j<=2*m;j++){
        let a=0
        for(const w of roots)a=(a+pow(w,j,p))%p
        let val=1
        for(const d of fs)val=val*((j%2===1&&d===r)?(j%r===0?0:r):j%d===0?(d-1)**2:1)%p
        requireBound(a*a%p===val,'power sum')
        modes++
      }
      sets++
    }
  }
}
console.log({sets,modes})
