// Exact checks for the Euler component and its integer weights. Run with node verify.mjs
// All real-valued bounds use rational arithmetic. No external packages.
"use strict";
function insist(ok) { if (!ok) throw Error("failed check"); }
function up(a,b) { return (a+b-1n)/b; }
const N=100000000;
const mark=new Uint8Array(N/2); // odd n indexed at n>>1
for (let i=3; i*i<N; i+=2) if (!mark[i>>1])
  for (let j=i*i; j<N; j+=2*i) mark[j>>1]=1;


const ps=[];
for(let i=3;i<=10000;i+=2) if(!(mark[i>>1]&1))ps.push(i);
function power(x,k,p) {
 let a=1;
 for(;k;k>>=1,x=x*x%p) if(k&1) a=a*x%p;
 return a;
}
const minimum=1000;
function possible(p) {
 if(p<=minimum)return false;
 const f=mark[p>>1];
 return p%3===2&&!(f&2)||p%7!==1&&!(f&4);
}
function euler(p){
 if(p<=2*minimum||p%12!==1)return false;
 let a=(p+1)/2;
 if(mark[a>>1]&1){
   for(let q of ps){
     if(q*q>a)break;
     if(a%q===0){
       if(!possible(q))return false;
       do a/=q;while(a%q===0);
     }
   }
 }
 return a===1||possible(a);
}
function pass(){
 let killed=0;
 for(let p=11;p<=90000000;p+=2) {
  let f=mark[p>>1];
  if(f&9||p%3!==1&&p%7!==1)continue;
  if(p>minimum&&(possible(p)||euler(p)))continue;
  mark[p>>1]|=8;killed++;
  for(const m of [3,7]) if(p%m===1) {
      let g=1;
      for(let a=2;g===1;a++) g=power(a,(p-1)/m,p);
      let h=g;
      for(let j=1;j<m;j++,h=h*g%p) {
        for(let n=(h&1)?h:h+p;n<N;n+=2*p) mark[n>>1]|=(m===3?2:4);
      }
  }
 }
 return killed;
}

function totals(bound) {
 let A=0,B=0,U=0,who=0;
 for(let p=1001;p<N;p+=2) {
   let f=mark[p>>1];
   if(f&1||!possible(p))continue;
   let w=Math.floor(1e13/p)+1;
   if(p%7===1) A+=w;
   else if(p%3===1)B+=w;
   else { U+=w; if(p<bound)who++; }
 }
 return [A,B,U,who];
}
for(let j=0;j<5;j++) if(!pass())break;

function qpow(u,e,q){
 let a=1n;while(e){if(e&1n)a=a*u%q;u=u*u%q;e>>=1n}return a
}
function reject(x){
 let p=BigInt(x),q=(p**7n-1n)/(p-1n);
 if(qpow(2n,q-1n,q)!==1n)return false;
 if(q%4n===1n&&!ps.some(a=>(a<=1000||mark[a>>1]&8)&&(q+1n)%BigInt(a)===0n))return false;
 let F=new Set([p]);
 for(let z of [x+1,x*x+x+1,x*x-x+1]){
  for(let m=2;m*m<=z;m+=m===2?1:2)if(z%m===0){F.add(BigInt(m));do z/=m;while(z%m===0)}
  if(z>1)F.add(BigInt(z))
 }
 for(let b of F){
  let y=2n;while(y<=32n&&qpow(y,(q-1n)/b,q)===1n)y++;
  if(y>32n||qpow(y,q-1n,q)!==1n)return false
 }
 return true
}

const X=1000000,cut=90000000,all=new Map();
function init(){
 for(let p=1001;p<X;p+=2){
   let f=mark[p>>1];
   if(f&1||p%7===1||f&4)continue;
   if(reject(p))mark[p>>1]|=4;
   else {let q=BigInt(p);all.set(p,(q**7n-1n)/(q-1n))}
 }
 for(let p=29;p<=cut;p+=14)if(!(mark[p>>1]&1)){
    let g=1;for(let a=2;g===1;a++)g=power(a,(p-1)/7,p);
    let h=g;
    for(let j=0;j<6;j++,h=h*g%p){
       for(let x=h%2?h:h+p;x<X;x+=2*p)if(all.has(x)){
          let z=all.get(x),d=BigInt(p);
          insist(z%d===0n);
          do z/=d;while(z%d===0n);
          all.set(x,z);
       }
    }
 }
}
function failLarge(z,m){
 let n=Number(z%21n),e=z%12n===1n;
 let b=m===3?n%3!==1:n%7!==1;
 if(m===3&&(n%7===2||n%7===4))b=false;
 for(let r of ps){
   if(r>1000&&!(mark[r>>1]&8))continue;
   let t=Number(z%BigInt(r));
   if(t===r-1)e=false;
   if(r%m===1&&t!==1&&power(t,m,r)===1)b=false;
   if(!b&&!e)return true;
 }
 return !b&&!e;
}
function reject3(x){
  let z=x*x+x+1;
  for(let p=7;p*p<=z;p+=6)while(z%p===0)z/=p;
  return z>cut&&failLarge(BigInt(z),7);
}
// A complete order certificate with recursively certified factors of z-1.
const cache=new Map();
function proven(z){
 if(z<2n)return false;
 if(z===2n)return true;
 if(z%2n===0n)return false;
 if(z<BigInt(N))return !(mark[Number(z)>>1]&1);
 if(cache.has(z))return cache.get(z);
 cache.set(z,false);
 if(qpow(2n,z-1n,z)!==1n)return false;
 let u=z-1n,R=[2n];
 while(!(u&1n))u/=2n;
 for(let p of ps){
    if(u===1n)break;
    let r=BigInt(p);
    if(u%r)continue;
    R.push(r);do u/=r;while(u%r===0n);
 }
 if(u>1n){
    if(!proven(u))return false;
    R.push(u);
 }
 for(let r of R){
    let y=2n;while(y<=32n&&qpow(y,(z-1n)/r,z)===1n)y++;
    if(y>32n||qpow(y,z-1n,z)!==1n)return false;
 }
 cache.set(z,true);
 return true;
}

for(let p=1001;p<N;p+=2)if(p%7===2||p%7===4)mark[p>>1]|=2;
init();
const cut2=BigInt(cut)**2n;
for(let i=0;i<2;i++){
 for(let p=1001;p<X;p+=2){
  let f=mark[p>>1];if(f&1)continue;
  if(!(f&2)&&p%3===2&&reject3(p))mark[p>>1]|=2;
  let z=all.get(p);
  if(!(f&4)&&z!==undefined&&z>1n&&(z<cut2||proven(z))&&failLarge(z,3))mark[p>>1]|=4;
 }
 for(let j=0;j<5;j++)if(!pass())break;
 console.log('new',totals(X));
}
let [total3,total7]=totals(X);
insist(total3===82139207089&&total7===444096980900);
let P=[],A=[];
for(let x=1001;x<X;x+=6){
 let f=mark[x>>1];
 if(f&1||!possible(x)||x%7===1)continue;
 P.push(x);A.push(f&2?3:1)
}
console.log('U',P.length,A.filter(x=>x===1).length);
insist(P.length===4684&&A.filter(x=>x===1).length===1182);

// Logarithms via 2 atanh((x-1)/(x+1)) on the interval [1,2].
const prec=10n**24n;
function series(p,t) {
 const a=p-t,b=p+t;
 let u=a,v=b,sum=0n;
 for(let k=1n;k<61n;k+=2n){
   sum+=2n*prec*u/(k*v);
   u*=a*a;v*=b*b;
 }
 return sum;
}
const base=series(2n,1n);
function logarithm(p) {
 let a=BigInt(p),t=1n,k=0n;
 while(t*2n<=a){t*=2n;k++}
 let L=series(a,t)+k*base;
 return [L,L+32n*(k+1n)];
}
function logLow(p) {
 const [l,h]=logarithm(p);
 insist((l<<26n)/prec===(h<<26n)/prec);
 return Number((l<<26n)/prec);
}
function integerChecks(){
 const scale=10n**13n;
 let mass=0n,cost=0n;
 for(let i=0;i<P.length;i++){
   let p=BigInt(P[i]);
   mass+=up(scale,p);
   let x=12000000n*up(scale,p)-2n*BigInt(A[i])*scale*logarithm(P[i])[0]/logarithm(10)[1];
   if(x>0n)cost+=x;
 }
 console.log("mass, cost upper numerators / 1e13",String(mass),String(cost));
 insist(mass<361930000000n);
 insist(cost<339671n*scale);
}
integerChecks();

function scoreBound(c,cut){
 const R=10000000000000;
 function possibleU(x){return x%5 && x%11 && x%7>1}
 let best=0;
 for(let q=385;q<770;q++)if(possibleU(q)){
   let x=0;
   for(let d=0;d<=cut;d+=6)if(possibleU(q-d))
     x+=Math.max(0,Math.ceil(R/(1000000-cut))-c*10000*d);
   best=Math.max(best,x);
 }
 console.log('large groups',c,best);
 return best;
}
function groups(){
 const charge=51150000,N=P.length,D=new Float64Array(N+1);
 insist(scoreBound(13,84)<charge);
 for(let i=1;i<=N;i++){
   let q=P[i-1],z=-charge;
   D[i]=D[i-1];
   for(let k=i-1;k>=0&&q-P[k]<=84;k--){
     z+=Math.max(0,Math.ceil(1e13/P[k])-Math.floor(13e10*A[k]*(q-P[k])/q));
     D[i]=Math.max(D[i],D[k]+z);
   }
 }
 console.log("low group excess / 1e13",D[N]);
 insist(D[N]<238300000000);
}
groups();
insist(scoreBound(25,42)<32100000);

function lattice(P,A,T,M) {
  // Grid i/M <= x <= (i+1)/M, d/S <= log p <= (d+1)/S
  const S=2**26,R=M*S,K=T*40*R,n=T*M;
  insist(Number.isSafeInteger(K));
  const scores=new Float64Array(n);
  for(let j=0;j<P.length;j++){
    const p=P[j],d=logLow(p),b=A[j],v=Math.ceil(K/p);
    let t=R;
    for(let i=0;i<n;i++){
      const u=v-b*(i<32000?6:(i<96000?2:1))*Math.max(0,t-d-1-i);
      if(u>0)scores[i]+=u;
      t-=d;if(t<0)t+=R;
    }
  }
  let max=0,at=0;
  for(let i=0;i<n;i++){
    if(scores[i]>max){max=scores[i];at=i;}
  }
  insist(Number.isSafeInteger(max));
  insist(1000n*BigInt(max)<22n*BigInt(K));
  return [max,K,at,max/K,max/K+.025*.34658+3.21*(T+1.347)/1e6];
}
console.log('grid upper sum',lattice(P,A,1500,128));
