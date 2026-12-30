// Exact checks for the delayed reciprocal sums. Run with node verify.mjs
// All real-valued bounds use rational arithmetic. No external packages.
"use strict";
function insist(ok) { if (!ok) throw Error("failed check"); }
function up(a,b) { return (a+b-1n)/b; }
const N=100000000;
const mark=new Uint8Array(N/2); // odd n indexed at n>>1
for (let i=3; i*i<N; i+=2) if (!mark[i>>1])
  for (let j=i*i; j<N; j+=2*i) mark[j>>1]=1;

const D=10n**24n, K=256n;
function exponentGrid() {
  // e^(1/256) through term 10. The tail is less than twice term 11.
  let lo=D, hi=D, den=1n;
  for(let j=1n;j<=10n;++j) {
    den*=j*K; lo+=D/den; hi+=up(D,den);
  }
  hi+=up(2n*D,den*11n*K);
  const low=[D], high=[D], end=[1];
  for(let j=1;j<=10240;++j) {
    low[j]=low[j-1]*lo/D;
    high[j]=up(high[j-1]*hi,D);
    if (j<=4800) {
      insist(high[j]/D===low[j]/D);
      end[j]=Number(low[j]/D);
    }
  }
  insist(end[4800]>N && end[147*32]<N && end[4716]>N);
  return {low,end};
}
const {low,end}=exponentGrid();

function optimized(m){
 const M=BigInt(m),ns=m===3?1n:5n,bs=m===3?3n:5n,U=1000n,coef=m===3?201n:605n,base=m===3?883n:172n;
 const primes=[];
 let th=0n,s=0n,y=0n,j=0;
 for(let p=11;p<N;p+=2)if(!(mark[p>>1]&1)&&p%m===1){
   while(end[j]<p)++j;
   const a=BigInt(p),l=BigInt(j-1),h=BigInt(j);
   insist(10n*K*(s+4n*D)>=10n*h*D+(m===3?8n:5n)*K*D);
   const v=(M-1n)*l*D/(K*(a-1n)); s+=v;
   y+=(M-1n)*l*D*(100000000n-a)**2n*(100000000n+2n*a)/(K*a*100000000n**3n);
   th+=up((M-1n)*a*h*D,K*(a-M));
   insist(10n*th<=23n*a*D);
   primes.push(p)
 }
 insist(s+(m===3?32n:35n)*D/10n>=D*18422n/1000n);
 const F=Array(4716).fill(0n),C=F.slice(),FU=F.slice();
 function hit(k,n,h,b,upper){
   let lo=0,hi=4716;while(lo<hi){let a=(lo+hi)>>1;if(end[a]<n)lo=a+1;else hi=a}
   if(lo===4716)return;
   F[lo]+=h;C[lo]+=b;FU[lo]+=upper;
   for(let i=k;i<primes.length&&n*primes[i]<=end[4715];i++){
     const p=BigInt(primes[i]); hit(i+1,n*primes[i],h*(M-1n)/(p-M),up(b*(M-1n)*(M+2n*(p-1n)),M*(p-M)),up(upper*(M-1n),p-M))
   }
 }
 hit(0,1,D,D,D);
 let cf=0n,cc=0n,cm=0n,ci=0n;
 const c=m===3?209n:185n,beta=m===3?32n:35n;
 let rows=[];
 for(let j=0;j<=4715;j++){
  let i=BigInt(j);
  cf+=F[j];cc+=C[j];cm+=C[j]*i;ci+=F[j]*(4715n-i);
  if(j>=4096)insist(10000n*K*cf>=D*c*(10n*i+10n+K*beta));
  if(j)FU[j]+=FU[j-1];
  if(!F[j])continue;
  const den=cf-up(coef*base*(FU[j-1766]??0n),1000000n);
  insist(den>0n);
  const v=up(ns*U*D*D,12000n*den);
  const w=up(161n*bs*U**2n*(4n*K*cc+2n*cm)*cc*D,300000000n*den*den*K);
  rows.push([v,w,j])
 }
 insist(200000n*K*ci>c*D*(47150n+K*beta)**2n);
 let total=0n,H=[];
 for(let j=371*16;j<20480;j+=16){
   const X=low[j>>1],a=BigInt(j),d=BigInt(Math.min(16,20480-j));
   let best=D;
   for(let [v,w,l] of rows){if(l*4>j)continue;let f=v+up(w*D,X); if(f<best)best=f}
   insist(best<D);
   total+=up(best*d*(100n*a+86n*K),100n*a*a);
   H.push(total);
 }
 console.log(m,Number(s)/1e24,Number(y)/1e24,Number(ci)/256e24,Number(total)/1e24);
 insist(1000000n*total<=(m===3?47729n:224808n)*D);
 insist(y*1000n>(m===3?14652n:14383n)*D);
 return {FU,H};
}

function mixTail(P,Q){
 let times=[1280],I=[[P.H.at(-1)],[Q.H.at(-1)]];
 const exp=x=>{let v=D,total=D;for(let k=1n;k<=30n;k++){v=up(v*x,k*D);total+=v}insist(x<=5n*D);return total+v};
 let t=1280,at=[0,0];
 while(t<160000000) {
  const r=t+Math.floor(t/512)+1;
  for(let i=0;i<2;i++){
   const U=4*r-(i?563:819),S=Math.ceil(U/16);
   // G is a lower bound for the unrestricted sum on the entire step.
   const G=(i?185n:209n)*D*(5n*BigInt(t)+(i?416n:0n))/320000n;
   const base=(i?172n:883n)*D/10000n,coef=i?605n:201n;
   // Use the earlier cumulative bound of the opposite type at each bin endpoint.
   let R=0n,L=0n,last=1766;
   const term=s=>{
    let q=U-last,b=0n,z=0n;
    if(q>=0)b=(q>4715?G:(i?Q:P).FU[q]);
    if(b>G)b=G;
    if(s>371&&s<=1232)z=(i?P:Q).H[s+48-372];
    else if(s>1232){
     insist(s+48<=t); while(times[at[i]]<s+48)at[i]++;
     z=I[1-i][at[i]];
    }
    let T=base+up(1009n*z,1000n);
    insist(T>=R);
    L+=up((T-R)*b,G);R=T;last=16*s;
   };
   term(Math.min(371,S));
   if(S>371){
    for(let a=384;a<S&&a<=1232;a+=16)term(a);
    term(S);
   }
   let loss=exp(up(coef*R,100n));
   let den=D-up(coef*L,100n);if(den>0n&&loss*den>D*D)loss=up(D*D,den);
   const c=i?9223n:1688n;
   let a=BigInt(t),d=BigInt(r-t);
   let incr=up(c*loss*80n*d*(100n*a+1376n),100000n*a*a*(5n*a+(i?416n:0n)));
   I[i].push(I[i].at(-1)+incr);
  }
  times.push(r);t=r;
 }
 insist(1000000n*(I[0].at(-1)+I[1].at(-1))<=452641n*D);
 insist(1000000n*I[0].at(-1)<=80769n*D && 1000000n*I[1].at(-1)<=371873n*D);
 console.log(t,times.length,...I.map(V=>Number(V.at(-1))/1e24));
}
mixTail(optimized(3),optimized(7));
