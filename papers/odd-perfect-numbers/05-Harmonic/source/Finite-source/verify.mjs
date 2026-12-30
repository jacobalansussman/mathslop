// Exact checks for the finite zero and large sieve argument. Run with node verify.mjs
// All real-valued bounds use rational arithmetic. No external packages.
"use strict";
function insist(ok) { if (!ok) throw Error("failed check"); }
function up(a,b) { return (a+b-1n)/b; }
const Y=100000, N=100000000;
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
let minimum=1000;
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
const small=totals(N);
console.log("head",small);
function range(m,to){
 const base=m===3?29:1,step=m===3?42:6,block=1<<22;
 let start=Math.ceil((N-base)/step),end=Math.ceil((to-base)/step);
 const ptab=new Uint32Array(2400000),it=new Uint32Array(ptab.length);
 let len=0;
 function forbid(p,r){
   let off=(r-base-step*(start%p))%p;if(off<0)off+=p;
   while(off%step)off+=p;
   ptab[len]=p;
   it[len++]=off/step;
 }
 for(let p=5;p<=10000000;p+=2) {
   if(mark[p>>1]&1)continue;
   if(p!==7||m!==3)forbid(p,0);
   if(p<=7||!(mark[p>>1]&8)||p%m!==1)continue;
   let g=1;
   for(let a=2;g===1;a++)g=power(a,(p-1)/m,p);
   let h=g;
   for(let j=1;j<m;j++,h=h*g%p)forbid(p,h);
 }
 insist(len<ptab.length&&to<=1e14);
 let flag=new Uint8Array(block),v=0,count=0;
 for(let j=start;j<end;j+=block){
    flag.fill(0);
    let b=Math.min(block,end-j);
    for(let k=0;k<len;k++){
      let p=ptab[k],a=it[k];
      for(;a<b;a+=p)flag[a]=1;
      it[k]=a-b;
    }
    for(let a=0;a<b;a++)if(!flag[a]&&(m===3||(j+a)%7)){
      let q=base+step*(j+a);
      v+=Math.floor(1e13/q)+1;
      count++;
    }
 }
 console.log("range",m,to,len,v,count);
 return v;
}
const a=small[0]+range(3,12000000000),b=small[1]+range(7,12000000000);
insist(a<162000000000&&b<873000000000);
console.log("typed totals",a,b);


// Second use of the initial sieve, when all primes exceed 100000.
minimum=100000;
for(let p=1;p<N;p+=2) {
 mark[p>>1]&=1;
 if(p%7===2||p%7===4) mark[p>>1]|=2;
}
for(let j=0;j<5;j++)if(!pass())break;
const narrow=totals(N);
insist(narrow[0]+narrow[1]<380600000000);
console.log("narrow head",narrow[0],narrow[1]);

function density(m,y) {
 const D=10n**20n, F=Array(y+1).fill(0n), C=F.slice();
 F[1]=C[1]=D;
 for(let p=5;p<=y;p+=2) {
   if(mark[p>>1]&1)continue;
   const r=BigInt(p%m===1?m:1),b=BigInt(p)-r;
   for(let i=Math.floor(y/p);i>0;--i) if(F[i]){
     F[i*p]=F[i]*r/b;
     C[i*p]=up(C[i]*r*BigInt(p+1),b);
   }
 }
 const f=F.reduce((a,b)=>a+b),c=C.reduce((a,b)=>a+b);
 insist(f*100n>347n*D&&100n*c<1691n*f);
 console.log("donor sieve",String(f),String(c));
}
density(3,70);

function checkMid(j){
 const S=10n**20n;
 const ceil=(a,b)=>(a+b-1n)/b;
 function partial(a,b){
   let u=a-b,v=a+b,x=u,y=v,s=0n;
   for(let i=1n;i<61n;i+=2n){s+=2n*S*x/(i*y);x*=u*u;y*=v*v}
   return s;
 }
 let log2=partial(2n,1n);
 function log(a,b,up=1n){
   let e=0n;
   while(a>=2n*b){e++;b*=2n}
   if(a<b)throw Error("log argument");
   return partial(a,b)+e*log2+up*32n*(e+1n)
 }
 const T=763n;
 let principal=0n,remainder=0n;
 function term(start,Q,dp,dq,ep,eq){
   principal+=(dp>0n?ceil(dp*log(T,start),dq):dp*log(T,start,0n)/dq);
   let e=S,u=S;
   for(let k=1n;k<=90n;k++){u=u*start/(20n*k);e+=u}
   let v=ceil(30n*(log(Q,1n)+2n*S)*S,start*e)+S/50000000n;
   remainder+=ceil(v*ep,eq)
 }
 let A=j===3n?1n:5n,B=j===3n?3n:5n,H=j-1n,P=[];
 term(229n,21n,A,12n,B,3n);
 let starts=j===3n?
 [229,229,229,229,230,240,250,250,260,270,270,280,280,290,290,300,300,310,310,320,330,330,340,340]:
 [229,229,229,229,229,230,240,250,250,260,270,270,280,290,310,320];
 for(let p=8n;p<=(j===3n?241n:547n);p++)if(p%j===1n){
   let ok=true;
   for(let k=2n;k*k<=p;k++)if(p%k===0n)ok=false;
   if(!ok)continue;
   let x=BigInt(starts[P.length]);
   term(x,21n*p,-A*H,12n*(p-1n),2n*B*H,3n*j);
   for(let q of P){
     let d=p*q,m=21n*d<=400000n?21n:j===3n?7n:3n*d<=400000n?3n:1n;
     if(m*d>400000n)throw Error("large modulus");
     let a=m===21n?A:m===7n?2n:m===3n?6n:12n,b=m===21n?B:3n;
     term(x,m*d,a*H*H,12n*(p-1n)*(q-1n),4n*b*H*H,3n*j*j)
   }
   P.push(p)
 }
 return [principal,remainder,principal+remainder]
}

function check(j){
 const Z=8886110,D=64,H=1024,R=3840,B=j===3?529n:557n,
 C=j===3?1636n:1851n,S=1e12,s=1000000000000n,U=10n**26n;
 let l=U,h=U,c=U,w=U;
 for(let a=1n;a<=10n;a++){w=w/(4096n*a);c+=w}
 let grid=[1];
 for(let i=1;i<=65536;i++){
   l=l*c/U;h=h*(c+20n)/U+1n;
   if(l/U!==h/U)throw Error("bad grid");
   grid.push(Number(l/U))
 }
 if(grid[65536]!==Z)throw Error("bad Z");
 let F=Array(R+1).fill(0n),M=Array(H+1).fill(0n),G=Array(R+2).fill(0n);
 let sieve=new Uint8Array(Z+1),f=new Float64Array(Z+1),W=0,Q=0,n=1,y=0;
 f[1]=S;
 for(let p=2;p<=Z;p++)if(!sieve[p]){
   for(let k=p*p;k<=Z;k+=p)sieve[k]=1;
   if(42%p===0)continue;
   while(grid[n]<p)n++;
   let a=p%j===1?j:1;
   Q=Math.max(Q,2*n*(S/4096)-W);
   let x=Math.floor((S/4096)*(n-1)*a/p);
   W+=x;M[Math.ceil(n/64)]+=BigInt(x);
   for(let k=Math.floor(Z/p);k>=1;k--)f[p*k]=Math.floor(f[k]*a/(p-a))
 }
 Q=Math.max(Q,32*S-W);
 if(Q>Number(B)*1e10-25e9)throw Error("bad Q");
 n=1;
 for(let i=0;i<=H;i++){
   while(n<=grid[64*i])y+=f[n++];
   F[i]=BigInt(y);G[i+1]=G[i]+F[i]
 }
 let cm=0;
 for(let i=H+1;i<=R;i++){
   let L=G[i]+499n*G[i-H-1]/250n;
   let sum=0n;
   for(let k=1;k<=H;k++)sum+=M[k]*F[i-k];
   F[i]=(L+sum*64n/s)/BigInt(i);G[i+1]=G[i]+F[i];
   if(i>=32*D){
     let u=BigInt(100*(i+1))+64n*B;
     if(2n*C*F[i]*6400n**2n < 100n*u*u*s)throw Error("bad C");
     cm=Math.max(cm,Number(u*u*s)/Number(2n*F[i]*6400n**2n))
   }
 }
 if(2n*C*749n*G[R]*100n**3n < 250n*100n*64n*s*(6000n+B)**3n)
   throw Error("bad tail");
 return [Q/S,W/S,Number(G[R])/64/S,cm,Number(F[R])/S]
}

const A=checkMid(3n),B=checkMid(7n);
console.log("middle",A.map(String),B.map(String));
insist(A[2]+B[2]<31249n*10n**15n);
for(let j of [3,7])console.log("denominator",j,check(j));
