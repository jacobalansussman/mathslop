// Exact checks for the Euler prime bounds. Run with node verify.mjs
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
for(let p=1;p<N;p+=2)if(p%7===2||p%7===4)mark[p>>1]|=2;
function possible(p) {
 if(p<=1000)return false;
 const f=mark[p>>1];
 return p%3===2&&!(f&2)||p%7!==1&&!(f&4);
}
function euler(p){
 if(p<=2000||p%12!==1)return false;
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
  if(p>1000&&(possible(p)||euler(p)))continue;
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

function head() {
 let v=0,c=0;
 for(let p=1001;p<N;p+=2) {
   let f=mark[p>>1];
   if(f&1||!possible(p))continue;
   v+=Math.floor(1e13/p)+1;
   c++;
 }
 console.log("head",v,c);
 insist(v<1800100000000);
}
for(let j=0;j<5;j++) {
 const k=pass();
 if(j===0){density(3,12000);density(7,12000);}
 if(!k)break;
}
head();
function range(base,to){
 const step=6,block=1<<21;
 let start=Math.ceil((N-base)/step),end=Math.ceil((to-base)/step);
 const ptab=new Uint32Array(2300000),it=new Uint32Array(ptab.length),
   mask=new Uint8Array(ptab.length);
 let len=0;
 function forbid(p,r,type){
   let off=(r-base-step*(start%p))%p;if(off<0)off+=p;
   while(off%step)off+=p;
   ptab[len]=p;
   mask[len]=type;
   it[len++]=off/step;
 }
 for(let p=5;p<=10000000;p+=2) {
   if(mark[p>>1]&1)continue;
   forbid(p,0,3);
   if(p===7){forbid(p,1,2);forbid(p,2,1);forbid(p,4,1);}
   if(p<=7||!(mark[p>>1]&8))continue;
   for(const m of [3,7]) if(p%m===1&&(m===7||base===5)){
     let g=1;
     for(let a=2;g===1;a++)g=power(a,(p-1)/m,p);
     let h=g;
     for(let j=1;j<m;j++,h=h*g%p)forbid(p,h,m===3?1:2);
   }
 }
 insist(len<ptab.length&&to<=1e14);
 let flag=new Uint8Array(block),v=0,count=0;
 for(let j=start;j<end;j+=block){
    flag.fill(base===1?1:0);
    let b=Math.min(block,end-j);
    for(let k=0;k<len;k++){
      let p=ptab[k],a=it[k],type=mask[k];
      for(;a<b;a+=p)flag[a]|=type;
      it[k]=a-b;
    }
    for(let a=0;a<b;a++)if(flag[a]!==3){
      let q=base+step*(j+a);
      v+=Math.floor(1e13/q)+1;
      count++;
    }
 }
 console.log("range",base,to,len,v,count);
 return v;
}
const segment=range(5,12000000000)+range(1,12000000000);
console.log("interval",segment);
insist(segment<489000000000);


function density(m,y) {
 const D=10n**20n, F=Array(y+1).fill(0n), C=F.slice();
 F[1]=C[1]=D;
 for(let p=5;p<=y;p+=2) {
   if(p===7||mark[p>>1]&1)continue;
   const r=BigInt((mark[p>>1]&8)&&p%m===1?m:1),b=BigInt(p)-r;
   for(let i=Math.floor(y/p);i>0;--i) if(F[i]){
     F[i*p]=F[i]*r/b;
     C[i*p]=up(C[i]*r*BigInt(p+1),b);
   }
 }
 const f=F.reduce((a,b)=>a+b),c=C.reduce((a,b)=>a+b);
 const slope=up(BigInt(m===3?3:5)*D*1000000n,42n*f);
 const error=up(BigInt(m===3?3:5)*c*c,f*f);
 insist(slope<=(m===3?11400n:20600n)&&error<=(m===3?9000000n:14000000n));
 console.log("density",m,y,Number(slope),Number(error));
}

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
  insist(end[4800]>N && high[742*8]<12000000000n*D && end[4716]>N);
  return {low,end};
}
const {low,end}=exponentGrid();
function progression(m) {
  const U=66666666n;
  let sum=0n, weighted=0n;
  let i=2*m+1;
  if(i===7)i+=2*m;
  for(let j=0;end[j]<N;++j) {
    insist(sum+(m===3?3000n:3400n)*D/1000n>=BigInt(j+1)*D/K);
    const b=Math.min(N,end[j+1]);
    let count=0;
    while(i<=b) {
      if(!(mark[i>>1]&1)) ++count;
      i+=2*m;
    }
    const v=BigInt(b);
    const add=BigInt(count*(m-1)*j)*D/(K*v);
    sum+=add;
    if(v<=U)weighted+=add*(U-v)**2n*(U+2n*v)/(U**3n);
  }
  console.log("progression",m,Number(sum*1000n/D),Number(weighted*1000n/D));
  insist(weighted*1000n>=(m===3?14224n:13954n)*D);
}

function denominator(m) {
  const M=BigInt(m), F=Array(Y+1).fill(0n), P=F.slice();
  F[1]=P[1]=D;
  for (let p=11;p<=Y;p+=2) if(!(mark[p>>1]&1)&&p%m===1) {
    const r=BigInt(p);
    for(let i=Math.floor(Y/p);i>=1;--i) if(F[i]) {
      F[p*i]=F[i]*(M-1n)/(r-M);
      P[p*i]=up(P[i]*(M-1n)*(M+2n*(r-1n)),(r-M)*M);
      insist(F[p*i]>0n);
    }
  }
  let sum=0n,num=0n,lwt=0n,integ=0n,j=0,ix=0;
  const rows=[];
  for(let n=1;n<=Y;++n) if(F[n]) {
    while(end[j]<n)++j;
    sum+=F[n]; num+=P[n];lwt+=P[n]*BigInt(j);
    if(j<2944) integ+=F[n]*BigInt(2944-j)/K;
    // Every retained row gives an upper bound. The thinning only saves time.
    if(++ix>120 && rows[rows.length-1][2]*1005n>BigInt(n)*1000n && n!==Y)continue;
    const Z=10011n;
    const main=up((m===3?1n:5n)*D*D*Z,120000n*sum);
    const rem=up(17n*(m===3?3n:5n)*(4n*K*num+2n*lwt)*num*D*Z*Z,
                 3000000000n*K*sum*sum);
    rows.push([main,rem,BigInt(n)]);
  }
  insist(sum*1000n>=(m===3?3145n:2850n)*D);
  insist(num<(m===3?11747n:3578n)*D);
  insist(integ*100n>(m===3?2190n:2015n)*D);
  let total=0n;
  for(let a=742n;a<1792n;++a) {
    const X=low[Number(4n*a)];
    let best=10n*D;
    for(const [v,w,z] of rows){
      if(z*D>low[Number(2n*a)])continue;
      const r=v+up(w*D,X);
      if(r<best) best=r;
    }
    insist(best<2n*D);
    total+=up(best*(100n*a+2752n),100n*a*a);
  }
  console.log("denominator",m,Number(1000n*integ/D),"integral",up(total*1000000n,D).toString());
  insist(total*1000000n<=(m===3?37656n:176987n)*D);
}


progression(3);progression(7);denominator(3);denominator(7);