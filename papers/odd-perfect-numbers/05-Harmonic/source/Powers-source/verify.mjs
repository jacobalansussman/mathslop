// Exact checks for lengths supported on 3 and 7. Run with node verify.mjs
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

for(let j=0;j<5;j++) if(!pass())break;

// Additional exclusions among the ordinary survivors.
function qpow(u,e,q){
 let a=1n;while(e){if(e&1n)a=a*u%q;u=u*u%q;e>>=1n}return a
}
function reject(x){
 let p=BigInt(x),q=(p**7n-1n)/(p-1n);
 if(qpow(2n,q-1n,q)!==1n)return false;
 if(q%4n===1n&&!ps.some(a=>a<=1000&&(q+1n)%BigInt(a)===0n))return false;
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
function reject3(x){
  let z=x*x+x+1;
  for(let p=7;p*p<=z;p+=6)while(z%p===0)z/=p;
  if(z<=90000000)return false;
  if(z%7!==1&&!ps.some(r=>r<=1000&&r%7===1&&z%r!==1&&power(z%r,7,r)===1))return false;
  return z%4!==1||ps.some(r=>r<=1000&&(z+1)%r===0);
}
let count=[0,0,0],V=[0,0,0];
for(let x=1001;x<=1000000;x+=2)if(!(mark[x>>1]&1)&&possible(x)){
 let i=x%3===1?(x<=100000?0:1):x%7===1?2:-1;
 if(i<0||!(i===2?reject3(x):reject(x)))continue;
 count[i]++; V[i]+=Math.floor(1e13/x)
}
console.log("extra removals",count,V);
insist(V[0]+V[1]+V[2]>240500000000);

// With no opp compute the auxiliary sieve. Otherwise use the opposite auxiliary table.
function denominator(j,opp){
 const Z=8886110,H=256,R=opp?6400:3200;
 const S=1e12,s=1000000000000n,U=10n**26n;
 let l=U,h=U,c=U,w=U;
 for(let a=1n;a<=10n;a++){w=w/(4096n*a);c+=w}
 let grid=[1];
 for(let i=1;i<=65536;i++){
   l=l*c/U;h=h*(c+20n)/U+1n;
   insist(l/U===h/U);
   grid.push(Number(l/U))
 }
 insist(grid[65536]===Z);
 let F=Array(R+1).fill(0n),M=Array(R+2).fill(0n);
 let G=Array(R+2).fill(0n);
 let f=new Float64Array(Z+1),n=1,y=0;
 f[1]=S;
 for(let p=5;p<=Z;p+=2)if(p!==7&&!(mark[p>>1]&1)){
   while(grid[n]<p)n++;
   let a=1;
   if(opp){if(p%j===1)a=j}
   else if(mark[p>>1]&8)while((p-1)%(a*j)===0)a*=j;
   insist(a*2<=p);
   M[Math.ceil(n/256)]+=s*BigInt(n-1)*BigInt(a)/(4096n*BigInt(p));
   for(let k=Math.floor(Z/p);k>=1;k--)
    f[p*k]=a>1000?
      Number(BigInt(f[k])*BigInt(a)/BigInt(p-a)):
      Math.floor(f[k]*a/(p-a))
 }
 n=1;
 for(let i=0;i<=H;i++){
   while(n<=grid[256*i])y+=f[n++];
   insist(Number.isSafeInteger(y));
   F[i]=BigInt(y);G[i+1]=G[i]+F[i]
 }
 let raw=0n,weight=0n,last=0n,d=0n,V=0n;
 const ceil=(a,b)=>(a+b-1n)/b;
 for(let i=H+1;i<=R;i++){
   let loss=0n;
   if(opp&&i>368){
     d=ceil((j===3?55n:11n)*s*s,
            420n*opp[(i-98)>>1])+s/1000000n;
     weight+=ceil(d*BigInt(i-16),256n);
     raw+=ceil(d,16n);
     loss=BigInt(j-1)*(weight+ceil(BigInt(i)*d,16n))
   }
   let z=BigInt(i-H)*s*(opp?1996n:999n)/16000n-s/40n-loss;
   if(z>last){M[i+1]=z-last;last=z}
   let sum=0n;
   for(let k=1;k<=i;k++)sum+=M[k]*F[i-k];
   F[i]=(G[i]+sum*16n/s)/BigInt(i);
   G[i+1]=G[i]+F[i];
   if(opp&&i>=548&&i<R){
      let e=s-s*BigInt(i+1-548)/524288n-1n;
      for(let k=0;k<16;k++)e=e*e/s;
      V+=ceil((j===3?1n:5n)*s*(41n*s/40n-e),
              336n*F[i])
   }
 }
 if(!opp)return F;
 console.log("tail",j,String(V),String(weight),String(raw+d),String(F[R]));
 insist(V<=(j===3?44192000000n:209600000000n));
 insist(weight<=(j===3?15296000000000n:511000000000n));
 insist(raw+d<=(j===3?304488000000n:13390000000n));
}
for(let j of [3,7])denominator(j,denominator(10-j,null));

// Additional exclusions apply to large exponents only. Bit 8 stays fixed.
for(let p=11;p<10000000;p+=2)if(mark[p>>1]&8){
 for(let m of [3,7])if(p%m===1){
  let i=1;
  while((p-1)%(i*m)===0)i*=m;
  if(i===m)continue;
  let g=1;
  for(let a=2;power(g,i/m,p)===1;a++)g=power(a,(p-1)/i,p);
  for(let h=g;h!==1;h=h*g%p)
   for(let n=(h&1)?h:h+p;n<10000000;n+=2*p)
    mark[n>>1]|=(m===3?2:4);
 }
}
function higher() {
 let A=0,B=0;
 for(let p=1001;p<10000000;p+=2) {
   let f=mark[p>>1];
   if(f&1||!possible(p))continue;
   let w=Math.floor(1e13/p)+1;
   if(p%7===1) A+=w;
   else if(p%3===1)B+=w;
 }
 return [A,B];
}

const hh=higher();
console.log("high powers",hh[0],hh[1]);
function range(m,to){
 const base=m===3?29:1,step=m===3?42:6,block=1<<22;
 let start=Math.ceil((8886111-base)/step),end=Math.ceil((to-base)/step);
 const ptab=new Uint32Array(2400000),it=new Uint32Array(ptab.length);
 let len=0;
 function forbid(p,r){
   let off=(r-base-step*(start%p))%p;if(off<0)off+=p;
   while(off%step)off+=p;
   ptab[len]=p;
   it[len++]=off/step;
 }
 for(let p=5;p<=150000;p+=2) {
   if(mark[p>>1]&1)continue;
   if(p!==7||m!==3)forbid(p,0);
   if(p<=7||!(mark[p>>1]&8)||p%m!==1)continue;
   let ord=m;
   while((p-1)%(ord*m)===0)ord*=m;
   let g=1;
   for(let a=2;power(g,ord/m,p)===1;a++)
    g=power(a,(p-1)/ord,p);
   let h=g;
   for(let j=1;j<ord;j++,h=h*g%p)forbid(p,h);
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

const hh3=hh[0]+range(3,12000000000),hh7=hh[1]+range(7,100000000)+184214952205;
console.log("small primes total",hh3,hh7);
insist(hh3<100000000&&hh7<250000000000);

// Final numerical comparisons, all bounds scaled by 10^12.
{
 const s=10n**12n;
 function ex(x){
    insist(x>=0n&&x<=2n*s);
    let term=s,y=s;
    for(let a=1n;a<=30n;a++){term=up(term*x,s*a);y+=term}
    return y+term;
 }
 function Q(j,u){
    const b=j===3?529n:557n,c=j===3?1636n:1851n,m=j===3?1n:5n;
    const h=100n*BigInt(u)+b,k=6000n+b;
    // Upper bound on (h/k)^(1/250).
    let lo=s,hi=2n*s,v=h*s**250n;
    while(lo+1n<hi){
      let r=(lo+hi)/2n;
      if(r**250n*k>=v)hi=r;else lo=r
    }
    insist(hi**250n*k>=v);
    return up(1004n*4n*m*c*1025n*hi,1000n*42n*996n*h)
 }
 const a=(x)=>ex(up(2016n*x,1000n)),b=(x)=>ex(up(6048n*x,1000n));
 const e=s/1000n;
 insist(Q(3,196)<8034000000n&&Q(7,196)<45385000000n);
 insist(Q(3,400)<4002000000n&&Q(7,400)<22620000000n);
 insist(1341n*s+up(8034n*a(695n*e),10n)<4610n*s);
 insist(32950n*s+up(45385n*b(471n*e/10n),10n)<39100n*s);
 insist(1341n*s+up(8034n*a(392n*e),10n)<3200n*s);
 for(let eps of [0n,e]){
   const part=up(1004n*(44192n*a(25n*e+eps)+209600n*b(e/100n+eps)),1000n);
   const total=part+4002n*a(391n*e+eps)+22620n*b(32n*e+eps)+s/10n;
   insist(total<(eps?294930n:293370n)*s);
   const u=eps?7496:3746;
   const tail=3n*Q(3,u)*a(392n*e)+Q(7,u)*b(33n*e)+s*s/50000000n;
   insist(tail<(eps?296n:590n)*s*s/100000n);
   console.log("final upper bounds / 1e12",String(up(total,1000000n)),String(up(tail,s)));
 }
}
