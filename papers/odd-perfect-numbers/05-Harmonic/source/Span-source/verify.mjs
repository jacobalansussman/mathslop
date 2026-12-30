// Exact checks for the weight ratio estimate. Run with node verify.mjs
// All real-valued bounds use rational arithmetic. No external packages.
"use strict";
function insist(ok) { if (!ok) throw Error("failed check"); }
function up(a,b) { return (a+b-1n)/b; }
const Y=100000, N=100000000;
const mark=new Uint8Array(N/2); // odd n indexed at n>>1
for (let i=3; i*i<N; i+=2) if (!mark[i>>1])
  for (let j=i*i; j<N; j+=2*i) mark[j>>1]=1;

function least() {
  const cap=31700000, list3=[], list7=[];
  for (let p=3; p<=cap; p+=2) if (!mark[p>>1]) {
    if (p%3===1) list3.push(p);
    if (p%7===1) list7.push(p);
  }
  const s7=p=>(BigInt(p)**7n-1n)/(BigInt(p)-1n);
  const mods=list7.map(v=>BigInt(v));
  const counts=[0,0,0,0];
  roots: for (let y=1001; y<=Y; y+=2) {
    if (mark[y>>1]||y%7===1) continue;
    ++counts[0];
    const n=s7(y), bound=y*(y+1)*(y+1);
    insist(cap*cap>bound+2*cap+1);
    let p=0;
    for (let j=0; j<list7.length && list7[j]*list7[j]<=bound; ++j)
      if (n%mods[j]===0n) {p=list7[j]; break;}
    if (!p||p<=y||p%3!==2) continue;
    ++counts[1];
    let a=p*p+p+1;
    const F=[];
    for (const t of list3) {
      if (t*t>a) break;
      while (a%t===0) { F.push(t); a/=t; }
    }
    if (a>1) F.push(a);
    if (F.length<2||F.length>3||F.some(v=>v<y)) continue;
    ++counts[2];
    for (const v of F) {
      const L=(v+1)/2;
      if (v%4===1 && v%7!==6 && L>=y && (L>cap||!mark[L>>1])) continue;
      if (v%7===1) continue roots;
      const h=s7(v);
      for (let j=0; j<list7.length && list7[j]<y; ++j)
        if (h%mods[j]===0n) continue roots;
    }
    ++counts[3];
    const z=62189;
    insist(y===1171 && !mark[z>>1] && z%3===2 && n%BigInt(z)===0n &&
           !mark[1051>>1] && (z*z+z+1)%1051===0);
  }
  console.log("least",counts);
}
function donors() {
  let G=0n, C=0;
  for (let d=1; d<=40; d++) {
    if (d%2===0||d%3===0) continue;
    let n=d, r=1, den=1;
    for(let p=5;p<=n;p+=2) if(n%p===0) {
      n/=p;
      const a=p%3===1?3:1;
      if(n%p===0) { r=0; break; }
      r*=a; den*=p-a;
    }
    C+=r; G+=BigInt(r)*1000000n/BigInt(den);
  }
  console.log("donors",G.toString(),C);
  insist(G>3110000n && C===24);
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
  insist(end[4800]>N && end[147*32]<N && end[4716]>N);
  return {low,end};
}
const {low,end}=exponentGrid();
function progression(m) {
  const U=BigInt(N);
  let sum=0n, weighted=0n;
  let i=2*m+1;
  if(i===7)i+=2*m;
  for(let j=0;end[j]<N;++j) {
    insist(sum+4n*D>=BigInt(j+1)*D/K);
    const b=Math.min(N,end[j+1]);
    let count=0;
    while(i<=b) {
      if(!mark[i>>1]) ++count;
      i+=2*m;
    }
    const v=BigInt(b);
    const add=BigInt(count*(m-1)*j)*D/(K*v);
    sum+=add;
    weighted+=add*(U-v)**2n*(U+2n*v)/(U**3n);
  }
  console.log("progression",m,Number(sum*1000n/D),Number(weighted*1000n/D));
  insist(weighted>14150n*D/1000n);
}

function head(partial) {
  function power(x,k,p) {
    let a=1;
    for(;k;k>>=1,x=x*x%p) if(k&1) a=a*x%p;
    return a;
  }
  for(let pass=0;pass<2;pass++)for(let p=11;p<=Y;p+=2) if(!(mark[p>>1]&1)) {
    if(pass===0&&p>1000||pass===1&&p<=1000)continue;
    if(partial && pass===1 && (p%7===1&&p%3===2&&!(mark[p>>1]&2)||
                   p%3===1&&p%7!==1&&!(mark[p>>1]&4))) continue;
    for(const m of [3,7]) if(p%m===1) {
      let g=1;
      for(let a=2;g===1;a++) g=power(a,(p-1)/m,p);
      let h=g;
      for(let j=1;j<m;j++,h=h*g%p) {
        for(let n=(h&1)?h:h+p;n<N;n+=2*p) mark[n>>1]|=(m===3?2:4);
      }
    }
  }
  let A=0,B=0;
  for(let n=partial?1001:Y+1;n<N;n+=2) {
    const f=mark[n>>1];
    if(f&1) continue;
    // The extra unit makes the upward bound independent of close rounding.
    if(n%7===1 && n%3===2 && !(f&2)) A+=Math.floor(1e13/n)+1;
    if(n%3===1 && n%7!==1 && !(f&4)) B+=Math.floor(1e13/n)+1;
  }
  console.log("head",A,B);
  insist(partial ? A<=220101827434 && B<=1100708555836 :
                   A<=84191340517 && B<=490348613830);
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
  let sum=0n,num=0n,integ=0n,j=0,ix=0;
  const rows=[];
  for(let n=1;n<=Y;++n) if(F[n]) {
    while(end[j]<n)++j;
    sum+=F[n]; num+=P[n];
    if(j<2944) integ+=F[n]*BigInt(2944-j)/K;
    // Every retained row gives an upper bound. The thinning only saves time.
    if(++ix>120 && ix%25 && n!==Y)continue;
    const main=up((m===3?1n:5n)*D*D,12n*sum);
    const rem=up(17n*(m===3?3n:5n)*(4n*K+2n*BigInt(j))*num*num*D,
                 30n*K*sum*sum);
    rows.push([main,rem,BigInt(n)]);
  }
  const c=m===3?170n:158n;
  insist(200000n*integ>c*159n*159n*D);
  let total=0n;
  for(let a=147n;a<640n;++a) {
    const X=low[Number(16n*a)];
    let best=10n*D;
    for(const [v,w,z] of rows){
      if(z*D>low[Number(8n*a)])continue;
      const r=v+up(w*D,X);
      if(r<best) best=r;
    }
    insist(best<2n*D);
    total+=up(best*(100n*a+688n),100n*a*a);
  }
  console.log("denominator",m,Number(1000n*integ/D),"integral",up(total*1000000n,D).toString());
  insist(total*1000000n<=(m===3?64600n:305010n)*D);
}

least();
donors();
progression(3);
progression(7);
head(true);
head(false);
denominator(3);
denominator(7);
