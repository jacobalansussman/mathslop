// Run with node verify.mjs. No external dependencies.
const check=ok=>{if(!ok) throw Error("check failed");};

// Fixed-point enclosures for c in (2). All divisions in this
// section are floors of positive ratios. Values represent multiples
// of 1/F. The log routine uses 2 atanh(1/d).
const F=10n**24n;
function logBounds(d) {
  let u=d, sum=0n;
  for(let i=0n;i<32n;i++) {
    sum+=2n*F/(u*(2n*i+1n));
    u*=d*d;
  }
  const tail=2n*F*d*d/(65n*u*(d*d-1n))+1n;
  return [sum,sum+32n+tail];
}
const [l2,h2]=logBounds(3n), [l54,h54]=logBounds(9n);
const N=1000000n;
let H=0n;
for(let i=1n;i<=N;i++) H+=F/i;
// 0 < H_N - log N - gamma < 1/N. log 10 = 3 log 2 + log(5/4).
const gLo=H-6n*(3n*h2+h54)-F/N, gHi=H+N-6n*(3n*l2+l54);
check(0n<gLo && gLo<gHi && gHi<F);
// Taylor through an odd degree gives a lower bound for exp(-gHi/F).
let d=1n, power=1n, eLo=F;
for(let k=1n;k<=17n;k++) {
  power*=gHi;
  d*=F*k;
  const term=F*power/d;
  eLo+=(k%2n ? -term-1n:term);
}
const tauHi=F-eLo*(3n*F-2n*h2)/F;
check(tauHi>0n && tauHi*100000n<9398n*F);
// pi > 3.14 and c^5=tau^5*12^6*24/(pi*4^5).
check((10n*tauHi)**5n*12n**6n*2400n < (7n*4n*F)**5n*314n);

function factors(n) {
  const ps=[];
  for(let p=2;p<=n;p++) if(n%p===0) {
    ps.push(p);
    n/=p;
    check(n%p!==0);
  }
  return ps;
}
function character(r) {
  const chi=Array(r).fill(-1); chi[0]=0;
  for(let i=1;i<r;i++) chi[i*i%r]=1;
  return chi;
}
const counts={spectrum:0,substitutions:0,signs:0,grids:0};
function spectrum(r,n) {
  const m=r*n, ps=factors(n), chi=character(r);
  const points=Array(2*m).fill(0);
  for(let i=1;i<m;i++) if(i%r && ps.every(p=>i%p))
    points[(2*i+(chi[i%r]<0?m:0))%(2*m)]=1;
  const corr=points.map((_,k)=>points.reduce(
      (s,x,i)=>s+x*points[(i+k)%(2*m)],0));
  let terms=[[1,1]];
  for(const p of ps)
    terms=terms.concat(terms.map(([d,w])=>[d*p,w*p*(p-2)]));
  // Invert (3) on the grid of size 2m, clearing the denominator.
  const local=[[1,r],[2,1-r],[r,-r],[2*r,r*(r-1)]];
  corr.forEach((value,k)=>{
    let total=0;
    for(const [d,a] of terms) for(const [b,c] of local)
      if(k%(2*m/(d*b))===0) total+=a*c*(2*m/(d*b));
    check(total===2*m*value);
    counts.spectrum++;
  });
}
for(const [r,n] of [[5,1],[5,3],[5,21],[5,77],[13,5],[17,15],[29,7]])
  spectrum(r,n);

// Leading coefficient first. An odd index has an implicit sqrt(r).
function split(r,n,rho) {
  const chi=character(r), ps=factors(n), t=ps.reduce((a,p)=>a*(p-1),r-1);
  const A=[1n], sums=[0n];
  for(let j=1;j<=t;j++) {
    const c=ps.reduce((v,p)=>v*(j%p===0?p-1:-1),1);
    sums.push(BigInt(c*(j%2 ? rho*chi[n%r]*chi[j%r] : j%r ? -1:r-1)));
    let w=0n;
    for(let i=1;i<=j;i++)
      w+=A[j-i]*sums[i]*(j%2===0 && i%2 ? BigInt(r):1n);
    check(w%BigInt(j)===0n);
    A.push(-w/BigInt(j));
  }
  check(A.every((x,i)=>x===A[t-i]));
  return A;
}
function product(a,b,r) {
  const s=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{
    s[i+j]+=x*y*(i%2 && j%2 ? BigInt(r):1n);
  }));
  return s;
}
for(const [r,n,p] of [[5,1,3],[5,1,11],[5,3,31],[13,1,7],[13,1,53],
                       [17,1,5],[5,7,71]]) for(const rho of [1,-1]) {
  const a=split(r,n,rho), b=split(r,n,rho*character(r)[p%r]);
  const ap=split(r,n*p,rho);
  const ab=product(b,ap,r);
  check(ab.every((x,i)=>x===(i%p?0n:a[i/p])));
  counts.substitutions++;
  if((p-1)%(r*n)!==0) continue;
  const top=Math.ceil((p-a.length+1)/2);
  const ordinary=product(ap,ap.map((x,i)=>i%2?-x:x),r);
  // Check the low coefficients of (15) through degree top-1.
  for(const eta of [1n,-1n]) {
    let mismatch=false;
    for(let i=0;i<top;i++) {
      const term=ap[i]*eta**BigInt(i)*BigInt(r)**BigInt(Math.ceil(i/2));
      if((term-ordinary[2*i])%4n!==0n) mismatch=true;
    }
    check(mismatch); counts.signs++;
  }
}

// Verify the three conditional sizes for every ordered pattern at q=15.
function gcd(a,b) {
  while(b) [a,b]=[b,a%b];
  return a;
}
const ds=[1,3,5,15];
for(const a of ds) for(const b of ds) for(const c of ds) for(const d of ds) {
  if([3,5].some(p=>[a,b,c,d].filter(x=>x%p===0).length===1)) continue;
  const pair=[3,5].reduce((x,p)=>a%p===0 && b%p===0 && c%p && d%p?x*p:x,1);
  let xCount=0;
  for(let x=0;x<15;x+=15/a) {
    let yCount=0;
    for(let y=0;y<15;y+=15/b) {
      let zCount=0;
      for(let z=0;z<15;z+=15/c)
        if((x+y+z)%(15/d)===0) zCount++;
      if(zCount) {
        check(zCount===gcd(c,d)); yCount++;
      }
    }
    check(yCount===b/pair);
    xCount++;
  }
  check(xCount===a); counts.grids++;
}

// Lemma (16)-(17) using direct sums and gcd, without a valuation formula.
counts.fermatRows=0;
counts.fermatLengths=0;
for(let N=3;N<=150001;N+=2) {
  let n=N, div=1, sigma=1;
  const rows=[];
  for(let p=3;n>1;p+=2) {
    if(p*p>n) p=n;
    if(n%p) continue;
    let T=1, S=1, len=1;
    do { T*=p; S+=T; n/=p; len++; } while(n%p===0);
    div*=len; sigma*=S;
    rows.push({p,T,S,len});
  }
  if(sigma%4===0) continue;
  const q=rows.at(-1).p, D=N/gcd(N,sigma);
  for(const {p,T,S,len} of rows) {
    if((p-1)&(p-2)) continue;
    check(BigInt(T)<=BigInt(D)*BigInt(div)*BigInt(q+1));
    counts.fermatRows++;
    if(S%q) continue;
    for(let j=2;j<=len;j++) if(len%j===0) {
      check(BigInt(q)<(2n*BigInt(p)*BigInt(D)*BigInt(div))**BigInt(j));
      counts.fermatLengths++;
    }
  }
}
console.log(JSON.stringify(counts));

