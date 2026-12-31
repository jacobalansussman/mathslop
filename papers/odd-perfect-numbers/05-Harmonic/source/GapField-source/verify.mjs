// Run with node verify.mjs. No dependencies.
// Coefficient arrays start at the leading term, except in traces().
const check=ok=>{if(!ok) throw Error("check failed");};
function cyclotomic(ps) {
  let A=[1,-1]; // Phi_1 with leading term first
  for(const p of ps) {
    // Divide Phi_n(z^p) by Phi_n(z) for p not dividing n.
    const d=(A.length-1)*(p-1), B=Array(d+A.length).fill(0);
    A.forEach((x,i)=>{ B[p*i]=x; });
    for(let i=0;i<=d;i++) {
      check(Math.abs(B[i])<=1000);
      for(let j=1;j<A.length;j++) B[i+j]-=B[i]*A[j];
    }
    check(B.slice(d+1).every(x=>x===0));
    A=B.slice(0,d+1);
  }
  check(A[0]===1 && A.at(-1)===1 && A.reduce((x,y)=>x+y)===1);
  return A;
}

function modFour(A,R,t,n,off) {
  const g=i=>A[i]+t*R[i+off];
  let plus=true, minus=true;
  for(let k=1;k<=n;k++) {
    let a=(k%2?-1:1)*g(k)**2;
    // Pair the off-diagonal terms. Their signs agree modulo 4 after doubling.
    for(let j=Math.max(0,2*k-n);j<k;j++) a+=2*g(j)*g(2*k-j);
    if((a-g(k))%4) plus=false;
    if((a-(k%2?-1:1)*g(k))%4) minus=false;
    if(!plus && !minus) return false;
  }
  return true;
}


// Recover the unique possible monic n-th root by its top
// coefficients. Only n prime and different from p needs to be tested.
function isPower(f,n,p) {
  const d=(f.length-1)/n;
  check(Number.isInteger(d) && n%p!==0 && f[0]===1);
  let inv=1;
  while(inv*n%p!==1) ++inv;
  function product(a,b,k) {
    const c=Array(Math.min(k+1,a.length+b.length-1)).fill(0);
    for(let i=0;i<a.length;i++)
      for(let j=0;j<b.length && i+j<c.length;j++)
        c[i+j]=(c[i+j]+a[i]*b[j])%p;
    return c;
  }
  const h=[1];
  function power(k) {
    let a=h,c=[1];
    for(let e=n;e>0;e=Math.floor(e/2)) {
      if(e%2) c=product(c,a,k);
      if(e>=2) a=product(a,a,k);
    }
    return c;
  }
  for(let i=1;i<=d;i++)
    h.push((f[i]-(power(i)[i]??0))*inv%p);
  return power(d*n).every((c,i)=>(f[i]-c)%p===0);
}

// BigInt power traces in Z[z]/(f). Compute the Newton sums of z,
// then reduce each power of G by monic long division.
function traces(f,G) {
  const t=f.length-1, T=[BigInt(t)];
  for(let i=1;i<=t;i++) {
    let s=-BigInt(i)*f[i];
    for(let j=1;j<i;j++) s-=T[i-j]*f[j];
    T.push(s);
  }
  const g=G.slice().reverse(), out=[];
  let h=Array(t).fill(0n);
  h[0]=1n;
  for(let b=1;b<=t;b++) {
    const w=Array(2*t).fill(0n);
    h.forEach((x,i)=>g.forEach((y,j)=>{w[i+j]+=x*y;}));
    for(let i=w.length-1;i>=t;i--)
      for(let j=1;j<=t;j++) w[i-j]-=w[i]*f[j];
    h=w.slice(0,t);
    out.push(h.reduce((s,x,i)=>s+x*T[i],0n));
  }
  return out;
}
function primeFactors(n) {
  const ps=[];
  for(let p=2;p<=n;p++) if(n%p===0) {
    ps.push(p);
    do { n/=p; } while(n%p===0);
  }
  return ps;
}
const counts={orders:0,positions:0,signs:0,powers:0,traces:0};
for(let m=15;m<=115;m+=2) {
  const ps=primeFactors(m);
  if(ps.length<2 || ps.some(p=>m%(p*p)===0)) continue;
  counts.orders++;
  const A=cyclotomic(ps), t=A.length-1, ns=primeFactors(t);
  const R=A.map(()=>0), previous=[];
  R[0]=1;
  for(let k=t;k<=m;k++) {
    if(k>t) {R.shift(); R.push(0);}
    const c=R[0];
    for(let i=0;i<=t;i++) {
      R[i]-=c*A[i];
      check(Math.abs(R[i])<=1000);
    }
    if(k===m) {
      check(R[t]===1 && R.slice(0,t).every(x=>x===0));
      break;
    }
    counts.positions++;
    const J=R.findIndex(x=>x!==0);
    check(J>=1);
    if(J>=3) for(const s of [-1,1]) {
      check(!modFour(A,R,s,t,0));
      counts.signs+=2;
    }
    if(J>=2) for(const p of ps) for(let l=1;l<p;l++) {
      const f=A.map((a,i)=>(a+l*R[i])%p);
      for(const n of ns) if(n!==p) {
        check(!isPower(f,n,p));
        counts.powers++;
      }
    }
    if(t<=24) {
      const a=A.map(BigInt), r=R.map(BigInt);
      const Q=a.reduce((s,c)=>3n*s+c,0n);
      for(const s of [-1n,1n]) {
        const f=a.map((c,i)=>c+s*Q*r[i]);
        for(const prev of [r.map(()=>0n),...previous]) {
          const G=prev.map((c,i)=>c-s*r[i]);
          const U=traces(f,G), V=traces(a,G);
          U.forEach((u,i)=>{
            check((u-V[i])%Q===0n);
            const b=BigInt(t)*2n**BigInt(i+1);
            check(-b<=V[i] && V[i]<=b);
            counts.traces++;
          });
        }
      }
      previous.push(r);
    }
  }
}
check(isPower([1,2,1],2,3) && isPower([1,0,3,0,3,0,1],3,5));
console.log(JSON.stringify(counts));
