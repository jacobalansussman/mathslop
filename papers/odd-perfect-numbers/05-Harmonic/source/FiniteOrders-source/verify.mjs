// Run with node verify.mjs. No external dependencies.
const check=ok=>{if(!ok) throw Error("check failed");};

// Fixed-point enclosures for c_* in (1). All divisions in this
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
// c_*^5 = tau^5 * 12^6 * 6 pi / 4^5, and pi < 22/7.
check((1000n*tauHi)**5n*12n**6n*6n*22n < (834n*4n*F)**5n*7n);

function factors(n) {
  const ps=[];
  for(let p=2;p<=n;p++) if(n%p===0) {
    ps.push(p);
    do {n/=p;} while(n%p===0);
  }
  return ps;
}
const phi=ps=>ps.reduce((x,p)=>x*(p-1),1);
const counts={variance:0,frequencies:0,remainders:0,descents:0};
function variances(m) {
  const ps=factors(m), t=phi(ps);
  check(ps.reduce((n,p)=>n*p,1)===m);
  const coprime=Array.from({length:m},(_,a)=>Number(ps.every(p=>a%p!==0)));
  let divs=[[1,1]];
  for(const p of ps) divs=divs.concat(divs.map(([d,w])=>[d*p,w*p*(p-2)]));
  check(divs.reduce((s,[d,w])=>s+w/d,0)===t);
  const c=Array(m).fill(0);
  for(let h=1;h<=m;h++) {
    let sum=0, Re=0;
    for(let a=0;a<m;a++) {
      c[a]+=coprime[(a+h-1)%m];
      sum+=(m*c[a]-h*t)**2;
    }
    let rhs=0, square=0;
    for(const [d,w] of divs) {
      const b=m/d, u=h%b;
      rhs+=m*w*u*(b-u);
      if(h%d===0) {
        square+=w;
        // Ramanujan sum via inclusion-exclusion.
        Re+=(factors(b).length%2?-1:1)*d;
      }
    }
    check(sum===rhs && Re**2===square);
    counts.variance++; counts.frequencies++;
  }
}
for(const m of [3,15,21,35,105,165,385,1155]) variances(m);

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
  check(A[0]===1 && A.at(-1)===1 && A.reduce((x,y)=>x+y)===(ps.length===1?ps[0]:1));
  return A;
}


// Descending coefficients, padded to length deg A + 1.
function remainders(ps) {
  const m=ps.reduce((n,p)=>n*p,1), A=cyclotomic(ps), t=phi(ps);
  const rows=[], R=A.map(()=>0);
  R[t]=1;
  for(let k=0;k<m;k++) {
    rows.push(R.slice());
    R.shift(); R.push(0);
    const c=R[0];
    for(let i=0;i<=t;i++) {
      R[i]-=c*A[i];
      check(Math.abs(R[i])<=1000);
    }
  }
  check(R[t]===1 && R.slice(0,t).every(x=>x===0));
  return rows;
}
for(let m=15;m<=385;m+=2) {
  const ps=factors(m);
  if(ps.length<2 || ps.some(p=>m%(p*p)===0)) continue;
  const P=ps.at(-1), t=phi(ps), d=t/(P-1);
  const r0=remainders(ps.slice(0,-1));
  remainders(ps).forEach((R,k)=>{
    const J=R.findIndex(x=>x!==0);
    counts.remainders++;
    if(J<=d) return;
    const a=k%P, H=r0[(k-a)/P];
    const J0=H.findIndex(x=>x!==0);
    check(J===P*J0-d-a);
    for(let i=0;i<=t;i++) {
      const e=t-i-a;
      check(R[i]===(e>=0 && e%P===0 ? H[d-e/P]:0));
    }
    counts.descents++;
  });
}
console.log(JSON.stringify(counts));
