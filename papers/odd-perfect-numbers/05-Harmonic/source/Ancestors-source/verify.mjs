// Run with node verify.mjs. No external dependencies.
const check=ok=>{if(!ok) throw Error("check failed");};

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
function phi(n) {
  if(n===1) return [-1,1];
  const ps=factors(n), d=ps.reduce((v,p)=>v*(p-1),1);
  const A=[1], sums=[0];
  for(let i=1;i<=d;i++) {
    sums[i]=ps.reduce((v,p)=>v*(i%p ? -1:p-1),1);
    let c=0;
    for(let j=1;j<=i;j++) c-=sums[j]*A[i-j];
    check(c%i===0); A.push(c/i);
  }
  return A.reverse();
}

// Test the first labels before raising Z to an auxiliary power.
const counts={ordinary:0,split:0,graphs:0,deletions:0,lifting:0};
function evaluate(a,x) {
  return a.reduceRight((t,c)=>t*x+BigInt(c),0n);
}
function evaluateSigned(a,r,k) {
  // a is reciprocal of even degree and k is odd, argument r^(k/2).
  return a.reduce((v,x,i)=>v+x*BigInt(r)**BigInt((i*k+(i%2))/2),0n);
}
for (const r of [7,11,13,19,23,29,37,41]) {
  for (const d of [1,2,3,5,6,7,11,13,15,21,35]) {
    if(d%2===0 && r%4!==1) continue;
    const A=phi(d), D=evaluate(A,BigInt(r));
    check(D>2n**BigInt(A.length-1));
    for(const P of [17,19,23]) {
      const v=evaluate(A,BigInt(r)**BigInt(P));
      check(v===D*evaluate(phi(d*P),BigInt(r)));
      counts.ordinary++;
    }
  }
}
for(const r of [13,29,37]) for(const n of [1,3,5]) {
  for(const k of [1,3]) for(const sign of [1,-1]) for(const P of [7,11]) {
    const a=split(r,n,sign);
    const D=evaluateSigned(split(r,n,sign*character(r)[P%r]),r,k);
    check(D>2n**BigInt(a.length-1));
    check(evaluateSigned(a,r,k*P)===D*evaluateSigned(split(r,n*P,sign),r,k));
    counts.split++;
  }
}

function reaches(m,seeds,reverse) {
  const seen=new Set(seeds);
  for(const i of seen) for(let j=0;j<m.length;j++)
    if(reverse ? m[j][i] : m[i][j]) seen.add(j);
  return seen.size===m.length;
}
function det(a) {
  if(!a.length) return 1;
  return a[0].reduce((s,x,i)=>s+(i%2 ? -1:1)*x*
    det(a.slice(1).map(row=>row.filter((_,j)=>i!==j))),0);
}

// Enumerate possible internal multiplicities for 2 to 4 vertices.
// Index zero is q. The first set is a prefix by relabeling.
for(let n=2;n<=4;n++) for(let f=1;f<=n;f++) {
  const I=Array.from({length:n},(_,i)=>i);
  const m=I.map(()=>I.map(()=>0));
  const pairs=I.flatMap(i=>I.filter(j=>i!==j && (i>=f || j>=f)).map(j=>[i,j]));
  function visit(t) {
    if(t<pairs.length) {
      const [i,j]=pairs[t];
      for(let x=0;x<=(i<f?1:2);x++) {m[i][j]=x;visit(t+1);}
      return;
    }
    const a=I.map(j=>(j<f?1:0)+I.reduce((z,i)=>z+m[i][j],0));
    if(a[0]<=1 || a.includes(0) || a.filter(x=>x%2).length>1) return;
    if(!reaches(m,I.slice(0,f),false)||!reaches(m,[0],true)) return;
    const del=I.find(i=>i<f && a[i]===1);
    const J=I.filter(i=>i!==del);
    const cut=J.map(i=>J.map(j=>m[i][j]));
    const deficit=[];
    for(let j=0;j<J.length;j++) {
      let sum=0;
      for(const row of cut) sum+=row[j];
      check(sum>0 && sum<=a[J[j]]);
      if(sum<a[J[j]]) deficit.push(j);
    }
    check(reaches(cut,deficit,false));
    check(det(J.map(i=>J.map(j=>i===j?a[i]:-m[i][j])))>0);
    counts.graphs++;
    if(del!==undefined) counts.deletions++;
  }
  visit(0);
}
function valuation(x,p) {
  let v=0;
  check(x>0n);
  while(x%p===0n) { v++; x/=p; }
  return v;
}
for(const r of [7n,11n,13n,19n,29n,37n,41n]) {
  for(let p=3n;p<=401n;p+=2n) {
    let prime=true;
    for(let f=3n;f*f<=p;f+=2n) if(p%f===0n) prime=false;
    if(!prime || p===r) continue;
    const cost=valuation(p**(r-1n)-1n,r);
    let s=1n;
    for(let n=2n;n<=100n;n++) {
      s=s*p+1n;
      if(s%r) continue;
      check(valuation(s,r)<=cost+valuation(n,r));
      counts.lifting++;
    }
  }
}
console.log(counts);
