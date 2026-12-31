// Run with node verify.mjs. No third-party dependencies.
// Check UnitValues section 7. Arrays run from highest to lowest degree.
// The integer inequality is the test. The recorded minimum uses cross-products.
function verify(limit=1155) {
  const primes=[], factors=[];
  const counts={conductors:0, positions:0, minNum:0, minDen:1};
  const check=ok=>{ if(!ok) throw Error("arithmetic check failed"); };
  check(limit===1155);
  for(let p=2;p<=limit;p++) if(!factors[p]) {
    primes.push(p);
    for(let t=p;t<=limit;t+=p) (factors[t]??=[]).push(p);
  }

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

  for(let m=3;m<=limit;m+=2) {
    if(factors[m].length<2 || factors[m].some(p=>m%(p*p)===0)) continue;
    ++counts.conductors;
    const A=cyclotomic(factors[m]), N=A.length-1;
    const zero=Array(N+1).fill(0), R=zero.slice();
    R[0]=1;
    for(let k=N;k<=m;k++) {
      // Multiply by z after the initial step and cancel the leading term.
      if(k!==N) { R.shift(); R.push(0); }
      let c=R[0];
      for(let j=0;j<=N;j++) {
        R[j]-=c*A[j];
        check(Math.abs(R[j])<=1000);
      }
      if(k===m) {
        check(R[N]===1 && R.slice(0,-1).every(x=>x===0));
        continue;
      }
      if(k===N) continue; // excluded analytically
      let off=R.findIndex(x=>x!==0);
      check(off>0 && off<N);
      const orderPhi=factors[m].filter(p=>k%p!==0).reduce((a,p)=>a*(p-1),1);
      check((N-off)*orderPhi>N);
      counts.positions++;
      const num=(N-off)*orderPhi;
      if(!counts.minNum || num*counts.minDen<counts.minNum*N) {
        counts.minNum=num;
        counts.minDen=N;
        counts.at=[m,k,N-off,orderPhi,N];
      }
    }
  }
  return counts;
}
console.log(verify());
