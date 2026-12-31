// Run with node verify.mjs. Adapted from LargeFactor-source/verify.mjs.
// Arrays go from the leading coefficient to the constant term.
function verify() {
  const limit=211, factors=[];
  const counts={pairs:0,positions:0,signs:0,overlap:0,away:0};
  const check=ok=>{if(!ok)throw Error("arithmetic check failed");};
  for(let p=2;p<=limit;p++)if(!factors[p])
    for(let j=p;j<=limit;j+=p)(factors[j]??=[]).push(p);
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

  function power(A,R,t,n,off,p) {
    // A necessary condition for g=h^(p-1) is g h=h(z^p), h(0)=1.
    let d=n;
    while(d && (A[d]+t*R[d+off])%p===0) --d;
    check(d>0);
    if (d%(p-1)) return false;
    const b=d/(p-1), h=[1];
    // Both g h and h(z^p) have degree at most p*b. Earlier rejection suffices.
    const stop=Math.min(n,p*b);
    for(let j=1;j<=stop;j++) {
      let x=j%p ? 0:h[j/p];
      let left=Math.max(1,j-b), u=0, v=0;
      for(let i=left;i<=j;i++) {
        u+=h[j-i]*A[i];
        v+=h[j-i]*R[off+i];
      }
      x=(x-u-t*v)%p;
      if(j<=b) h.push(x);
      else if(x) return false;
    }
    return true;
  }


  for(const [M,L] of [[15,31],[21,43],[15,61],[35,71],[15,211]]){
    check((L-1)%M===0 && factors[L][0]===L);
    const B=cyclotomic(factors[M]), A=cyclotomic([...factors[M],L]);
    const t=B.length-1, n=A.length-1;
    check(n===t*(L-1) && n<=1680);
    counts.pairs++;
    let C=Array(t+1).fill(0);
    C[t]=1;
    for(let s=0;s<M;s++){
      counts.positions++;
      const R=Array(n+1).fill(0);
      for(let i=1;i<=t;i++)R[n-(t-i)*L]=C[i];
      for(const a of [1,-1]){
        if(modFour(A,R,a,n,0))throw Error("sign "+[M,L,s,a]);
        counts.signs+=2;
      }
      for(const p of factors[L-1])if(p!==2)for(let a=1;a<p;a++){
        if(power(A,R,a,n,0,p))throw Error("power "+[M,L,s,a,p]);
        if(M%p===0)counts.overlap++;else counts.away++;
      }
      C.shift();C.push(0);
      const lead=C[0];
      for(let i=0;i<=t;i++){C[i]-=lead*B[i];check(Math.abs(C[i])<=1000);}
    }
    check(C[t]===1 && C.slice(0,t).every(x=>!x));
  }
  return counts;
}
console.log(verify());
