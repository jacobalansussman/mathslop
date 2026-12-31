// Run with node verify.mjs. No third-party dependencies.
// Strengthened rerun of Conductor-source/verify.mjs, allowing zeros at the origin.
// All arithmetic is integral. Arrays for the two tests run from the
// leading coefficient to the constant (the reversed polynomial).
function verify(limit=1155) {
  const primes=[], factors=[];
  const counts={conductors:0, unshifted:0, shifted:0, mod4:0, powers:0, extra:0};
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

  for(let m=3;m<=limit;m+=2) {
    if(factors[m].length<3 || factors[m].some(p=>m%(p*p)===0)) continue;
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
      const shifted=R.reduce((x,y)=>x+y)%2===0;
      if(shifted) {
        ++counts.shifted;
        off=0;
      } else {
        if(!R[N] || Math.abs(R[off])!==1) continue;
        ++counts.unshifted;
      }
      const base=shifted?A:zero, n=N-off;
      for(const t of shifted?[1,-1]:[R[off]]) {
        if(modFour(base,R,t,n,off)) throw Error("mod4 "+[m,k,t]);
        counts.mod4+=2;
      }
      for(const p of primes) {
        if(p>n+1) break;
        if(p===2) continue;
        if(n%(p-1)){
          // Constant coefficient must vanish. The shifted case has at most one residue.
          let t=R[off];
          if(shifted){
            const a=R[N]%p;
            if(!a) continue;
            let x=a, y=p, u=1, v=0;
            while(y){const q=Math.trunc(x/y);[x,y]=[y,x-q*y];[u,v]=[v,u-q*v];}
            t=(-u*x)%p;
            check(Math.abs(t)<p && (1+t*R[N])%p===0);
          } else if (R[N]%p) continue;
          if(power(base,R,t,n,off,p)) throw Error("extra "+[m,k,t,p]);
          ++counts.extra;
          continue;
        }
        const first=shifted?1:R[off], last=shifted?p-1:first;
        for(let t=first;t<=last;t++) {
          if(power(base,R,t,n,off,p)) throw Error("power "+[m,k,t,p]);
          ++counts.powers;
        }
      }
    }
  }
  return counts;
}
console.log(verify());
