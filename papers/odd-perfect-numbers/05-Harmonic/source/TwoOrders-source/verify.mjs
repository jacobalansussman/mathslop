// Run with node verify.mjs. Checks selected algebra, not the height input.
// Integer coefficients are stored in ascending order. The larger
// evaluations at +/-2 use BigInt. Finite fields use small primes.
function verify() {
  const totals = {pairs:0, remainders:0, outer:0, mod4:0, offsets:0, substitutions:0};
  const check = x => { if (!x) throw Error("Identity failed"); };
  const trim = f => {
    while (f.length && !f[f.length-1]) f.pop();
    return f;
  };
  const mono = i => Array(i).fill(0).concat(1);
  const scale = (a,c) => a.map(t=>t*c);
  const add = (a,b,c=1) => trim(Array.from({length:Math.max(a.length,b.length)},
    (_,i)=>(a[i]||0)+c*(b[i]||0)));
  const mul = (a,b) => {
    let u = Array(a.length+b.length).fill(0);
    a.forEach((x,i)=>{if(x) b.forEach((y,j)=>{u[i+j]+=x*y;});});
    return trim(u);
  };
  const compose = (a,n,c=1) => {
    let u=Array(a.length*n).fill(0);
    a.forEach((z,i)=>{u[n*i]=z*c**i;});
    return trim(u);
  };
  const series = (n,d=1) => Array.from({length:n*d+1},(_,i)=>+(i%d===0));
  const evalAt = (a,z) => a.reduceRight((b,t)=>b*BigInt(z)+BigInt(t),0n);
  const same = (a,b) => check(!add(a,b,-1).length);
  const reduce = (a,p) => trim(a.map(t=>(t%p+p)%p));
  function divrem(a,b,p=0) {
    let q=Array(a.length).fill(0), f=a.slice();
    if(!b.length) throw Error("zero divisor");
    let inv=1;
    if(p) { while(inv*b.at(-1)%p !== 1) ++inv; }
    else check(b.at(-1)===1);
    while(f.length>=b.length){
      let d=f.length-b.length, c=f.at(-1)*inv;
      q[d]=c;
      b.forEach((t,i)=>{ f[i+d]-=c*t; });
      f=p?reduce(f,p):trim(f);
    }
    return [trim(q),f];
  }
  function gcdDeg(a,b,p) {
    while (b.length) [a,b]=[b,divrem(a,b,p)[1]];
    return a.length-1;
  }
  function testOffset(A,R,a,b) {
    for(let d of [a,b]) for(let i of [1,d-1])
      for(let c of (a===3?[-1,1]:[-3,-1,1,3])) {
        let f=add(compose(A,d),mul(mono(i),compose(R,d)),c);
        let fp=f.map((x,k)=>x*k).slice(1);
        for(let p of [2,3,5,7,11,13]) {
          let m=gcdDeg(reduce(f,p),reduce(fp,p),p);
          check(3*m < 2*(f.length-1));
          if (d%p===0 || c%p===0) check(!m);
          if (p===3) check(2*m < f.length-1);
          ++totals.offsets;
        }
      }
  }
  function pair(a,b) {
    let [A,rem]=divrem(series(b-1,a),series(b-1));
    check(!rem.length);
    let phi=(a-1)*(b-1);
    check(A.length===phi+1 && A[0]===1 && A[1]===-1 && A[2]===0);
    same(mul(A,compose(A,1,-1)),compose(A,2));
    check(2**a+1<=3*(2**(a-1)-1));
    for(let D of [1,a,b,a*b]) for(let [u,h] of [[0,1],[1,2],[2,3]]) {
      const r=5n, T=3n;
      let U=r**BigInt(u)*T**BigInt(h);
      let W=r**BigInt(u*D)*T**BigInt(h*D);
      check(W===U**BigInt(D) && (-U)**BigInt(D)===-W);
      ++totals.substitutions;
    }
    ++totals.pairs;
    for(let l=0;l<=a+b-2;++l){
      let k=phi+l, R=divrem(mono(k),A)[1];
      check(R.every(Number.isSafeInteger));
      if(l<a-1) {
        same(R,add(mono(k),mul(A,series(l)),-1));
        check(R.length===phi && R[0]===-1 && R.at(-1)===1);
        check(evalAt(R,1)===BigInt(-l));
      } else if(l<b) {
        let i=l-a+1;
        same(R,scale(mul(mono(i),series(a-2,b)),-1));
        check(evalAt(R,1)===BigInt(1-a));
        if(i%2){
          let f=add(A,R);
          check(evalAt(f,1)===BigInt(2-a));
          for(let sign of [1,-1]) {
            let diff=add(compose(f,2,sign),mul(f,compose(f,1,-1)),-1);
            let first=diff.findIndex(x=>x%4!==0);
            check(first===(sign===-1 || i===1 ? 2:i+1));
            ++totals.mod4;
          }
        }
      } else {
        let i=a+b-2-l;
        same(mul(mono(i+1),R),add([1],mul(series(i),A),-1));
        check(R.length===phi && R[0]===1 && R.at(-1)===-1);
        check(evalAt(R,1)===BigInt(-i));
        if(!i) check(add(A,R)[0]===2 && add(A,R)[1]===-1);
      }
      ++totals.remainders;
      if(evalAt(R,1)%2n!==0n) continue;
      if(l<a-1 || l>=b) for(let z of [-2,2]){
        let y=evalAt(R,z), t=evalAt(A,z);
        check(t>16n && 5n*(y<0n?-y:y)>t);
        check(y*BigInt(z*R.at(-1))>0n);
        ++totals.outer;
      }
      if([15,21,35].includes(a*b) && [0,a-1,a,a+b-2].includes(l))
        testOffset(A,R,a,b);
    }
  }
  const primes=[3,5,7,11,13,17,19,23,29,31];
  for(let a of primes) for(let b of primes) if(a<b) pair(a,b);
  return totals;
}
console.log(verify());
