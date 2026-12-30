// Run with node verify.mjs. No dependencies.
// Tests of elementary inputs to Quadratic.md, not proofs of its hypotheses.
function check(ok, label) { if (!ok) throw new Error(label); }
function factors(n) {
  const out = new Map();
  for (let p=2; p*p<=n; ++p) while (n%p===0) {
    out.set(p,(out.get(p)||0)+1); n/=p;
  }
  if (n>1) out.set(n,1);
  return out;
}
function product(arr) { return arr.reduce((a,b)=>a*b,1); }
function squareclass(n) {
  return product([...factors(n)].filter(([,v])=>v%2).map(([p])=>p));
}
function modpow(a,k,p) {
  a%=p; let x=1;
  while(k>0) {
    if(k%2) x=(x*a)%p;
    k=Math.floor(k/2); a=(a*a)%p;
  }
  return x;
}
function signs(ds,p) {
  let tag=0;
  for (let j=0;j<ds.length;j++) {
    const y=modpow(ds[j],(p-1)/2,p);
    check(y===1||y===p-1,"bad prime");
    if(y!==1) tag+=2**j;
  }
  return tag;
}
function parity(n) {
  let r=0; while(n) { r^=n&1; n>>=1; } return r;
}
// Distinct odd roots. The first row uses an actual divisor sum.
// The other two pass through 31 | 5^3-1 and 19 | 7^3-1.
check((5**3-1)%31===0 && (7**3-1)%19===0,"path");
const rows=[(3**3-1)/2,31**2+31+1,19**2+19+1];
const ds=rows.map(squareclass);
const m=2**rows.length;
for(let j=0;j<rows.length;j++) {
  const ok=[...factors(rows[j])].some(([p,v])=>
    p>2 && v===1 && rows.every((a,i)=>i===j || a%p));
  check(ok,"no private prime");
}
const exclude=new Set([2,3,...ds.flatMap(d=>[...factors(d).keys()])]);
// A negative control from an odd imperfect integer: 11^2 has no odd valuations.
check(squareclass((3**5-1)/2)===1,"negative control");
const values=[];
for (const n of [9,14,18,22,26]) {
  const X=Math.exp(Math.log(n)**2);
  const w=Array(m).fill(0), chars=Array(m).fill(0);
  let count=0;
  for(let p=Math.ceil(X);p<=Math.floor(Math.exp(0.5)*X);p++) {
    if(exclude.has(p) || !factors(p).has(p)) continue;
    const tag=signs(ds,p), weight=Math.log(p)/p;
    w[tag]+=weight; count++;
    for (let i=0;i<m;i++) {
      const v=product(ds.filter((_,j)=>i&(1<<j)));
      const y=modpow(v,(p-1)/2,p);
      check(y===1||y===p-1,"character zero");
      const sign=y===1?1:-1;
      check(sign===(parity(tag&i)?-1:1),"tensor character");
      chars[i]+=weight*sign;
    }
  }
  check(count>0,"empty window");
  for(let tag=0;tag<m;tag++) {
    const recovered=chars.reduce((s,u,i)=>s+u*(parity(i&tag)?-1:1),0)/m;
    check(Math.abs(recovered-w[tag])<1e-11,"Fourier inversion");
  }
  const ratio=m*w.reduce((s,u)=>s+u*u,0)/chars[0]**2;
  const parseval=chars.reduce((s,u)=>s+u*u,0)/chars[0]**2;
  check(Math.abs(parseval-ratio)<1e-11 && ratio>=1-1e-11 && ratio<=m+1e-11,"norm");
  values.push({n,count,ratio});
}
// In rank two enumerate residue embeddings with units and additive shears.
// At the diagonal threshold the zero-weight coordinate reads the quotient.
let tests=0;
for(let n=1;n<=3;n++) {
  const z=2**n;
  for(let u=1;u<z;u+=2) for(let v=1;v<z;v+=2)
    for(let s=0;s<z;s++) {
      const points=[];
      for(let a=0;a<z;a++) for(let b=0;b<z;b++)
        points.push([a,b,(u*a+s*b)%z,(v*b)%z]);
      for(const [a,b,c,d] of points) for(const [A,B,C,D] of points) {
        check((b===B)===(d===D),"quotient changed");
        check((a===A && b===B)===(c===C && d===D),"equality changed");
        tests++;
      }
    }
}
// Off-diagonal high digit equality can change under a unit.
check(Math.floor(0/2)===Math.floor(1/2) &&
      Math.floor(0/2)!==Math.floor((3*1%4)/2),"carry");
console.log(JSON.stringify({rows,ds,values,tests},null,2));
