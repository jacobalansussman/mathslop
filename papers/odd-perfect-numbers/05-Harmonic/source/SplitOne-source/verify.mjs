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
function product(a,b,r) {
  const s=Array(a.length+b.length-1).fill(0n);
  a.forEach((x,i)=>b.forEach((y,j)=>{
    s[i+j]+=x*y*(i%2 && j%2 ? BigInt(r):1n);
  }));
  return s;
}

// Work with residues (ascending coefficient order) for the local tests.
function mod(a,p) { return (a%p+p)%p; }
function trim(a) {
  while(a.length && !a.at(-1)) a.pop();
  return a;
}
function rem(a,b,p) {
  a=trim(a.slice());
  let inv=1;
  while(inv<p && inv*b.at(-1)%p!==1) inv++;
  check(inv<p);
  while(a.length>=b.length) {
    const u=inv*a.at(-1)%p, delta=a.length-b.length;
    for(let i=0;i<b.length;i++)
      a[i+delta]=mod(a[i+delta]-u*b[i],p);
    trim(a);
  }
  return a;
}
function gcdDegree(a,b,p) {
  a=trim(a.slice()); b=trim(b.slice());
  while(b.length) [a,b]=[b,rem(a,b,p)];
  return a.length-1;
}
function multiply(a,b,p) {
  const out=Array(a.length+b.length-1).fill(0);
  for(let i=0;i<a.length;i++) for(let j=0;j<b.length;j++)
    out[i+j]=mod(out[i+j]+a[i]*b[j],p);
  return out;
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
const counts={signed:0,exceptional:0,mod3:0,base:0,partialPowers:0,normalizations:0};
for(const r of [13,17,29,37,41,53,61,73,89,97,101,109,113]) {
  for(const n of [1,5,7,11,13,17,19,35,55,77,85,119]) {
    if(n%r===0 || n*r>1600) continue;
    for(const sign of [1,-1]) {
      const G=split(r,n,sign), s=G.length-1;
      for(let j=0;j<3;j++)
        check(G.some((x,i)=>i%3===j && x%3n!==0n));
      counts.signed++;
      if(s%3===1) counts.exceptional++;
      if(n*r>350) continue;
      const A=split(r,3*n,sign*character(r)[3%r]), GG=product(G,G,r);
      check(A.every((x,i)=>(x-GG[i])%3n===0n));
      counts.mod3++;
    }
  }
}

for(const r of [13,29,37,41,53,61,73,97]) for(const n of [1,3,5,7,11,15,21,35]) {
  if(n*r>550) continue;
  const a=(r-1)/2, P=phi(n), d=P.length-1;
  let D=[1];
  for(let j=1;j<=a;j++) D=multiply(D,P,r);
  const B=split(r,n,1).reverse();
  check(B.length===2*a*d+1);
  check(D.every((v,i)=>v===mod(Number(B[2*i]%BigInt(r)),r)));
  let R=[1];
  for(let j=0;j<r*n;j++) {
    if(j>=a*d) for(const sign of [1,-1]) {
      const H=D.map((v,i)=>mod(v+sign*(R[i]||0),r));
      if(!H[0]) continue;
      const deriv=H.map((v,i)=>mod((i-j)*v,r));
      check(deriv.some(Boolean));
      const g=gcdDegree(H,deriv,r);
      check(g<=d && g<a*d/2);
      counts.base++;
      for(let p=3;p<=a;p+=2) {
        if(a%p || Array.from({length:p-2},(_,i)=>i+2).some(i=>p%i===0)) continue;
        check(g<a*d/p);
        counts.partialPowers++;
      }
    }
    R=rem([0,...R],D,r);
  }
  check(R.length===1 && R[0]===1);
}
for(let h=2;h<=24;h+=2) for(let u=1;u<h;u+=2) {
  if(Array.from({length:u-1},(_,i)=>i+2).some(i=>h%i===0 && u%i===0)) continue;
  for(const D of [1,3,5,7,9,15,21,25]) {
    const b=h*D/2;
    for(let v=1;v<=b;v++) if(b%v===0) for(const j of [1,2,7,101]) {
      const w=u+h*j, c=(u*D-1)/2%v;
      const z=((u*D-1)/2-c)/v+j*(b/v);
      check(z===Math.floor((w*D-1)/(2*v)));
      check(2*(c+v*z)+1===w*D);
      counts.normalizations++;
    }
  }
}
console.log(counts);
