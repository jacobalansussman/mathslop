// Run with node verify.mjs. Checks selected algebra, not the height input.
// Coefficients ascend in degree. Use BigInt for arithmetic in Z[sqrt(5)]
// and small residues for polynomial tests in characteristic p and modulo 4.
function verify() {
  const totals = {mixed:0, local:0, split:0, common:0};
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
  // Encode a + b sqrt(5) as [a,b].
  const pair = (a,b=0)=>[BigInt(a),BigInt(b)];
  const prod = ([a,b],[c,d])=>[a*c+5n*b*d,a*d+b*c];
  const conjugate = f=>f.map(([a,b])=>[a,-b]);
  function division(f,g) {
    let u=f.slice(), v=[];
    check(g.at(-1)[0]===1n && g.at(-1)[1]===0n);
    for(let j=f.length-g.length;j>=0;--j) {
      v[j]=u.at(-1);
      g.forEach((a,t)=>{
        let [b,c]=prod(a,v[j]);
        u[t+j]=[u[t+j][0]-b,u[t+j][1]-c];
      });
      u.pop();
    }
    return [v,u];
  }
  const isZero = u=>u.every(([a,b])=>a===0n && b===0n);
  function extend(A,p,split) {
    let g=split && [2,3].includes(p%5)?conjugate(A):A;
    let [v,u]=division(Array.from({length:(A.length-1)*p+1},
      (_,i)=>i%p?pair(0):A[i/p]),g);
    check(isZero(u));
    return v;
  }
  function scaled(a,n,split) {
    let w=prod(a,split?pair(5n**BigInt(Math.floor(n/2))):pair(1));
    if(split && n%2) w=prod(w,pair(0,1));
    check(w[1]===0n);
    return w[0];
  }
  const small = (a,p)=>Number((a%BigInt(p)+BigInt(p))%BigInt(p));
  function mixed(F,d,i) {
    let f=F.map(a=>small(a,4)),g=mul(f,compose(f,1,-1));
    let offset=g.filter((a,k)=>k%d===i && a%4!==0);
    check(offset.length>0 && offset.every(a=>a%2===0));
    for(let eta of [1,-1]){
      check(reduce(add(g,compose(f,2,eta),-1),4).length>0);
      ++totals.mixed;
    }
  }
  function local(F,f,n,d,Q,m,split) {
    for (let p of [2,3,5,7,11,13]) {
      if(Q%p===0 && m%p===0) continue;
      let z=split && p===5?f.map(a=>small(a[0],p)):F.map(a=>small(a,p));
      check(z.at(-1)!==0);
      let v=gcdDeg(z,reduce(z.map((a,i)=>a*i).slice(1),p),p);
      check(v<=2*n-1 && 3*v<2*d*n);
      if(p===3) check(2*v<d*n);
      if(d%p===0 || Q%p===0) check(v===0);
      if(split && p===5){
        check(v<=n+n/2-1 && 2*v<d*n);
        ++totals.split;
      }
      ++totals.local;
    }
  }
  function test(A,m,d,split) {
    let n=A.length-1;
    for (let k of new Set([n,n+1,m-2,m-1])) {
      let R=division(mono(k).map(t=>pair(t)),A)[1];
      for(let i=1;i<d;i++) {
        if(split && (k+i)%2) continue;
        for(let Q of [1,-1,3,-7]){
          if(split && Q%5===0) continue;
          let f=Array(n*d+1).fill(pair(0));
          A.forEach((a,t)=>{f[t*d]=a;});
          R.forEach((a,t)=>{f[t*d+i]=prod(a,pair(Q));});
          let F=f.map((a,t)=>scaled(a,t,split));
          check(F[0]===1n && F.at(-1)%2n!==0n);
          mixed(F,d,i);
          local(F,f,n,d,Q,m,split);
        }
      }
    }
  }
  const start=[pair(1),pair(0,1),pair(3),pair(0,1),pair(1)];
  function phi(ps){
    return ps.reduce((A,p)=>extend(A,p,false),[pair(-1),pair(1)]);
  }
  for(let ps of [[3],[5],[3,5],[3,7],[5,7],[3,5,7],[3,5,11]]) {
    let m=ps.reduce((x,y)=>x*y), A=phi(ps);
    test(A,m,ps[0],false);
    if(m%5===0){
      let B=ps.filter(p=>p!==5).reduce((B,p)=>extend(B,p,true),start);
      for(let C of [B,conjugate(B)]) {
        let g=Array(2*C.length-1).fill(0n);
        C.forEach((a,k)=>C.forEach((b,l)=>{
          let t=prod(a,b);
          g[k+l]+=(l%2?-1n:1n)*t[0];
        }));
        check(g.every((c,k)=>c===(k%2?0n:A[k/2][0])));
        test(C,m,ps[0],true);
      }
    }
  }
  // Examples of (3). Test actual roots of the scaled cyclotomic
  // polynomial modulo p where p divides the squarefree conductor.
  for(let [p,d] of [[19,3],[37,3],[101,5]]){
    let A=phi([p,d]).map(c=>small(c[0],p));
    let ev=(f,t)=>f.reduceRight((b,x)=>(b*t+x)%p,0);
    for(let z=1;z<p;++z) {
      let t=Number(BigInt(z)**BigInt(d)%BigInt(p));
      if(ev(A,t))continue;
      for(let k of [A.length-1,A.length,p*d-1]){
        let R=divrem(mono(k),A,p)[1];
        for(let sign of [-1,1]) {
          let u=sign*z*ev(R,t);
          check((1+u+p*p)%p!==1);
          check(BigInt((u%p+p)%p)===(BigInt(p+sign*z)*BigInt(t)**BigInt(k))%BigInt(p));
          ++totals.common;
        }
      }
    }
  }
  check(totals.common>0);
  return totals;
}
console.log(verify());
