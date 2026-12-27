"use strict";
// Run with node ore-check.js. No dependencies.
// F4 = F2[a]/(a^2+a+1). The operator t acts by B times Frobenius.
// B is the direct sum of binary nilpotent and unipotent Jordan blocks.
// Lengths are F2 ranks divided by the F2 dimension of the source.
const check=(b,s)=>{if(!b)throw Error(s)};
const prod=(x,y)=>(((x&1)?y:0)^((x&2)?((y<<1)^((y&2)?7:0)):0));
const conj=x=>prod(x,x);
function* spaces(d) {
  // One reduced basis for each left F4-subspace.
  for(let piv=0;piv<(1<<d);piv++) {
    const base=[],free=[];
    for(let i=0;i<d;i++)if(piv>>i&1) {
      for(let j=i+1;j<d;j++)if(!(piv>>j&1)) free.push([base.length,j]);
      base.push(1<<(2*i));
    }
    for(let m=0;m<4**free.length;m++){
      const h=base.slice();
      free.forEach(([r,j],k)=>{h[r]|=((m>>(2*k))&3)<<(2*j)});
      yield h;
    }
  }
}
const all=Array.from({length:6},(_,d)=>Array.from(spaces(d)));
function rank(rows) {
  const a=[];
  let n=0;
  for(let v of rows)while(v) {
    const j=31-Math.clz32(v);
    if(a[j])v^=a[j]; else{a[j]=v;n++;break}
  }
  return n;
}
function experiment(types,d) {
  let n=0;
  const blocks=types.map(([e,size])=>{const off=n;n+=size;return {e,size,off}});
  const T=v=>{
    const out=[];
    for(const {e,size,off} of blocks)for(let i=0;i<size;i++) {
      out.push(conj((e?v[off+i]:0)^(i?v[off+i-1]:0)));
    }
    return out;
  };
  const basis=Array.from({length:2*n},(_,i)=>Array.from({length:n},(_,j)=>i>>1===j?1<<(i&1):0));
  const polys=basis.map(v=>{
    const powers=[v];
    for(let i=0;i<d;i++)powers.push(T(powers[i]));
    return powers;
  });
  const slots=[];
  let used=0;
  for(const e of [0,1]) {
    // q=t or q=t^2+1. In the second case R/Rq is M2(F2).
    const m=e+1;
    const counts=[0];
    for(let j=1;j<=n+1;j++){
      const diff=blocks.filter(b=>b.e===e).reduce((s,b)=>
        s+Math.min(b.size,m*j)-Math.min(b.size,m*(j-1)),0);
      counts.push(Math.floor(d*diff/(m*n)));
    }
    for(let j=1;j<=n;j++)for(let k=counts[j+1];k<counts[j];k++){
      const axes=[];
      for(const b of blocks)if(b.e===e)
        for(let i=0;i<Math.min(b.size,j*m);i++)axes.push(b.off+i);
      slots.push({at:used,len:j*m,axes,e,j});
      used+=m*j;
    }
  }
  check(used<=d,"width");
  if(used<d)slots.push({at:used,len:d-used,axes:Array.from({length:n},(_,i)=>i),e:-1});
  const tab=Array.from({length:4**d},(_,w)=>{
    const rows=[];
    for(const {at,len,axes} of slots) for(const coord of axes) {
      let lo=0,hi=0;
      for(let i=0;i<2*n;i++) {
        let val=0;
        for(let j=0;j<len;j++) val^=prod((w>>(2*(at+j)))&3,polys[i][j][coord]);
        lo|=(val&1)<<i;
        hi|=(val>>1)<<i;
      }
      rows.push(lo,hi);
    }
    return rows;
  });
  let tight=0,split=0,mixed=0;
  for(const h of all[d]){
    const r=rank(h.flatMap(w=>tab[w]));
    check(r*d>=2*n*h.length,JSON.stringify({types,d,h,r}));
    if(r*d===2*n*h.length&&r&&r<2*n)tight++;
    if(r%2===1)split++;
    if(used>0&&used<d&&h.some(w=>(w>>(2*used))&&(w%4**used)))mixed++;
  }
  // Check the designated transition on each retained F4 basis vector.
  function rightT(w){
    let out=0;
    for(const {at,len,e,j} of slots)for(let i=0;i<len;i++){
      const a=(w>>(2*(at+i)))&3;
      if(i+1<len)out^=a<<(2*(at+i+1));
      else if(e===1){
        // t^(2j) reduced modulo (t^2+1)^j by the binary binomial formula.
        for(let k=0;k<j;k++)if((k&j)===k)out^=a<<(2*(at+2*k));
      }else if(e===-1)check(!a,"open end");
    }
    return out;
  }
  const tv=polys.map(p=>p[1].reduce((s,c,k)=>s|(c<<(2*k)),0));
  const parity=n=>{let v=0;while(n){v^=1;n&=n-1}return v};
  let tests=0;
  for(let i=0;i<d-(used<d?1:0);i++)for(let a=1;a<=3;a++) {
    const w=a<<(2*i),u=rightT(w);
    tab[u].forEach((row,k)=>tv.forEach((v,l)=>{
      check(((row>>l)&1)===parity(v&tab[w][k]),"transition");
      tests++;
    }));
  }
  return [all[d].length,tight,split,mixed,tests];
}
const models=[
  [[1,1]], [[1,2]], [[1,3]], [[1,4]], [[1,5]],
  [[1,2],[1,1],[0,1]], [[1,3],[0,2]], [[1,1],[1,1],[0,3]],
  [[1,4],[0,1],[0,1]], [[1,3],[1,1],[0,1],[0,1],[0,2]]
];
const total=[0,0,0,0,0];
for(const types of models)for(let d=1;d<=5;d++)
  experiment(types,d).forEach((n,i)=>total[i]+=n);
console.log("Subspaces by width",JSON.stringify(all.slice(1).map(a=>a.length)));
console.log("Tests, proper tight, odd binary rank, mixed basis, transition bits",JSON.stringify(total));
