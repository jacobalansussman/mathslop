"use strict";
// Run with node exposed.js. No packages.
// Characteristic two, with coefficients in F_2048 realized by regular matrices
// over F_2 if desired. The test calculates with field elements directly.
const check=(b,msg)=>{if(!b)throw Error(msg)};
const seq=n=>Array.from({length:n},(_,j)=>j);
const q=2048,exp=[],log=[];
let u=1;
for(let i=0;i<q-1;i++){
  check(log[u]===undefined,"not primitive");
  log[u]=i;exp.push(u);
  u<<=1;if(u&q)u^=q+5;
}
check(u===1,"period");
const m=(a,b)=>a&&b?exp[(log[a]+log[b])%(q-1)]:0;
const inv=a=>{check(a!==0,"inverse");return exp[(q-1-log[a])%(q-1)]};
const pow=(x,n)=>exp[((log[x]*n)%(q-1)+q-1)%(q-1)];
const add=(a,b)=>a.map((r,i)=>r.map((x,j)=>x^b[i][j]));
const mul=(a,b)=>a.map(r=>{
  const z=Array(b[0].length).fill(0);
  r.forEach((v,k)=>{if(v)for(let j=0;j<z.length;j++)z[j]^=m(v,b[k][j])});
  return z;
});
const eq=(a,b)=>a.every((r,i)=>r.every((v,j)=>v===b[i][j]));
const zero=n=>seq(n).map(()=>Array(n).fill(0));
const eye=n=>seq(n).map(i=>seq(n).map(j=>Number(i===j)));
const scale=(a,M)=>M.map(r=>r.map(v=>m(a,v)));
const rank=M=>{
  M=M.map(r=>r.slice());
  let i=0;
  for(let j=0;j<M[0].length&&i<M.length;j++){
    let k=i;while(k<M.length&&!M[k][j])k++;
    if(k===M.length)continue;
    [M[i],M[k]]=[M[k],M[i]];
    const w=inv(M[i][j]);
    for(let t=i+1;t<M.length;t++)if(M[t][j]){
      const c=m(M[t][j],w);
      for(let l=j;l<M[t].length;l++)M[t][l]^=m(c,M[i][l]);
    }
    i++;
  }
  return i;
};
const A=[[131,1],[0,131]],B=[[131,0],[1,131]],I=eye(2),O=zero(2);
check(!eq(mul(A,B),mul(B,A)),"commuting data");
const instr=[];
for(const word of ["AB","BA",""]){
  instr.push("reset");
  for(const c of word.split("").reverse()){
    if(instr.length%2!==Number(c==="B"))instr.push("wait");
    instr.push(c);
  }
  instr.push("add");
}
instr.push("test","clear");
if(instr.length%2===0)instr.push("wait");
const n=instr.length+1,N=2*n;
const used=new Set(),alpha=[];
for(let r=1;alpha.length<n;r++){
  const a=exp[r];
  if(used.has(a)||seq(40).some(k=>pow(a,k+1)===1))continue;
  alpha.push(a);for(let k=0;k<11;k++)used.add(pow(a,1<<k));
}
const beta=alpha.map(x=>m(x,x));
const roots=[],values=[];
for(let i=0;i<n;i++)for(let k=0;k<11;k++){
  roots.push(pow(beta[i],1<<k));
  values.push(pow(beta[(i+1)%n],1<<k));
}
check(new Set(roots).size===11*n,"overlap");
const evalP=(p,x)=>p.reduceRight((s,c)=>m(s,x)^c,0);
const lin=(p,x)=>seq(p.length+1).map(i=>(i?p[i-1]:0)^(i<p.length?m(p[i],x):0));
let basis=[1],f=[];
for(let i=0;i<roots.length;i++){
  const a=roots[i],c=m(values[i]^evalP(f,a),inv(evalP(basis,a)));
  f=basis.map((v,j)=>(f[j]||0)^m(c,v));basis=lin(basis,a);
}
check([...f,...basis].every(x=>x===0||x===1),"prime coefficients");
check(roots.every((a,i)=>!evalP(basis,a)&&evalP(f,a)===values[i]),"cyclic interpolation");
console.log("Instructions",instr.join(" "));
console.log("Positions",n,"minimal polynomial product degree",basis.length-1);
const diag=a=>seq(N).map(i=>seq(N).map(j=>i===j?a[i>>1]:0));
const Z=diag(beta),X=diag(alpha),F=diag(beta.map(a=>evalP(f,a)));
const R=diag(beta.map((a,i)=>inv(a^beta[(i+1)%n])));
const D=zero(N);
for(let i=0;i<n;i++)for(let j=0;j<2;j++)for(let k=0;k<2;k++)
  D[2*i+j][2*i+k]=(i%2?B:A)[j][k];
function trial(t,r,full){
  const T=zero(N),b=zero(N);
  for(let i=0;i<N;i++){
    T[i][(i+2)%N]=t;b[(i+2)%N][i]=inv(t);
  }
  const Y=add(T,D),Yb=mul(Y,b),J=mul(T,Yb);
  const W=zero(N),H=zero(N),L=zero(N);
  let h=I,l=O;
  for(let i=0;i<n;i++){
    for(const [U,v] of [[W,I],[H,h],[L,l]])for(let a=0;a<2;a++)for(let c=0;c<2;c++)
      U[2*i+a][c]=m(v[a][c],pow(t,-i));
    switch(instr[i]){
      case "reset":h=I;break;
      case "A":h=mul(A,h);break;
      case "B":h=mul(B,h);break;
      case "add":l=add(l,h);break;
      case "test":check(eq(l,O),"test");break;
      case "clear":l=O;break;
    }
  }
  const raw=[eye(N),Z,mul(Z,Z),b,mul(Z,b),Yb,mul(Z,Yb),J,mul(Z,J),T,W,mul(Z,W),H,mul(Z,H),L,mul(Z,L)];
  const inputs=raw.slice(0,3).concat([scale(r,eye(N)),scale(r,Z)]);
  for(let j=2;j<=14;j++)inputs.push(j===2?b:j===4?mul(D,b):add(raw[j+1],diag(beta.map(a=>m(r,pow(a,j))))));
  const y=inputs.map(g=>mul(Y,g));
  const outputs=y.slice(0,3);
  const step=(a,c)=>mul(R,add(c,mul(Z,a)));
  const TR=step(y[3],y[4]),DR=add(y[3],TR);
  for(let j=2;j<=14;j++){
    const left=mul(diag(beta.map((a,i)=>pow(beta[(i+1)%n],j))),TR);
    const right=mul(diag(beta.map(a=>pow(a,j))),DR);
    outputs.push(j===2?y[j+3]:j===4?add(y[j+3],y[0]):add(y[j+3],add(left,right)));
  }
  check(inputs.length===18&&outputs.length===16&&raw.every((g,i)=>eq(outputs[i],mul(Y,g))),"mask");
  const c=inputs[7];
  check(eq(mul(c,T),D)&&eq(mul(T,c),mul(mul(T,D),b)),"swapped data");
  check(eq(add(mul(mul(c,T),mul(T,c)),mul(mul(T,c),mul(c,T))),eye(N)),"symmetric test");
  const t0=step(outputs[0],outputs[1]);
  check(eq(t0,T)&&eq(step(outputs[1],outputs[2]),mul(F,T)),"shift");
  check(eq(step(outputs[3],outputs[4]),eye(N)),"inverse");
  check(eq(step(outputs[5],outputs[6]),J)&&eq(step(outputs[7],outputs[8]),outputs[9]),"period");
  const TW=step(outputs[10],outputs[11]),TH=step(outputs[12],outputs[13]),TL=step(outputs[14],outputs[15]);
  const DH=add(outputs[12],TH);
  for(let i=0;i<n-1;i++){
    const op=instr[i];
    const h2=op==="reset"?W:op==="A"||op==="B"?DH:H;
    const l2=op==="add"?add(L,H):op==="clear"?zero(N):L;
    for(const [lhs,rhs] of [[TW,W],[TH,h2],[TL,l2]])
      check(eq(lhs.slice(2*i,2*i+2),rhs.slice(2*i,2*i+2)),"register");
  }
  if(!full)return true;
  const tests=[zero(N),...inputs,...inputs.map(g=>mul(X,g)),...y];
  let pairs=0;
  for(let i=0;i<tests.length;i++)for(let j=0;j<i;j++){
    if(rank(add(tests[i],tests[j]))!==N)return false;
    pairs++;
  }
  console.log("Shift coefficient",t,"mask coefficient",r,"full differences",pairs,"width",N);
  return true;
}
for(let i=1;i<=20;i++)trial(exp[i],exp[17*i],false);
let found=false;
for(let i=21;i<200&&!found;i++)found=trial(exp[i],exp[17*i],true);
check(found,"no specialization");
console.log("All 16 outputs recovered, 18 inputs, 20 additional register and mask trials passed");
