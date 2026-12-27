"use strict";
// Non-Pappus rank check over F13, d=1,...,10. Run with node lines.js.
const check=(b,s)=>{if(!b)throw Error(s)};
const range=n=>Array.from({length:n},(_,i)=>i);
const P=13;
const lines=["123","157","168","247","269","348","359","456"];
function rank(a){
  if(!a.length)return 0;
  const n=a[0].length;
  let i=0;
  for(let j=0;j<n&&i<a.length;j++){
    let k=i;
    while(k<a.length&&!a[k][j])k++;
    if(k===a.length)continue;
    [a[k],a[i]]=[a[i],a[k]];
    for(k=i+1;k<a.length;k++)if(a[k][j]){
      const u=a[k][j],v=a[i][j];
      for(let m=j;m<n;m++)a[k][m]=((v*a[k][m]-u*a[i][m])%P+P)%P;
    }
    i++;
  }
  return i;
}
for(let d=1;d<=10;d++){
  const m=f=>range(d).map(i=>range(d).map(j=>(f(i,j)%P+P)%P));
  const mul=(a,b)=>m((i,j)=>range(d).reduce((s,k)=>s+a[i][k]*b[k][j],0));
  const neg=a=>m((i,j)=>-a[i][j]);
  const O=m(()=>0),I=m((i,j)=>+(i===j)),T=m((i,j)=>2*(i===j)+(j===i+1));
  const S=m((i,j)=>(3+i%2)*(i===j)),U=m((i,j)=>(i%2?10:9)*(i===j));
  const C=m((i,j)=>I[i][j]-S[i][j]);
  const Z=mul(mul(S,T),U);
  const cols=[[I,O,O],[O,I,O],[neg(mul(S,T)),I,O],[O,I,S],[I,O,I],
    [C,I,I],[O,O,I],[mul(Z,C),I,I],[mul(C,T),I,T]].map(v=>v.flat());
  let exact=0;
  for(let mask=0;mask<512;mask++){
    const set=range(9).filter(i=>(mask>>i)&1);
    const key=set.map(i=>i+1).join("");
    const r=set.length<3?set.length:(lines.includes(key)?2:3);
    const q=rank(range(3*d).map(j=>set.flatMap(i=>cols[i][j])));
    check(q===d*r-Number(key==="789"),JSON.stringify({key,q,d,r}));
    exact+=Number(q===d*r);
  }
  console.log("Width",d,"exact",exact,"loss one on 789 only");
}

// Scalar directions reduce all free-pair tests to affine-linear forms in u,v.
const A=[1,0],B=[0,1],C=[1,1],X=[1,2],Y=[1,3];
const pts=[[[0,0],[1,0,0]],...[A,B,C,X,Y].map(dir=>[dir,[0,0,0]])];
for(let k=0;k<3;k++){
  const f=range(3).map(j=>+(j===k));
  pts.push([A,f.map(x=>-3*x)],[B,f]);
}
pts.push([C,[7,0,0]]);
const wedge=([a,b],[c,d])=>a*d-b*c;
const ylines=new Set();
let triples=0;
for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++){
  const [[a,f],[b,g],[c,h]]=[pts[i],pts[j],pts[k]];
  const det=range(3).map(s=>f[s]*wedge(b,c)+g[s]*wedge(c,a)+h[s]*wedge(a,b));
  const dep=det.every(x=>!x);
  check(dep===(det[0]+100*det[1]+10000*det[2]===0),"specialization");
  if(i&&dep&&[i,j,k].includes(5))ylines.add([i,j,k].filter(x=>x!==5).join(","));
  triples++;
}
check(triples===286&&ylines.size===9,"number of triples");
for(const k of ["1,2","1,3","1,4","2,3","2,4","3,4","6,7","8,9","10,11"])
  check(ylines.has(k),"incidence "+k);
console.log("Rational specialization, triples",triples,"long lines at Y off p",4);
