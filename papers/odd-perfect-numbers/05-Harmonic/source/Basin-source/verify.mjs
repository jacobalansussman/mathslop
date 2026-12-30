// Run with Node.js. No external dependencies.
// The triples in a are [b_i,c_i,m_i]. The input prime y precedes the Euler prime in w.
// Small indices, degree bounds and residue computations use Number. All series and
// elimination coefficients, and the final inequalities, use exact BigInt arithmetic.
const cap=5;
"use strict";
function insist(v,msg="failed"){if(!v)throw Error(msg)}
function gcd(a,b){if(a<0)a=-a;if(b<0)b=-b;while(b)[a,b]=[b,a%b];return a}
function generate(cap,cb){
 for(let d=0;d<cap;d++){
 function next(a,B,C,U,W,odd){
  if(B>0&&U%2==0&&W<12&&odd)cb({a,d});
  const [p=0,q=0]=a.at(-1)||[];
  for(let b=p;b<=6-B;b++)
  for(let c=b==p?q+1:1;c<=cap-C&& (b>0||c==1);c++)
  for(let m=1;m<=2;m++)next([...a,[b,c,m]],B+b,C+c,U+m,W+b*m,odd||m==1)
 }
 next([],0,d,0,0,d%2==1)
 }
}
function local({a,d},r){
 let v=[],f=Array.from({length:r},()=>[]),p=[],g=[];
 for(let i=1;i<r;i++)if(gcd(i,r)==1){
  v.push(i);
  if((r%3||i%3==2)&&(r%7||i%7==1))f[(i*i+i+1)%r].push(i)
  let w=[1];for(let j=1;j<=Math.max(cap,6);j++)w.push(w[j-1]*i%r);p[i]=w;g[i]=w.slice(0,7).reduce((x,y)=>x+y)%r;
 }
 for(let y of v){
  if((r%3==0&&y%3!=1)||(r%7==0&&y%7==1)||!g[y])continue;
  for(let e of v){
   if((r%3==0&&e%3!=1)||(r%4==0&&e%4!=1)||(r%7==0&&d>0&&e%7!=1))continue;
   let t=[p[e][d]];
   for(let [b,c,m] of a){
    let u=[];for(let x of f[p[y][b]*p[e][c]%r])for(let k of t)u.push(k*p[x][m]%r);
    t=u;if(!t.length)break
   }
   if(t.includes(g[y]))return true
  }
 }
 return false
}
function candidates(){
 let rows=[];generate(cap,g=>rows.push(g));let count=[rows.length];
 for(let m of [7,8,49]){rows=rows.filter(g=>local(g,m));count.push(rows.length)}
 return {rows,count}
}

function prepare({a,d}){
 const n=a.length,A=12-a.reduce((s,[b,c,m])=>s+b*m,0),C=2*d+a.reduce((s,[b,c,m])=>s+c*m,0);
 insist(A>0&&C>0);
 let D=BigInt(2*A),B=D*D;
 let w=[...a.map(([b,c])=>b*C+c*A),2*C,2*A],g=w.reduce(gcd);w=w.map(t=>t/g);
 return {a,d,D,B,A,C,w,n}
}
function series(G,K){
 const {a,d,D,B,A,C,w,n}=G;
 const one=[1n,...Array(K).fill(0n)];
 let y=Array.from({length:n+1},()=>one.slice()),step=w.map(u=>B**BigInt(u));
 function times(f,g,k){let h=Array(k+1).fill(0n);for(let i=0;i<=k;i++)if(f[i])for(let j=0;j<=k-i;j++)if(g[j])h[i+j]+=f[i]*g[j];return h}
 // Compute coefficients of each product from those of its two factors.
 const nodes=[];
 function product(f,g){
  const h=one.slice();nodes.push([f,g,h]);return h
 }
 let powers=[one,y[n]];
 while(powers.length<=6)powers.push(product(powers.at(-1),y[n]));
 let squares=y.slice(0,n).map(u=>product(u,u)),t=one;
 for(let i=0;i<n;i++)t=product(t,a[i][2]==1?y[i]:squares[i]);
 function update(k){for(let [f,g,h] of nodes){
   let s=0n;for(let j=0;j<=k;j++)if(f[j]&&g[k-j])s+=f[j]*g[k-j];h[k]=s
 }}
 for(let k=1;k<=K;k++){
  update(k);let r=[];
  for(let i=0;i<n;i++){
    let s=powers[a[i][0]][k]-squares[i][k];
    if(k>=w[i])s-=step[i]*y[i][k-w[i]];
    if(k==2*w[i])s-=step[i]*step[i];
    r.push(s)
  }
  let v=t[k];
  for(let j=0;j<=6&&j*w[n]<=k;j++)v-=step[n]**BigInt(j)*powers[6-j][k-j*w[n]];
  let h=2n*v+r.reduce((s,x,i)=>s+BigInt(a[i][2])*x,0n);
  insist(h%BigInt(A)==0n);h/=BigInt(A);y[n][k]=h;
  for(let i=0;i<n;i++){let s=r[i]+BigInt(a[i][0])*h;insist(s%2n==0n);y[i][k]=s/2n}
  update(k);
  // Check the normalized equations again after inserting the new coefficients.
  for(let i=0;i<n;i++) {
    let v=squares[i][k]-powers[a[i][0]][k];
    if(k>=w[i])v+=step[i]*y[i][k-w[i]];
    if(k==2*w[i])v+=step[i]*step[i];
    insist(v==0n)
  }
  let z=t[k];
  for(let j=0;j<=6&&j*w[n]<=k;j++)z-=step[n]**BigInt(j)*powers[6-j][k-j*w[n]];
  insist(z==0n)
 }
 y.push(one);
 return {y,times,one}
}
function simplify(x){let g=x.reduce(gcd,0n);return g<2n?x:x.map(u=>u/g)}
function minus(x,y,a,b){let g=gcd(a,b);a/=g;b/=g;return simplify(x.map((v,i)=>v*a-b*(y[i]??0n)))}
function certificate(G,K,maxW){
 let {y,one,times}=series(G,K),{w,B}=G;
 let original=[];
 let pivot=new Map(),monoms=[],pool=Array.from({length:maxW+1},()=>[]);
 function fill(i,t,m){if(i==w.length){pool[t].push(m);return}for(let j=0;t+j*w[i]<=maxW&&(i>=G.n||j<=1);j++)fill(i+1,t+j*w[i],[...m,j])}
 fill(0,0,[]);
 for(let t=0;t<=maxW;t++)for(let m of pool[t]){
   let f=one;
   for(let j=0;j<w.length-1;j++)for(let k=0;k<m[j];k++)f=times(f,y[j],t+K-maxW);
   let x=[...Array(maxW-t).fill(0n),...f.slice(0,t+K-maxW+1),...monoms.map(()=>0n),1n];
   original.push(x.slice(0,K+1));monoms.push(m);
   let i=0;for(;i<=maxW;i++){
    if(x[i]==0n)continue;
    if(!pivot.has(i)){pivot.set(i,x);break}
    let h=pivot.get(i);x=minus(x,h,h[i],x[i])
   }
   if(i<=maxW)continue;
   while(i<=K&&x[i]==0n)i++;if(i>K)continue;
   let coeff=x.slice(K+1),j=i-maxW;
   // Reconstruct every coefficient through the first nonzero positive term.
   for(let k=0;k<=i;k++){
      let value=0n;
      for(let r=0;r<coeff.length;r++)value+=coeff[r]*original[r][k];
      insist(value==x[k]);insist(k==i?value!=0n:value==0n)
   }
   let R=10000n,W=0,F=0n;
   for(let l=0;l<coeff.length;l++){
     let u=coeff[l];if(!u)continue;
     let deg=monoms[l].reduce((a,b)=>a+b,0),wt=monoms[l].reduce((a,b,k)=>a+b*w[k],0);W=Math.max(W,wt);
     if(u<0)u=-u;F+=u*B**BigInt(wt)*3n**BigInt(deg)
   }
   let cost=8n*F*R**BigInt(Math.ceil((W+j+1)/Math.min(...w)))*B**BigInt(j);
   return {t,j,W,log:cost.toString().length,need:cost.toString().length*w.at(-1),terms:coeff.filter(k=>k!=0n).length}
 }
 return null
}
const {rows,count}=candidates();
console.log("Survivors",count);
let maxNeed=0,maxWeight=0,maxIndex=0,seen=0;
for(let g of rows){
 let G=prepare(g),out=null;
 for(let bound of [24,64,100,160,290]){
   out=certificate(G,bound+16,bound);
   if(out)break
 }
 insist(out!=null,JSON.stringify(g));
 insist(out.need<=25760);
 maxNeed=Math.max(maxNeed,out.need);maxWeight=Math.max(maxWeight,out.W);
 maxIndex=Math.max(maxIndex,out.j);seen++;
 console.log(JSON.stringify({pattern:g,weights:G.w,result:out}))
}
console.log("Certified",seen,"max threshold",maxNeed,"max weight",maxWeight,"max positive index",maxIndex);
