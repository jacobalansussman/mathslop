// Run with node replay.mjs. Independent checks for Conductor.md.
// Coefficients ascend in degree. Build Phi_m by the Mobius product,
// then use its reciprocal series to recover all the remainders.
function replay(){
 const cnt={m:0,u:0,s:0,m4:0,p:0,point:0,euclid:0,exceptions:[]};
 const assert=b=>{if(!b)throw Error("replay assertion failed")};
 function prime(n){for(let t=2;t*t<=n;t++)if(n%t===0)return false;return n>=2;}
 const gcd=(x,y)=>y?gcd(y,x%y):x;
 function coeffs(m,pr) {
    const n=pr.reduce((a,p)=>a*(p-1),1),phi=[1,...Array(n).fill(0)];
    for(let d=1;d<=n;d++)if(m%d===0){
      let mob=pr.filter(p=>d%p).length%2?-1:1;
      if(mob<0)for(let i=d;i<=n;i++) phi[i]+=phi[i-d];
      else for(let i=n;i>=d;i--)phi[i]-=phi[i-d];
      assert(phi.every(x=>Number.isSafeInteger(x)&&Math.abs(x)<100000));
    }
    const inv=Array(m-n+1).fill(0);inv[0]=1;
    for(let i=1;i<inv.length;i++)for(let j=1;j<=i&&j<=n;j++)inv[i]-=phi[j]*inv[i-j];
    assert(inv.every(x=>Math.abs(x)<10000));
    assert(phi[n]===1&&phi[0]===1&&inv[m-n]===-1);
    return [phi,inv,n];
 }
 const md=(x,p)=>(x%p+p)%p;
 function at(poly,z,p){
   let r=0;
   for(let i=poly.length-1;i>=0;--i)r=(r*z+poly[i])%p;
   return md(r,p);
 }
 // A (p-1)st power of degree n must share at least n-n/(p-1)
 // degrees with its derivative. Stop Euclid when that is impossible.
 function hasHighGcd(a,p,bound) {
    const inv=[0,1];
    for(let i=2;i<p;i++)inv[i]=md(-Math.floor(p/i)*inv[p%i],p);
    let b=a.slice(1).map((x,i)=>(x*(i+1))%p);
    while(true){
       while(b.length&&b.at(-1)===0)b.pop();
       if(!b.length)return a.length-1>=bound;
       if(b.length-1<bound)return false;
       for(let i=a.length-b.length;i>=0;i--){
         const t=a[i+b.length-1]*inv[b.at(-1)]%p;
         if(t)for(let j=0;j<b.length;j++)a[i+j]=md(a[i+j]-t*b[j],p);
       }
       a.length=b.length-1;
       [a,b]=[b,a];
    }
 }
 // Compare f(eta z^2) with the signed product before reversal.
 function four(a) {
   let n=a.length-1,ok1=true,ok2=true;
   for(let k=n-1;k>=0&&(ok1||ok2);--k){
      let t=0;for(let i=Math.max(0,2*k-n);i<=Math.min(n,2*k);i++)t+=(i%2?-1:1)*a[i]*a[2*k-i];
      if((t-(n%2?-1:1)*a[k])%4)ok1=false;
      if((t-(k%2?-1:1)*a[k])%4)ok2=false;
   }
   return ok1||ok2;
 }
 for(let m=105;m<=1155;m+=2){
   const pr=[];for(let j=3;j<=m;j+=2)if(m%j===0&&prime(j))pr.push(j);
   if(pr.length<3||pr.reduce((a,p)=>a*p,1)!==m)continue;
   const [A,inv,n]=coeffs(m,pr);
   const distinct={};
   for(let l=1;l<=n;l++){
      distinct[l]=[];
      for(let b=1;b<=l;b++) if(l%b===0&&prime(b+1)&&b!==1)distinct[l].push(b+1);
   }
   ++cnt.m;
   for(let k=n+1;k<m;k++){
      const R=Array(n).fill(0);
      for(let j=0;j<=k-n;j++)if(inv[k-n-j])for(let a=0;a+j<n;a++)R[a+j]-=inv[k-n-j]*A[a];
      while(R.length&&!R.at(-1))R.pop();
      assert(R.length>=2&&R.every(t=>Math.abs(t)<1000));
      let shift=(R.reduce((x,y)=>x+y,0)&1)===0;
      if(!shift&&(!R[0]||Math.abs(R.at(-1))!==1))continue;
      if(shift)cnt.s++;else cnt.u++;
      const l=shift?n:R.length-1, F=t=>shift?A.map((c,i)=>c+t*(R[i]||0)):R.map(c=>c*t);
      for(let t of (shift?[1,-1]:[R.at(-1)])){
        cnt.m4+=2;assert(!four(F(t)));
      }
      for(let p of distinct[l]){
        let cand=shift?Array.from({length:p-1},(_,i)=>i+1):[R.at(-1)];
        cnt.p+=cand.length;
        // A (p-1)st power takes only the values 0 and 1 on F_p.
        for(let z of [0,1,-1,2,-2,3,-3,4,-4,5,-5,6,-6,7,-7]){
           if(!cand.length)break;
           if(Math.abs(z)>(p>>1))break;
           let a=shift?at(A,z,p):0,r=at(R,z,p);
           let before=cand.length;
           cand=cand.filter(t=>md(a+t*r,p)<=1);
           cnt.point+=before-cand.length;
        }
        for(let t of cand) {
           if(!hasHighGcd(F(t).map(x=>md(x,p)),p,l-l/(p-1)))cnt.euclid++;
           else cnt.exceptions.push([m,k,p,t]);
        }
      }
   }
 }
 return cnt;
}
const totals=replay();
console.log(totals);
if(totals.exceptions.length || totals.point+totals.euclid!==totals.p ||
   totals.m!==54 || totals.u!==1887 || totals.s!==11212 ||
   totals.m4!==48622 || totals.p!==5901543) throw Error("replay failed");
