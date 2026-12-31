// Run with node verify.mjs. No dependencies.
// Each coefficient of odd degree in A and an even-power remainder
// is stored after removing sqrt(5). Array indices start at the top.
const check=ok=>{ if(!ok) throw Error("check failed"); };
const limit=4095, r=5, leg=[0,1,-1,-1,1];
const counts={orders:0,evenPowers:0,monic:0,odd:0,square:0,mod5:0,mod4:0};
const hits=[];

function factorSquarefree(n) {
  const ps=[];
  for(let p=3;p<=n;p+=2) if(n%p===0) {
    ps.push(p);
    n/=p;
    if(n%p===0) return null;
  }
  return ps;
}

function split(ps,t) {
  // Newton sums. Select the factor with odd sums sqrt(5)*chi(j)*c_n(j).
  const A=[1], ss=[0];
  for(let j=1;j<=t;j++) {
    const c=ps.reduce((v,p)=>v*(j%p===0?p-1:-1),1);
    ss.push(c*(j%2 ? leg[j%r] : j%r ? -1 : r-1));
    let w=0;
    for(let i=1;i<=j;i++)
      w+=A[j-i]*ss[i]*(j%2===0 && i%2 ? r:1);
    check(w%j===0 && Math.abs(w/j)<1e7);
    A.push(-w/j);
  }
  check(A.every((x,i)=>x===A[t-i]));
  return A;
}

function signTest(g,eta) {
  const s=g.length-1;
  for(let i=0;i<=s;i++){
    let v=(i%2?-1:1)*g[i]*g[i];
    for(let j=Math.max(0,2*i-s);j<i;j++) v+=2*g[j]*g[2*i-j];
    if((v-g[i]*(i%2?eta:1))%4!==0) return false;
  }
  return true;
}

for(let n=1;n<=limit/r;n+=2) {
  if(n%r===0) continue;
  const ps=factorSquarefree(n);
  if(!ps) continue;
  counts.orders++;
  const m=r*n, t=ps.reduce((v,p)=>v*(p-1),r-1);
  const A=split(ps,t);
  const R=new Float64Array(t+1); R[t]=1;
  for(let j=0;j<2*m;j++) {
    // Here R holds z^j mod A, with the removed factor sqrt(5)
    // at index i precisely if i and j have different parity.
    if(j%2===0 && j>=t) {
      counts.evenPowers++;
      let i=0;
      while(i<=t && R[i]===0) i++;
      check(i<=t);
      if(i%2===0 && i<t && Math.abs(R[i])===1) {
        counts.monic++;
        const sig=R[i], u=sig*R[t];
        let sum=0;
        for(let a=i;a<=t;a++) sum+=R[a];
        if(sum%2!==0) {
          counts.odd++;
          const v=u>0 ? Math.round(Math.sqrt(u)):0;
          if(v>0 && v*v===u) {
            counts.square++;
            if(u%5===1) {
              counts.mod5++;
              const g=Array.from(R.slice(i),x=>(sig*x)%4);
              for(const eta of [-1,1]) if(signTest(g,eta)) {
                counts.mod4++;
                hits.push({m,j,eta});
              }
            }
          }
        }
      }
    }
    const c=R[1], w=(j%2===0 ? r*c:c);
    R[0]=0;
    for(let i=1;i<=t;i++) {
      R[i]=(i<t?R[i+1]:0)-(i%2?w:c)*A[i];
      if(Math.abs(R[i])>=1e7) throw Error("coefficient bound");
    }
  }
  check(R[t]===1 && R.slice(0,t).every(x=>x===0));
}
console.log(JSON.stringify({counts,hits}));
