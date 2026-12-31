// node verify.mjs. No dependencies. These are finite checks of selected identities.
const stats={cyclotomic:0, twistedProducts:0, oddRepresentatives:0, possiblePairs:0};
function check(test){if(!test)throw Error("failed check");}
const mod3=x=>((x%3)+3)%3;

// Section 5, the polynomial in (3) has all three degree classes.
const factors=[];
for(let p=2;p<=3003;p++)if(!factors[p]){
  for(let n=p;n<=3003;n+=p)(factors[n]??=[]).push(p);
}
for(let m=5;m<=3003;m+=2){
  if(m%3===0 || factors[m].some(p=>m%(p*p)===0))continue;
  let A=[1,2]; // leading coefficient first
  for(const p of factors[m]){
    const d=(p-1)*(A.length-1);
    let G=Array(d+A.length).fill(0);
    A.forEach((x,i)=>G[i*p]=x);
    for(let i=0;i<=d;i++)if(G[i])for(let j=1;j<A.length;j++)
      G[i+j]=mod3(G[i+j]-G[i]*A[j]);
    check(G.slice(d+1).every(x=>x===0));
    A=G.slice(0,d+1);
  }
  check(new Set(A.flatMap((x,i)=>x?[(A.length-1-i)%3]:[])).size===3);
  stats.cyclotomic++;
}

// In F_3[pi]/(pi^2), a coefficient in degree i has pi-part delta*(s-i)*B_i.
// Direct multiplication by the reversal, compared with the Wronskian.
// Loop over every monic B over F_3 of the indicated degrees with B(0)!=0.
for(const s of [3,6,9]){
  for(let a=1;a<3**s;a++)if(a%3){
    let B=Array.from({length:s+1},(_,i)=>i===s?1:Math.floor(a/3**i)%3);
    let J=B.slice().reverse(), W=Array(2*s+1).fill(0);
    for(let i=0;i<=s;i++)for(let j=0;j<=s;j++)
      W[i+j]=mod3(W[i+j]+(j-i)*B[i]*J[j]);
    if(W.every((x,i)=>!x||i===s))check(W[s]===0);
    for(const delta of [-1,1]){
      const D=B.map((x,i)=>mod3(delta*(s-i)*x)), U=Array(2*s+1).fill(0);
      for(let i=0;i<=s;i++)for(let j=0;j<=s;j++)
        U[i+j]=mod3(U[i+j]+D[i]*J[j]+B[i]*D[s-j]);
      check(U.every((x,i)=>x===mod3(delta*W[i])));
      stats.twistedProducts++;
    }
  }
}

// Section 7. A supplier of order three has an odd representative y in (0,2x).
// Enumerate these and both primitive sixth roots up to the same cutoff.
// For a pair, test the possible sum/difference intervals coming from 0<=c_i<=1/2.
for(let x=7;x<=3003;x+=6)if(factors[x].length===1 && factors[x][0]===x){
  const roots=[];
  for(let y=1;y<2*x;y+=2)if((y*y+y+1)%x===0)roots.push(y);
  check(roots.length===2);
  stats.oddRepresentatives+=roots.length;
  for(const y of roots)for(const z of roots){
    const opposite=2*x-z;
    check((opposite*opposite-opposite+1)%x===0);
    if(z===y)check(y+opposite>x);
    else{
      check((opposite-y-1)%x===0 && 2*Math.abs(opposite-y-1)>x);
      check((y+z+1)%x===0);
      if(y+z+1<=x){check(y+z+1===x);stats.possiblePairs++;}
    }
  }
}
console.log(stats);
