// node verify.mjs. All comparisons use integers. No third-party dependencies.
function check(ok) {if(!ok)throw Error("comparison failed");}
const primes=[];
for(let n=3;primes.length<20;n+=2)if(primes.every(p=>n%p))primes.push(n);
const scale=1000000n;
let prod=1n,den=1n,t=1n;
for(let i=0;i<primes.length;i++){
  const p=BigInt(primes[i]),e=p-1n;
  const rhs=(scale*e)**e*p;
  let lo=scale,hi=2n*scale;
  check((lo*p)**e<rhs && (hi*p)**e>rhs);
  while(hi>lo+1n){
    const b=(hi+lo)/2n;
    if((b*p)**e>rhs)hi=b;else lo=b;
  }
  if(i===0)var lower3=lo;
  if(p===17n)check(hi<lower3);
  prod*=hi;den*=scale;t*=e;
  const [num,div]=i<6?[2n,1n]:i<13?[5n,2n]:[149n,50n];
  check(2n*prod**2n*div**4n < num**4n*den**2n);
  if(i===2)check(t>=48n);
  if(i===6)check(t>=10000n);
  if(i===13)check(t>=85200000000000000n);
}
// For C=n/d, [24(t+1)]^(1/t) C^2/sqrt(C^2-1) < 3.
for(const [n,d,h] of [[2n,1n,48n],[5n,2n,10000n]]) {
  check((24n*(h+1n))**2n*n**(4n*h)<(9n*d*d*(n*n-d*d))**h);
}
// For j>=14, 12 sqrt((j+1)/t) < 1/5000000. Check at j=14.
check(144n*15n*5000000n**2n<85200000000000000n);
// log(8)/t + 1/200 + 400/5000000 < 3/500. Then C/(1-3/500) < 3.
check(3n*5000000n < 85200000000000000n*(30000n-25000n-400n));
check(149n*500n<3n*50n*497n);
console.log({checks:"passed",lastPrime:primes.at(-1),totient20:t.toString()});
