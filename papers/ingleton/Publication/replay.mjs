// Node.js 22+ with JSON.parse context.source. Run from any directory.
import {readFileSync} from "node:fs";
const read = path => JSON.parse(readFileSync(new URL("../"+path+".json",import.meta.url),"utf8"),
  (key,value,context)=>typeof value==="number" && Math.abs(value)>1e10 ? BigInt(context.source) : value);

function rows(n) {
  const out = {};
  // Integer coefficients on names such as p1, r3, eps.
  function put(key, ...terms) {
    let f = {};
    for (let [k,v] of terms) f[k]=(f[k]||0)+v;
    out[key]=Object.fromEntries(Object.entries(f).filter(([,v])=>v));
  }
  put('initP',['p1',-1]); put('initL',['eps',1],['l1',-1]); put('initR',['r1',-1]);
  for(let j=1;j<n;j++){
    let k=n+1-j, s=j+1;
    for(let c of 'plrzmhjdfv'+(j>=2?'u':'')) put('non'+c+j,[c+j,1]);
    put('R'+j,['eps',k],['r'+j,-1]);
    put('D'+j,['r'+j,1],['d'+j,-1]);
    put('H'+j,['h'+j,1],['z'+j,-1]);
    put('M'+j,['z'+j,1],['m'+j,-1]);
    put('P'+j,['p'+j,1],['z'+j,-1],['h'+j,1-k]);
    put('J'+j,['h'+j,1],['m'+j,1],['z'+j,-1],['j'+j,-1]);
    if(j<n-1){
      put('dyn'+j,['p'+j,1],['z'+j,-1],['eps',k-1],['p'+s,-1],['r'+s,-1]);
      put('Z'+j,['z'+s,1],['z'+j,-1],['j'+j,-1],['m'+j,1]);
      put('L'+j,['l'+j,1],['z'+j,-1],['eps',1],['m'+j,1],['r'+s,1],['theta',-1],['u'+s,-1],['v'+j,-1],['l'+s,-1],['z'+s,1]);
    }
    if(j>=2) {
      put('edge'+j,['z'+j,1],['r'+j,1],['eps',-1]);
      let g=[];
      for(let i=2;i<=j;i++)g.push(['d'+i,-1],['f'+i,-1]);
      put('mixed'+j,['b',1],['l'+j,2],['z'+j,-1],['h'+j,1],['eps',1],['m'+j,1],['v'+j,-1],...g);
    }
  }
  for(let t=3;t<n;t++)for(let e=t;e<n;e++){
    let g=[['b',1],['eps',3],['z'+e,1],['h'+e,1],['m'+e,-1]];
    for(let i=t-1;i<=e;i++)g.push(['u'+i,1],['v'+i,1]);
    for(let j=t;j<=e;j++){
      g.push(['r'+j,1],['l'+(t-2),1],['eps',1],['m'+(t-2),1],['z'+(t-2),-1],['v'+(t-2),-1],['h'+j,2],['z'+j,2],['d'+j,2],['f'+j,1],['a',-1]);
      for(let i=t-1;i<j;i++)g.push(['d'+i,2],['f'+i,2]);
    }
    put('joint('+t+', '+e+')',...g);
  }
  return out;
}

function history(weights, witnesses, log) {
  function check(q,m){if(!q)throw Error(m)}
  for(let n of [6,7,9]){
    let f=rows(n), z={}, w=weights[n].weight;
    for(let [k,t] of Object.entries(w)){
      check(Number.isSafeInteger(t)&&t>0,k);
      for(let [s,x] of Object.entries(f[k])) z[s]=(z[s]||0n)+BigInt(t*x);
    }
    let exp={6:[1700,-34,62,-248],7:[28014,-462,690,-3990],9:[8116320,-101910,120330,-1010730]}[n];
    for(let [i,s] of ['eps','a','b','theta'].entries()){
      check(z[s]===BigInt(exp[i]),s);delete z[s];
    }
    check(Object.values(z).every(t=>!t),'failed cancellation');
    log('PASS',n,Object.keys(w).length,'positive rows',exp);
  }
  function pair(v){let [p,q='1']=String(v).split('/');return [BigInt(p),BigInt(q)]}
  function gcd(a,b){return b?gcd(b,a%b):a}
  let tests=0, count=0;
  for(let n=3;n<=25;n++){
    let f=rows(n);
    for(let [x,w] of Object.entries(witnesses)){
      let [p,q]=pair(x), [a,b]=[[1700n,62n,34n],[28014n,690n,462n],[270544n,4011n,3397n]]
        .map(([u,v,r])=>[u*q+v*p,q*r]).reduce(([s,t],[u,v])=>s*v<u*t?[s,t]:[u,v]);
      let y=w[n], z={eps:1,b:x,a:a+'/'+b,theta:0};
      if(Array.isArray(y)){
        z.l1=1;
        for(let j=2;j<n;j++){
          z['d'+j]=z['r'+j]=n+1-j;
          z['l'+j]=1+(j-1)*(2*n+2-j)/2;
          z['f'+j]=y[j-2];
        }
      }else {check(!Object.keys(y).some(t=>t in z),'collision');Object.assign(z,y)}
      let scale=1n;
      for(let [k,v] of Object.entries(z)){let f=pair(v);check(f[1]>0n,'den');scale=scale/gcd(scale,f[1])*f[1];z[k]=f}
      for(let [k,[a,b]] of Object.entries(z))z[k]=a*(scale/b);
      for(let [k,a] of Object.entries(f)){
        let s=0n;for(let [v,m] of Object.entries(a))s+=(z[v]||0n)*BigInt(m);
        check(s>=0n,[n,x,k]);tests++;
      }
      count++;
    }
  }
  check(tests===42665&&count===115,'count');
  log('PASS',count,'witnesses',tests,'inequalities');
}

function certificate(stages, meta, local, log) {
  const need=(x,s)=>{if(!x)throw Error(s)};
  const abc='ABCDEFGHIJKLMN', cycle='EABGKL';
  const tr=(s,a,b)=>[...s].map(c=>a.includes(c)?b[a.indexOf(c)]:c).join('');
  const mask=s=>typeof s==='number'?s:[...s].reduce((x,c)=>{
    let i=abc.indexOf(c);
    need(i>=0&&!(x&(1<<i)),'bad set '+s);
    return x|(1<<i);
  },0);
  const tables=[], copy=[];
  function sheet(j,n){
    const N=1<<n, parent=Array.from({length:N},(_,i)=>i);
    function root(i){need(i>=0&&i<N,'mask');while(parent[i]!==i)i=parent[i]=parent[parent[i]];return i}
    function equate(a,b){
      let i=root(mask(a)),k=root(mask(b));if(i===k)return false;
      parent[Math.max(i,k)]=Math.min(i,k);return true;
    }
    function swap(x,y,s){
      let bit=[...s].map(c=>[mask(c),mask(tr(c,x+y,y+x))]);
      let m=mask(s); for(let u=m;u;u=(u-1)&m){
        let v=0;for(let [a,b] of bit)if(a&u)v|=b;equate(u,v);
      }
    }
    function cell(t){for(let s of [t.slice(0,3),t.slice(0,2)+t[3],t.slice(2),t[0]+t.slice(2),t.slice(1)])equate(s,t)}
    if(j<2){
      cell('ABCD');swap('A','B','ABCD');swap('C','D','ABCD');
      let old='ABCD';
      for(let [x,k,y] of [['BD','AC','EF'],['AD','BC','GH'],['CD','ABFH','IJ'],['C','ABEGI','K'],['C','BEHJ','L'],['L','CEG','M']]){
        swap(x,y,x+k+y);
        if(j===0)copy.push([k+y,old,k,old+y]);old+=y;
      }
      swap('AEF','BGH','ABCDEFGHIJK');
    }else if(j===5){
      swap('BCHIJ','FEMLK',abc);swap('ABEHK','DCFJM',abc);swap('G','N','ABCDEFGN');
      let w='ABCDEF',m='HIJKLM';
      for(let i=0;i<6;i++){
        let a=(i+5)%6,b=(i+1)%6,l=w[a]+m[a],r=w[b]+m[i];
        cell(w[i]+w[b]+'G'+m[i]);swap(l,r,w[i]+'G'+l+r);
      }
    }else{
      let aux=j===6?'M':'';
      for(let t of ['ABCD','AECF','BGCH','ABIJ'])cell(t);
      swap('BD','EF','ABCDEF'+aux);swap('AD','GH','ABCDGH');swap('CD','IJ','ABCDFHIJ'+aux);
      if(j===2)swap('AB','LK',cycle+'C');
      if(j<4)swap('AEFK','BGHL','ABCDEFGHIJKL');
      else {swap('EAD','KGH',cycle+'CDH');swap('EKB','AGL',cycle+'CF')}
      if(j===6)equate('A','AM');
    }
    // Propagate deterministic determination to supersets, until stable.
    let more=true;
    while(more){
      more=false;
      for(let s=0;s<N;s++)for(let k=1;k<N;k*=2){
        if((s&k)||root(s)!==root(s|k))continue;
        for(let a=1;a<N;a*=2)if(!((s|k)&a)&&equate(s|a,s|a|k))more=true;
      }
    }
    return s=>root(mask(s));
  }
  [13,13,12,12,12,14,13].forEach((n,j)=>tables.push(sheet(j,n)));
  const H=(j,s)=>{let m=tables[j](s);return m?{[j+':'+m]:1n}:{}};
  function sum(...pairs){
    const r={};for(let [w,v] of pairs)for(let [s,k] of Object.entries(v)){
      r[s]=(r[s]||0n)+BigInt(w)*k;if(!r[s])delete r[s];
    }
    return r;
  }
  const sub=(j,x,y,z,t)=>sum([1,H(j,x)],[1,H(j,y)],[-1,H(j,z)],[-1,H(j,t)]);
  const I=(j,x,y,z='')=>sub(j,x+z,y+z,z,x+y+z);
  const A=H(0,'A'),B=H(0,'AB'),E=H(0,'AC'),Q=H(0,'ABCD');
  const V=sum([2,A],[-1,B],[3,Q],[-4,E]);
  const U=sum([1,Q],[1,I(0,'A','B')],[-9,V]);
  const [projection,extra]=local;
  const cap=sum([1,U],...Object.entries(projection).filter(([k])=>k!=='M').map(([k,v])=>[-v,H(4,k)]));
  function check0(row,s){need(!Object.keys(row).length,s+' '+Object.keys(row).slice(0,8))}
  function sh(j,x,y,z,t){
    let a=mask(x),b=mask(y);
    need(((a&b)===mask(z)&&(a|b)===mask(t))||(!b&&!mask(t)&&(a&mask(z))===mask(z)),'invalid Shannon term');
    return sub(j,x,y,z,t);
  }
  check0(sum(...extra.map(([d,w])=>{need(w>0,'local');return [w,sh(6,...d)]}),
    [-8,H(6,'M')],[18,I(6,'M','B')],[-10,I(6,'M','C')],[-10,I(6,'IM','K')],[-10,I(6,'IM','L')],[18,I(6,'IM','KL')],
    ...Object.entries(projection).filter(([k])=>k!=='M').map(([k,v])=>[v,H(6,k)])),'record');
  log('PASS local identity',extra.length,'terms');
  function pos(kind,j,...args){
    if(kind==='history'){
      let [u,v,w,z]={6:[1700,-34,62,-248],7:[28014,-462,690,-3990],9:[8116320,-101910,120330,-1010730]}[j];
      let d=sum(...Object.entries({ABCDEF:1,ABCDEFG:-2,FG:2,DJ:2,F:-2,G:-1,DEFG:2,DFG:-2}).map(([s,c])=>[c,H(5,s)]));
      return sum([-2*v,d],[2*v,I(5,'A','C','DG')],[2*v,I(5,'A','D','G')],[w,I(5,'B','F','DG')],[-w,I(5,'A','CE','DG')],[u,I(5,'A','E','BDG')],[z,I(5,'A','E','BG')]);
    }
    if(kind==='sh')return sh(j,...args);
    if(kind==='rib'||kind==='channel'){
      let [xy,o]=args,[x,y]=xy;
      need((cycle+'E').includes(x+y)||(cycle+'E').includes(y+x),'oriented edge');
      return kind==='rib'?sum([1,U],[18,I(j,xy,o)],[-10,I(j,x,o)],[-10,I(j,y,o)]):
        sum([1,U],[26,I(j,xy,o)],[-20,I(j,x,o)],[-8,I(j,y,o)]);
    }
    let [x,y,p,r,b,c]=args;
    if(kind==='phi')return sum([-4,I(j,x,y,b)],[6,I(j,x,y,p+b)],[3,I(j,x,y,r+b)],[3,I(j,p,r,b)],[1,I(j,p,x+y+r,b)]);
    need(kind==='m1','unknown positive');
    return sum([-1,I(j,x,y,c)],[1,I(j,x,y,p+c)],[1,I(j,x,y,r+c)],[1,I(j,p,r,c)],[1,I(j,r,x,b+c)],[1,I(j,r,b,x+c)],[1,I(j,x,b,r+c)]);
  }
  function eq(kind,j,s,t){
    switch(kind){
      case 'glue':need(mask(tr(s,cycle+'CFDH','ABCDEFGHIJ'))===mask(t),'glue');return sum([1,H(j,s)],[-1,H(5,t)]);
      case 'draw':return sum([-1,I(5,'N','GHIJKLM','ABCDEF')]);
      case 'copy':need(s<6&&s>=2*j,'independence');return sub(j,...copy[s]);
      case 'base':return sum([1,H(0,j)],[-1,H(1,j)]);
      case 'join':return sum([1,H(2,cycle+'C')],[-2,H(2,'CEABG')],[1,H(2,'CEG')]);
      case 'attach':return sum([-1,I(j,'IJ','CDEGKL','ABFH')]);
      case 'path':return sum([1,H(j,s)],[-1,H(j+2,s)]);
      case 'cross':return sum([-2,H(3,j)],[1,H(2,tr(j,'EABGKLD','ABGKLEH'))],[1,H(2,tr(j,'EABGKLD','LEABGKF'))]);
      case 'forward':return sum([1,H(4,j)],[-1,H(2,tr(j,'EABGKLDF','ABGKLEHD'))]);
      case 'mix':return sum([-2,H(3,j)],[1,H(4,j)],[1,H(4,tr(j,'AEFKBGHL','BGHLAEFK'))]);
      default:throw Error(kind);
    }
  }
  let {num:N,den:D,link:[x,p,zero,q,r]}=meta,n=3539n,k=16n,t=n-k;
  need(meta.n===3539&&meta.k===16&&zero===0&&x>0n&&p>0n&&D>0n,'parameter');
  let R=sum([18,I(4,'L','I')],[-13,I(4,'EL','I')]),h=I(4,'L','I','E');
  let W=0n;
  for(let i=0;i<2;i++){
    let a=stages[i],w=0n;
    let terms=a.positive.map(([v,...args])=>{need(v>0n,'sign');return [v,pos(...args)]});
    for(let [v,kind,...args] of a.zero){
      if(kind==='copy'&&args[1]===6){w+=v;terms.push([v,I(args[0],'C','D')]);continue}
      terms.push([v,eq(kind,...args)]);
    }
    // Verify B_i+w_i m = N_i Q - [i=0] D V - links_i as a free vector.
    W+=w;
    need(a.scale===D&&a.stage===i,'stage mismatch');
    let links=i?[[n*x,cap],[-k*x,R],[k*(p+r),h],[-t*r,A],[-q,B],[-t*p,E]]:
                 [[-t*x,R],[t*(p+r),h],[t*r,A],[q,B],[t*p,E],[D,V]];
    let resid=sum(...terms,...links,[-a.numerator,Q]);
    check0(resid,'stage '+i);
    need(Object.keys(sum([1,resid],[1,V])).length>0,'control');
    log('PASS stage',i,a.positive.length,'positive rows',terms.length-a.positive.length-2,'equations plus two dependence entries',w.toString());
  }
  need(stages[0].numerator+stages[1].numerator===N&&W-5n*n*x===N,'dependence');
  const num=30692449667663623017577378043n,den=209086518172743861009326103218n;
  need(N*den===D*num&&34n*num<5n*den&&num*10n**18n<146793059332051353n*den,'comparison');
  // Symbolic cancellation of the finite-depth inequality in the article.
  // Coordinates are S_i, R_i, a_i, b_i, e_i, h_i, R_0, a_0, b_0, e_0, h_0, m.
  const pair=[n*x,-k*x,-t*r,-q,-t*p,k*(p+r),-t*x,t*r,q,t*p,t*(p+r),W-N];
  const incoming=[t*x,0n,-t*r,-q,-t*p,0n,0n,0n,0n,0n,0n,0n];
  const out=[0n,t*x,-t*r,-q,-t*p,-t*(p+r),0n,0n,0n,0n,0n,-5n*t*x];
  const out0=[0n,0n,0n,0n,0n,0n,t*x,-t*r,-q,-t*p,-t*(p+r),-5n*t*x];
  need(pair.every((v,i)=>t*v===n*incoming[i]-k*out[i]-t*out0[i]),'potential');
  log('PASS dependence correction, rational comparison and all 12 potential coordinates');
}
history(read("HistoryProfiles/weights"),read("HistoryProfiles/witnesses"),console.log);
certificate([read("SharperDiscount/stage0"),read("SharperDiscount/stage1")],
  read("SharperDiscount/links"),read("HistoryProfiles/local"),console.log);
