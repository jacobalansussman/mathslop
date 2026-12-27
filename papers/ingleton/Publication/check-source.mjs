// A consistency check on the serialized row arithmetic, not a Lean parser or verifier.
import {readFileSync} from 'node:fs';
function staticCheck(files, log){
  const must=(v,s)=>{if(!v)throw Error(s)};
  const C=files["lean/Challenge.lean"],S=files["lean/Solution.lean"];
  const names=JSON.parse(files["lean/comparator.json"]).theorem_names;
  function types(s){return Object.fromEntries([...s.matchAll(/^theorem (\w+)\s([\s\S]*?) := by/gm)].map(a=>['Ingleton.'+a[1],a[2]]))}
  let c=types(C),s=types(S);
  must(C.split('/-- A single transfer')[0]===S.split('/-- A single transfer')[0],"declarations");
  for(let name of names)must(c[name]&&s[name]===c[name],name);
  must(Object.keys(c).length===names.length,"comparison coverage");
  must(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(S),"solution");
  must(C.split('\n').length<=300&&C.length<32000,"size");
  log('PASS',names.length,'matching statement texts and shared definitions. Solution has no literal proof holes.');
  const parser=x=>{
    let expr=x.replace(/[() ]/g,''),i=0,z={};
    for(let m of expr.matchAll(/([+-]?)(?:(\d+)\*)?s\.([a-z]+\d*)/g)){
      must(m.index===i,'slack parse');i+=m[0].length;
      let k=m[3];z[k]=(z[k]||0n)+(m[1]==='-'?-1n:1n)*BigInt(m[2]||1);
    }
    must(i===expr.length,'unparsed');return z;
  };
  for(let n of [6,7,9]){
    const a=C.split('def rows'+n+' ')[1].split('Prop :=\n')[1].split('\n\n')[0].split(' ∧\n').map(x=>parser(x.split('0 ≤ ')[1]));
    const b=S.split('theorem history'+n+' ')[1].split('  grind')[0];
    let tree={},used=0;
    for(let m of b.matchAll(/have (v\d+) := timesSlack (\d+) h(\d+)/g)){
      let i=Number(m[3]);must(i===used++,'index');
      tree[m[1]]=Object.fromEntries(Object.entries(a[i]).map(([k,v])=>[k,v*BigInt(m[2])]));
    }
    must(a.length===used,'row count');let h;
    for(let m of b.matchAll(/have (w\d+) := plusSlack (\w+) (\w+)/g)){
      h=tree[m[1]]={...tree[m[2]]};
      for(let [k,v] of Object.entries(tree[m[3]]))h[k]=(h[k]||0n)+v;
    }
    let [l,r]=c['Ingleton.history'+n].split(' :\n')[1].split(' ≤ ').map(parser);
    for(let k of new Set([...Object.keys(h),...Object.keys(l),...Object.keys(r)]))must((h[k]||0n)===(r[k]||0n)-(l[k]||0n),'tree '+n+' '+k);
    log("PASS",n,used,"serialized scalar rows reproduce the stated sum.");
  }
}
const files = Object.fromEntries(["lean/Challenge.lean","lean/Solution.lean","lean/comparator.json"].map(s=>[s,readFileSync(new URL(s,import.meta.url),"utf8")]));
staticCheck(files,console.log);
