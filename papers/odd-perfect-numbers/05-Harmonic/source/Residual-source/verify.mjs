// Finite tests for Residual.md. No external modules. Run with node verify.mjs.
function check(x) { if (!x) throw Error("check failed") }
function bits(x) {
  const indices=[]
  for(let j=0;x;j++,x>>>=1) if(x&1) indices.push(j)
  return indices
}
function sum(arr) { return arr.reduce((a,b)=>a+b,0) }
// An exact recursion. Choose the first diagonal column, then all rows
// touching it are forbidden in the remaining triangular minor.
function triangular(rows) {
  let best=0
  const mask=rows.reduce((x,y)=>x|y,0)
  for (const j of bits(mask)) {
    best=Math.max(best,1+triangular(rows.filter(x=>!(x&(1<<j)))))
  }
  return best
}
function prune(rows,r) {
  let rest=rows.slice(), steps=0
  for(;;) {
    const support=rest.reduce((x,y)=>x|y,0)
    const small=bits(support).find(j=>rest.filter(x=>x&(1<<j)).length*4<rest.length)
    if(small===undefined) {
      const cost=mask=>sum(bits(mask).map(j=>j+1))
      check(cost(support)<=4*Math.max(0,...rest.map(cost)))
      check(steps<=r && rest.length*4**r>=rows.length*3**r)
      return steps
    }
    steps++
    rest=rest.filter(x=>!(x&(1<<small)))
  }
}
function bands(rows,r) {
  // weights are powers of two by construction. Column j has cost j+1.
  const cost=mask=>sum(bits(mask).map(j=>j+1))
  let seen=0, selected=0
  const heavy=new Set()
  const weighted=rows.map((x,i)=>[x,2**(2+(3*i+x)%7)])
  weighted.sort((a,b)=>a[1]-b[1])
  for(const [x,w] of weighted) {
    check(cost(x)<=2*w)
    if(x&~seen) selected++
    seen|=x
    if(cost(x)*16>=w) heavy.add(w)
  }
  check(selected<=r && heavy.size<=128*r)
}
let matrices=0,paired=0,removed=0
for(let m=0;m<2**15;m++) {
  const rows=Array.from({length:5},(_,i)=>(m>>(3*i))&7)
  const r=triangular(rows)
  bands(rows,r)
  removed+=prune(rows,r)
  for(const next of [[1,2,3,4,0],[0,0,1,1,1],[0,0,0,0,0]]) {
    const block=rows.map((x,i)=>x|(rows[next[i]]<<3))
    check(triangular(block)<=2*r)
    removed+=prune(block,2*r)
    paired++
  }
  matrices++
}
check(removed>0)

// Enumerate small directed forests whose successors have larger indices.
// Each vertex has a weight. Test every marking covering the sinks and
// leaving at most one unmarked predecessor per target.
let forests=0,partitions=0,mergers=0
let alternate=false, decreasing=0
function forest(next) {
  const n=next.length, w=Array.from({length:n},(_,i)=>alternate?(i%2?9:10)*2**Math.floor(i/2):2**i)
  let down=false
  for(let i=0;i<n;i++) {
    const j=next[i]
    if(j===n) continue
    check(10*w[j]>=9*w[i])
    if(w[j]<w[i]) down=true
    if(next[j]!==n) check(5*w[next[j]]>=9*w[i])
  }
  const children=Array.from({length:n},()=>[])
  next.forEach((y,i)=>{ if(y!==n) children[y].push(i) })
  if (children.some((arr,k)=>sum(arr.map(i=>w[i]))>3*w[k])) return
  forests++
  if(down) decreasing++
  for(let mask=0;mask<(1<<n);mask++) {
    const marked=i=>Boolean(mask&(1<<i))
    if(next.some((y,i)=>y===n&&!marked(i))) continue
    if(children.some(arr=>arr.filter(i=>!marked(i)).length>1)) continue
    const end=[]
    for(let i=n-1;i>=0;i--) end[i]=marked(i)?i:end[next[i]]
    const total=Array(n).fill(0),pre=Array(n).fill(0)
    let edges=0
    for(let i=0;i<n;i++) {
      check(marked(end[i]))
      total[end[i]]+=w[i]
      if(marked(i)&&next[i]!==n) {
        const parent=end[next[i]]
        check(parent>i)
        pre[parent]+=w[i]
        edges++
      }
    }
    check(sum(total)===sum(w))
    for(let i=0;i<n;i++) {
      check(total[i]<=(alternate?5:2)*w[i])
      check(pre[i]<=3*total[i])
    }
    check(edges===bits(mask).length-next.filter(x=>x===n).length)
    if(children.some(x=>x.length>1)) mergers++
    partitions++
  }
}
function extend(n,next=[]) {
  if(next.length===n) return forest(next)
  for(let i=next.length+1;i<=n;i++) extend(n,next.concat(i))
}
extend(7)
check(forests===5040 && mergers>0)
const increasing={forests,partitions,mergers}
alternate=true
forests=partitions=mergers=0
extend(7)
check(decreasing>0 && mergers>0)
// Test the geometric sum in Section 2 with 513 possible scales.
// Use a common denominator 2^512 to keep the comparisons exact.
let sums=0
for(let i=0n;i<=512n;i++) {
  for(const s of [2n**i,2n**(i+1n)-1n]) {
    let charge=0n
    for(let n=i;n<=512n;n++) charge+=2n*s*2n**(512n-n)
    check(charge<=8n*2n**512n)
    sums++
  }
}
console.log(JSON.stringify({matrices,paired,removed,sums,increasing,alternate:{forests,partitions,mergers,decreasing}}))
