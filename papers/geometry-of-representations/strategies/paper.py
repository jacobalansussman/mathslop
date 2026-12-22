"""Build the paper with Python 3, ReportLab and Matplotlib. Run next to results.json."""
from pathlib import Path
import json
import matplotlib as mpl
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fonts
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph

mpl.rcParams['mathtext.fontset']='stix'
mpl.rcParams['mathtext.fallback']='stix'
M=MathTextParser('path')
R=json.loads(Path('results.json').read_text())
out=Path('Strategies-in-sequence.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Compression strategies in sequence')
c.setAuthor('mathslop | AI-assisted research draft')
navy=HexColor('#142941')
teal=HexColor('#006960')
muted=HexColor('#496074')
pale=HexColor('#E9F5F1')
edge=HexColor('#CBDAD9')
rust=HexColor('#9A481E')
ink=HexColor('#172533')
white=HexColor('#FFFFFF')
registered={}
page=0
y=0

def text(X,Y,txt,size=10,font='Helvetica',color=ink,right=False):
    c.setFont(font,size)
    c.setFillColor(color)
    (c.drawRightString if right else c.drawString)(X,Y,txt)

def rule(Y):
    c.setStrokeColor(edge)
    c.setLineWidth(.65)
    c.line(x,Y,x+span,Y)

def start(section,title):
    global page,y
    page+=1
    c.bookmarkPage('p'+str(page))
    c.addOutlineEntry(title,'p'+str(page))
    text(x,755,'MATHSLOP     /     GEOMETRY OF REPRESENTATIONS',9,'Helvetica-Bold',teal)
    text(x+span,755,'RESEARCH DRAFT     /     22 DEC 2026',9,'Helvetica-Bold',muted,True)
    rule(744)
    text(x,718,section.upper(),10,'Helvetica-Bold',rust)
    z=25 if page>1 else 26
    if fonts.stringWidth(title,'Times-Bold',z)>span:
        raise ValueError(title)
    text(x,685,title,z,'Times-Bold',navy)
    y=670
    rule(46)
    text(x,28,'Compression strategies in sequence',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    15'%page,9,'Helvetica-Bold',teal,True)

def end():
    print('page',page,'bottom',round(y))
    if y < 48: print('PAGE OVERFLOW')
    c.showPage()

def par(s,sz=11.6,lead=15.1,gap=8,shade=False):
    global y
    d=11 if shade else 0
    p=Paragraph(s,ParagraphStyle('p',fontName='Times-Roman',fontSize=sz,leading=lead,
                    textColor=navy if shade else ink,spaceAfter=0,allowWidows=1))
    h=p.wrap(span-2*d,720)[1]
    if shade:
        y-=4
        c.setFillColor(pale)
        c.rect(x,y-h-16,span,h+16,fill=1,stroke=0)
        c.setFillColor(teal)
        c.rect(x,y-h-16,2.5,h+16,fill=1,stroke=0)
        y-=8
    p.drawOn(c,x+d,y-h)
    y-=h+gap+(8 if shade else 0)

def sub(title):
    global y
    y-=15
    text(x,y,title,12,'Helvetica-Bold',teal)
    y-=7

def eq(tex,size=14,gap=8):
    global y
    w,h,dep,glyphs,rects=M.parse('$'+tex+'$',dpi=72,prop=FontProperties(size=size))
    if w>span: print('WIDTH', w, tex)
    left=x+(span-float(w))/2
    base=y-float(h)+float(dep)-2
    for font,sz,ch,dx,dy in glyphs:
        if font.fname not in registered:
            name='eq'+str(len(registered))
            fonts.registerFont(TTFont(name,font.fname))
            registered[font.fname]=name
        text(left+float(dx),base+float(dy),chr(ch),float(sz),registered[font.fname],navy)
    c.setFillColor(navy)
    for dx,dy,wi,he in rects:
        c.rect(left+float(dx),base+float(dy),float(wi),float(he),fill=1,stroke=0)
    y-=float(h)+gap+3

def table(headers,data,widths,row=23):
    global y
    assert sum(widths)==span
    y-=2
    for i,values in enumerate([headers]+data):
        c.setFillColor(navy if i==0 else (pale if i%2 else white))
        c.rect(x,y-row,span,row,stroke=0,fill=1)
        xx=x
        for t,w in zip(values,widths):
            face='Helvetica-Bold' if i==0 else 'Helvetica'
            if fonts.stringWidth(str(t),face,10)>w-12: raise ValueError(t)
            text(xx+w-8 if xx!=x else x+8,y-row/2-3.4,str(t),10,face,
                 white if i==0 else navy,xx!=x)
            xx+=w
        y-=row
    rule(y)
    y-=10

def ref(n,s,url):
    global y
    text(x,y-10,'['+str(n)+']',9.5,'Helvetica-Bold',teal)
    text(x+21,y-10,s,9.6,'Helvetica',navy)
    if fonts.stringWidth(s,'Helvetica',9.6)>span-22:raise ValueError(s)
    c.linkURL(url,(x+19,y-14,x+span,y+2),relative=0,thickness=0)
    y-=16


start('Note 03   /   The geometry of mathematical representations','Compression strategies in sequence')
par('How much memory must survive a chain of changes in representation? We give an exact entropy formula for any fixed finite chain, then exhibit pairs of chains that agree on every proper projection yet have different asymptotic costs.',13.3,17.3)
par('<b>The main distinction.</b> The formula takes a limit over block sizes. At each size it optimizes a finite graph of compatible partitions. We can compress the graph recursively, recover a code and derive a dual lower bound. We also identify conditions under which one copy of the random variables suffices. The general one-copy problem remains open here.',12,15.5,shade=True)
sub('A pair of systems that fool every shorter test')
par('Take any number of stages from three onward. Each visible symbol is a point in a plane over the integers modulo an odd prime p. Impose one condition on the full sequence. Its final value minus the sum of all previous values must belong to a specified set of p points. Compare a line with a parabola.')
par('With uniform legal inputs, delete any one stage. Both systems now give exactly the same uniform distribution on all remaining symbols. The total numbers of legal sequences also agree. Even the counts of possible continuations on every interval are identical. Yet with the same packet sizes their optimal peak storage rates differ.')
table(['Allowed set','Lower bound','Achievable','Unit'],[
 ['Line','9.9787','9.9787','bits per copy'],
 ['Parabola','13.1791','13.3049','bits per copy']],[142,120,115,129],24)
par('Here p = 1009. The table shows rates rounded to four decimals. As p grows, the ratio of optimal rates tends to 4/3. The bounds are independent of the number of middle stages, and the lower bound allows arbitrary joint encoding over all copies.')
sub('Reading guide')
par('<b>Pages 2–5.</b> Model, exact regularized theorem, proof and recursive reduction of the strategy space.<br/><b>Pages 6–8.</b> One-copy lower and upper bounds, shared auxiliary variables and cases of equality.<br/><b>Pages 9–12.</b> The two plane examples, explicit encoders and a tensor inequality for the lower bound.<br/><b>Pages 13–15.</b> A one-copy certificate, consequences, tests, remaining questions and sources.')
par('AI-assisted research draft for independent review. The statements concern zero-error storage and communication in a specified model. No claim of priority or formal verification is made.',10.9,14.1)
end()

start('02   /   The model','From observations to strategies')
par('Let X be a nonempty finite set of legal traces x = (a<sub>0</sub>, …, a<sub>m</sub>), with m at least one. A<sub>i</sub> reads the i-th coordinate. We encode n traces jointly, and every element of X<super>n</super> must decode correctly. An offline sender knows the full input. It chooses an initial label and a packet at each transition. The receiver has a clock and a fixed public code. Its update has the form')
eq(r'(A_{i+1}^n,Z_{i+1})=D_i(A_i^n,Z_i,M_i),\qquad |M_i|\leq q_i^n,\quad r_i=\log_2 q_i.')
par('Here bars denote alphabet size, and q<sub>i</sub> is a positive integer. The receiver cannot inspect prior outputs or the original input. The current visible word and the public code are free. We count the peak persistent label size K across stages, with no final label. Temporary workspace and setup time are separate. Let K<sub>n</sub> be the minimum K. Independent concatenation gives K<sub>u+v</sub> at most K<sub>u</sub>K<sub>v</sub>, so the limiting rate exists.')
eq(r'R=\lim_{n\to\infty}\frac{\log_2 K_n}{n}=\inf_{n\geq1}\frac{\log_2 K_n}{n}.')
sub('The new optimization variables')
par('Fix a probability law P on X, and group k independent draws into a block. A strategy is a path of partitions S<sub>0</sub>, …, S<sub>m</sub> of X<super>k</super>. A partition is represented by its cell index. Each S<sub>i</sub> must determine A<sub>i</sub><super>k</super>. Set S<sub>0</sub> = A<sub>0</sub><super>k</super> and S<sub>m</sub> = A<sub>m</sub><super>k</super>. Initial storage will enter through the first transition. Define the normalized costs in bits by')
eq(r'h_i=\frac{1}{k} H(S_i\mid A_i^k),\qquad b_i=\frac{1}{k} H(S_{i+1}\mid S_i).',15.4)
par('Each vertex pays for the distinctions it keeps beyond the visible word. Each edge pays for the next refined state given the current one. Both edges at an interior vertex must use the same partition. This is the compatibility constraint that independent optimizations lose.')
sub('Price a choice over every interval')
eq(r'F(h,b)=\max_{0\leq i\leq j\leq m}\left(h_i+\sum_{t=i}^{j-1}(b_t-r_t)\right).',15.4)
par('When i = j we simply pay for storage. For a longer interval we add the information needed to meet future packet deficits. The decoder can carry a prefix of a future message while it still has room. This explains why a surplus in an earlier packet can offset a later deficit, but a late packet cannot repair a missed deadline.',11.3,14.5,shade=True)
par('<b>Example.</b> If the three message lengths are 2, 1, 4 and the packet capacities are 1, 3, 2 bits, the last message needs two bits in advance. The middle packet can carry both along with its own bit. Only one bit must be loaded at the start. These buffers are in addition to the chosen partition labels.',11.1,14.2)
end()

start('03   /   Exact characterization','A game on whole paths of partitions')
par('For fixed k and P let C<sub>k</sub>(P) be the convex hull of the finitely many cost vectors (h,b) from page 2. Mixing means using different paths on disjoint groups of copies. Define')
eq(r'G_k=\max_{P\in\Delta(X)}\ \min_{(h,b)\in C_k(P)} F(h,b).',15.5)
sub('Theorem 1. Any fixed number of stages')
eq(r'R=\lim_{k\to\infty}G_k=\inf_{k\geq1}G_k=\max_{P,\lambda}\ \inf_{k\geq1}c_k(P,\lambda).',16.3)
par('Here λ is a probability distribution on the intervals [i,j), including the zero-length ones. Write α<sub>i</sub> for the weight of intervals beginning at i and β<sub>t</sub> for the weight crossing transition t. The last expression uses one deterministic path at a time.')
eq(r'c_k(P,\lambda)=\min_{\mathrm{paths}}\left\{\sum_i\alpha_i h_i+\sum_t\beta_t(b_t-r_t)\right\}.',15)
par('In particular, the same law P and the same interval weights can certify the rate against every block size. Checking such a certificate in general still requires a bound uniform in k. A large value at a single k does not give that certificate.',11.2,14.4,shade=True)
sub('Proof of the lower bound and duality')
par('Run an optimal k-copy code under any product law. Use the actual visible word and label as the interior partition. Then each h is at most log<sub>2</sub> K<sub>k</sub> / k. After the first transition each b is at most its packet rate. At the first transition b<sub>0</sub> is at most r<sub>0</sub> + log<sub>2</sub> K<sub>k</sub> / k, and h<sub>0</sub> is zero. Thus every interval costs at most log<sub>2</sub> K<sub>k</sub> / k. Taking the maximum over P proves G<sub>k</sub> is at most this quantity.')
par('Page 4 proves the other direction. For fixed k it constructs n-copy codes using at most nG<sub>k</sub> + O<sub>k,X,m</sub>(log(n+1)) bits. Consequently R is at most every G<sub>k</sub>, and the two bounds force convergence.')
par('For fixed P, finite minimax [3] exchanges the mixture of paths and the mixture of intervals. Thus G<sub>k</sub> = max<sub>P,λ</sub> c<sub>k</sub>. Each c<sub>k</sub> is continuous on a fixed compact domain. Concatenation of independent paths makes k c<sub>k</sub> subadditive at each (P,λ). In particular c<sub>dk</sub> is at most c<sub>k</sub>.')
par('Take maximizers at block sizes l! and a convergent subsequence. For any fixed k, all sufficiently late factorials are multiples of k. Continuity implies c<sub>k</sub> at the limiting pair is at least R. This holds for every k. The reverse bound follows from c<sub>k</sub> at most G<sub>k</sub>, completing the proof.')
par('<b>Reading the bounds.</b> Each G<sub>k</sub> is an upper bound on R. A lower bound can instead come from one fixed law and price vector if every block strategy pays at least the claimed amount. The maximum need not be recomputed separately at every block size.',11,14)
end()

start('04   /   The encoding argument','From average entropy to exact recovery')
par('Fix k. For each empirical law P of the n traces, choose a minimizing mixture of paths for that law. We show how to meet its entropy costs on <i>every</i> word of that type. All constants here may depend on k and the fixed alphabets. The argument uses the method of types [2].')
sub('1. Arrange the traces into blocks')
par('For each path l of weight θ<sub>l</sub> and each block x in X<super>k</super>, prescribe the following number of copies of that block in a segment assigned to l.')
eq(r'N_{\ell,x}=\left\lfloor (n/k)\,\theta_\ell\,P^{\otimes k}(x)\right\rfloor.')
par('Before rounding, each single symbol a occurs exactly nP(a) times across the blocks, counting all k positions. Rounding down leaves a nonnegative integral remainder of bounded length. Store that tail directly. Permuting whole blocks inside each segment gives a set of arranged words of size at least 2 raised to nH(P) divided by a polynomial in n.')
par('Indeed the product of the segment multinomials has that logarithm up to O(log(n+1)). The corresponding unrounded log sizes are the segment lengths in blocks times kH(P). In the factorial estimate each of the finitely many counts changes by O(1), changing each term x log x by O(log(n+1)). This is uniform even for very small θ or P.')
sub('2. Cover all words of the type')
par('A random coordinate permutation sends any fixed word uniformly around its type class, whose size is at most 2 raised to nH(P). Thus a polynomial list of permutations covers the entire class, by choosing enough independent permutations to make each miss probability smaller than |X| raised to –n divided by two, and using a union bound. Fix such lists publicly. Retain the type and a successful list index in O(log(n+1)) bits. The decoder can reorder each visible word and undo the permutation on output.')
sub('3. Store the cell and meet all deadlines')
par('For the arranged words each group has a fixed block type. Counting conditional type classes, the current cell given the visible word takes at most n h<sub>i</sub> + O(log(n+1)) bits. The next cell given the current one takes at most n b<sub>i</sub> + O(log(n+1)) bits. Here h and b are the mixture averages. Use fixed widths L<sub>i</sub> for the latter indices and concatenate them in time order. Let W<sub>m</sub> = 0 and set')
eq(r'W_i=\max\{0,L_i+W_{i+1}-\lfloor nr_i\rfloor\}.',14.8)
par('Keep the first W<sub>i</sub> bits of the unconsumed stream. The packet completes L<sub>i</sub> + W<sub>i+1</sub> bits. Decode the next cell, retain its local index and leave the prescribed prefix. Initially the sender preloads W<sub>0</sub> bits. Unrolling the recursion gives exactly the interval maximum up to logarithmic overhead. No packet exceeds its budget.',11.2,14.5,shade=True)
end()

start('05   /   Recursion on strategies','When can two compression plans be merged?')
par('Fix k and P. At each stage list all partitions refining the visible one, with the endpoints fixed. Write h(u) for the vertex cost and b(u,v) for the edge cost. The path optimization uses ordinary backward dynamic programming with terminal value zero.')
eq(r'V_i(u)=\alpha_i h(u)+\min_v\{\beta_i[b(u,v)-r_i]+V_{i+1}(v)\}.',15)
par('The second recursion acts on this graph itself. Give the terminal vertex one class. At each earlier layer replace a vertex u by the following signature, with C ranging over the successor classes.')
eq(r'\sigma_i(u)=\left(h(u),\ \left(\min_{v\in C} b(u,v)\right)_{C}\right).',16.2)
sub('Proposition 2. One quotient works for every interval weighting')
par('Merge vertices with identical signatures, retaining an attaining successor in every target class for each original vertex. For any nonnegative weights the value is constant in every class. This follows by backward induction. Inside a successor class the continuation value is fixed, and nonnegative β lets us use its cheapest incoming edge. The stored choices lift a minimizing path back to the original graph.')
par('The same proof preserves a stronger property. For any original path start at its first vertex and repeatedly choose a cheapest edge into the next prescribed class. The new path has the same storage costs and no larger cost on any transition. The quotient therefore preserves all upper budget tests on the convex hull. It may still have more classes than a minimal quotient.')
sub('An example with exact arithmetic')
par('Take uniform binary traces (a,b,c,a + b + c), with addition modulo two. In either middle layer, each visible value has four possible traces. Each four-element set has 15 partitions. The two fibers can be partitioned independently.')
table(['Layer','Original vertices','Backward classes'],[
  ['Initial',1,1],['First middle',225,28],['Second middle',225,25],['Final',1,1]],[160,160,186],19)
par('There are 50,625 pairs of middle partitions and 700 pairs of resulting classes. At unit price on the full interval the minimum sum of edge entropies is two bits. Save the parity a + b at the first middle stage, then a + b + c at the second. The final bit is determined. Given a, four futures prove optimality.')
par('This is the recursive step inspired by the earlier ATG work. It groups partitions by the cost of their possible continuations. The graph can still be large.',10.9,14.0,shade=True)
end()

start('06   /   What one copy can prove','A single-letter lower bound')
par('The block size k in Theorem 1 can grow without bound. Can a single draw of the random trace replace that limit? Denote the random full trace by X as well. Let T<sub>i</sub> be arbitrary jointly distributed finite random variables given X, each determining A<sub>i</sub>. Set the two end variables equal to the corresponding visible symbols. Use these one-copy costs.')
eq(r'h_i=I(X;T_i\mid A_i),\qquad b_i=I(X;T_{i+1}\mid T_i).',15.2)
par('For fixed P and λ, let L(P,λ) be the infimum of the weighted expression on page 3 with these costs. Deterministic variables are allowed. Correlated random choices at adjacent stages are also allowed. We will see why the latter deserve attention.')
sub('Proposition 3. Slicing a block strategy')
eq(r'L(P,\lambda)\ \leq\ \inf_{k\geq1} c_k(P,\lambda).',16)
par('Let a deterministic path on k copies have cells S<sub>i</sub>. Choose a uniform independent index J. For each interior stage use the same index and the same past.')
eq(r'X=X_J,\quad T_i=(J,S_i,X_{<J})\quad (0<i<m),\qquad T_0=A_{0,J},\quad T_m=A_{m,J}.')
par('An interior variable determines its current visible symbol. By independence across copies and the chain rule, I(X<sub>J</sub> ; T<sub>i</sub>) equals H(S<sub>i</sub>)/k, since S<sub>i</sub> is deterministic given the block. Subtract H(A<sub>i</sub>) to get exactly the memory term. For an edge between interior stages we obtain')
eq(r'I(X_J;T_{i+1}\mid T_i)=\frac{1}{k} I(X^k;S_{i+1}\mid S_i)=\frac{1}{k}H(S_{i+1}\mid S_i).',14.8)
par('At the first edge enlarge the conditioning in the subtracted entropy from the single visible symbol to the entire starting word. Explicitly, the following comparison uses independence of the copies.')
eq(r'I(X_J;T_1\mid A_{0,J})\leq \frac{1}{k} I(X^k;S_1\mid A_0^k)=\frac{1}{k}H(S_1\mid A_0^k).')
par('At the last edge, conditioning on earlier full traces gives at most the entropy obtained by conditioning only on earlier final symbols and S<sub>m–1</sub>. This is at most H(A<sub>m</sub><super>k</super> | S<sub>m–1</sub>)/k. The one-edge case is immediate. All weights are nonnegative, proving the bound.')
par('The common past in this construction can correlate the interior variables even after X is fixed. Independently sampling a codebook for each layer could destroy that correlation. We next give one way to retain it explicitly.',11.2,14.4,shade=True)
end()

start('07   /   A construction from one copy','How to reuse a random choice')
par('Choose finite auxiliary variables Y<sub>1</sub>, …, Y<sub>d</sub> in a directed acyclic graph, in topological order. Given X their joint law must factor as the product of channels from X and the parents of each node. Stage i retains a set D<sub>i</sub> containing every ancestor of its nodes. Take D<sub>0</sub> and D<sub>m</sub> empty and set')
eq(r'T_i=(A_i,Y_{D_i}),\qquad P(y\mid x)=\prod_{v=1}^d P(y_v\mid x,y_{\mathrm{pa}(v)}).')
par('For instance, a common parent W may be retained in two adjacent stages along with different children. A child can depend on X and W. Retaining the parent identifies the same conditional list at both stages. Denote the infimum of weighted one-copy costs over these choices by U(P,λ).')
sub('Proposition 4. The common choices can be implemented')
eq(r'L(P,\lambda)\ \leq\ \inf_{k\geq1}c_k(P,\lambda)\ \leq\ U(P,\lambda).',15.7)
par('We prove the upper bound. For a k-word of empirical law Q on X, round the joint law induced by Q and the channels to a joint type, preserving Q by rounding counts within each x. Every probability changes by O(1/k) and every entropy by O(log(k+1)/k), uniformly for these fixed alphabets. Use the unrounded Q law in the exponents below. All polynomial factors can absorb this rounding.')
sub('1. Prepare the lists')
par('For each node v and each admissible parent word tuple, independently draw a list of words uniformly with replacement from the rounded conditional type given the parents. With a sufficiently large fixed c use length')
eq(r'\left\lceil (k+1)^c\,2^{k I(X;Y_v\mid Y_{\mathrm{pa}(v)})}\right\rceil.')
par('Given an admissible tuple of the trace word and all earlier node words, the probability that a draw extends the prescribed joint type is the ratio of two conditional type counts. Its exponent is minus I(X, earlier nodes ; Y<sub>v</sub> | parents). By the factorization this equals minus I(X ; Y<sub>v</sub> | parents). The polynomial multiplier makes the chance of no extension at most exp(–k²) for large k. A union bound over exponentially many tuples suffices.')
par('This lets the encoder pick words in order for every trace, deterministically using the first successful entry. The decoder state can use the selected words themselves. An index needed to reach one of them is counted only among words compatible with information already held.',11.1,14.3,shade=True)
par('The ancestor condition has a concrete purpose. When the receiver keeps a child, it has the parent words needed to identify its list. When the receiver adds a missing parent, no old child of that parent can already reveal details of the draw. Both facts matter for the cost calculation on the next page.',11.25,14.5)
end()

start('08   /   Pricing the shared lists','When the two one-copy bounds agree')
sub('2. Bound the number of compatible choices')
par('For any node v, let E denote a collection of other nodes preceding v or unrelated to v, with no descendants of v, together with any visible symbols. Include all parents. Fix their words. A list entry is compatible with the joint marginal type with probability at most a polynomial times 2 raised to –k I(Y<sub>v</sub> ; E | parents). Its expected count in the list is at most a polynomial times')
eq(r'2^{k[I(X;Y_v\mid Y_{\mathrm{pa}(v)})-I(E;Y_v\mid Y_{\mathrm{pa}(v)})]}=2^{k I(X;Y_v\mid E)}.')
par('The equality uses conditional independence of the node and its other nondescendants given X and its parents. For a count Z of mean M, independence of the draws gives E exp(Z) at most exp((e – 1)M). The chance that Z exceeds 2M + k² is at most exp(–k²). A union bound over all fixed tuples and all required marginals gives these bounds and the coverage on page 7 simultaneously.')
sub('3. Price a transition')
par('To enumerate a state from its visible word, add its nodes in topological order. The exponents telescope to h<sub>i</sub>. For the next state, first enumerate its visible word given T<sub>i</sub>, paying H(A<sub>i+1</sub> | T<sub>i</sub>). Keep common words and add only missing nodes in order. No missing node has a descendant in the old set, by ancestor closure. The chain rule gives total exponent b<sub>i</sub>.')
par('Store the empirical type in every interior state. It adds O(log(k+1)) bits, including on the first edge. Under independent P draws the type converges to P. Averaging the conditional log counts gives the desired entropy costs up to o(k) by continuity and boundedness. This proves Proposition 4.')
sub('Corollary 5. A test using the dual prices')
par('At any interior i with α<sub>i</sub> at least β<sub>i</sub>, replace T<sub>i</sub> by A<sub>i</sub>. Incoming cost cannot increase. Outgoing cost rises by at most h<sub>i</sub>, since adjoining T<sub>i</sub> to the next variable bounds its information. The saved memory payment covers that rise. If no two remaining interior indices are adjacent, conditionally independent private nodes realize all remaining incident costs. Hence the bounds coincide at such prices.')
par('More generally choose a set C of interior indices meeting every edge between two interior stages. Replace the variables at those indices by visible symbols. The same argument gives a quantitative bound. Minimize over these vertex covers of a path.')
eq(r'0\leq U(P,\lambda)-L(P,\lambda)\leq \min_C\ \sum_{i\in C}(\beta_i-\alpha_i)_+\,H(X\mid A_i).',14.1)
par('<b>Three stages.</b> There is only one interior node, so equality always holds. With endpoints A,C and T<sub>1</sub> = (B,Y), the three costs are I(X ; Y | B), H(B | A) + I(C ; Y | A,B) and H(C | B,Y). These are exactly the quantities in Note 2 [1]. Page 14 explains the packet constraint.',11.1,14.2,shade=True)
end()

start('09   /   A family at every length','Delete any stage and the difference vanishes')
par('Let p be an odd prime, G the two-dimensional vector space over the field with p elements, g = p² and L = log<sub>2</sub> p. Use s middle stages for any s at least one. Each visible symbol belongs to G. The trace and its only restriction are')
eq(r'(A,B_1,\ldots,B_s,D),\qquad D=A+\sum_{i=1}^s B_i+E,\qquad E\in H.',15.7)
par('The first and last packets each have p choices per copy. Every intervening packet has g choices. Compare these two sets, with t ranging over the field.')
eq(r'H_{\mathrm{line}}=\{(t,0)\},\qquad H_{\mathrm{par}}=\{(t,t^2)\}.',16)
sub('Theorem 6. A separation invisible in every proper marginal')
par('For both sets, every proper projection of the uniform legal trace is uniform on the full projected alphabet. The interval continuation counts agree, including on the complete interval. Yet the two optimal storage rates satisfy')
eq(r'R_{\mathrm{line}}=L,\qquad \frac{4L}{3}-\frac{1}{3}\log_2(1+3p^{-1/3})\ \leq\ R_{\mathrm{par}}\ \leq\ \frac{4L}{3}.',15.7)
par('The gap is positive for p at least five. As p grows, the additive uncertainty in the parabolic rate tends to zero. The ratio of the two rates tends to 4/3. Pages 10–12 give a code and a counting bound, without assuming an answer to the one-copy question.')
sub('Why shorter descriptions agree')
par('Fix all but one of the visible coordinates. For each of the p offsets there is a unique completion because the missing coordinate has coefficient 1 or –1. The completions are distinct. Deleting more coordinates just takes another uniform marginal. This proves equality of the projected supports and laws, including all shorter windows. Both full traces are uniform on g raised to s + 1 times p legal tuples. Even the entire vector of subset entropies, including joint entropy, is identical.')
par('On any proper interval [i,j] there are g raised to j – i possible continuations of each current value. On the full interval there are g raised to s times p continuations per starting value. These pass the tests from [1] with a label of size p. The first packet and label together can name the first middle symbol. At the end the final packet and label together can name a plane point.')
par('The difference appears when the same state must serve many histories. Two translates of the line are equal or disjoint. Two distinct translates of the parabola meet in at most one point. The next pages turn this incidence difference into a quantitative memory requirement.',11.2,14.5,shade=True)
end()

start('10   /   The compression side','Three jobs for three copies')
sub('The line needs one field element')
par('For every copy let the first label hold the second coordinate of B<sub>1</sub>. The first packet supplies its first coordinate. At this update replace the label by the second coordinate of A. Each intervening packet names the next middle point, while the label accumulates the second coordinate of the point just left. At the final step add the last middle point’s second coordinate. The offset contributes zero there. The last packet supplies the first coordinate of D.')
par('The first middle point has g possibilities for every A, and the first packet has only p possibilities. Thus the label must have at least p choices per copy, including under repetition. The line construction meets that count.')
sub('A three-copy construction for the parabola')
par('Assign three different tasks to three copies. In the first transition the packet sends one coordinate of each first middle point. The starting label contains the other three coordinates and the single parameter t of the offset in copy 2. Each interior label will hold two full plane points, a total of four field elements.')
table(['Copy','State entering middle stage i','Last packet'],[
 ['1','A plus the sum of earlier middle points','Offset parameter t'],
 ['2','A plus E and all earlier middle points','Nothing'],
 ['3','No saved point','Both coordinates of D']],[54,297,155],25)
par('At each intervening transition add the current middle point into each retained sum for its own copy. The packet transmits all three next visible points. At the end the first copy uses its t to add the missing offset. The second copy already included the offset at the start. The third reads D directly. The last packet carries three field elements in total, exactly its budget.')
eq(r'\frac{\log_2 K_3}{3}\ \leq\ \frac{1}{3}\log_2 p^4=\frac{4}{3}L.',16)
par('This upper bound only uses the size of the offset set. One can number any p offsets. The encoder and the updates need a constant number of field operations per copy per transition for the displayed sets. They work at every length. Independent triples and a bounded leftover suffice for an arbitrary number of copies.')
par('<b>Why the order of the jobs matters.</b> In copy 2 the sender preloads the offset while A is still visible. The other two copies share the last packet unequally. Averaging their individual storage maxima would charge too much. Combining their demands at each stage before taking a maximum is what achieves four elements.',11.1,14.5,shade=True)
end()

start('11   /   The impossibility side','A cubic inequality that survives repetition')
par('Let M have rows indexed by u in G, columns indexed by v in G and entry one exactly when v – u lies on the parabola. Every row and column has p ones. Any two distinct columns occur together in at most one row. Indeed for a nonzero difference (a,b) the equations t – t′ = a and t² – (t′)² = b determine both parameters if a is nonzero. If a is zero there is no solution.')
sub('Lemma 7. The one-copy estimate')
eq(r'\|Mf\|_3\leq C_p\|f\|_{3/2},\qquad C_p=(p+3p^{2/3})^{1/3}.',16.4)
par('Use counting measure. We may take f nonnegative, since M is nonnegative. Normalize the sum of f raised to 3/2 to one. Expand the cube of the sum on each row and add over rows. There are three kinds of ordered triples of columns.')
par('<b>All equal.</b> These contribute p times the sum of the cubes of f, by column regularity.')
par('<b>Exactly two equal.</b> A pair of distinct columns occurs together at most once. The contribution is at most three times the product of the sum of squares and the sum of entries. These two sums are at most 1 and g raised to 1/3 respectively. Thus this part contributes at most 3 times p raised to 2/3.')
par('<b>All distinct.</b> For three distinct column indices use the arithmetic–geometric mean inequality.')
eq(r'f_a f_b f_c\leq\frac{(f_a f_b)^{3/2}+(f_b f_c)^{3/2}+(f_c f_a)^{3/2}}{3}.',15)
par('For each ordered pair there are at most p – 2 choices for the third column. The three pair sums agree by cyclic relabeling, giving a total at most')
eq(r'(p-2)\sum_{a\ne b}f_a^{3/2}f_b^{3/2}=(p-2)\left(1-\sum_a f_a^3\right).')
par('Together the first and third contributions are at most p. Adding the second proves the lemma.')
sub('No product assumption on the tested sets')
par('The bound for the n-fold tensor power has constant at most C<sub>p</sub><super>n</super>. Split a nonnegative input by its first coordinate into slices f<sub>v</sub>. The output slice at u is the sum over v of M<sub>uv</sub> times the smaller tensor applied to f<sub>v</sub>. Take the 3-norm of each slice, apply the triangle inequality and induction, then apply the lemma to the vector of slice 3/2-norms. Its 3/2-norm equals the full input norm. This controls every input, including indicators of arbitrary sets of words.')
eq(r'\|M^{\otimes n} f\|_3\leq C_p^n\|f\|_{3/2}.',15)
end()

start('12   /   Applying the inequality','Every middle stage faces the same demand')
par('Fix a middle position i from 1 through s. For n copies let K<sub>0</sub> and K<sub>i</sub> be the initial and current label counts. At a fixed visible word b for B<sub>i</sub>, a row is a complete visible past (A through B<sub>i–1</sub>), and a column is a complete visible future (B<sub>i+1</sub> through D). Mark a pair when the full trace is legal.')
par('Collapse each past to its sum, and each future to D minus its middle points and b. Legality is precisely the tensor from page 11. Each row is repeated g raised to n(i – 1) times. Each column is repeated g raised to n(s – i) times. Repeating rows by a factor h multiplies the output 3-norm by h raised to 1/3. Summing groups of h input entries costs at most the same factor in the 3/2-norm by Hölder. Therefore, for arbitrary sets S of pasts and T of futures, the number of marked pairs satisfies')
eq(r'e_b(S,T)\ \leq\ C_p^n\, g^{n(s-1)/3}\, |S|^{2/3}|T|^{2/3}.',16)
sub('Cover the legal traces by decoder states')
par('For each pair (b,z) of current visible word and label, let S consist of pasts reaching it on some input. Let T consist of futures it can generate from the remaining packets. Their Cartesian product may contain illegal pairs. Counting only marked pairs still covers every legal trace. The following three budgets hold.')
eq(r'\#(b,z)\leq g^n K_i,\qquad \sum_{b,z}|S|\leq g^{ni}p^nK_0,\qquad |T|\leq g^{n(s-i)}p^n.',14.9)
par('For the middle bound count the starting word, its label and all packet strings through arrival at i. They determine the entire past and the current pair. For the final bound just count the remaining packet strings. Substitute into the incidence estimate and use the sum of |S| raised to 2/3 at most the number of sets raised to 1/3 times their total size raised to 2/3.')
eq(r'g^{n(s+1)}p^n\leq C_p^n g^{n(s-1)/3}(g^{n(s-i)}p^n)^{2/3}(g^n K_i)^{1/3}(g^{ni}p^n K_0)^{2/3}.',13.7)
par('Use g = p² and cancel. The resulting inequality holds at every middle position, including either end of the middle sequence.')
eq(r'\frac{2\log_2 K_0+\log_2 K_i}{3n}\ \geq\ \frac{4L}{3}-\frac{1}{3}\log_2(1+3p^{-1/3}).',16)
par('Replacing each label size by the peak proves Theorem 6. The stronger weighted inequality also shows how extra initial memory can lower the demand later. Nothing in the counting argument restricts the encoder to linear functions or separate treatment of copies.',11.2,14.5,shade=True)
par('<b>For scale.</b> At p = 1,000,003 the line costs about 19.932 bits. The parabola lies between 26.561 and 26.576 bits per copy, using outward rounding. The difference can grow without bound as the visible alphabet grows.',11.1,14.3)
end()

start('13   /   A general lower-bound certificate','Turning a matrix bound into interval prices')
par('There is a second way to use the tensor estimate. It produces explicit prices for Theorem 1 and applies to arbitrary trace sets. Fix an interior index i and a law P on the full trace X. Write B for the visible past strictly before i, V = A<sub>i</sub> and D for the remaining future. Given v, form a matrix M<sub>v</sub> on pasts and futures. Put a positive entry on every legal pair and zero elsewhere. Write M(X) for the entry on the observed trace.')
sub('Proposition 8. A certificate from one copy')
par('Choose 0 &lt; w &lt; 1. Let C<sub>v</sub> be the operator norm of M<sub>v</sub> from the space with exponent 1/w to the space with exponent 1/(1 – w), with counting measure. An upper bound on this norm also suffices. Then')
eq(r'R\ \geq\ H(X)-w\left(H(A_0)+\sum_t r_t\right)-(1-w)H(V)+\mathrm{E}\log_2\frac{M(X)}{C_V}.',14.6)
par('Price the entire interval [0,m) with weight w and the storage interval [i,i) with weight 1 – w. We prove this bound even for the arbitrary one-copy variables on page 6. Let T = T<sub>i</sub>. Within each conditional law given T, the visible value v is fixed. Let f and g be the conditional probability masses of B and D. By Hölder, the sum over all pairs of M<sub>v</sub>(b,d) f(b)<super>w</super> g(d)<super>w</super> is at most C<sub>v</sub>. Normalize those weights and use nonnegativity of relative entropy. Averaging gives')
eq(r'H(X\mid T)\leq w[H(B\mid T)+H(D\mid T)]+\mathrm{E}\log_2\frac{C_V}{M(X)}.',15)
sub('Why the two interval prices suffice')
par('Moving from left to right, retain all earlier visible symbols temporarily in the entropy calculation. The information in these symbols and T<sub>j+1</sub> is at most the information in those symbols and T<sub>j</sub> plus b<sub>j</sub>. Adjoining T<sub>j</sub> gives this bound because conditioning on deterministic functions of X can only decrease I(X ; T<sub>j+1</sub> | T<sub>j</sub>). Starting at A<sub>0</sub> gives the first inequality. For the second split the conditional entropy of the future by adjoining T<sub>j+1</sub>. Its mutual information term is at most b<sub>j</sub>, and the next symbol is determined. Drop T<sub>j</sub> in the remaining entropy and iterate.')
eq(r'H(B\mid T)+I(X;T)\leq H(A_0)+\sum_{t<i}b_t,\qquad H(D\mid T)\leq\sum_{t\geq i} b_t.')
par('Substitute both estimates, use I(X ; T) = H(V) + h<sub>i</sub>, and subtract the packet credits. The result bounds the weighted cost from below by the claimed expression. Proposition 3 and Theorem 1 finish the proof.')
par('<b>Plane example.</b> Take the uniform law, w = 2/3 and all legal entries one. Page 12 gives C<sub>v</sub> at most C<sub>p</sub> times g raised to (s – 1)/3. Substitution recovers Theorem 6. The very same inequality thus bounds arbitrary strategies through the one-copy dual.',11.2,14.3,shade=True)
end()

start('14   /   Consequences and limits','Which optimizations really need blocks?')
sub('Recovering the three-stage formula')
par('With one interior stage, Proposition 4 gives equality at all prices. Mixing channels and including the independent choice flag in Y makes the cost set convex. Preserve the trace law and the averages of H(X | B), H(C | A,B) and H(C | B) within the conditional laws indexed by Y. Carathéodory gives at most |X| + 3 values of Y, hence compactness.',11.3,14.5)
par('Minimax for a compact convex cost set and finitely many interval tests gives the minimum of F. Here F is max(h<sub>1</sub>, b<sub>0</sub> – r<sub>0</sub>) plus the positive part of b<sub>1</sub> – r<sub>1</sub>. If the latter is δ above zero, augment Y with an independent flag and reveal C on a δ / b<sub>1</sub> fraction of cases. This reduces b<sub>1</sub> by δ and increases each of the first two costs by at most δ. We can therefore impose the last packet constraint directly, giving [1].')
eq(r'R=\max_P\ \min_{Y:\ H(C\mid B,Y)\leq r_1}\ \max\{I(X;Y\mid B),\ H(B\mid A)+I(C;Y\mid A,B)-r_0\}.',13.4)
sub('How symmetry removes the search over source laws')
par('If coordinatewise relabelings act transitively on the legal traces, the uniform law maximizes c<sub>k</sub> at any λ. The minimum path cost is concave in the joint law of k traces by concavity of conditional entropy and nonnegative prices. It is invariant under independent relabelings on the copies because they permute the admissible paths. Averaging a product law over these actions gives the uniform product law.',11.3,14.5)
par('Both plane families have this symmetry. Translate each free input by a prescribed point and adjust the output by their sum. To change offsets, add a parameter on the line, or use the shear (x,y) to (x,y + 2tx) on all points and add (t,t²) to D. The latter sends the offset parameter u to u + t. Translations then match the free coordinates.')
sub('When does the isolated peak rate suffice?')
par('Let d<sub>i</sub> be the maximum number of next symbols for one current value. Allow isolated steps to preload their labels.')
eq(r'R_{\mathrm{loc}}=\max_i(\log_2 d_i-r_i)_+,\qquad \sup_{P,\lambda}L(P,\lambda)\leq R\leq\sup_{P,\lambda}U(P,\lambda)\leq G_1.',14.1)
par('The isolated peak suffices up to sublinear overhead exactly when every (P,λ) has infimum block cost at most R<sub>loc</sub>. Deterministic paths are allowed in U, giving the last inequality.',11.1,14.1)
sub('The unresolved step')
par('For a general chain, slicing supplies correlated random variables. The construction uses auxiliary variables whose parents are available wherever they are needed. We have neither proved that this always suffices to attain the one-copy lower bound nor exhibited a strict gap between that bound and R. The plane example separates proper projections from the full task. It does not settle this different question.',11.25,14.5,shade=True)
end()

start('15   /   Reproducibility','What was checked')
par('The companion programs use Python 3.10 or later and the standard library for the mathematical checks. Run <b>python3 check.py</b> in the strategies directory to regenerate the JSON results. The PDF generator separately uses ReportLab and Matplotlib.')
table(['Check','Count','Comparison'],[
 ['Prices on the parity example',R['strategies']['prices'],'50,625 paths per setting, both graph algorithms'],
 ['Other weighted graphs',R['strategies']['weighted_instances'],'Brute force, full and reduced dynamic programs'],
 ['Message schedules',f"{R['buffer_schedules']:,}",'Backward storage and every deadline interval'],
 ['Plane traces',f"{R['planes']['total']:,}",'All single deletions and decoding in all three roles'],
 ['Mixed blocks',f"{R['planes']['independent_blocks']:,}",'Both encoders, up to 30 intermediate stages'],
 ['Cubic estimates',f"{R['tensor']['cubic_tests']:,}",'Integer inequalities on nonnegative test vectors'],
 ['Two-copy rectangles',R['tensor']['rectangle_tests'],'Random row and column sets for p = 3']
],[161,58,287],21)
par('For integer input weights of total N, the strategy tests store each conditional entropy H as the exact rational number 2 raised to NH. Products and integer powers implement weighted sums and preserve comparisons. The code recovers a path in the original graph and checks its cost. These experiments test finite cases. They do not optimize over all block sizes or formally verify any limiting assertion.')
sub('Background and attribution')
par('The starting model and the three-stage result come from [1]. The type class estimates and game duality use [2,3]. Entropy characterizations of networks [4] and type graph estimates [5] are relevant precedents. The recursion here uses partitions and nonnegative tensors. It does not require a general theorem about arithmetic tensor geometry. No claim of priority is made.')
root='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'When do local compressions compose? Geometry of Mathematical Representations, note 2.',root+'When-compressions-compose.pdf')
ref(2,'I. Csiszár. The Method of Types. IEEE Transactions on Information Theory 44, 1998.','https://doi.org/10.1109/18.720546')
ref(3,'A. Karlin and Y. Peres. Game Theory, Alive. Theorem 2.3.1, finite minimax.','https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf')
ref(4,'T. H. Chan and A. Grant. Network Coding Capacity Regions via Entropy Functions.','https://arxiv.org/abs/1201.1062')
ref(5,'L. Yu, V. Anantharam and J. Chen. Graphs of Joint Types, Noninteractive Simulation, and','https://arxiv.org/abs/2102.00668')
text(x+21,y-6,'Stronger Hypercontractivity. arXiv:2102.00668.',9.6,'Helvetica',navy)
y-=15
sub('Scope of the limiting formula')
par('The horizon is fixed before taking n to infinity. The convergence proof gives no useful general cutoff for k. Enumerating partitions can require very large tables. The explicit plane encoders have a short implementation, while the unrestricted entropy construction is an existence result.',11.1,14.4,shade=True)
end()
c.save()
