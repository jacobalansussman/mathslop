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
out=Path('When-intervals-suffice.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('When Interval Counts Suffice')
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
    text(x,28,'When Interval Counts Suffice',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    14'%page,9,'Helvetica-Bold',teal,True)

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


start('Note 05   /   The geometry of optimal representations','When Interval Counts Suffice')
par('A sequence of mathematical observations can be cheap to reconstruct on each interval yet expensive to implement with a single evolving state. Which sequences escape this problem?',13.7,17.5)
par('<b>Answer for all interval prices.</b> Split any interval at an interior observation. Look at the information that the two halves can each recover exactly. Once that common information is given, the two halves must be independent. This test is necessary and sufficient for every weighted interval bound to be sharp at a fixed source law.',12.1,15.7,shade=True)
sub('Why the distinction matters')
par('The test gives a class of chains of arbitrary length where the search over longer blocks disappears from the entropy formula. When the test fails, it also gives three specific intervals that certify a loss. A separate reduction can still prove the one-copy formula in some of those cases.')
table(['Zero-error example','Interval rate','Certified limiting rate'],[
['Three stages, unequal ternary symbols','1','(1.10358757, 1.10358758)'],
['Four stages, two unequal pairs','1.169925…','(1.59932690, 1.59932692)']],[251,93,162],25)
par('Rates are bits of peak supplementary storage per trace. The first example was left between about 1.052 and 1.158 in Note 2. The second has two adjacent hidden states. We derive both enclosures from the same six-entry probability problem, with a finite numerical certificate for each.')
sub('How to read the note')
par('<b>Pages 2–3</b> specify the storage problem and its two distinct one-copy tests.<br/><b>Pages 4–6</b> prove the criterion, construct the states and bound the loss away from equality.<br/><b>Page 7</b> turns the criterion into a test on legal traces alone and gives a long-range obstruction.<br/><b>Page 8</b> removes an endpoint even when interval counts fail.<br/><b>Pages 9–12</b> derive and certify both numerical results.<br/><b>Pages 13–14</b> describe the checks, limitations and related work.')
par('Research draft for independent review. The proofs concern storage, exact decoding and fixed message budgets. The unrestricted one-copy question for chains remains open here. No claim of priority or formal verification is made.',11.2,14.3,shade=True)
end()

start('02   /   A finite chain','What does an interval cost?')
par('Let X be a nonempty finite set of legal traces (A<sub>0</sub>, …, A<sub>m</sub>). We also write X for a random trace with law P. Write A<sub>u:v</sub> for the tuple from u through v, including both endpoints. All logarithms are binary. Delete zero-probability traces when testing a fixed law.')
par('For n traces, an offline encoder sees all of them. At step i the receiver sees the current observation word and its saved label, then receives one of q<sub>i</sub><super>n</super> messages. It must reproduce the next observation word and its next saved label. Every input works. The final label is empty. Let K<sub>n</sub> be the minimum peak label count, r<sub>i</sub> = log q<sub>i</sub> and R the limit of (log K<sub>n</sub>)/n. Concatenation gives existence.')
sub('Three levels of accounting')
par('On one trace allow arbitrary jointly random finite states T<sub>i</sub> given X. Each determines A<sub>i</sub>. The two endpoints are their visible observations. Define')
eq(r'h_i=I(X;T_i\mid A_i),\qquad b_i=I(X;T_{i+1}\mid T_i).',16)
eq(r'C_{uv}=h_u+\sum_{i=u}^{v-1} b_i,\qquad D_{uv}=H(A_{u:v}\mid A_u).',16)
par('We postpone the fixed packet credits. For deterministic states on k independent copies use the same definitions with block variables and divide all entropies by k. Choose nonnegative weights λ on intervals [u,v], allowing u = v. Normalize to total one for the rate formula. Let α<sub>i</sub> be the mass starting at i and β<sub>i</sub> the mass crossing from i to i + 1. The weighted cost is')
eq(r'\sum_{u\leq v}\lambda_{uv} C_{uv}=\sum_i\alpha_i h_i+\sum_i\beta_i b_i.',15.8)
par('Write L for its infimum over one-copy random states, c<sub>k</sub> for its minimum over deterministic k-copy states and c<sub>*</sub> for the infimum of c<sub>k</sub> over k. All depend on P and the weights. Note 3 [2] gives')
eq(r'L\leq c_*\leq c_1,\qquad R=\max_{P,\lambda}\left(c_*(P,\lambda)-\sum_i\beta_i r_i\right).',16)
par('For the first inequality, select a uniform coordinate of a block and give each interior state the same earlier coordinates. The chain rule preserves interior costs and can decrease the endpoint costs. The rate formula uses a type covering argument, packet scheduling and minimax [2].',11.1,14.2,shade=True)
end()

start('03   /   Organizing the prices','One lower bound, two equality questions')
par('For arbitrary correlated random states we must be careful. The entire tuple of states can reveal more than the sum of the successive costs. Instead keep only the observations already produced and the last state. The chain rule gives')
eq(r'C_{uv}\ \geq\ I(X;A_{u:v},T_v\mid A_u)=D_{uv}+I(X;T_v\mid A_{u:v}).',15.4)
par('Indeed, appending T<sub>i+1</sub> to the observed history and T<sub>i</sub> costs at most b<sub>i</sub>. The difference is I(A<sub>u:i</sub> ; T<sub>i+1</sub> | T<sub>i</sub>), because the visible history is a function of X. Then discard T<sub>i</sub> while keeping the visible history. Iterate from the initial cost h<sub>u</sub>.')
sub('Order the intervals without changing the prices')
par('Only the starting and ending masses of λ matter to a strategy. Sort the starts and ends separately and match in order, splitting masses as needed. The j-th start is no later than the j-th end, because a valid matching originally existed. Equivalently, couple the quantiles of the two endpoint distributions. This pairing preserves α and β. Write ρ for the resulting interval weights.')
par('Among pairings with the same endpoints, this one maximizes the sum of interval entropies. For a ≤ b ≤ c ≤ d, replacing [a,d] and [b,c] by [a,c] and [b,d] gains')
eq(r'D_{ac}+D_{bd}-D_{ad}-D_{bc}=I(A_{a:b-1};A_{c+1:d}\mid A_{b:c})\geq0.',14.7)
par('Interpret an empty tuple as a constant. Sort inversions by this exchange for rational weights and use continuity for real weights. In particular, two positively weighted intervals in ρ cannot be strictly nested at both ends. Define the strongest such interval bound by')
eq(r'B=\sum_{u\leq v}\rho_{uv}D_{uv},\qquad B\leq L\leq c_*\leq c_1.',16.2)
par('<b>Two distinct questions.</b> Does the interval bound B match the minimum cost of a compatible strategy? If B is too small, can the richer one-copy bound L still equal c<sub>*</sub>? The first question has an exact answer on the next three pages. The second has a partial answer on page 8.',11.3,14.5,shade=True)
sub('Why rearrange the intervals?')
par('With one unit each on [0,3] and [1,2], the same path pays the same total as it would on [0,2] and [1,3]. It pays once for each starting state at 0 and 1 and has edge weights 1, 2, 1. But the second pair detects additional dependence between observations 0 and 3 given the two middle ones. It also lets us construct each saved state from ordered pieces.',11.45,14.7)
end()

start('04   /   The criterion','What can both halves recover exactly?')
par('Fix an interval [u,v] and a cut i, with u ≤ i ≤ v. Put Y = A<sub>u:i</sub> and Z = A<sub>i:v</sub>. The shared observation A<sub>i</sub> appears on both sides. Form a bipartite graph of the possible values of Y and Z, joining pairs of positive probability. Let G<sub>uiv</sub> be the connected component of the realized edge.')
par('Each side determines G. Every function determined by both sides is constant on adjacent edges and therefore factors through G. This is the classical common part [4]. It contains A<sub>i</sub>. Write')
eq(r'\delta_{uiv}=I(Y;Z\mid G_{uiv})=I(Y;Z)-H(G_{uiv}).',16)
par('Call the cut resolved when δ is zero. Equivalently the table of probabilities on each component has rank one. At each endpoint of the interval, G is just the visible observation and the cut is always resolved.')
sub('Theorem 1. Exact criterion at a fixed law')
par('The following are equivalent for a finite trace law P.',11.8,15)
par('<b>1.</b> Every interior cut of every interval is resolved.<br/><b>2.</b> For every interval weighting, B = L.<br/><b>3.</b> For every interval weighting, B = c<sub>*</sub>.<br/><b>4.</b> For every interval weighting, B = c<sub>1</sub>.')
par('For sufficiency at a particular weighting only cuts of intervals in the support of ρ need to be resolved. For necessity, one failed cut gives a witness with three equally weighted intervals. The quantifier “every weighting” is essential. One chosen packet schedule can have a sharp interval rate even if some cuts fail.',11.25,14.5,shade=True)
sub('The construction')
par('Use one deterministic state at time i. Include the visible symbol and every component belonging to a positively weighted ordered interval through i.')
eq(r'S_i=\left(A_i,\ (G_{uiv})_{u\leq i\leq v,\ \rho_{uv}>0}\right).',16.8)
par('At the endpoints the extra entries are redundant. This construction can be evaluated by connected-component searches on the trace table. The subtle point is whether combining these common functions introduces new costs elsewhere. The order of the intervals prevents that failure.')
par('<b>Example.</b> Let the four observations be x, y, x, y for independent fair bits. Put weight on [0,2] and [1,3]. The state at time 1 includes x because it must reproduce x again. The state at time 2 includes y for the same reason. The two states both store the pair, with their visible roles interchanged. Each of the two priced intervals pays exactly one bit.',11.2,14.4,shade=True)
end()

start('05   /   Proof of sufficiency','Why the same state works everywhere')
sub('1. A component can be updated in either direction')
par('Fix a positive interval [u,v]. Abbreviate its components to G<sub>i</sub>. At a transition inside it, G<sub>i+1</sub> is a function of the left half Y and A<sub>i+1</sub>, and also a function of the right half Z. Conditional data processing gives')
eq(r'H(G_{i+1}\mid G_i,A_{i+1})\leq I(Y;Z\mid G_i,A_{i+1})\leq\delta_{uiv}.',15.6)
par('The last inequality uses that A<sub>i+1</sub> is part of Z. The reverse argument gives H(G<sub>i</sub> | G<sub>i+1</sub>, A<sub>i</sub>) at most δ<sub>u,i+1,v</sub>. For resolved cuts these costs vanish. Components starting or ending at a transition boundary are determined by that visible symbol. Consequently the tuples (S<sub>i</sub>, A<sub>i+1</sub>) and (A<sub>i</sub>, S<sub>i+1</sub>) determine one another.')
sub('2. All other entries come from one side or the other')
par('Still fix [u,v] and its cut at i. For any other ordered interval [a,b] through i, either a ≥ u or b ≤ v. In the former case its component can be read from Y. In the latter it can be read from Z. Thus S<sub>i</sub> consists of G<sub>i</sub> together with separate functions of the two halves. Conditioning successively on such functions can only decrease their conditional mutual information.')
eq(r'I(A_{u:i};A_{i:v}\mid S_i)\leq\delta_{uiv}.',16.6)
par('At the beginning of [u,v] the entire S<sub>u</sub> is determined by A<sub>u:v</sub>. Any other interval starting there contributes just A<sub>u</sub>. Any earlier start has an end no later than v.')
sub('3. Telescope the cost of the remaining observations')
par('Under resolution, the two previous steps give the exact recursion for u ≤ i < v')
eq(r'H(A_{i:v}\mid S_i)=H(S_{i+1}\mid S_i)+H(A_{i+1:v}\mid S_{i+1}).',15.4)
par('Expand the next symbol first. Its conditional cost equals that of S<sub>i+1</sub> by step 1. For the remaining suffix replace the conditioning pair by (A<sub>i</sub>, S<sub>i+1</sub>) and discard A<sub>i</sub> by step 2 at i + 1. Sum and add H(S<sub>u</sub> | A<sub>u</sub>). The result is D<sub>uv</sub> on each positive interval, proving c<sub>1</sub> = B.',11.15,14.4,shade=True)
sub('How the reduction uses the strategy space')
par('Different price vectors producing the same set of ordered intervals use exactly the same state construction. Only their supports matter here. At most 2m + 1 intervals carry positive mass, since a new pair starts only at an endpoint of one of the two cumulative distributions. Even the list of all possible component tables has just one entry per triple of indices. This is a finite search on the observed traces. No enumeration of all partitions is needed when the criterion holds.')
end()

start('06   /   Necessity and stability','Three intervals witness a failure')
par('Fix u < i < v and write Y = A<sub>u:i</sub>, Z = A<sub>i:v</sub>, T = T<sub>i</sub>. Put equal weight on [u,i], [i,v] and [u,v]. These endpoints are already ordered. Write e for C minus D on an interval. The first two inequalities follow from page 3, applied forward and backward.')
eq(r'e_{ui}\geq I(Z;T\mid Y),\qquad e_{iv}\geq I(Y;T\mid Z).',16)
par('For the backward inequality, reverse the history argument for the right interval. Specifically, the reverse edge cost is I(X ; T<sub>j</sub> | T<sub>j+1</sub>). Its difference from the forward cost is I(X ; T<sub>j</sub>) minus I(X ; T<sub>j+1</sub>). Summing and swapping starting memories changes C and D by the same H(A<sub>i</sub>) minus H(A<sub>v</sub>).')
par('For the whole interval, the first segment costs at least D<sub>ui</sub> + I(X ; T | Y). The suffix costs at least H(Z | T). For random states run the page 3 argument on the suffix in reverse. It gives e<sub>iv</sub> at least I(X ; T | Z). Subtract h<sub>i</sub> and use that T determines A<sub>i</sub>. Combining yields')
eq(r'e_{uv}\geq I(X;T\mid Y)+H(Z\mid T)-H(Z\mid Y)\geq I(Y;Z\mid T).',14.6)
par('Therefore L exceeds B by at least one third of the minimum sum of the three tension coordinates [4]. The minimum is attained. In the posterior mixture given T preserve the law of (Y,Z) and the mean of H(Y | Z) + H(Z | Y) – I(Y ; Z), computed inside each posterior. Carathéodory gives at most |supp(Y,Z)| + 1 values for this unrestricted minimum.')
par('If the sum were zero, the channel to T would agree given either side on every positive edge. It would be constant throughout each component. Hence conditioning on T cannot remove dependence within a component. Indeed Y and Z independent given T force their shared component to be determined by T. This proves necessity.')
sub('Proposition 2. A quantitative upper bound')
eq(r'c_1-B\leq\sum_{[u,v]:\,\rho_{uv}>0}\ \sum_{u<i<v}(\rho_{uv}+\beta_{i-1}+\beta_i)\,\delta_{uiv}.',14.7)
par('In the page 5 recursion, the excess at edge i is at most the cost of updating forward given the next symbol, the cost of updating backward given the previous symbol, and the residual at cut i + 1. Bound the two updates by summing step 1 over components. Weight by the crossing masses for the updates and by the interval mass for its own residual. The start and end terms are exact.',11,14)
par('Explicitly, put E = A<sub>i+2:v</sub>, allowing an empty suffix. The difference between H(E | S<sub>i+1</sub>) and H(E | S<sub>i</sub>, A<sub>i+1</sub>) is at most I(E ; S<sub>i</sub> | S<sub>i+1</sub>). Adjoin A<sub>i</sub> to the second argument to bound this by the residual at i + 1 plus H(S<sub>i</sub> | A<sub>i</sub>,S<sub>i+1</sub>). The other error is H(S<sub>i+1</sub> | S<sub>i</sub>,A<sub>i+1</sub>).',11,14.2,shade=True)
end()

start('07   /   A test on the legal traces','When does counting alone suffice?')
sub('Corollary 3. Classification for all laws and all weights')
par('All four conditions in Theorem 1 hold for every law supported on a fixed set of legal traces exactly when every interval split has a support graph whose connected components are stars. A single edge counts as a star.')
par('In a star at least one variable is constant on that component, which gives conditional independence for every law. Restricting to a subset of edges preserves this. Conversely, a connected bipartite graph that is not a star contains a simple path of three edges. Put equal mass on one trace lifting each of those edges. The resulting two-by-two table has exactly three positive cells, so it cannot be a product.')
def graph_figure():
    global y
    c.setFillColor(pale)
    c.rect(x,y-128,span,128,fill=1,stroke=0)
    for n,(label,links,caption) in enumerate([
      ('A star',[(0,0),(0,1)],'Every law works'),
      ('A rectangle',[(0,0),(1,0),(0,1),(1,1)],'The weights matter'),
      ('A three-edge path',[(0,0),(0,1),(1,0)],'No positive law works')]):
        mid=x+(n+.5)*span/3
        text(mid-fonts.stringWidth(label,'Helvetica-Bold',10.5)/2,y-17,label,10.5,'Helvetica-Bold',teal)
        def pos(side,j):
            return (mid+38*(2*side-1),y-62+(0 if n==side==0 else (1-2*j)*21))
        c.setStrokeColor(navy)
        c.setLineWidth(1.5)
        for a,b in links:
            c.line(*pos(0,a),*pos(1,b))
        for i in range(2):
            for j in {p[i] for p in links}:
                c.setFillColor((teal,rust)[i])
                c.circle(*pos(i,j),6,stroke=0,fill=1)
        text(mid-fonts.stringWidth(caption,'Helvetica',10)/2,y-113,caption,10,'Helvetica',navy)
    y-=140
graph_figure()
par('Let N<sub>uv</sub> be the largest number of distinct continuation strings through v possible from one A<sub>u</sub>. Under the star test, substitute B for c<sub>*</sub> on page 2. The packet credit is invariant under re-pairing. Maximizing over weights selects a single interval. Maximizing its conditional entropy puts equal probability on the distinct futures in a largest fiber. Thus')
eq(r'R=\max_{u\leq v}\left[\log_2 N_{uv}-\sum_{i=u}^{v-1} r_i\right].',16.5)
par('A sufficient special case is that any two fibers of adjacent observation pairs, even at different times, are disjoint or nested. The fibers of either half of an interior cut are intersections of such sets, hence are themselves nested or disjoint across the halves. Any intersecting pair has one contained in the other, so at least one end of every support edge has degree one.')
par('<b>Checking consecutive triples misses long-range dependence.</b> Use traces (a,0,0,d) with (a,d) in {(0,0),(0,1),(1,0)}. Each consecutive triple passes. The whole interval fails at both cuts. Inserting more zeros hides the obstruction from every proper interval. Failure gives a price witness. A particular choice of packet sizes could still be governed by other intervals.',11.1,14.25,shade=True)
end()

start('08   /   A separate one-copy result','Removing an endpoint exactly')
par('Write the beginning as A, B, C and put F = (B,C,…,A<sub>m</sub>). Suppose G is determined both by (A,B) and by (B,C), contains B, and makes (A,B) and F conditionally independent. The maximal common part of (A,B) and (B,C) suffices for this test. For example, A can be a function of (B,C).')
sub('Theorem 4. Reduction at any fixed law and interval prices')
par('Put p = β<sub>0</sub>, q = β<sub>1</sub>, a = α<sub>1</sub>. Then p + a ≥ q. For each of L and c<sub>*</sub> the following prescription is exact. Replace the first two observations by the single starting observation G if q > a and B otherwise. Keep all subsequent observations, edge prices from q onward and memory prices beyond B. Add the constant')
eq(r'pH(B\mid A)+a H(G\mid B)\,{\bf 1}_{\{q>a\}}.',15)
par('Here the second term is simply a H(G | B) when q > a and zero otherwise. The new initial memory is zero. Map interval endpoints 0 and 1 to the new start to obtain valid reduced prices.')
sub('Proof')
par('Write U,V for the states at B,C. For the case of a three-stage chain V is simply C. If q ≤ a, erase U down to B. Incoming cost decreases and outgoing cost increases by at most I(X ; U | B). Marginalize away A on the remaining states, which can only lower their conditional information costs. For q > a, write z = I(F ; U | G) and w = H(G | U). After subtracting pH(B | A), the three affected costs are bounded below by')
eq(r'pz+a\left[H(G\mid B)-w+z\right]+q\left[I(F;V\mid G)+w-z\right].',15.2)
par('For the first term use I(X ; U | A,B) at least I(F ; U | G), by conditional independence. For the second use I(F ; U | B) and expand through G. For the third, G is known from (U,V). Expand I(F ; U,V | G) in two orders and discard I(F ; U | G,V). The extra terms (p + a – q)z and (q – a)w are nonnegative.')
par('For deterministic blocks draw the initial A word from the G word with an independent seed, using the conditional law. Independence ensures the original joint law. First set aside pH(B | A) per copy, then condition all remaining entropy costs on the seed, which only lowers them. At each fixed seed the states are deterministic on the F word and the same argument applies. The law of F is unchanged at every seed. The initial term set aside must stay unconditioned. The residual incoming entropy given A,B and the seed is the entropy given G and the seed, since these determine A,B.')
par('Conversely, lift a reduced path by taking U equal to the new start, and using the reduced states thereafter. The stated constant is paid exactly. This proves equality for L and at each deterministic block length. A reduction to three observations gives L = c<sub>*</sub> by Note 3, even if Theorem 1 fails.',11.1,14.3,shade=True)
end()

start('09   /   Exact reductions for two examples','One ternary relation, two chains')
par('An unequal pair (P,Q) consists of two symbols from {0,1,2} with P different from Q. In this section P denotes a symbol. With d such pairs write U for the vector of first symbols, V for the vector of seconds and C for a free binary symbol. All legal combinations are present.')
table(['Case','d','Observations','Packet bits in order','Interval rate'],[
  ['I, Note 2','1','U, C, V','0, 1','1'],
  ['II, two hidden stages','2','C, U, C, V','2, 0, 2','2 log(3/2)']],[147,32,97,124,106],24)
par('In Case I the three interval demands after packet credits are 1, log 3 – 1 and 1. In Case II the intervals starting at the first observation all cost log 9 – 2. Those starting at the second cost 1. The last step costs log 9 – 2. This verifies the table, since log 9 – 2 exceeds 1.')
sub('Proposition 5. A common optimization for both limits')
par('Use the uniform trace law. Let T contain C and an arbitrary random description of the trace. Define J = H(U,V | T)/d, M = H(U | T)/d, N = H(V | T)/d and l = log 3. Put c = 1 for Case I and c = l – 1 for Case II. In either case the exact limiting rate satisfies')
eq(r'\frac{R}{d}=\inf_{T:\,N\leq1}\ \max\{\ell+1-J,\ c+1-J+M\}.',17.1)
par('Uniformity suffices because simultaneous permutations of the symbols of each unequal pair, together with the binary flip, act transitively on legal traces. For a fixed block path its weighted cost is concave in the block law by conditional entropy concavity. A minimum preserves concavity. Independent group actions on each coordinate send any product law to the uniform product after averaging. Thus the uniform law is worst for every price and block length [2].')
sub('Converse')
par('Use n independent uniform traces and take the state at the last occurrence of C. Its label costs at most log K<sub>n</sub> bits and it leaves at most dn bits of uncertainty about V words. In Case I the C word and this label together are reachable from U words with K<sub>n</sub> choices. In Case II the U word and this label are reachable from the initial C word with at most K<sub>n</sub> times 4 raised to n choices.')
par('Hence the two terms per pair are exactly the lower bounds from the final label and from access to it. Page 10 spells out the normalization and gives a matching construction.',11.15,14.45,shade=True)
end()

start('10   /   Matching construction','From a posterior table to a valid code')
par('Let S be the last C word and its label. Storage gives log K<sub>n</sub> at least I(U<super>n</super>, V<super>n</super> ; S | C<super>n</super>). The access inequalities from page 9 are')
eq(r'\log K_n\geq dn c + I(V^n;S\mid U^n,C^n).',16.5)
par('In Case I this uses H(C<super>n</super> | U<super>n</super>) = n. In Case II it uses H(U<super>n</super> | C<super>n</super>) – 2n = n(log 9 – 2). Select a uniform index j independently and take T to contain j, S and earlier complete traces. The storage mutual information divided by n is exactly I(U,V ; T | C) by the chain rule. The access mutual information divided by n is at least I(V ; T | U,C), since its expansion conditions additionally on future U and C. The final packet implies H(V | T) at most d because conditioning on earlier traces includes earlier V. This proves the lower bound.')
sub('Achievability')
par('In Case I use T at the middle stage. In Case II use (U,C) at the first hidden stage and T at the second. The observation C has returned. The first hidden stage needs one extra bit and the initial transition costs log 9 before its two-bit packet credit. Going to T costs I(V ; T | U,C). Thus the initial excess log 9 – 2 already covers the one-bit cost when computing the largest interval. In both cases the last edge costs at most d. The largest interval payment is exactly d times the displayed maximum on page 9.')
par('The one random description is implementable by the three-stage covering construction [1,2]. Equivalently use the deterministic first refinement and one private auxiliary at the last C. This upper bounds c<sub>*</sub> at every price for the uniform law. Transitivity and the rate formula of page 2 complete the proof. This also exhibits the endpoint reduction on page 8, since the first C is known from the next two observations.')
sub('Symmetry on the space of descriptions')
par('Any posterior law on one unequal pair can be implemented at a uniform prior by taking its six simultaneous permutations with equal weights. Indeed every legal ordered pair then has prior mass 1/6. Regard the permutation as the auxiliary output and use Bayes’ rule to obtain the channel. For d = 2 take independent copies of this procedure. Include the binary symbol C in T.')
par('For example, if a seed table has masses w(a,b), then given a realized unequal pair (p,q) the probability of choosing permutation g is w(g inverse of p, g inverse of q). These six numbers sum to one. The three normalized conditional entropies are now those of the seed table. This is an upper construction. The lower bound on page 11 allows arbitrary correlations across the two pairs and unrestricted posterior mixtures.',11.15,14.4,shade=True)
end()

start('11   /   A six-entry entropy inequality','The same lower bound works on both scales')
par('Take 0 < s,t < 1. For probability vectors x,y on three symbols define the constant')
eq(r'Z(s,t)=\max_{x,y}\ \sum_{i\ne j} x_i^s y_j^t.',18)
par('For any unequal pair with marginals x,y, normalize the six displayed products by their sum. Nonnegativity of the relative entropy of the actual table against this candidate gives')
eq(r'H(P,Q)\leq s H(P)+t H(Q)+\log_2 Z(s,t).',16.5)
par('The same inequality holds conditionally by averaging. For d pairs, expand H(U,V | T) in pair order. Apply the inequality to each pair conditioned on T and all earlier pairs. Keeping only the earlier first symbols in the first marginal entropies and only the earlier second symbols in the second marginal entropies can only increase the result. Thus')
eq(r'J\leq sM+tN+\log_2 Z(s,t).',16.8)
sub('Corollary 6. Rate certificates')
par('Weight the memory term on page 9 by 1 – s and the access term by s. The coefficient of M cancels. Since N is at most one, we get')
eq(r'R\ \geq\ d\left[\ell+1-s(\ell-c)-t-\log_2 Z(s,t)\right].',16.6)
table(['Case','s','t','Upper bound for Z'],[[i,z['s'],z['t'],z['norm_cap']] for i,z in zip(('I','II'),R['certificates'])],[70,128,128,180],22)
par('For an upper bound on R use the six entries below in the order (01,02,10,12,20,21). Divide each integer by 10 raised to 14. Both rows sum to that denominator. The entropy of the second marginal is strictly below one in both cases.')
for name,z in zip(('I','II'),R['certificates']):
    vals=z['posterior_numerators']
    par('<b>Case '+name+'.</b>  '+',  '.join(str(n) for n in vals[:3])+',<br/>'+',  '.join(str(n) for n in vals[3:])+'.',11.1,14.1,gap=6)
par('The search for these numerical parameters was heuristic. The inequalities use only the printed rational choices and the independent finite verification on page 12. No assertion that these tables are exactly optimal is required.',11.15,14.35,shade=True)
end()

start('12   /   Verifying the bounds','Covering the whole probability triangle')
par('Fix x. Hölder’s inequality, with equality for the optimizing y, reduces the problem to a two-dimensional simplex. Put q = 1/(1 – t). Then')
eq(r'Z(s,t)^q=\max_x\sum_{j=0}^2\left(\sum_{i\ne j}x_i^s\right)^q.',17.3)
par('By permutation symmetry sort x in decreasing order. This leaves the triangle with vertices (1,0,0), (1/2,1/2,0) and (1/3,1/3,1/3). For any subtriangle let h<sub>i</sub> be the largest i-th coordinate at its vertices. Use the tangent bound')
eq(r'x_i^s\leq h_i^s(1-s+s x_i/h_i).',16.7)
par('Every triangle examined has positive area, so all h values are positive. Substitute the three nonnegative affine majorants into the objective. The result is convex, hence its maximum on the triangle is bounded by its largest vertex value. If all three pass the proposed cap raised to q, accept the triangle. Otherwise connect the side midpoints and check all four children. These cover the parent including boundaries.')
table(['Case','Triangles visited','Leaves accepted','Maximum depth'],[[i,f"{z['triangles']:,}",f"{z['accepted']:,}",z['max_depth']] for i,z in zip(('I','II'),R['certificates'])],[72,142,146,146],23)
sub('Arithmetic and error direction')
par('The verifier retains integer triangle coordinates over a common denominator. Decimal operations use 34 significant digits, rounding upper bounds upward and lower bounds downward. For a positive power, it forms the logarithm, multiplies and divides by positive numbers, then exponentiates. Python specifies correct nearest rounding for Decimal.ln and Decimal.exp [5]. The code moves each of these results one representable number outward. It uses no fractional power primitive.')
par('At a vertex every tangent and every term of the objective is bounded upward. The comparison threshold is bounded downward. For the rate calculation the joint entropy is rounded down, the two marginal entropies up, and the lower rate bound uses a lower log 3 with nonnegative coefficient and an upper log of the norm cap.')
table(['Case','Strict lower bound on R','Strict upper bound on R'],[[i,*z['reported_open_interval']] for i,z in zip(('I','II'),R['certificates'])],[92,207,207],23)
par('The results file gives tighter endpoints under the stated arithmetic contract.',11,14.2)
end()

start('13   /   Computations','Checks against unrestricted finite search')
par('Run <b>python3 check.py</b> in the accompanying cuts directory and compare with results.json. The programs use the Python standard library. The finite comparisons are exact. The two numerical rate enclosures use the directed arithmetic on page 12.')
data=R['small']
table(['Experiment','Count','Scope'],[
['Binary supports',f"{data['supports']:,}",'All one to four distinct four-bit traces'],
['Resolved at the uniform law',f"{data['resolved']:,}",'Every interval and every cut'],
['Resolved at every law',f"{data['stars']:,}",'The star criterion'],
['Price comparisons',f"{data['cost_checks']:,}",'Two weightings per support'],
['Strict witnesses',f"{data['strict_witnesses']:,}",'Every unresolved cut at the uniform law'],
['Endpoint reductions',f"{data['peel_tests']:,}",'Eligible supports under both weightings'],
['Longer weighted examples',R['long']['weighted'],'Seeded integer masses, up to ten stages'],
['Coordinate examples',R['long']['resolved_coordinate'],'Independent bits with overlapping views']
],[165,58,283],23)
sub('How the independent comparisons work')
par('For integer input masses with total N, the programs store 2 raised to N times a conditional entropy as a positive rational. Integer weighted sums become products. Equality of two costs becomes exact rational equality. The dynamic program from Note 3, included as strategies.py, searches all refining partitions without using the component-based construction.')
par('For each small case, check that the ordered interval bound dominates the original pairing, is no larger than the unrestricted deterministic optimum and is met by the constructed states when all cuts resolve. Check the forward and reverse updates at every edge of resolved examples. At an unresolved cut compare the price of its three intervals with the exact deterministic minimum. The proof on page 6 extends strictness beyond this finite computation.')
par('For each eligible endpoint compare the minimum with the prescribed first state against the minimum with a freely chosen state there. Longer examples compare the explicit construction against the interval and residual bounds, without enumerating all partitions. The verifier for the ternary examples runs separately as <b>python3 certify.py</b>.')
par('The count of universal supports is smaller than the count at the uniform law. A full two-by-two rectangle with equal weights resolves, but changing the weights can introduce conditional dependence. The support-only test must protect against that change.',11.1,14.2,shade=True)
end()

start('14   /   Scope and references','What remains between the bounds?')
par('Theorems 1 and 4 answer different questions. The first detects exactly when the ordered interval lower bound B is sufficient at every price. In this class even deterministic one-copy strategies attain the weighted entropy optimum. Realizing a storage rate can still require coding over many traces.')
par('The second theorem sometimes reduces L and the regularized optimum c<sub>*</sub> together even though B is too small. It can be applied repeatedly. The reverse direction is available as well. For the reversed chain exchange the start and end masses and reverse the crossing masses. As on page 6, each interval cost changes by an endpoint entropy difference independent of the strategy. Restore this constant when returning to the original direction.')
sub('A narrower open question')
par('Take a four-stage chain (A,B,C,D) in which the common part of (A,B) and (B,C) fails to resolve the dependence of (A,B) on (B,C,D), and the reversed test fails too. Restrict to prices where deleting either intermediate state costs something in the deletion estimate of Note 3. Does L still equal c<sub>*</sub>? A positive gap over B alone cannot separate these two stronger bounds.')
par('The recursive idea used here is to ask what information must survive inside the description of a strategy. A component retains exactly what can be recovered from either half. Ordering the intervals makes these components compatible across the whole path. In the numerical examples, symmetry acts on entire posterior tables and the entropy inequality persists under repeated conditioning. These arguments use concrete information inequalities and require no general theorem about arithmetic tensor geometry.',11.1,14.4,shade=True)
sub('Related work and provenance')
root='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'When do local compressions compose? Note 2. Three stages and the unequal-pair example.',root+'When-compressions-compose.pdf')
ref(2,'Compression strategies in sequence. Note 3. The block formula, its dual and the coding proof.',root+'Strategies-in-sequence.pdf')
ref(3,'The Geometry of Optimal Representations. Note 4. Finite tasks and joint observations.',root+'Optimal-representations.pdf')
ref(4,'V. M. Prabhakaran and M. M. Prabhakaran. Assisted Common Information, Section II.', 'https://arxiv.org/abs/1206.1282')
ref(5,'Python 3.12 documentation. Decimal arithmetic, ln, exp and directed rounding.', 'https://docs.python.org/3.12/library/decimal.html')
par('The common part is due to Gács and Körner. Perfect resolvability, the three tension coordinates and their zero criterion are established in [4]. Here they are used to compare overlapping intervals, build compatible states and identify price witnesses. Numerical bounds are specific to the two stated models. The links above point to prior notes and background sources.',11,14.3)
end()
c.save()
