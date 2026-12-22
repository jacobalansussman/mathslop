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
out=Path('When-compressions-compose.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('When do local compressions compose?')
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
    text(x,28,'When do local compressions compose?',9,'Helvetica',muted)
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

start('Note 02   /   The geometry of mathematical representations','When do local compressions compose?')
par('A receiver moves through a sequence of representations. At each step it keeps a small label and may get a limited amount of fresh information. Can the cheapest individual steps be made to work in sequence?',13.5,17.6)
par('<b>For linear observations, yes exactly when every interval fits.</b> A backward choice of bases realizes the least possible memory at every time simultaneously. A collection of disjoint intervals certifies the minimum total communication, even against nonlinear encodings. For arbitrary observations, the same interval test can fail at a positive rate.',12,15.7,shade=True)
sub('Two sequences that look identical one step at a time')
par('Start with a visible bit. Every stage may retain one additional bit. In the first row below, x and y can vary freely. In the second, all four bits can vary freely. Any two consecutive positions in either row allow all four possible pairs. In isolation each transition can preload its next bit and use zero fresh bits.')
table(['Visible sequence','Local sum','Optimal fresh bits','Initial extra bits'],[
    ['x, y, x, y','0','0','1'],['x, y, z, w','0','2','1']],[152,91,137,126],25)
par('In the first row just exchange the visible and retained bits. In the second row, after x is fixed there are eight possible futures. The initial label distinguishes only two. Two more bits must arrive. Saving y initially, then sending z and w when needed, attains the lower bound.')
sub('Guide to the results')
par('<b>Pages 2–3.</b> We specify who knows the original data, give a test for any finite chain and solve the case where histories can be joined freely at a shared state.<br/><b>Pages 4–6.</b> We prove the linear criterion, derive the optimal packet schedule, and extend the counting argument to cosets in finite abelian groups of prime-power order.<br/><b>Pages 7–8.</b> A three-stage relation passes all interval counts yet needs exponentially more labels under repetition.<br/><b>Pages 9–11.</b> A finite-dimensional entropy optimization gives the exact limiting rate for every fixed three-stage relation. Small blocks yield a uniform implementation.<br/><b>Pages 12–13.</b> We count distinct future sets in longer chains and prove that symmetry makes this cost stable under sublinear extra initial storage.<br/><b>Page 14.</b> Checks, sources and scope.')
par('AI-assisted research draft for independent review. All results concern exact deterministic recovery in the stated model. No claim of priority, formal verification or general complexity lower bound is made.',10.9,14)
end()

start('02   /   Decoder model','Who still has the original data?')
par('Let a trace be a tuple (a<sub>0</sub>, ..., a<sub>m</sub>) drawn from a known nonempty finite set X of legal tuples. Write A<sub>i</sub> for coordinate i. If several original inputs give the same trace, keep just one. At stage i the decoder holds the visible value a<sub>i</sub> and a label z<sub>i</sub> with K<sub>i</sub> possible values. Set K<sub>m</sub> = 1. At transition i it receives a packet u<sub>i</sub> with q<sub>i</sub> possible values. Its entire update is')
eq(r'(a_{i+1},z_{i+1})=D_i(a_i,z_i,u_i),\qquad 0\leq i<m.')
par('An offline encoder sees the full trace. It chooses the initial label and all packets. A packet with one possible value conveys nothing. The decoder cannot reread the original or its past outputs. It has a clock and a public fixed code. We count persistent labels and packets separately. We do not charge the visible values or fixed program to the labels. Workspace and execution cost are addressed where stated.')
sub('An exact finite test for arbitrary observations')
par('Let d(B,C) be the maximum number of distinct C-values among traces with one fixed B-value, as in [1]. Call R<sub>i</sub> a refinement of A<sub>i</sub> if R<sub>i</sub> determines A<sub>i</sub>. Feasibility is equivalent to the existence of refinements satisfying')
eq(r'R_m=A_m,\qquad d(A_i,R_i)\leq K_i,\qquad d(R_i,R_{i+1})\leq q_i.')
par('Given a code, take R<sub>i</sub> to be its visible value and label. Conversely, index the R<sub>i</sub>-values locally within each A<sub>i</sub>-class, then index the next refined values within each current one. The encoder supplies those indices. This is a finite search over partitions. It does not imply an efficient search for arbitrary input descriptions.')
par('If all K are one, each packet can simply name the next visible value among the possibilities for the current one. The local packet counts from [1] then always compose. The interesting case lets an isolated step save a label in advance, and asks whether the preceding step can actually provide that label within its budget.')
sub('The interval lower bound')
par('For i at most j, let L(i,j) be the greatest number of distinct continuation strings through j possible for a fixed a<sub>i</sub>. Put L(i,i) = 1. Determinism gives')
eq(r'L(i,j)=d(A_i,(A_{i+1},\ldots,A_j))\ \leq\ K_i\prod_{t=i}^{j-1}q_t.\qquad (1)',14.6)
par('<b>No packets.</b> If every q is one, the optimal K<sub>i</sub> is L(i,m), simultaneously. Save the index of the remaining suffix within the current class. Emit the next value and reindex the shorter suffix. In particular, a sequence of isolated one-step memory minima works exactly when each already accommodates its full suffix. This equality uses label counts. For bit budgets round the logarithms up.',11.1,14.3,shade=True)
end()

start('03   /   Free joining of histories','A recursion that counts actual paths')
par('Suppose every path in a given layered graph is legal. Each vertex is a visible value at its stage, with no parallel edges. Remove unreachable vertices and dead ends. Equivalently, any legal past ending at a vertex can be joined to any legal future starting there. This property concerns the support of the traces, with no probability assumption.')
sub('Theorem 1. A matching construction and lower bound')
eq(r'N_m(v)=1,\qquad N_i(v)=\left\lceil\frac{\sum_{w:v\to w} N_{i+1}(w)}{q_i}\right\rceil,\qquad K_i^*=\max_v N_i(v).',15)
par('<b>Necessity.</b> Fix a particular past ending at v. Count the labels that actually occur there as the future varies. At the last stage at least one occurs. For each child w, that same past continued by w admits every future of w. By induction at least N<sub>i+1</sub>(w) downstream labels occur at w. The output pairs for distinct children are disjoint. Each incoming label has only q<sub>i</sub> possible packets, which proves the ceiling recurrence.')
par('<b>Construction.</b> Number all pairs of a child and its needed label consecutively starting at zero. For pair number r, use quotient and remainder on division by q<sub>i</sub> as the current label and packet. The encoder works backward from terminal label zero. The decoder reconstructs r and selects a child by prefix sums. Every capacity is achieved at once.')
par('<b>Rounding matters.</b> Give a single root two children, each with three possible last values. Let the two packets have sizes three and two. A first label of size one passes (1) at the root since two fits in three and six fits in six. Each child needs two labels. The four child-label pairs cannot fit in three slots, so the root in fact needs two labels.')
sub('When the simpler interval counts give the rate')
par('Let P<sub>ij</sub>(v) count paths from v through layer j, including the path of length zero. Write Q<sub>ij</sub> for the product of packet sizes in that interval. Applying (1) at v, then unrolling the recurrence using ceiling(x) at most x + 1, gives')
eq(r'\max_{j\geq i}\frac{P_{ij}(v)}{Q_{ij}}\ \leq\ N_i(v)\ \leq\ \sum_{j=i}^m\frac{P_{ij}(v)}{Q_{ij}}.')
par('The upper bound is within a factor m – i + 1 of the lower. Under n independent copies with packet alphabets raised to the n-th power, paths also multiply. The difference in log label counts is at most log<sub>2</sub>(m – i + 1) for the whole batch. For a fixed horizon, the interval test is therefore exact in rate.')
par('<b>Implementation.</b> On an explicit graph, one backward pass builds the prefix sums. A step uses a multiply-add and binary search among the children. Count integer bit costs separately. The counts have polynomial bit length in the explicit description, even if there are exponentially many paths.',11,14,shade=True)
end()

start('04   /   Linear observations','Every interval bound can be attained')
par('Let the original datum range over the whole vector space of dimension d over the finite field of order s. At time i the visible value consists of evaluations of the linear forms in a basis of U<sub>i</sub>, a subspace of the dual. Redundant displayed rows can be computed from that basis. Let the packet budget at i be r<sub>i</sub> field symbols. Define')
eq(r'S_{h,j}=U_h+\cdots+U_j,\qquad R_{i,j}=r_i+\cdots+r_{j-1},\qquad R_{i,i}=0.')
sub('Theorem 2. Minimum memory at all stages')
eq(r'k_i^*=\max_{i\leq j\leq m}\left(\dim S_{i,j}-\dim U_i-R_{i,j}\right),\qquad K_i^*=s^{k_i^*}.',15)
par('For a fixed current observation there are exactly s raised to the rank increment possible output strings through j. Thus (1) proves necessity for every deterministic code. We now construct linear states V<sub>i</sub> containing U<sub>i</sub>, using only k<sub>i</sub>* extra forms. Set V<sub>m</sub> = U<sub>m</sub>.')
sub('Backward construction')
par('At step i, take a basis of V<sub>i+1</sub> adapted in order to its intersections with the nested spaces S<sub>i,i</sub>, S<sub>i–1,i</sub>, ..., S<sub>0,i</sub>. Begin with a basis for the smallest intersection. Extend it for each larger intersection, then to all of V<sub>i+1</sub>. Discard the last r<sub>i</sub> vectors, or the entire basis if shorter. Let W be the span of the surviving prefix and put V<sub>i</sub> = U<sub>i</sub> + W.')
par('Send enough of the discarded forms to complete V<sub>i+1</sub> from V<sub>i</sub>. The packet fits. For every h at most i, the adapted basis places the vectors outside S<sub>h,i</sub> last. The retained dimension modulo that space is the old dimension modulo it minus r<sub>i</sub>, clipped at zero. Thus')
eq(r'\dim(S_{h,i}+V_i)=\max\{\dim S_{h,i},\ \dim(S_{h,i}+V_{i+1})-r_i\}.')
par('Because V<sub>i+1</sub> contains U<sub>i+1</sub>, the second sum can use S<sub>h,i+1</sub> instead. Iterating backward proves the stronger identity')
eq(r'\dim(S_{h,i}+V_i)=\max_{j\geq i}\{\dim S_{h,j}-R_{i,j}\}.')
par('<b>Why order matters.</b> Suppose the visible sequence is x, then a constant, then (x,y), for two independent field symbols. Only the last transition allows a fresh symbol. Keeping x in the middle lets the decoder use its first observation and receive y later. Keeping y instead is just as small in isolation, but would require preloading y at the initial stage.',11.2,14.3,shade=True)
par('Set h = i to obtain the formula. The key is simultaneous optimization for all earlier start points. An arbitrary basis need not give it. Gaussian elimination computes the intersections and the step matrices in polynomial time. With independent rows, no more than d packet forms are needed and each online step takes O(d²) field operations plus any redundant output writes.',11.1,14.3)
end()
start('05   /   Optimizing the transformations','A certificate for the cost of the whole chain')
par('Fix the memory budgets k<sub>i</sub> in field symbols. We can now choose how many fresh symbols to send at each transition. Define the required amount over an interval and the local one-step minimum by')
eq(r'w_{ij}=\max(0,\dim S_{i,j}-\dim U_i-k_i),\qquad e_i=w_{i,i+1}.')
sub('Theorem 3. Local optimality and its exact shortfall')
par('The locally cheapest packet sizes compose if and only if the sum of the local minima covers w<sub>ij</sub> on every interval [i,j). More generally the minimum total communication is the following maximum over families of intervals with disjoint transition slots. Intervals may touch at an endpoint.')
eq(r'\min\sum_{i=0}^{m-1}r_i=\max_{\mathcal{D}}\sum_{[i,j)\in\mathcal{D}} w_{ij}.',16)
par('The minimum excess over the sum of local minima has exactly the same formula with each weight replaced by its residual demand.')
eq(r'w^{\rm res}_{ij}=\max\left(0,w_{ij}-\sum_{t=i}^{j-1}e_t\right).',15)
sub('Proof and algorithm')
par('By Theorem 2, a nonnegative integer schedule works exactly when every interval receives at least its weight. Summing the demands of disjoint intervals is a lower bound on the total. Put P<sub>0</sub> = 0 and scan forward using')
eq(r'P_j=\max_{0\leq i<j}(P_i+w_{ij}),\qquad r_i=P_{i+1}-P_i.')
par('The adjacent inequalities make P nondecreasing. All interval demands hold. Following maximizing predecessors backward from m partitions the time axis into disjoint tight intervals, whose weight is exactly the constructed cost. Zero-weight gaps may be dropped. Subtracting the mandatory local payments gives the same problem on the residual weights, proving the second assertion.')
par('After the rank table is available this needs O(m²) arithmetic operations. Predecessors give a short lower-bound certificate. The backward bases on page 4 give actual encoders and decoders for the resulting schedule. No choice of nonlinear labels or packets of the same alphabet sizes can improve it.')
par('<b>What has been minimized?</b> Memory budgets are fixed in advance. Initial loading is free up to k<sub>0</sub>, and a packet carries information about the whole trace. An online sender seeing only past inputs or a sender allowed to reread only certain source coordinates defines a different problem.',11.1,14.4,shade=True)
end()

start('06   /   Beyond vector spaces','The same rule for abelian prime-power groups')
par('The proof on page 4 needs a chain of compatible choices. To see which part uses linearity, take a finite abelian group G of order a power of a prime p, with arbitrary subgroups H<sub>i</sub>. The visible value is the coset x + H<sub>i</sub> for an unrestricted x in G. Use packets of size p raised to the integer r<sub>i</sub>. Write')
eq(r'F_{h,i}=\bigcap_{t=h}^i H_t,\qquad D(h,j)=\log_p[H_h:F_{h,j}].')
sub('Proposition 4. The interval criterion survives')
par('The optimal extra label count at stage i is p to the maximum of D(i,j) – R<sub>i,j</sub> over j at least i. The proof of Theorem 3 applies in base p with these D in place of rank differences.')
par('<b>Proof.</b> At a fixed current coset, two inputs give the same string through j just when their difference belongs to F<sub>i,j</sub>. This supplies (1). For the upper bound, use a refined state x + L<sub>i</sub>, where L<sub>i</sub> is a subgroup of H<sub>i</sub>. Begin with L<sub>m</sub> = H<sub>m</sub>. At step i write J for the intersection of H<sub>i</sub> and L<sub>i+1</sub>. Inside H<sub>i</sub> consider the nested subgroups')
eq(r'J\ \subseteq\ F_{0,i}+J\ \subseteq\cdots\subseteq\ F_{i,i}+J=H_i.')
par('Fill the gaps with subgroups so that each strict step has index p. Indeed each successive nontrivial quotient is an abelian p-group, has an element of order p and permits induction on its order. Choose L<sub>i</sub> along this chain with index over J equal to the smaller of the packet size and the index of J in H<sub>i</sub>.')
par('The next refined coset has at most [L<sub>i</sub> : J] possibilities given the current one, so the packet fits. For F = F<sub>h,i</sub>, either F + J lies in L<sub>i</sub>, or L<sub>i</sub> lies in F + J. In the second case L<sub>i</sub> = (F intersect L<sub>i</sub>) + J. The two cases give')
eq(r'\log_p[F:F\cap L_i]=\max\{0,\log_p[F:F\cap L_{i+1}]-r_i\}.')
par('For fixed h, put g<sub>i</sub> = log index of F<sub>h,i</sub> intersect L<sub>i</sub> in H<sub>h</sub>, in base p. The displayed equality gives g<sub>i</sub> = max(D(h,i), g<sub>i+1</sub> – r<sub>i</sub>), since L<sub>i+1</sub> lies in H<sub>i+1</sub>. Unroll and take h = i. This proves simultaneous optimality. The argument is a cardinality result and makes no efficiency claim for succinctly presented groups.')
sub('Example with four possible residues')
par('Take G to be the integers modulo four. Show parity first, then a constant, then the entire residue. With one fresh bit allowed only on the last step, remember parity in the middle and send the high bit. The subgroups H are the even residues, the whole group and zero. The backward choice of L at the middle stage is the even subgroup. At the first stage no additional memory is needed.')
par('The subgroup chain matters for the proof. A nontrivial prime-power group has intermediate subgroup sizes at every power of its prime. The argument cannot simply assume an intermediate subgroup with an arbitrary prescribed number of elements.',11,14.4,shade=True)
end()

start('07   /   A counterexample','Three stages where local plans conflict')
par('Let A and C take values in {0,1,2}, let B take values in {0,1}, and allow exactly the triples with A different from C. No packet arrives between A and B. One fresh bit arrives between B and C. Let K be the common upper bound on the number of saved labels at each of the first two stages.')
table(['Interval','Possible continuations','Capacity with K = 2'],[
    ['A to B','2','2'],['B to C','3','4'],['A through C','4','4']],[143,181,182],23)
par('The three counts fit, and the steps work separately. Yet at K = 2 each fixed A must spend one initial label on each B. There is just one resulting middle label for each pair (A,B). At fixed B, the two possible C-values must therefore be exactly the two outcomes of that label and the final bit. The three values of A require three distinct pairs. Two middle labels cannot represent all three.')
par('<b>Exact cost.</b> Three labels suffice. Save B initially, then store A while B is visible. The last bit selects one of the other two ternary values. Thus the minimum is three labels, or two fixed-length bits. If memory stays at one bit, the minimum total communication is two bits. The isolated minima sum to one.',11.3,14.6,shade=True)
sub('Two independent copies need exactly six labels')
par('Write a, b, c for words. Call the possible last words for a given middle state a menu. Each a has a neighborhood of four allowed c words, and each menu holds at most four. For each b there are nine distinct neighborhoods. At most K can each be covered using just one menu. Every other neighborhood needs at least two. Since every a has at most K initial labels across all four values of b,')
eq(r'9K\ \geq\ 4(18-K),\qquad K\geq 6.')
par('For each b omit a residue class of a<sub>1</sub> + a<sub>2</sub> modulo three. Use the four omitted residues 0, 1, 2, 0. Store as menus the neighborhoods of the six remaining words. An omitted word uses the two menus obtained by changing its first coordinate to either other value. Their union covers its neighborhood. Each a is omitted at most twice, so needs at most six (b, menu) pairs. The initial label can name that pair given a. Two final bits then suffice.')
par('This is a failure of compatibility across a shared intermediate state. A counterexample at one copy need not persist in rate, because batching can absorb rounding losses. The next page proves that this example has a genuine rate gap.',11.1,14.3)
end()

start('08   /   Repetition','The gap survives joint compression')
par('Repeat the preceding example n times. Both saved label sets have size at most K. A final packet can choose among 2<super>n</super> possibilities. The interval counts still permit K = 2<super>n</super>. We prove a larger lower bound allowing arbitrary joint encoding across copies.')
eq(r'K\ \geq\ 2^n(4/3)^{n/8}.',18)
sub('Counting the uses of a menu')
par('For each binary middle word b and each of its labels j, let T be its menu of at most 2<super>n</super> last words and S the set of first words a that can select this (b,j) in some legal trace. The set N(a) of legal last words has size 2<super>n</super>. Write f<sub>T</sub>(a) for the fraction of N(a) contained in T. For each (a,b) these fractions must sum to at least one. Each a can reach at most K distinct pairs (b,j), since there is no first packet. Therefore, summing over all menus with multiplicity,')
eq(r'6^n\leq\sum_{b,j}\sum_{a\in S} f_T(a),\qquad \sum_{b,j}|S|\leq 3^n K,\qquad \#\mathrm{menus}\leq 2^n K.')
sub('One menu cannot serve too many different first words')
par('Two neighborhoods intersect in 2 raised to n minus the Hamming distance d of their first words. Apply Cauchy–Schwarz to the counts of neighbors over c in T, then extend the sum of squares to all c. Using the bound on the menu size gives')
eq(r'\left(\sum_{a\in S} f_T(a)\right)^2\leq\sum_{a,a^{\prime}\in S} 2^{-d(a,a^{\prime})}.')
par('For each fixed a, the sum of fourth powers of this kernel over all ternary words is (1 + 2/16)<super>n</super>. Hölder bounds the sum over S by |S|<super>3/4</super>(9/8)<super>n/4</super>. Summing over a and taking square roots bounds a single menu’s contribution by |S|<super>7/8</super>(9/8)<super>n/8</super>. A final application of Hölder yields')
eq(r'6^n\leq (9/8)^{n/8}(2^n K)^{1/8}(3^n K)^{7/8}.')
par('Rearrange to obtain the claim. The saved information per copy is at least 1 + log<sub>2</sub>(4/3)/8, about 1.05188 bits. This counts persistent memory conditional on the visible value. It is independent of the decoder’s computational power.',11.3,14.6,shade=True)
sub('Why aggregation still costs extra')
par('An isolated step would like to pick the menu that suits a particular earlier value. The middle state must reuse a limited catalogue of menus across many different earlier values. Neighborhoods corresponding to distant words overlap little. This is the extra constraint absent from the interval counts.')
end()
start('09   /   A matching rate for three stages','An entropy formula for arbitrary triples')
par('Fix any nonempty finite set of triples X on alphabets A, B, C. We use A, B, C also for their random coordinates. Take all n-fold Cartesian products of X, allow packet sizes q<sub>0</sub><super>n</super> and q<sub>1</sub><super>n</super>, and write r<sub>i</sub> = log<sub>2</sub> q<sub>i</sub>. Let K<sub>n</sub> be the smallest common label count at the first two stages. Codes must be correct for every legal word. Probability distributions below serve to bound that worst-case problem.')
sub('Theorem 5. A single-copy optimization')
par('For each law P on X choose an auxiliary finite variable U using any conditional law given the triple. Impose H(C | B,U) at most r<sub>1</sub>. All logarithms and entropies use base two. Define')
eq(r'R_* = \sup_P\ \min_U\ \max\{ I(A,C;U\mid B),\ H(B\mid A)+ I(C;U\mid A,B)-r_0\}.',14.7)
eq(r'n R_*\ \leq\ \log_2 K_n\ \leq\ nR_*+O_X(\log(n+1)).',16.5)
par('The auxiliary needs at most |X| + 3 values. In the mixture of laws conditional on U, preserve |X| – 1 independent probabilities together with the averages of H(AC | B), H(C | AB) and H(C | B). The convex hull theorem of Carathéodory gives the bound. The feasible minimum exists by compactness. Taking U = C is always feasible.')
sub('Converse')
par('Run any correct code on n independent triples of law P. Let J denote the middle label. Given A<super>n</super>, the pair (B<super>n</super>, J) has at most K<sub>n</sub> q<sub>0</sub><super>n</super> possibilities. Given that pair, there are at most q<sub>1</sub><super>n</super> possible last words. Consequently')
eq(r'\log K_n\geq I(A^n,C^n;J\mid B^n),\qquad H(C^n\mid B^n,J)\leq nr_1,',14.2)
eq(r'\log K_n+nr_0\geq H(B^n,J\mid A^n)\geq n H(B\mid A)+I(C^n;J\mid A^n,B^n).',14.2)
par('Choose t uniformly in 1 through n, independently. Use the t-th triple and put U = (t, J, B<super>n</super>, A<sub>&lt;t</sub>, C<sub>&lt;t</sub>). By the chain rule, the first mutual information divided by n equals I(A,C;U | B). The last divided by n is at least I(C;U | A,B), since it additionally conditions the subtracted entropy on future A-symbols. Also H(C | B,U) is at most H(C<super>n</super> | B<super>n</super>,J)/n, by conditioning on past A-symbols. This gives the bound for every P.')
eq(r'I(C^n;J\mid A^n,B^n)=nH(C\mid A,B)-\sum_{t=1}^n H(C_t\mid J,A^n,B^n,C_{<t}).',14)
sub('An exact test for composing the isolated memory rates')
eq(r'M=\max\{0,\ \log_2 d(A,B)-r_0,\ \log_2 d(B,C)-r_1\}.',14.4)
par('Each isolated step can preload its own label. Their peak rate M is achievable jointly up to sublinear overhead exactly when for every law P there is a feasible U with both terms in the maximum defining R<sub>*</sub> at most M. The first term prices the middle label. The second prices which middle states a fixed first word must be able to reach.',11.1,14.2,shade=True)
end()

start('10   /   Constructing a code','Make all permitted traces work at once')
par('We prove the upper bound of Theorem 5. Work separately for each empirical distribution P of legal triples of length n. There are only polynomially many. The middle label may include this type. We absorb factors polynomial in n into the final label count. This argument uses conditional type classes [4] and is related to the shared description in Gray–Wyner coding [3].')
sub('1. Round and cover')
par('Round the optimizing conditional law of U to integer counts separately within each triple, preserving P. The joint probabilities change by O<sub>X</sub>(1/n) in total, so each entropy changes by O<sub>X</sub>(log(n+1)/n), by the modulus of continuity of –x log x. In the rest of this proof use the rounded law. For each compatible middle word b, independently draw a list of auxiliary words u uniformly with replacement from the conditional class given b. Use list size')
eq(r'L=\left\lceil (n+1)^c\, 2^{n I(A,C;U\mid B)}\right\rceil.')
par('A conditional type class has size 2 raised to n times its conditional entropy, within polynomial factors, by the multinomial formula. For a fixed triple of words the probability that one draw gives the prescribed joint type is the ratio of the counts given (a,b,c) and given b. It is at least 2 raised to –n I(A,C;U | B) divided by a polynomial. Choose the fixed exponent c large enough that the probability of missing the triple is at most exp(–n²). A union bound covers all triples for large n.')
sub('2. Control how many pairs any first word can reach')
par('Fix an initial word a. The number of compatible b is at most 2 raised to n H(B | A). For each (b, list index), the chance of matching the marginal type of (a,b,u) is at most a polynomial times 2 raised to –n I(A;U | B), by the same ratio. The resulting count Z is a sum of independent indicators for this a. Its mean is at most')
eq(r'\mathrm{poly}(n)\,2^{n[H(B\mid A)+I(C;U\mid A,B)]}.')
par('Indeed subtract I(A;U | B) from the list exponent by the chain rule. With mean M, the exponential moment E exp(Z) is at most exp((e – 1)M). Thus Z is at most 2M + n² except with probability at most exp(–n²). Another union bound over a supplies lists satisfying both requirements simultaneously.')
sub('3. Pack the labels')
par('For each (b,u) split its compatible c-words into menus of size at most q<sub>1</sub><super>n</super>. Since H(C | B,U) exceeds r<sub>1</sub> by at most the rounding error, this uses only polynomially many menus per list entry. The middle label names a type, list index and menu. Given a, index the possible (b, middle label) pairs across all types. Divide the index by q<sub>0</sub><super>n</super> to obtain the initial label and first packet. The last packet selects c. The larger of the two resulting label exponents is at most R<sub>*</sub> up to the stated overhead. The construction is deterministic once the lists are fixed.',11.25,14.7)
end()

start('11   /   Applying the rate theorem','A nonzero gap and a uniform implementation')
sub('A certified upper bound for the example on page 7')
par('Write L = log<sub>2</sub> 3. Use this U for any law on the twelve triples. Draw an independent flag and include it in U. With probabilities x, y and z, respectively, reveal A, reveal C, or reveal neither. Choose')
eq(r'z=\frac{L-1}{2L-1},\qquad y=(L-1)z,\qquad x=1-Lz.')
par('These numbers are nonnegative and sum to one. Given A, at most two last values are possible. Hence H(C | B,U) is at most x + Lz = 1. The first term in Theorem 5 is at most (1 – z)L. The second is at most 1 + y because B is binary and I(C;U | A,B) equals y H(C | A,B). The bounds agree. Combining with page 8 gives')
eq(r'1+\frac{1}{8}\log_2(4/3)\ \leq\ R_*\ \leq\ 1+\frac{(L-1)^2}{2L-1}.',16)
par('The endpoints are about 1.05188 and 1.15769 bits per copy. This bracket rules out the local rate even with sublinear extra storage. Finding the optimizer remains open here.')
par('<b>Symmetry simplifies Theorem 5.</b> When coordinatewise permutations act transitively on X, as here, the uniform law attains the supremum. Use its optimal channel on a uniformly random group translate of the input and include the group element in U. For any input law each of the two costs and the constraint is then the average over translated laws, since the group element is independent of the input. These expressions are concave in the law for a fixed channel, by conditional entropy concavity and linearity of H(U | A,B,C). The averages are bounded above by the values at the uniform law.',11,14)
sub('Can the rate be attained without storing an exponential table?')
par('For fixed X and packet sizes, yes in the asymptotic sense below. Put d = max(2, |X|). Choose the largest block length l with d raised to 2l at most log<sub>2</sub> n, using length one for small n. For one block enumerate the initial and middle labels assigned to all legal traces, trying capacities up to d raised to l. Test the refinement criterion on page 2. This takes at most 2 raised to O(l d<super>l</super>) operations, which is n<super>o(1)</super>. The optimal block code and its tables can be built without solving the entropy optimization.')
par('Use the same public table on successive blocks, encoding the short remainder directly. For each stage, packet sizes multiply within the given budgets. Use a fixed field of bits for each block label. By Theorem 5 the retained memory is at most')
eq(r'nR_*+O_X\!\left(\frac{n\log(\ell+1)}{\ell}+\ell\right)=nR_*+o(n).',15)
par('A block fits in O(log n)-bit words. The tables and setup use sublinear space, and scanning all blocks takes O(n) word operations at each stage, including unpacked input and output. Blockwise updates can overwrite old labels. This is a uniform existence result with very slow convergence. It gives no attractive finite-size runtime guarantee.',11.2,14.4,shade=True)
end()

start('12   /   Long chains with no spare capacity','Which pasts can share a label?')
par('Suppose every legal prefix ending at stage i permits exactly e<sub>i</sub> next values. The choices themselves may depend on the whole prefix. Let q<sub>0</sub> divide e<sub>0</sub>. Fix K<sub>0</sub> = e<sub>0</sub> / q<sub>0</sub> and take q<sub>i</sub> = e<sub>i</sub> from stage one onward. These budgets give just enough choices to name each complete future from the starting value.')
par('For a prefix p ending at stage i, let T<sub>i</sub>(p) be the set of all its possible remaining strings. Among prefixes ending at the same visible value, count how many different such sets occur. Let t<sub>i</sub> be the largest count over visible values. At the last stage there is just one set, containing the empty string.')
sub('Theorem 6. Exact cost when the choices are fully used')
eq(r'K_i^*=t_i\quad(1\leq i\leq m),\qquad K_i^*(n)=t_i^n\quad\mathrm{if}\quad K_0(n)=(e_0/q_0)^n.',14.8)
par('<b>Lower bound.</b> At a fixed first value, the initial label and first packet give exactly e<sub>0</sub> choices. Every next value must be possible. Exactly one choice leads to each, so the resulting label is determined by the prefix. The same argument applies at every subsequent step. At stage i, a fixed prefix has D = e<sub>i</sub> ··· e<sub>m–1</sub> possible suffixes and there are just D packet strings left. The decoder must generate exactly that set. Two prefixes at the same visible value with different future sets cannot share a label.')
par('<b>Construction.</b> Use the future set itself as the label, numbered locally at the current value. Each next value picks out a slice of this set. Remove its first symbol to obtain the next future set. The packet indexes the choice. Initially split the index between the first label and first packet. Under repetition the future sets are Cartesian products. Their nonempty factors are recovered by projection, so the counts multiply.')
par('For explicit traces, compute labels backward without listing each suffix set repeatedly. Group prefixes by their current value and their sets of (next value, next label) pairs. Equality of these signatures is exactly equality of future sets, by induction. Sorting the signatures takes polynomial time in the explicit input size.')
sub('Identical interval counts, different answers')
par('Keep the alphabets and packets from page 7. Make the allowed C-values depend only on A, in the order A = 0, 1, 2. Both rows have the same three interval counts, 2, 3 and 4.')
table(['Allowed sets in order','Distinct sets','Middle labels needed'],[
    ['{1,2}, {0,2}, {0,1}','3','3'],['{1,2}, {1,2}, {0,1}','2','2']],[204,122,180],22)
par('The second row can reuse one label for the first two histories. Even knowing every interval count cannot distinguish these two tasks. The difference is which histories permit exactly the same continuations.',11.1,14.4,shade=True)
end()

start('13   /   Stability under repetition','Symmetry makes the lower bound stable')
par('In Theorem 6 allow a<sub>n</sub> = o(n) extra initial bits, so log<sub>2</sub> K<sub>0</sub>(n) = n log<sub>2</sub>(e<sub>0</sub>/q<sub>0</sub>) + a<sub>n</sub>. Packets retain their original product sizes. Choose any law of the first value and then each next value uniformly over its legal choices. Fix a stage i after the first observation. Write P for the prefix, V for the current value, F for the future and T for its allowed set T<sub>i</sub>(P).')
sub('Theorem 7. A lower bound with sublinear extra storage')
eq(r'\log_2 K_i(n)\ \geq\ nH(T\mid V)-o(n).',16.2)
par('If a group of coordinatewise permutations preserves the trace set and acts transitively on it, choose a uniform first value. All traces are then equiprobable. For any two prefixes ending at the same value, extend each to a trace. A permutation carrying one trace to the other fixes the current value and matches their future sets bijectively. Hence all classes at that value have equal mass and every value has the same number of classes. Thus H(T | V) = log<sub>2</sub> t<sub>i</sub>, meeting Theorem 6 in rate at every stage.')
sub('Proof')
par('Run the code on n independent traces and write Z for the label at i. Given the first values, the prefix and Z are determined by the initial label and the packets so far. The prefix already uses n times the sum of the preceding log degrees in entropy. Thus H(Z | P<super>n</super>) is at most a<sub>n</sub>. Also H(F<super>n</super> | V<super>n</super>,Z) is at most n log D by the remaining packets, exactly the value of H(F<super>n</super> | P<super>n</super>). Subtraction gives')
eq(r'I(F^n;Z\mid P^n)\leq a_n,\qquad I(P^n;F^n\mid V^n,Z)\leq a_n.')
par('Take a uniform independent copy index j and put U = (j, Z, V<super>n</super>, P<sub>&lt;j</sub>). Drop the subscript j on single-copy variables. The chain rule and independence give')
eq(r'I(F;U\mid P)\leq a_n/n,\quad I(P;F\mid U)\leq a_n/n,\quad \log_2 K_i(n)\geq nI(P;U\mid V).',14.2)
par('For the first inequality, enlarge the conditioning in the subtracted entropy to all prefixes and earlier futures. For the second, expand in successive prefixes and keep only the matching future coordinate. For the third, expand I(P<super>n</super> ; Z | V<super>n</super>) in the same order.')
par('By Pinsker’s inequality and averaging [6], the laws of F given P and given U have expected total variation distance at most the square root of 2 ln(2) a<sub>n</sub>/n. Compare each to the law given both, then use the triangle inequality. The first law is uniform on T. Distinct such laws differ by at least 1/D. Selecting the nearest one from U gives error tending to zero, hence H(T | U) = o(1) by Fano’s inequality. Since T is a function of P and U includes V, the third bound proves the theorem.')
par('For page 7, one initial bit per copy plus sublinear extra bits force a middle rate of log<sub>2</sub> 3. Allowing extra initial storage at a positive rate changes the tradeoff, as page 11 shows.',11.2,14.2,shade=True)
end()

start('14   /   Reproduction and open questions','What the checks establish')
par('The Python programs use only the standard library for the mathematical checks. They include a binary linear encoder, matrices for each decoder transition, the minimum-communication schedule, the disjoint-interval witness and the explicit graph construction.')
table(['Test','Cases','Comparison'],[
 ['Binary linear schedules',f"{R['linear']['linear_schedules']:,}",'All four-stage subspace sequences in dimension 2'],
 ['Individual decoder steps',f"{R['linear']['decoded_transitions']:,}",'Direct evaluation on the original vector'],
 ['Minimum total payments',f"{R['linear']['min_cost_cases']:,}",'Exhaustive budgets and disjoint witnesses'],
 ['Nonlinear partitions',f"{R['linear']['nonlinear_partition_optima']:,}",'All middle partitions for three binary-vector stages'],
 ['Abelian group schedules',f"{R['cosets']['schedules']:,}",'Subgroups of the product of cycles of sizes 4 and 2'],
 ['Layered graph schedules',f"{R['paths']['graph_schedules']:,}",'Every legal path and both interval estimates'],
 ['Regular prefix trees',f"{R['regular']['regular_schedules']:,}",'Backward signatures and direct sets of suffixes']
],[146,70,290],22)
par('The larger binary checks use 500 seeded trials in dimension 12. The graph tests decode 27,648 paths including repeated uses under different budgets. The three-stage example is checked by a menu search at one copy and an explicit assignment and counting bound at two copies. None of these finite checks proves Theorem 5 or verifies the general arguments formally.')
sub('How this fits the research track')
par('Note 1 counted what one summary forgets. Here the decoder must actually deliver the next summary. In the linear case we can price every interval using the same rank data that construct compatible representations. This is the same methodological duality as in [2], but with a different cost and a different theorem.')
par('The next unresolved case in this draft is a formula of the strength of Theorem 5 for four or more arbitrary stages. The difficulty is that two consecutive hidden labels may need to share structure. A separate choice of a codebook for every triple need not give consistent labels on their overlaps. It would also be useful to obtain practical table sizes or stronger time guarantees at short block lengths.')
sub('References and background')
root='https://github.com/jacobalansussman/mathslop/blob/main/papers/'
ref(1,'What must survive the next operation? Geometry of Mathematical Representations, note 1.',root+'geometry-of-representations/What-must-survive.pdf')
ref(2,'Compression and lower bounds from the same cuts. EndBit, note 6.',root+'endbit/EndBit-duality.pdf')
ref(3,'R. M. Gray and A. D. Wyner. Source Coding for a Simple Network. 1974.','https://doi.org/10.1002/j.1538-7305.1974.tb02812.x')
ref(4,'I. Csiszár. The Method of Types. IEEE Transactions on Information Theory, 1998.','https://iest2.ie.cuhk.edu.hk/~whyeung/post/manuscript/06_SAEP/method%20of%20types.pdf')
ref(5,'L. Yu, V. Anantharam and J. Chen. Graphs of Joint Types, Noninteractive Simulation, and Stronger','https://arxiv.org/abs/2102.00668')
text(x+21,y-6,'Hypercontractivity. arXiv:2102.00668. Related type-graph bounds.',9.6,'Helvetica',navy)
y-=15
ref(6,'Y. Polyanskiy and Y. Wu. Information Theory, MIT 6.441, 2016. Chapters 2, 4 and 5.','https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/pages/lecture-notes/')
end()
c.save()
