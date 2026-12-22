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
out=Path('Third-pillar.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Learning as a Third Pillar')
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
    text(x,28,'Learning as a Third Pillar',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    23'%page,9,'Helvetica-Bold',teal,True)

def end():
    print('page',page,'bottom',round(y))
    if y < 48: raise ValueError('PAGE OVERFLOW')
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
    if w>span: raise ValueError(('WIDTH', w, tex))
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



P=json.loads(Path('proof_results.json').read_text())
start('Note 12    /    Geometry of optimal representations','Learning as a Third Pillar')
par('A representation preserves distinctions. Compatibility determines which choices can be used together. <b>Learning asks what it costs to discover, choose and revise those choices.</b> We test this third question on a storage problem, a family of linear updates and a proof search with two inference rules.',12.3,16.5)
sub('Three results')
par('<b>1. A limit and a way past it.</b> Under the orbit rules of Note 11, coupling any number of four-color traces cannot improve the optimized entropy budget. Letting the encoder use the observed switches to choose an orientation beats that limit. The receiver still uses the original packet sizes.',11.6,15.2,shade=True)
eq(r'\log_2 3+0.0000115 < R < 1.606832 < 1.61383975 < B_{\rm orb}',15.5)
par('<b>2. Arbitrarily many updates can matter together.</b> In a linear residual flow, every proper subset of a set of m extra updates can be useless and the whole set useful. This holds for every m at least two. Choosing a small enough useful set is NP-hard in a specified finite dictionary model.',11.6,15.2,shade=True)
par('<b>3. A learned test for merging proofs.</b> In a finite bilinear calculus, probes identify exactly which partial proofs have the same observable continuations. The same summary preserves tree counts and the smallest number of nodes when lemmas can be reused. The two optimization procedures differ.',11.6,15.2,shade=True)
table(['Pages','What changes?','How the claim is checked'],[
('2–4','Number of traces','Conditional entropy and stabilizers'),
('5–7','Access to the switches','A code and 2,080 rational inequalities'),
('8–12','Available update operators','Quadratic forms and a graph reduction'),
('13–16','Memory in proof search','Active probes and checked replay'),
('17–20','Tied compression choices','Two exact broadcast asymptotics'),
('21–22','Rates shrinking together','A change in the leading coefficient'),
('23','Research directions','Scope and references')],[64,195,247])
par('These are separate mathematical models. Passing a result from one to another requires a reduction preserving the available information, legal operations and costs. The calculations establish finite inequalities and test examples. The proofs are AI-assisted research drafts for review. No priority or formal verification claim is made.',10.9,14)
end()
start('02    /    The representation problem','Can two traces help each other?')
par('Use the single swap of Notes 8 and 11 [1,2]. A legal trace T = (A,B,C,D) has four possible colors for A and D, two bits B and C, and a forbidden final color. Write g for the swap of 0 and 1, fixing colors 2 and 3.')
eq(r'D\ne g^{BC}A,\qquad Y=g^{BC}D,\qquad X=(A,Y).')
par('The encoder sees a whole block in advance. The receiver begins with A and a saved label. It must produce B, C and D successively, each time retaining just its current observation and a label. The three packets carry 0, 1 and 1 bits per trace. All legal blocks must work. The limiting minimum peak log label count per trace is R. All information quantities use binary logarithms.')
sub('The restricted optimization')
par('Group n traces. Let the n independent swaps act on the aligned pairs and, by any group action, on a finite label S. An admissible channel is equivariant. For a given input its support meets each label orbit in at most one point. The orbit and the input therefore determine S. Use input laws invariant under all n swaps.')
eq(r'h=I(X^n;S),\quad b=n+I(Y^n;S\mid A^n),\quad v=H(Y^n\mid S).',13.5)
eq(r'B_n=\frac{1}{n}\sup_P\,\inf_S\{\max(h,b)+(v-n)_+\},\qquad B_1=B_{\rm orb}.',14.2)
par('The maximization is over invariant laws and the channel can be chosen for each law. Its alphabet can be arbitrarily large and finite. A joint label need not factor into n separate labels.')
sub('Theorem 1. No gain from grouping under these rules')
par('<b>For every positive n, B<sub>n</sub> = B<sub>1</sub>.</b> More precisely, under an independent product of n copies of any invariant input law, every admissible joint channel yields a one-trace channel whose three costs are at most the original costs divided by n.',11.9,15.4,shade=True)
par('For the easy direction take the product of near-optimal channels for the n marginals of an arbitrary invariant law. The product meets both orbit conditions. Entropy subadditivity and conditioning bound each cost by the sum of its one-trace versions. For b use H(S | A<super>n</super>) at most the sum of the n separate conditional entropies and additivity given the input. The maximum and positive part are subadditive. This proves B<sub>n</sub> at most B<sub>1</sub>.')
end()
start('03    /    Higher-order symmetry','The subgroup that fixes a joint label')
par('Take the product law in Theorem 1. Condition on one possible label s. Replace either moved color by the symbol * and keep each fixed color. Call the resulting pair of symbols Z. Thus a tag records both endpoint orbits. Its two entries can both be stars, in which case the underlying colors are opposite.')
sub('A posterior has one orbit for each tag word')
par('Identify the swap group with the binary vector space of dimension n. Let L be the subgroup fixing s. It is a linear subspace. Given s and a possible tag word z, the underlying pair words form exactly one L-orbit, uniformly distributed.')
par('<b>Proof.</b> Any two such words differ by a group element. It must fix s, since equivariance sends s to a label in its orbit possible at the second word and the orbit rule allows only one. Conversely every element of L produces another possible word. The invariant prior and the equivariant channel give equal probabilities. In particular every swap fixing the pair word also fixes s.')
sub('Choose coordinates that determine L')
par('Let J be pivot coordinates for L, so projection of L onto J is bijective onto the binary cube of dimension |J|. It depends only on s. Let I and K be the positions containing a star at the first and second endpoint of z, and F the positions in neither. The unit vector at every position of F belongs to L, hence F is contained in J.')
eq(r'H(X^n\mid s,z)=|J|-|F|.')
par('Indeed the kernel of the action on that word consists of all flips supported on F. For the first endpoint the relevant dimension is the rank of the projection of L onto I, at least |I intersect J|. The same argument applies to K.')
eq(r'H(A^n\mid s,z)\geq |I\cap J|,\qquad H(Y^n\mid s,z)\geq |K\cap J|.')
par('<b>Why this includes a shared orientation.</b> Suppose flipping both positions together fixes the label but neither individual flip does. Then L = {00,11}. One pivot suffices. For the tag word ((*,2),(3,*)), the joint orientation contains one random bit. Both endpoints see that bit. Charging it to the first coordinate keeps the joint entropy and can only lower one of the endpoint entropies.',11.45,14.9,shade=True)
par('The calculation is specific to one transposition. With more moved colors, two endpoint orbits may admit several incompatible relative orientations. The next page uses the unique opposite pair when both colors move.')
end()
start('04    /    Reduction to one trace','How to remove the joint label')
par('For the posterior at s visit indices i in their natural order. Condition on the preceding tags. Let Z<sub>i</sub> have its actual conditional law. Form a one-trace posterior as follows.')
table(['Position','How to assign the underlying colors'],[
('i in J','Flip all moved colors together with one fresh fair bit.'),
('i outside J','Use 0 at a moved first endpoint and 1 at a moved second endpoint.')],[104,402])
par('In the first row start with the deterministic assignment in the second. Fixed colors stay fixed. A posterior for a pivot is invariant. Outside J it meets each pair orbit at one point at most and contains no fully fixed pair.')
sub('Realize these posteriors by one admissible channel')
par('Mix the posteriors with their actual probabilities of s and tag prefix, and with i uniform. For a pivot, use a fixed label. For a nonpivot, split the weight equally between this posterior and its flipped copy, with two exchanged labels. Give each context separate labels. This construction recovers the invariant one-trace input law, since it gives every tag its correct frequency with uniform orientation. Conditioning this joint law on the input defines a channel. On unused inputs add separate fixed labels, one per unused orbit.')
par('The paired posteriors have disjoint supports and are exchanged by the swap. Both orbit rules hold. Denote the new label by S*. The sum of the conditional tag entropies is H(Z<super>n</super> | S). Each pivot carrying a star adds one bit to the joint entropy. By page 3 their number is exactly |J| – |F|.')
eq(r'n H(X\mid S^*)=H(X^n\mid S).')
par('Write U for the tag of A alone. The sum of H(U<sub>i</sub> | S, preceding pair tags) is at most H(U<super>n</super> | S). Orientation adds the mean of |I intersect J|. On the original side the extra entropy given U<super>n</super> and S is at least that given all pair tags and S, which covers the same mean by page 3. Repeat at the other endpoint.')
eq(r'nH(A\mid S^*)\leq H(A^n\mid S),\qquad nH(Y\mid S^*)\leq H(Y^n\mid S).',13)
par('For the product prior h is preserved per trace. Expand b as n plus H(Y<super>n</super> | A<super>n</super>) minus H(X<super>n</super> | S) plus H(A<super>n</super> | S). It can only decrease, as can v. Taking the infimum and then the supremum proves Theorem 1. This rules out a gain within the displayed budget. It leaves unrestricted codes open.',11.55,14.8,shade=True)
end()


start('05    /    Beyond the orbit budget','Use both switches when choosing the label')
par('The encoder already knows B and C. Previously its random label depended only on the aligned endpoints. Allow a parent W with a law depending on the full trace T. For each parent w choose an integer size d<sub>w</sub> and an initial offset o(T,w). At the two switches save respectively')
eq(r'U=(W,o),\qquad V=(W,(o+BC)\ {\rm mod}\ d_W).')
par('Each label determines the parent and both refinements are deterministic given T and W. The receiver can convert U to V using only the two switch bits. More generally we may use any deterministic conversion depending on B, C and U that preserves the parent. The construction below also uses relabeled conversions.')
sub('Proposition 2. A sufficient storage budget')
eq(r'h_0=I(T;U\mid B),\quad h_1=I(T;V\mid C),\quad b=1+I(T;U\mid A,B),')
eq(r'v=H(D\mid C,V),\qquad R\leq\sup_{P_T}\,\inf_{\rm schemes}[\max(h_0,h_1,b)+(v-1)_+].')
par('The scheme may depend on the empirical distribution of traces. A mixture index independent of T can be put into the parent, so all four costs average. The one bit in b pays for B. The term after the maximum carries any excess final information through every label.')
sub('Proof for every legal block')
par('For each type on N traces, round the conditional counts of W within each trace row, preserving zeros. Choose a public list of parent words independently and uniformly from their marginal type. A polynomial times 2 raised to NI(T;W) trials suffices. By the multinomial type bounds the expected number of matches to a fixed trace word can be made at least N².')
par('For each side word Z of B, C or (A,B), the expected number M of compatible list indices is at most a polynomial times 2 raised to NI(T;W | Z), since Z is a function of T. A binomial count exceeds 2M + N² with probability at most exp(–N²) by the exponential moment at one. A fixed input is missed with probability at most exp(–N²). A union bound therefore gives a list meeting all requirements.')
par('Given the side word and the parent, index U or V by its conditional type, adding NH(U | W,Z) or NH(V | W,Z) bits. These exponents telescope to the information costs because the child identifies W and is deterministic given T,W. Index D given C,V at the last step. Store B and the index for U given A,B at the start. Reindex U given B. The second packet supplies C, so compute and index V given C. Send the last N bits of the D index in the third packet, carrying its overflow unchanged from the start. The type and rounding add O(log N) bits for fixed alphabets. A finite set of schemes suffices at any positive tolerance by continuity for each scheme and compactness of the law simplex.',11.3,14.7)
end()
start('06    /    Learning a better construction','One choice per parent, then a softmax')
par('For each trace t give reference laws for U given B, V given C, U given A,B, and D given C,V. Call them µ, ρ, ν and q with conditioning indices as needed. Write p for the chosen row of parent probabilities. An offset fixes u and v for each w. The following row costs upper bound the four information costs after averaging.')
eq(r'd_0=\sum_w p_w\log\frac{p_w}{\mu_B(u)},\quad d_1=\sum_w p_w\log\frac{p_w}{\rho_C(v)},')
eq(r'e=1+\sum_w p_w\log\frac{p_w}{\nu_{AB}(u)},\qquad l=-\sum_w p_w\log q_{C,v}(D).')
par('These are divergence and cross-entropy bounds. In each row different parents give different children. Replacing each reference by the corresponding true conditional distribution makes its averaged bound exact.')
sub('An exact local learning step')
par('Let nonnegative prices x, y, z sum to one and let k lie in [0,1]. With fixed positive references minimize xd<sub>0</sub> + yd<sub>1</sub> + ze + k(l – 1). For each parent take the offset maximizing')
eq(r'L_{wo}=x\log\mu_B(u)+y\log\rho_C(v)+z\log\nu_{AB}(u)+k\log q_{C,v}(D).',13)
eq(r'p_w^*=\frac{2^{\max_o L_{wo}}}{\sum_j 2^{\max_o L_{jo}}}.')
par('Indeed after taking those maxima the objective is z – k minus the log of the denominator plus D(p || p*). The search alternated this step with reference refits and added candidates where mixtures had a large residual. Prices for the two saved states could vary by input class. The proof uses the final integer tables alone.')
sub('Why there are just four classes of traces')
par('Let i,j,r,f be independent fair bits. Replace B,C by B + i,C + j, using addition modulo two. Apply g to A with exponent jB + r and to D with exponent iC + ij + r. Also swap 2 and 3 on both endpoints when f = 1. The aligned pair undergoes the same permutation on both colors. For each original trace the result is uniform on its class, according to whether each endpoint moves under g.')
par('Use this random index as part of W. The receiver can implement the transformed update. Given B or C it knows the corresponding transformed bit. Given A,B it knows their transformed pair. Given C the transformation of D is bijective. Thus class averages of the row costs are valid bounds for every law. The class sizes are 8, 16, 16 and 8.',11.4,14.9,shade=True)
end()
start('07    /    An exact finite certificate','A strict improvement for the single swap')
sub('Theorem 3. A full-trace strategy beats every old block budget')
eq(r'R<1.606832,\qquad B_n=B_1>1.61383975\quad(n\geq 1).',16)
par('The last strict inequality is the restricted lower certificate of [2, pp. 7–8]. The unrestricted lower bound from [1] remains in force. We reduce the width of the Note 11 interval by approximately 24.3%.')
sub('Two prices suffice for the verification')
par('For each class and each side s = 0,1, average the row costs on page 6. Consider the affine upper plane')
eq(r'G_s(\alpha,\gamma)=\alpha d_s+(1-\alpha)e+(1-\gamma)(l-1),\qquad 0\leq\alpha,\gamma\leq 1.',13)
par('At every price we exhibit one mixture bounding all eight class and side combinations. Thus for every trace law the same bound holds for any fixed convex combination of the two sides. Equivalently it holds against any adversarial prices x,y,z,k on page 6, taking α = x + y and γ = 1 – k. For fixed law the payoff is bilinear in the library mixture and these adversarial prices. Finite minimax gives one mixture working for all prices. Their maximum gives the budget of Proposition 2.')
par('Let H = log 3, a = (α + γ)/2 and w = (α – γ)/2. The direct strategies constant, U = A and U = Y give triples (d<sub>s</sub>,e,l) bounded in expectation by (0,1,2), (2,1,H) and (2,1+H,0). For the latter two apply the actual color swap to U at the update. The receiver has V equal to the transformed A or to D. For a at least 1/5 use the constant. For a at most 1/5 and |w| at least 1/25, the cheaper other plane is at most H + (2 – H)/5 – H/25, below 1.606832.')
sub('Interpolate on the remaining rectangle')
par('For each of 26 cells take four given mixtures p<sub>i</sub> at its corners z<sub>i</sub>. For a point use the same convex coefficients to interpolate both the corner and its mixture. The cost is a convex average of the following ten numbers for each class and side, with G the vector of library planes.')
eq(r'[p_i\cdot G(z_j)+p_j\cdot G(z_i)]/2,\qquad i\leq j.')
par('The exact verifier checks 29 tables, 3 direct strategies and 26 × 10 × 8 coefficients. The greatest upper enclosure over those cells is '+R['upper']+'. Parts of the rectangle outside the physical square use only affine extensions. Margins are uniform. The price interpretation is used only inside the square.',11.25,14.25,shade=True)
end()


start('08    /    Learning dynamics','When is a group of updates useful?')
par('Use the continuous linear residual model of Learning Note 1 [3]. Fix an initial residual y. A schedule is any measurable choice K(t) in the convex hull of allowed symmetric positive semidefinite matrices. Minimize the integrated squared error')
eq(r'\dot r=-K(t)r,\qquad r(0)=y,\qquad A=\int_0^\infty \|r(t)\|^2\,dt.')
par('Note 11 gives an exact test in a planar sector. The swarm paper [5] studies optimality for every initial residual at once. Here we fix one target and vary the available updates. For a baseline D always available, call a subset useful if adding its members permits a strictly smaller area than the best fixed mixture in the full dictionary.')
sub('Two certificates for one target')
par('For a symmetric matrix P set J(P,K) = I – PK – KP. Along a finite-area schedule the residual norm is nonincreasing and tends to zero. Integrating the derivative of the quadratic form gives')
eq(r'A-y^\top P y=\int_0^\infty r^\top J(P,K(t))r\,dt.')
par('If J is positive semidefinite at each generator, then y<super>T</super>Py is a lower bound. P may be indefinite. With D positive definite the baseline area is given by P<sub>0</sub> = D<super>–1</super>/2. Equality of the two quadratic forms is needed only at y.')
par('Conversely, use M for time t and D thereafter. Its cost difference is the integral with P<sub>0</sub> over the pulse alone. Write J = J(P<sub>0</sub>,M). For short t this is')
eq(r't\,y^\top J y-t^2(My)^\top Jy+O(t^3).')
par('The first term can vanish for every generator. The second term then compares interactions between the visible residual and the extra coordinates reached during the pulse. Learning Note 1, page 10, gives a three-dimensional example of this failure of the first derivative test.')
sub('The next three pages')
par('We prescribe the second term by a symmetric matrix W in a hidden space. A second quadratic form proves impossibility for entire subdictionaries. This produces examples in which no bounded-size test on groups of generators can detect every useful schedule.',11.7,15.2,shade=True)
end()
start('09    /    A matrix construction','Put the interaction in the second derivative')
par('Work in dimension m + 2 with m at least two. Fix a real symmetric m by m matrix W of operator norm at most one, and 0 &lt; ε ≤ 1/100. Write e<sub>j</sub> for a coordinate vector in the last m entries. The initial residual and the baseline are')
eq(r'y=(1,1,0,\ldots,0)^\top,\qquad D={\rm diag}(1,4,I_m),\qquad A(D)=5/8.')
par('For each j let M<sub>j</sub> have visible block F with diagonal (3/4, 3) and off-diagonal 2/5, hidden block I/2, upper right block εB<sub>j</sub> and lower left block its transpose. The two rows of B<sub>j</sub> are transposes of')
eq(r'a_j=-(e_j+8We_j)/3,\qquad b_j=(4e_j+8We_j)/3.')
par('The rows have norms at most 3 and 4, so the block norm is at most 5. F has eigenvalues between 7/20 and 17/5 by diagonal dominance bounds. Adding the off-diagonal blocks perturbs eigenvalues by at most 1/20. In particular all kernels are positive definite with norm below 5.')
sub('D beats every other fixed mixture')
par('The area for a constant kernel is half the inverse quadratic form at y. It is convex in the kernel by writing it as the supremum over w of w<super>T</super>y – w<super>T</super>Kw/2. For w = D<super>–1</super>y the quantity w<super>T</super>(M<sub>j</sub> – D)w equals –9/80. The same trial vector proves strict worsening for every mixture assigning positive weight to extra updates.')
sub('Lemma 4. A pulse detects a quadratic interaction')
par('For a probability vector p let M be the combination of the M<sub>j</sub> with weights p. The visible block of J(P<sub>0</sub>,M) has diagonal 1/4 and off-diagonal –1/4. It kills (1,1). The relations a<sub>j</sub> + b<sub>j</sub> = e<sub>j</sub> and a<sub>j</sub>/2 + b<sub>j</sub>/8 = –We<sub>j</sub> give')
eq(r'(My)_{\rm hid}=\epsilon p,\qquad Jy=(0,0,\epsilon(W-I/2)p)^\top.')
eq(r'A(M\ {\rm then}\ D)-A(D)=-\epsilon^2 t^2 p^\top(W-I/2)p+E(t).',14.5)
par('For t ≥ 0, |E(t)| ≤ 200t³. The second derivative of the integrand has magnitude at most 4 times the product of the squared norm of M, the norm of J and the squared norm of y. This is at most 4 × 25 × 6 × 2. Integrating the Taylor remainder gives the stated constant.',11.45,14.8,shade=True)
end()
start('10    /    A sharp threshold','Every smaller group can be useless')
sub('Lemma 5. A completion proves optimality')
par('For a subset S of the extra indices, suppose a symmetric matrix L satisfies')
eq(r'Le_j=We_j\ (j\in S),\qquad L\preceq I/2,\qquad 5\epsilon(1/2+\|L\|)\leq 1/2.')
par('Then D minimizes area over every schedule using D and those extra indices. Take P with blocks diag(1/2,1/8) and L, with zero cross terms. It agrees with P<sub>0</sub> on y. Against D its test matrix has blocks zero and I – 2L. Against M<sub>j</sub> the visible block is the one on page 9, with eigenvalues 0 and 1/2. The hidden block I – L dominates I/2.')
par('The cross block has norm at most 5ε(1/2 + ||L||) and its transpose annihilates (1,1) by the column equation. On the remaining directions the diagonal blocks contribute at least half the sum of the squared norms, covering the cross term. Apply page 8.')
sub('Theorem 6. An obstruction of every order')
par('Take ε = 1/100 and W with every entry equal to c, where 0 ≤ c ≤ 1/(2m – 1). For <b>every</b> proper subset the baseline is optimal over all schedules. With all m extra generators the baseline is optimal exactly when c ≤ 1/(2m).',11.9,15.3,shade=True)
par('Below and at that threshold take L = W. Above it use a uniform pulse over all m generators. The coefficient of –ε²t² in Lemma 4 becomes c – 1/(2m), strictly positive.')
par('If index k is missing, subtract 2 from the kth diagonal entry of W to obtain L. Then ||L|| ≤ 2 because 0 ≤ W ≤ I in matrix order. To see L ≤ I/2, apply weighted Cauchy–Schwarz.')
eq(r'(\sum_i v_i)^2\leq[2(m-1)+2/5]\,[\|v\|^2/2+2v_k^2].')
par('The first factor is smaller than 2m – 1. Lemma 5 applies at every c in the specified range. This proves the claim even if the scheduler knows the residual exactly and is allowed arbitrarily rapid changes.')
par('<b>Example.</b> At m = 9 and c = 1/17, testing every set of eight extra generators gives no improvement. A short pulse mixing all nine has quadratic cost coefficient –1/3,060,000. This is an existence result. The size of the advantage can be small.',11.6,15,shade=True)
end()
start('11    /    The cost of choosing a dictionary','A support budget makes selection NP-hard')
par('Give the scheduler D for free and let it select at most k distinct extra generators for the entire run. It can then use any measurable schedule in their convex hull with D. We ask whether they can improve on the full dictionary’s best fixed mixture.')
sub('Theorem 7. A reduction with an inverse-polynomial gap')
par('Even for rational positive definite generators with norm below five, deciding whether such a selection improves the area is NP-hard. The reduction separates no gain from a specified inverse-polynomial gain. The number of generators used by a mixture counts against the budget.',11.65,15,shade=True)
par('Take a simple graph on m vertices with adjacency matrix G and 2 ≤ k ≤ m. Use the following parameters in the construction on page 9.')
eq(r'\theta=k-1-1/k,\quad W=I/2+(G-\theta I)/(4m),\quad \delta=1/(12mk),\quad \epsilon=\delta/100.',13.3)
par('The norm condition follows from the row sums. If the graph has a k-clique, the uniform vector on that clique has p<super>T</super>(W – I/2)p = 1/(4mk²). Write b = ε²/(4mk²). Lemma 4 with t = b/400 gives a saving of at least b³/320000.')
sub('Why every no instance forbids all schedules')
par('Without such a clique, each k-subgraph is contained after relabeling in a complete graph minus one edge. Its largest adjacency eigenvalue is bounded by that of the latter, by taking absolute values in the Rayleigh quotient. The missing-edge endpoints form one class and the remaining vertices another. A nonnegative maximizing eigenvector can be averaged over these symmetries. The resulting two equations give')
eq(r'\lambda_{\max}\leq (k-3+\sqrt{(k+1)^2-8})/2\leq k-1-2/(k+1)\leq\theta-1/(3k).',13)
par('For k = 2 the largest eigenvalue is zero, satisfying the same formula. The middle bound follows by rationalizing. Smaller subsets inherit it by padding. Thus W restricted to the chosen S is at most (1/2 – δ)I.')
par('Subtract (2/δ + 2) times the projector onto omitted coordinates from W to get L. Its columns on S match W. To bound L by I/2 split a vector into parts of lengths a on S and b outside. The cross term is at most 2ab ≤ δa²/2 + 2b²/δ and the omitted diagonal block of W contributes at most b². This proves the bound. Since ||L|| ≤ 4/δ, Lemma 5 applies. This is a polynomial reduction from CLIQUE [6]. It gives no hardness claim for unconstrained scheduling.',11.4,14.6)
end()


start('12    /    A general verification tool','Certify a policy library in any dimension')
par('Return to a finite dictionary of symmetric positive semidefinite generators with a positive definite baseline. Write V(x) for the infimum of areas from x. Every schedule which eventually holds the baseline has a finite quadratic cost matrix P. For a finite library take U(x) to be the minimum of these quadratic forms.')
sub('Proposition 8. An a posteriori lower bound')
par('For each piece P and each generator M check the following inequality on unit vectors for which that piece attains the minimum, including ties.')
eq(r'x^\top(PM+MP)x\leq 1+\eta,\qquad \eta\geq 0.')
eq(r'\frac{U(x)}{1+\eta}\leq V(x)\leq U(x).',16)
par('Indeed along any finite-area schedule the minimum is absolutely continuous on bounded time intervals. Its derivative almost everywhere is the derivative of an active piece. The test extends by convexity over the updates and by homogeneity over states. Integrate the derivative inequality, using U(r) tending to zero. The upper bound just chooses a minimizing library member. This tests whole regions, so a finite sample of directions alone is insufficient.')
sub('Arbitrarily accurate libraries exist')
par('Let C be the norm of the baseline cost matrix and L the maximum generator norm. For a unit initial state choose a schedule within δ of optimal. Its remaining area F(t) is at most C||r(t)||² + δ by comparison with the baseline tail. Thus F(t) ≤ δ + C exp(–t/C) by the derivative F′ = –||r||². After T = C log<sub>e</sub>(C/δ) + C, monotonicity gives C||r(T)||² ≤ 2δ. Switching permanently to the baseline there yields cost within 3δ and matrix norm at most B = T + C.')
par('The infimum over all these bounded matrices is 2B-Lipschitz on the unit sphere. A finite operator-norm δ-net drawn from them therefore gives V ≤ U ≤ V + 4δ there. For any active P prepend a pulse of duration h from M to its schedule. This new cost is at least V. Contraction bounds the initial cost by h. Taylor expansion of the quadratic tail gives')
eq(r'x^\top(PM+MP)x\leq 1+4\delta/h+2h B L^2.')
par('Take h equal to the square root of δ/B. The excess tends to zero with δ. This establishes completeness in the limit. It does not bound the number of pieces needed by a polynomial. Learning Note 1 [3, p. 11] gives a separate time-grid construction. This test can also be applied to libraries proposed by a learned policy.',11.4,14.7,shade=True)
end()
start('13    /    The geometry of proof discovery','Learn which histories may be merged')
par('Take the experiment proposed in Learning Note 2 [4, p. 19]. Two checked partial proofs may look different and permit exactly the same final answers. Conversely, matching their current outputs can lose a distinction required at the next join.')
sub('A finite grammar with competing rules')
par('States are d-bit vectors over the binary field. Start with a finite set of labeled leaves. To build a tree of height t + 1, choose a rule b and two ordered trees of height t. Apply the bilinear map F<sub>b</sub> to their states. All such combinations are legal. At height H, a linear map O gives the goal. A proposed proof is checked by replaying its tree from the given leaves. Different rule choices count as different trees.')
par('A one-hole context at level t consists of all future rules, argument positions and reachable siblings on the path to the root. It gives an observable linear function of the missing state. Two level-t states can share a key when every such context produces the same goal.')
sub('Theorem 9. Learn an exact quotient by probing the rules')
par('Under the bilinearity and linearity promises, r rules require rd² + d probes. A probe may evaluate a map at a basis input even when the input is unreachable. The learner recovers all coefficients. It uses no training labels saying which states to merge.',11.65,15.2,shade=True)
par('<b>Forward.</b> Let E<sub>0</sub> span the leaves. Span E<sub>t+1</sub> by applying every rule to all ordered pairs from a basis of E<sub>t</sub>. This is the reachable span by bilinearity. Keep independent actual states as basis members, with their proof pointers.')
par('<b>Backward.</b> Let L<sub>H</sub> be the row span of O. From a basis of L<sub>t+1</sub> and a basis of E<sub>t</sub> form')
eq(r'L_t={\rm span}\{\ell F_b(\,\cdot\,,s),\ \ell F_b(s,\,\cdot\,)\ :\ b,\ell,s\}.')
par('By induction this spans exactly all rows of all one-hole contexts. Keep original independent rows to obtain separating contexts. The key of x is the vector of evaluations on a basis of L<sub>t</sub>. Equal keys give identical continuation outputs. If keys differ, some actual context distinguishes them. Hence the partition on reachable states is the coarsest preserving every contextual output.')
par('This is the reachable and observable space method for weighted tree automata [7], specialized to a layered proof grammar with explicit probes. Arbitrary nonlinear rules cannot be certified from these probes alone.',11.15,14.4)
end()
start('14    /    Recursive compression','Counting trees and paying for shared lemmas')
par('If two left children have equal keys, pairing either with the same reachable right child gives the same parent key by the backward recurrence. Replace the right child next. Thus the parent key is determined by the rule and the two child keys. Reachable children can always be paired under this grammar.')
sub('Count proof histories')
par('Keep one real proof pointer per key. For every rule and ordered pair of keys add the product of the two child counts to the parent count. The independent subtrees and the rule identify the tree uniquely, so this gives exact counts by induction. If at most w keys occur in any layer, at most rHw² rule evaluations suffice after training. The bit lengths of the counts must be charged separately.')
sub('Theorem 10. The quotient also preserves optimal sharing')
par('Allow arbitrary reuse of a derived node at the same level. Charge one per distinct node, including leaves, and require only the final observed goal. Then some optimal directed acyclic proof graph uses at most one node per level and key. Any needed set of keys can be priced by the following recursion.',11.65,15.15,shade=True)
par('Let C<sub>t</sub>(S) be the minimum cost to supply every key in S at height t. For a set L of available child keys write F(L) for all parent keys obtainable using two members of L, possibly the same member, under any rule. Start with C<sub>0</sub>(S) = |S| for available leaf keys.')
eq(r'C_{t+1}(S)=|S|+\min_{L:\, S\subseteq F(L)} C_t(L).',15)
par('For the lower bound collect the keys of all immediate premises of the required nodes. Their graph costs at least C<sub>t</sub>(L) and at least |S| last nodes are needed. Conversely take an optimal graph for L and apply one rule per required parent using its available representatives. The two-child property makes each choice valid. Induction gives the stated form of an optimum. Minimize over singleton terminal keys giving the goal.')
par('A direct implementation considers at most 4 raised to w pairs of subsets per layer, with additional work to test each pair. Space for the sets can also be exponential. The count of proof trees and the minimum graph cost are different invariants of one quotient.')
par('<b>Boundary.</b> If a rule also tests literal identity of two proof objects, two contexts may interact through that test. The replacement proof needs the test recorded in the key or an independent argument for compatibility. This is precisely where the unrestricted pairing assumption is used.',11.4,14.8,shade=True)
end()
start('15    /    A reproducible experiment','Eight learned states preserve all four counts')
par('One leaf, two bilinear rules on ten bits and height eight give 255 rule choices per tree. Count all trees for each two-bit goal and exhibit one checked tree per goal. The learner uses algebraic probes under a supplied promise. No transformer was trained.')
sub('Four searches under a common three-million-call cap')
table(['Key','Peak width','Rule expansions','Calls charged','Exact counts'],[
('Full history','32,768','32,906','32,906','Stopped'),
('Formal state','512','2,085,102','2,086,638','Yes'),
('Learned context','8','700','1,938','Yes'),
('Current output','4','188','1,438','No')],[120,78,113,105,90])
par('A call evaluates a rule or reads an output. The totals include 210 probes for the learned method and 1,024 calls for four fresh tree replays in each completed search. The output control includes 33 diagnostic calls. The next complete history layer alone needs 2,147,483,648 expansions. Stopping there says nothing about a search that only needs one proof.')
sub('Fraction of trees reaching each goal')
def shares(name):
    return ['%.6f'%(a/P[name]['denominator']) for a in P[name]['numerators']]
table(['Method','0','1','2','3'],[['Formal and learned',*shares('formal')],['Current output',*shares('output')]],[146,90,90,90,90])
par('Both exact methods return identical integer counts with common denominator 2 raised to 255 for these fractions. Replaying the current-output representatives succeeds for all four goals too. Its implied distribution is incorrect.')
par('<b>A concrete bad merge.</b> At height two, formal states 654 and 192 both read 2. Place either on the left, use an all-rule-zero sibling of matching height on the right, and apply rules 0,0,0,0,0,1 in sequence, growing each sibling to the required height. The resulting root outputs are 2 and 0. The key consisting only of the displayed output discards information the final proof can use.',11.55,15,shade=True)
sub('Optimal shared proofs')
par('The subset recursion evaluated 206,964 transitions. Minimum graph sizes for goals 0 through 3 are 9, 10, 9 and 10 nodes. In the two larger proofs one extra node appears at height seven. The program reconstructs and replays each graph. These optimization calls and the post-run separating-context search are separate from the search table.')
end()
start('16    /    Scope of the benchmark','What the learner had to discover')
par('Before a fixed invertible change of coordinates, the state has three active bits, a homogeneous bit and six bits recording past rule choices. The leaf has only the homogeneous bit set. Each rule maps the two four-bit prefixes by three binary bilinear forms and multiplies the two homogeneous bits. The remaining entries record the rule and interleaved earlier bits, multiplied by homogeneous bits as needed for bilinearity.')
par('For exact replication, the coefficient masks are (7665, 27904, 65043) and (4320, 63496, 11873). Bit 4i + j multiplies bit i of the left input by bit j of the right. The output reads the two lowest active bits. The code specifies the coordinate change and six history entries. This illustrative instance was selected to expose errors in the output-only control and differing optimal proof sizes. It is not a held-out benchmark.')
sub('Account for the learning work')
par('The learner receives a scrambled leaf and basis access to the maps. It does 9,908 local bilinear contractions during fitting, plus basis elimination and key formation. Reachable span dimensions start at 1, 2, 7 and reach 10. Backward row dimensions are 4 until the terminal layer, where they are 2. One of the four coordinates is constant on reachable states. The first four original bits suffice for every height by the explicit rule definition.')
par('For any fixed hidden prefix of this form the learned width on reachable states is at most eight at every height, even if extra history bits are added and the entire state is scrambled again. With d growing, the learner uses polynomially many field operations per layer. Retaining all internal rule bits through height h gives at least 2 raised to (2 raised to h minus one) formal states when enough history cells are provided. This is a separation for these representations and this exhaustive task.')
sub('Bit costs behind the call comparison')
par('The proof counts need up to 256 bits. As a reproducible arithmetic model, let w = 2<super>h–1</super> for a child count at a height-h expansion. Charge w² partial-product gates, w length-2w additions and one more such addition, at five Boolean gates per full adder. The charge per expansion is 11w² + 10w. The formal search uses 126,667,289,994 such gates and the learned search 31,056,986. These are dense arithmetic estimates, excluding address, storage and control overhead.')
par('For scale, a dense d-bit bilinear contraction uses at most d² + 2d³ binary gates with explicit tensor coefficients. At d = 10 the 9,908 fitting contractions cost at most 20,806,800 more gates before elimination and keying. The call ratio is not a wall-clock speedup. The separate graph optimization has exponential dependence on width.',11.35,14.65,shade=True)
end()


start('17    /    Addendum on phase transitions','When the cheapest box stops being usable')
par('We also address the tied boxes and zero base weights left open in [2, p. 18]. In its separate broadcast problem an encoder sees a block of legal pairs (X,Y). Each receiver gets a common message and its own private packet, at rates r and s. It must recover its coordinate word exactly. Let R be the limiting minimum common rate and E = R – log |G| + r + s the excess over counting on the relation G.')
par('Suppose each row and column has d ≥ 2 legal entries and no all-legal rectangle (box) has more than d entries. Put L = log d. A full row or column is called a star. A box of size d is tight. For each tight box and each new row, let f be the fraction of its columns legal in that row. Include the analogous column tests. Set c to the least log(1/f) for positive f, and c<sub>row</sub> to the least using only new rows on row stars. Both exist and are positive by regularity and maximal size.')
sub('Theorem 11. Two different leading constants')
par('Suppose a tight box realizing c belongs to a partition of G into tight boxes with the same dimensions. For any fixed 0 &lt; u &lt; L the first formula holds. The second holds without any partition assumption.',11.6,15.2,shade=True)
eq(r'E(u+t,L-u)\sim c\,\frac{t}{\log(1/t)},\qquad E(t,L)\sim c_{\rm row}\,\frac{t}{\log(1/t)}\quad(t\downarrow0).',15)
sub('An exact factor of two')
par('On two copies of the residues modulo 23, declare (x,y) legal when x – y belongs to {0,4,5,6,7,9,10,18,20}. Among pairs of distinct rows the maximum common neighborhood has size four. Among triples it has size three. Both statements hold for columns too. A box with shorter side two thus has size at most eight. One with both sides at least three has size at most nine.')
par('The 23 simultaneous translates of {0,20,18} × {0,14,13} partition the 207 entries. Row 9 meets two of those three columns. A new row cannot meet all three. Thus the best fraction at a square is 2/3, while the best fraction at a star is 4/9. The interior coefficient is log(3/2). The endpoint coefficient is twice that.')
par('This table lacks transitivity on pairs. Among the other rows through column 0, two meet row 0 in just two columns. Among the other rows through column 14, none do. These counts distinguish (0,0) and (0,14). The script broadcast.py checks all the stated finite properties.',11.2,14.7,shade=True)
end()

start('18    /    Converse for broadcast','Which local gains survive averaging?')
par('Let U be uniform on G. Use [2, p. 9] with a description T chosen from the input, h<sub>X</sub> = H(X | T), h<sub>Y</sub> = H(Y | T), and J = I(X;Y | T). The exact formula, in bits, is')
eq(r'E(r,s)=\max_P\left\{\min_T[J+(r-h_X)_++(s-h_Y)_+]-D(P\Vert U)\right\}.')
par('For the lower bounds take P = U and write g for the inner minimum. For one posterior q put e = I<sub>q</sub>(X;Y). A small-cost posterior can have positive H(X) + H(Y) – L only near uniform laws on tight boxes. Indeed an independent limit is supported on a box and the sum must reach L. We claim the uniform asymptotic estimate')
eq(r'[H(X)+H(Y)-L]_+\leq (1/c+o(1))e\log(1/e)+O(e).')
sub('A local bound including two varying sides')
par('Work along a sequence converging to the uniform law on a tight box. Let Q be the product of the marginals. Each outside row or column has a fixed positive fraction of forbidden partners on the opposite side. As e ≥ –log Q(G), the total outside marginal mass is O(e). Write a for any one outside symbol’s mass. If f = 0 then its conditional law on the opposite axis is supported on outsiders, giving e ≥ a log(1/O(e)) by the conditional divergence formula. Its entropy contribution is O(e).')
par('For each symbol with f positive multiply Q on that row or column by 1/f. Multiply both factors at intersections and discard forbidden entries. The resulting measure has mass at most 1 + o(e). Indeed each single-outsider slice retains a fraction f + o(1) before rescaling and double-outsider mass is O(e²). Nonnegative divergence to the normalized measure gives')
eq(r'\sum_{f>0} a\log(1/f)\leq e+o(e).')
par('Splitting each marginal into its original side and outside symbols, the possible gain is at most the sum of a log(1/a) plus O(e). Since a = O(e), each such summand is at most a log(1/e) + O(e). This proves the claim by compactness. It also explains why a tied box can change the coefficient.')
sub('Average and invert')
par('For any fixed positive tolerance the bound holds with that extra coefficient and a constant times e on the whole simplex. Use concavity of e log(1/e), with value zero at zero, then add the two shortfalls. Thus t ≤ (1/c + o(1))g log(1/g) + O(g) as g tends to zero. The inverse gives the first lower bound. At the base, mixing the two star descriptions in proportions u/L and 1 – u/L gives zero excess by the calculation on page 19.')
end()

start('19    /    Matching the interior constant','Allocate a small share to the tied boxes')
par('At base rates reveal the column with probability u/L and the row otherwise, recording the choice. Each posterior has zero correlation. For example L – H(X | Y) = D(P || U) – D(P<sub>Y</sub> || U<sub>Y</sub>). The weighted deficits are at most D = D(P || U), strictly less if either marginal is nonuniform. If both are uniform but D is positive, both rates have strict slack in the conditional entropies. Occasionally erasing the description keeps those entropies below the rates and strictly reduces I(X,Y;T). With both caps slack the objective including –D equals I(X,Y;T) – log |G| + r + s.')
par('Hence only U maximizes at the base. By continuity of the finite-channel formula of [2], maximizing laws P tend to U as t decreases to zero. Name the side receiving the cheapest new symbol X and its rate r, interchanging coordinates and rates if necessary. Either rate can contain the added t.')
sub('Make room for the prior correction')
par('Put l = log(1/t), b = 3D + t/l. Use the partition in Theorem 11 with a fixed small probability w in (0,1/8), otherwise reveal a row or column. Choose w small enough that the other weights stay positive. Under uniform input the mean log side sizes can then be made s+b on the axis Y and L – s – b on X. This uses r+s = L+t and interiority. The intended gain at X is z = t + 2b. Let B be the chosen box and f its eligible fraction. Fix η &gt; 0 and put')
eq(r'\tau=\frac{(1+\eta)z}{wU(B) f\log(1/z)}.')
par('In the partition branch at B, replace X by the extra row with probability τ if Y is eligible. Let M be the resulting stochastic map including branch selection. Start with P′ = PM<super>–1</super>, a probability vector since M is near identity and P tends to U. The modified input has law P. Condition on this input to sample the recorded original branch and box. Taylor expansion near U gives D′ ≤ 2D + O(τ²) ≤ b for small t, where D′ = D(P′ || U). Here τ² is little-oh of D when D ≥ t and little-oh of t/l otherwise.')
sub('Cost of the correction')
par('In each unmodified branch, the mean joint entropy deficit inside the boxes is at most D′ by the chain rule. It covers each side deficit and the correlation. Only the partition can incur correlation. The replacement leaves Y unchanged and increases h<sub>X</sub> by at least wP′(B)[h<sub>2</sub>(f′τ) – O(τ)] with f′ tending to f, since the old conditional distribution on X changes by O(τ) in the interior of its simplex. This exceeds z. The cost estimate continues on page 20.',11.3,14.6)
end()

start('20    /    The endpoint','Why the endpoint can cost twice as much')
par('Inside B let F be the replacement flag. The increase of correlation is at most I(F;Y | X) ≤ I(F;Y). The modified X is a function of X and F, and F depends only on Y and fresh randomness. This gives the conditional cost h<sub>2</sub>(f′τ) – f′h<sub>2</sub>(τ) = f′τ log(1/f′) + O(τ²). Page 19 therefore gives')
eq(r'0\leq E\leq wD^\prime-D+(1+\eta)(c+o(1))z/\log(1/z).')
par('If D ≥ t this is eventually negative. Hence D &lt; t, the logarithm is asymptotic to l, and the negative multiple of D absorbs the O(D/l) contribution. Let η decrease to zero. This completes the interior proof.')
sub('At rates (t,L) a star is forced')
par('In the uniform-law lower bound on page 18, the mean of e is at most g. So is the mean of j = L – H(Y | X) computed inside each posterior, since its mean is L – h<sub>Y</sub> + J. Each j is nonnegative. If e and j both vanish the posterior is independent with a full uniform row at each used X. Two such rows cannot share their entire support. Thus it is a row star.')
par('Near such a star the Y marginal tends to the uniform row. A different row sees at most a fraction exp(–c<sub>row</sub> ln 2) plus o(1) of that marginal. Conditional divergence gives e ≥ (c<sub>row</sub> – o(1)) times the total mass of other rows. Consequently H(X) ≤ (1/c<sub>row</sub> + o(1))e log(1/e) + O(e). Away from these neighborhoods, a constant times e+j bounds H(X) by compactness. Average, add the X shortfall and invert as on page 18.')
sub('Match the endpoint for every law')
par('Maximizers still tend to U. Revealing X bounds the excess by t minus the divergence of its marginal from uniform. If a limiting law has uniform X but H(Y | X) &lt; L, erase that description with a small fixed probability. For all nearby laws and small t this gives h<sub>X</sub> ≥ t and h<sub>Y</sub> ≤ L. Now J + L – h<sub>Y</sub> = L – H(Y | X,T). The last quantity is at most D because T depends only on X. This gives zero excess or less for that law and nearby laws, contradicting the positive lower bound.')
par('Use only row stars and repeat the replacement of page 19 with w = 1, z = t and a cheapest row change. The X entropy reaches t. The Y deficit is at most D′ because Y is unchanged within each recorded star. This time D′ – D = O(τ D<super>1/2</super> + τ²) = o(τ) by smoothness at U. The flag estimate gives the second upper bound after η tends to zero.',11.25,14.5)
end()

start('21    /    Approaching the endpoint','A change of regime inside the leading term')
par('The discrepancy on page 17 suggests a joint limit. Start a small distance u from the endpoint and then add t to the first rate. If a good box has small available weight, its gain is governed by the logarithm of that weight divided by its cost. This changes the leading constant.')
sub('Theorem 12. A crossover law')
par('Keep the hypotheses of the first part of Theorem 11. Let u = u(t) be positive, tend to zero and satisfy log(1/u) / log(1/t) tending to a in [0,∞], including an infinite limit. Then',11.55,15.1,shade=True)
eq(r'E(u+t,L-u)\sim\min\left\{c_{\rm row},\frac{c}{(1-a)_+}\right\}\frac{t}{\log(1/t)},')
par('where division by zero means positive infinity. In the example, u = t<super>a</super> gives a change of formula at a = 1/2. The cheaper square loses its advantage once the initial rate shrinks as fast as the square root of the added rate on this logarithmic scale.')
table(['Starting rate u','Leading coefficient divided by log(3/2)'],[
('1 / log(1/t)','1'),('t to power 1/4','4/3'),('t to power 1/2','2'),('t or smaller','2')],[207,299],21)
sub('Lower bound by pricing the available weight')
par('Return to the uniform-law minimum g of page 18. It is at most t by using the base mixture. The mean of j from page 20 is at most u + g. Around tight boxes other than row stars, j is bounded away from zero because their X sides have at least two symbols. Thus these neighborhoods have total weight W = O(u + g). Near row stars use the gain estimate of page 18 with c<sub>row</sub>, since a new column has no partner. Outside the tight neighborhoods, positive gain is at most a constant times e by compactness.')
par('Let p and q be the contributions to mean e near the row stars and near the other tight boxes respectively. By concavity, for any fixed small ε &gt; 0 and sufficiently small neighborhoods,')
eq(r't\leq(1/c_{\rm row}+\epsilon)p\log(1/p)+(1/c+\epsilon)q\log(W/q)+O_\epsilon(g).',13.4)
par('Zero masses give zero terms. Since p+q ≤ g, each replacement of log(1/p) or log(1/q) by log(1/g) costs O(g). The inequality first gives g at least a constant times t/log(1/t). Hence log(1/g) is asymptotic to log(1/t), and log(W/g) is at most [(1 – a)<super>+</super> + o(1)] log(1/t) when W is positive. Take the larger coefficient and send ε to zero.')
end()
start('22    /    Uniformity of the construction','Pay only for the fraction that can move')
sub('The worst prior stays close enough')
par('At a maximizing law, write D<sub>X</sub> and D<sub>Y</sub> for the marginal divergences, d<sub>Y</sub> = L – H(Y | X) = D – D<sub>X</sub>. Revealing X gives D<sub>X</sub> ≤ u + t. Erasing this description with probability (u+t)/H(X) gives the required first entropy. If the other cap is met, the argument on page 20 gives excess at most –u. Thus d<sub>Y</sub> ≤ u + O(u + t) and P tends to U. We need the stronger estimate D = O(t).')
par('Only the case u/t tending to infinity needs work, by passing to subsequences. At the base rates (u,L–u), reveal Y with probability λ = u/H(X | Y) and X otherwise. Then h<sub>X</sub> = u, the spare Y capacity is at least (1–λ)d<sub>Y</sub>, and the excess for this channel is')
eq(r'\lambda(L-H(X\mid Y))+(1-\lambda)d_Y-D=-\lambda D_Y-(1-\lambda)D_X.')
par('Erase with probability β = κ min(u,d<sub>Y</sub>), reducing the Y reveal probability by βH(X)/H(X | Y), with X revealed the remaining time. A fixed sufficiently small κ keeps the weights nonnegative and the Y cap feasible, since the Y entropy changes by O(β). The X entropy stays u. With both caps met the change of objective equals the change in mutual information. Its decrease divided by β, for β positive is')
eq(r'H(X)+\frac{H(X)}{H(X\mid Y)}[H(Y)-H(X)],')
par('bounded below near U by a positive constant since the two alphabets have equal size. Increasing the first rate costs at most t. Positivity of the optimum therefore forces D<sub>X</sub> + min(u,d<sub>Y</sub>) = O(t), as required.')
sub('Two matching constructions')
par('For the star bound use the original base weights u/L and 1 – u/L. Apply the page 20 replacement to a row star in the second branch. Include its branch weight in the denominator of τ. The gain exceeds t + o(t), as the original X deficit is at most (u/L)D′ = o(t). The Y deficit is at most D′, and D′ – D is little-oh of t/log(1/t). This gives the coefficient c<sub>row</sub>.')
par('For a &lt; 1 use page 19 with w = κ′u for small fixed κ′. Both target log side sizes remain feasible since b = O(t) = o(u). In τ replace log(1/z) by log(w/z), asymptotic to (1–a)log(1/t). The law correction is O(wτ), so D′ ≤ 2D + O((wτ)²). The gain still exceeds z. The cost is at most wD′ – D plus (1+η)(c+o(1))z/log(w/z). The negative term absorbs the O(D)/log(w/z) part as before. Taking the better bound proves Theorem 12.',11.3,14.5)
end()

start('23    /    Outlook and sources','What to pursue next')
sub('Three questions for one research program')
par('<b>Representation.</b> What distinctions does a future continuation need? In the single swap the pivot set accounts for every available orientation bit. In the proof grammar the backward rows identify what a later rule can detect.')
par('<b>Compatibility.</b> Can the choices operate together? In proof search the parent keys form a set of simultaneous obligations. For the switching problem a partially prescribed matrix can certify that an entire family of schedules is powerless.')
par('<b>Learning.</b> What does it cost to discover the right choice? A masked local optimum can suggest a storage code. The actual guarantee comes from verifying every price. In the proof grammar a finite number of probes determines exact keys only because the rule class is known.')
sub('Tests that could change the conclusions')
par('<b>Storage.</b> Obtain a converse for labels chosen with both switches visible. Determine how much a longer block can gain when the strategy on page 5 replaces the orbit rules. Theorem 1 does not extend by inspection.')
par('<b>Scheduling.</b> Characterize exact equality at a single target for general noncommuting updates. Measure how many pieces the verification on page 12 needs at a given error. The support restriction is essential in the hardness theorem.')
par('<b>Proof search.</b> Learn a key when some joins share typed witnesses. Use failed replacements as new observable tests. Compare the storage, fit, search and checking costs on proof-assistant tasks with held-out families. The present experiment supplies none of that external validation.')
sub('Sources   /   click each title')
root='https://github.com/jacobalansussman/mathslop/blob/'
prev=root+'1a79e609bd06d51f9cee3cd39b38e8ecc5c76b79/papers/geometry-of-representations/'
learn=root+'3513765b5487fe0df1447abea2e2ce18efb1ca82/papers/geometry-of-learning/'
ref(1,'MathSlop. The Cost of Carrying a Choice. Representation Note 8, pp. 5–14.',prev+'Transport.pdf')
ref(2,'MathSlop. Learning to Choose a Representation. Representation Note 11, pp. 2–8, 15–18.',prev+'Routing.pdf')
ref(3,'MathSlop. When does a cheap representation learn quickly? Learning Note 1, pp. 10–11.',learn+'Learning-geometry.pdf')
ref(4,'MathSlop. When can a learner find a proof? Learning Note 2, pp. 11–12 and 19.',learn+'Proof-access.pdf')
ref(5,'MathSlop. A mathematical research swarm. Strategy Note 1, pp. 2–4 and 7–8.',root+'5d15d7c9b24cb039b617dea89799984d3a277706/papers/mathematical-research-swarm/MathSlop-Swarm.pdf')
ref(6,'R. M. Karp (1972). Reducibility Among Combinatorial Problems. CLIQUE.','https://www.cs.umd.edu/~gasarch/BLOGPAPERS/Karp.pdf')
ref(7,'S. Kiefer, I. Marusic and J. Worrell. Minimisation of Multiplicity Tree Automata.','https://arxiv.org/abs/1410.5352')
ref(8,'G. Lample et al. (2022). HyperTree Proof Search for Neural Theorem Proving. Related empirical work.','https://arxiv.org/abs/2205.11491')
par('The accompanying archive contains the integer certificate, exact matrix checks, proof experiment, numerical records and source. See the README for the verification procedure.',10.9,14)
end()
if page!=23:raise ValueError(page)
c.save()

