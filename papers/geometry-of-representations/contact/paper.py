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
out=Path('Contact.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('How a Compatibility Cost Vanishes')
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
    text(x,28,'How a Compatibility Cost Vanishes',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    11'%page,9,'Helvetica-Bold',teal,True)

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



from math import log2
start('Note 09    /    Geometry of optimal representations','How a Compatibility Cost Vanishes')
par('Does a sharp boundary force a sharp change in cost? In one three-color system, the extra storage meets zero with a horizontal tangent along every open edge of a triangle. At its lower corner the cost has a nonzero directional slope.',12.8,16.6)
def triangle():
    global y
    h=log2(3)
    i=h-1
    base=x+26
    bottom=y-194
    step=167/h
    def pos(a,b):
        return base+a*step,bottom+b*step
    c.setStrokeColor(edge)
    c.rect(base,bottom,167,167,stroke=1,fill=0)
    c.setFillColor(HexColor('#FBE3D5'))
    c.setStrokeColor(rust)
    c.setLineWidth(1.5)
    poly=c.beginPath()
    poly.moveTo(*pos(0,0))
    for a,b in [(h,i),(i,h),(0,0)]:poly.lineTo(*pos(a,b))
    c.drawPath(poly,stroke=1,fill=1)
    c.setLineWidth(.85)
    c.setStrokeColor(teal)
    c.setDash(3,2)
    c.line(*pos(0,0),*pos(1.32,1.32))
    c.setDash()
    for a,b in [(0,0),(h,i),(i,h)]:
        c.setFillColor(navy)
        c.circle(*pos(a,b),3.1,stroke=0,fill=1)
    for a,b,t,dx,dy in [(0,0,'0',-10,-11),(h,i,'(L, J)',6,-2),(i,h,'(J, L)',-10,7),(h,0,'x',2,-12),(0,h,'y',-13,2)]:
        X,Y=pos(a,b)
        text(X+dx,Y+dy,t,9.8,'Helvetica-Bold',navy)
    text(*pos(.40,.92),'Extra cost',10,'Helvetica-Bold',rust)
    for a,b in [(.12,1.14),(1.02,.15)]:
        text(*pos(a,b),'Zero',10,'Helvetica-Bold',teal)
    left=x+244
    for yy,subtitle,lines in [(y-33,'Inside the triangle',['Local interval budgets can only be met','by paying extra storage. The three edges','themselves have zero cost above baseline.']),
        (y-104,'Along the dashed line',['Move up from the origin. The penalty','starts at one third of the distance moved','in each coordinate. At the far edge, the','slope tends to zero.'])]:
        text(left,yy,subtitle,11.5,'Helvetica-Bold',teal)
        for j,line in enumerate(lines):text(left,yy-18-14*j,line,11.4,'Times-Roman',ink)
    y=bottom-28
triangle()
par('The coordinates x and y measure the two packet shortfalls from L = log<sub>2</sub> 3 bits. Write J = L – 1. The boundary locations come from Note 6 [1]. Here we study how the extra cost vanishes as the budgets cross them.',11,14)
sub('One boundary, two questions')
par('<b>Where is the boundary?</b> Conditional independence forces the possible first and last colors in each state to form a rectangle of allowed pairs. Finite incidence constraints determine which rectangles fit. The two other sides of this triangle come from an information contraction inequality.')
par('<b>How expensive is a small violation?</b> Giving a previously unused row probability s can gain about s log(1/s) bits of entropy while costing only order s in dependence. That difference makes a flat approach to zero possible even when the set of legal pairs never changes.',11.55,15,shade=True)
par('Pages 2–8 prove the three-color claims. Pages 3–4 also give an incidence test for arbitrary finite relations. Pages 9–10 extend the rectangle calculation to every number of colors. Page 11 describes the checks. AI-assisted research draft for independent review. No claim of priority.',11.1,14)
end()

start('02    /    The model','The penalty and its boundary')
par('An encoder sees n triples of observations (U,M,V). The endpoints are different colors among q choices. The middle symbol is any of q choices. A receiver starts with the U word and an auxiliary label. Each of two updates uses only the current word, saved label and a packet to output the next word and update the label. No errors are allowed. Packets have floor(2<super>nu</super>) and floor(2<super>nv</super>) possible values. Let R be the limiting minimum peak log label count per triple as n grows.')
eq(r'L=\log_2 q,\quad D=\log_2(q-1),\quad J=L-D,\quad \eta=J/L,\quad x=L-u,\quad y=L-v.',14)
par('Use packet rates u,v in [0,L] and all logarithms in base two. Define the interval lower bound and extra cost')
eq(r'R_0=\max(0,x,y,x+y-J),\qquad E=R-R_0.',16.5)
sub('The rate formula used here')
par('We use Theorem 5 of [1, pp. 14–16] throughout. Give (U,V) the uniform law on ordered unequal pairs. Choose any finite random description T conditional on the pair. Put')
eq(r'a=I(V;T\mid U),\quad b=I(U;T\mid V),\quad c=I(U;V\mid T),\quad m=I(U,V;T)=J+a+b-c.',13.3)
eq(r'R=\min_T\max\{0,x+a,y+b,x+y-J+c\}.',16.4)
par('The same optimum holds on adding m to the maximum as an extra entry [1]. Any proposed conditional law of a pair can be used by averaging all simultaneous color permutations, with the permutation recorded in T. This recovers the required uniform prior. Time sharing also records its choice. All conditional entropies then average.')
sub('Theorem 1. Contact with the boundary for three colors')
par('The positive region in the square is exactly y &gt; ηx, x &gt; ηy and x + y &lt; L + J [1]. Write B(e) = e log(1/e), B(0) = 0. The following limits approach from inside the triangle.',11.4,14.6)
table(['Approach','Parameter tending to zero','Conclusion'],[
 ['Far side, x and y at least J','d = L + J – x – y','d = B(E) + O(E)'],
 ['Hold 0 < x < L fixed','d = y – eta x','L d = B(E) + O(E)'],
 ['Hold 0 < y < L fixed','d = x – eta y','L d = B(E) + O(E)'],
 ['Along the diagonal at zero','x = y = t','E = t/3 + O(t²)']],[173,176,157],22)
par('The first row is uniform. The next two are uniform on compact subintervals of the fixed coordinate. Thus every open side has derivative zero across it, since the cost is zero outside. The claim concerns first derivatives. Smoothness of all orders would be stronger.',11.1,14.25,shade=True)
end()

start('03    /    A general incidence test','When can a rare row help?')
par('Fix a nonempty finite relation G of allowed row and column pairs. A rectangle A × B consists of two nonempty sets with all cross pairs allowed. With α,β positive, define a local optimization problem over all probability laws supported on G.')
eq(r'F(e)=\max_{I(U;V)\leq e} [\alpha H(U)+\beta H(V)],\quad F(0)=\max_{A\times B\subseteq G}[\alpha\log|A|+\beta\log|B|].',14.1)
par('Independence proves the second formula. Equality at zero requires the uniform product on a maximizing rectangle. At each such rectangle, inspect every row outside A. If it touches d columns in B, with d positive, record the first number below. Do the same for every outside column meeting r rows in A, recording the second number.')
eq(r'\frac{\alpha}{\log(|B|/d)},\qquad \frac{\beta}{\log(|A|/r)}.',18)
par('Full coverage would enlarge a maximizing rectangle and is impossible. Let K be the largest recorded number, or zero if no number was recorded. All estimates below hold for fixed G and fixed weights.')
sub('Theorem 2. Three possibilities')
table(['Structure','Gain F(e) – F(0) as e decreases to zero'],[
 ['Some maximizing rectangle has a partial neighbor','K B(e) + O(e)'],
 ['Every maximizer is isolated, other edges exist','(alpha + beta)e + o(e)'],
 ['The entire relation is a rectangle','0']],[287,219],24)
par('Here B(e) is the function on page 2. In the first case the least dependence needed to gain a small amount d is asymptotic to d divided by K log(1/d). In the second it is asymptotic to d divided by α + β. Below the independent optimum that least dependence is zero.')
sub('Construction for a partial neighbor')
par('Take a maximizing rectangle and a row realizing K. Give the row mass s and choose a column uniformly among its d neighbors in B. Otherwise use the uniform product on the rectangle. The row entropy gains h(s) – s log|A|, with h the binary entropy. Column entropy loses O(s²) by Taylor expansion about the uniform law on B.')
par('The mean divergence of the conditional column laws from uniform on B is s log(|B|/d). This equals mutual information plus the divergence of the column marginal from uniform. Hence s = e/log(|B|/d) fits the budget and gives K B(e) + O(e). Exchange rows and columns for the other case.',11.25,14.4,shade=True)
end()

start('04    /    Proof of Theorem 2','Why several rare choices cannot do better')
par('Put i = I(U;V) and consider laws with weighted entropy at least F(0). As i tends to zero they approach the finite set of optimal uniform products by compactness. Fix one such nearby rectangle A × B. Write p and r for the marginals, s = p(A<super>c</super>) and t = r(B<super>c</super>). Constants can be chosen uniformly over the finitely many rectangles.')
par('Each outside row misses a column of B, and each outside column misses a row of A. These two groups of forbidden pairs are disjoint. Their mass under p times r is at least a constant times s + t. Divergence from that product is at least the negative log of the allowed mass. Hence s + t = O(i).')
sub('Upper estimate when K is positive')
par('Decompose each entropy according to inside and outside membership. The increase is at most αh(s) + βh(t) + O(i), before subtracting the weighted entropy deficits inside A and B. Those deficits must therefore be O(B(i)). The two normalized inside marginals differ from uniform by O(√B(i)) in total variation, by the quadratic entropy deficit near uniform.')
par('On allowed pairs set the weight w below and set it to zero elsewhere. The divergence bound follows by normalizing the weighted product law.')
eq(r'w=2^{(\alpha {\bf 1}_{U\notin A}+\beta {\bf 1}_{V\notin B})/K},\qquad i\geq(\alpha s+\beta t)/K-\log\,{\rm E}_{p\otimes r} w.',14.7)
par('Under the product law the inner rectangle contributes (1 – s)(1 – t). In each outside row meeting d columns of B the conditional weighted average over B is at most 1 + O(√B(i)), since 2<super>α/K</super> d/|B| is at most one. The column argument is identical. Doubly outside pairs contribute O(st). Thus the log term is at most O(i√B(i) + i²).')
par('For s = O(i), h(s) = s log(1/i) + O(i), and likewise for t. Substitution gives the claimed upper bound K B(i) + O(i). This bound, with a larger linear constant, holds for every law on G. Averaging over any auxiliary T preserves it with i replaced by the mean i, by concavity of B. For the single-law maximum, use that B increases near zero.')
sub('Isolated maximizers')
par('If K = 0, leaving A and leaving B are the same event on G. Its entropy h(s) is at most i. The weighted gain is at most (α + β)h(s) + O(s). If other edges exist, mix the uniform rectangle with one such edge, choosing h(s) = e on the small branch. The dependence is e and the gain is (α + β)e + O(s), with s = o(e). A full rectangle already permits both marginal maxima.',11.15,14.35,shade=True)
sub('Two examples')
par('If the bipartite graph is connected and incomplete, every maximizing rectangle has a partial neighbor. An isolated maximizer would be a whole connected component. In a matching of two or more edges, every maximizing rectangle is isolated. Page 11 gives two random models in which these opposite cases prevail.',11.05,14.2)
end()


start('05    /    The far side of the triangle','Exact feasibility and a flat approach')
par('When x,y are both at least J, the full interval gives R<sub>0</sub>. Equivalently 0 ≤ u,v ≤ D. Subtract this baseline from page 2. Put P = H(U | T) and Q = H(V | T). Since a = D – H(V | U,T) and b = D – H(U | V,T),')
eq(r'E=\min_T\{c+\max(0,u-P,v-Q)\}.',18)
par('For zero cost, every conditional pair law is independent, so its supports are disjoint. For three colors they have sizes at most (1,2) or (2,1), giving P + Q at most one. Conversely any nonnegative u,v with u + v at most one fit by mixing the two uniform rectangle shapes and relabeling. This is the far side on page 1.')
sub('Lower bound on the cost')
par('Take q = 3, α = β = 1. Each optimal rectangle has one side of size one and the other of size two. An outside row or column with a positive partial neighborhood meets one of two possibilities. Thus K = 1 on page 3. For an optimal description T the averaged bound on page 4 gives')
eq(r'd=u+v-1\leq P+Q-1+2(E-c)\leq B(c)+O(c)+2(E-c)\leq B(E)+O(E).',14.4)
par('The last comparison holds for small E since c ≤ E. Small E will follow from the next construction. Notice that u + v – 1 equals L + J – x – y for three colors.')
sub('Matching construction')
par('Choose V uniformly from colors 2 and 3. Given V, choose U = 1 with probability 1 – s. Otherwise choose the only remaining color. This produces only allowed pairs. The conditional law, before simultaneous relabeling, has')
eq(r'H(U)=h(s)+s,\qquad H(V)=1,\qquad I(U;V)=s.',16)
par('Take s on the small branch of h(s) + s = d. Mix the displayed law and its transpose. Their two entropy points are (d,1) and (1,d), so every pair of budgets u,v in the square with sum 1 + d is attained. Time sharing and relabeling preserve c = s. The first formula gives E at most s. Since d = B(s) + O(s), this gives d at least B(E) for small s.')
par('Consequently d = B(E) + O(E) uniformly along this side. In particular E is asymptotic to d/log(1/d). The cost is positive on the conflict side and E/d tends to zero. Yet E/d² diverges, ruling out a finite quadratic Taylor expansion.',11.3,14.4,shade=True)
sub('A single path through the triangle')
par('Give each packet (1 + d)/2 bits. Near d = 0 the interval bound fits exactly on the side d ≤ 0. Just above zero, the construction needs at most the small solution of h(s) + s = d extra bits. The ratio to d vanishes. The packets grew, so the interval benchmark dropped. The true storage decreases a little more slowly.',11.1,14.4)
end()

start('06    /    The two sides through the origin','What happens near equality in contraction?')
par('Use three colors. For a single posterior law on unequal pairs let p,r be the row and column marginals. W sends a row uniformly to either other color. Write A for the mean divergence in bits from these row channels, so A = 1 – H(V | U). For a probability vector p let d(p) = L – H(p).')
sub('Lemma 3. A bound when the row channel changes')
eq(r'd(r)-\eta d(p)\leq B(A)/L+O(A).',17)
par('It suffices to work near A = 0, where r = pW. The contraction d(pW) ≤ η d(p) is the three-color case of [2, Prop. 32]. Here we give its equality cases and the perturbation argument.')
par('<b>Equality.</b> With natural logs let f(z) = –(1 – z) ln(1 – z) + 2η z ln z. The inequality says that the sum of f over p is nonnegative. Its minima on the boundary can occur only at vertices, since adding an infinitesimal mass to a zero from a coordinate strictly between zero and one decreases the sum. In the interior f′ first increases then decreases, by f″ = 2η/z – 1/(1 – z). At a nonuniform minimum there can be at most one entry on the decreasing branch by the second derivative test. Thus the only further candidates are (1 – 2z,z,z), 0 &lt; z &lt; 1/3.')
eq(r'\sum_i f(p_i)=2\ln 2\,[H(pW)-1-\eta H(p)],\qquad 1/4<\eta<1/2.',15)
par('Along this curve, half the derivative of the sum is ln((1 – z)/(2z)) + 2η ln(z/(1 – 2z)). Its derivative has the sign of 2η(1 – z) – (1 – 2z), changing from negative to positive. The half derivative starts at positive infinity and ends at zero. The sum first rises and then falls, with both endpoint values zero. Thus only the vertices and the uniform law give equality.')
sub('A strict margin near the uniform law')
par(' The distance between r and pW is O(√A) by divergence contraction to the column marginal and the quadratic bound near uniform. The map p to pW multiplies centered vectors by –1/2. The Taylor quadratic of d is a positive multiple of squared distance. Since η &gt; 1/4, the inequality (a + b)² ≤ (1 + γ)a² + (1 + 1/γ)b² for sufficiently small fixed γ gives d(r) ≤ η d(p) + O(A).')
sub('The opposite endpoint')
par(' Suppose p<sub>1</sub> = 1 – s. Write r<sub>1</sub> = sz, since row 1 forbids column 1. For s = 0 the desired bound follows directly. Otherwise, the two rare rows pay at least s[1 – h(z)] by grouping column 1 and averaging. Also H(p) ≤ h(s) + s and H(r) ≥ h(sz) + 1 – s – A, by separating column 1 and keeping the row-1 entropy. The proof continues on page 7.',11.1,14.2,shade=True)
end()

start('07    /    Completing the side calculation','The optimal way to use a rare row')
par('The last two bounds on page 6 give the following estimate uniformly in z between zero and one.')
eq(r'd(r)-\eta d(p)\leq s(\eta-z)\log(1/s)+O(s+A).',16)
par('If z is at least (η + 1/2)/2, the negative leading term absorbs the O(s) term for small s. Otherwise A ≥ s[1 – h(z)] bounds s by a fixed multiple of A. The key scalar inequality follows by taking divergence to a Bernoulli law of parameter 1/4.')
eq(r'1-h(z)\geq J-Lz=L(\eta-z),\qquad\text{with equality at }z=1/4.',15.4)
par('Replace s log(1/s) by s log(1/A) + O(A), valid since s = O(A). The leading term is at most B(A)/L. Compactness gives strict slack away from the equality neighborhoods as A tends to zero. Enlarging the linear constant covers all remaining A. This proves Lemma 3.')
sub('The lower bound at the x side')
par('Fix 0 &lt; x &lt; L and put y = ηx + d. For small positive d, R<sub>0</sub> = x. Take an optimal T with m ≤ x + E using page 2. Then a ≤ E, I(U;T) = m – a ≤ x + E and I(V;T) = J + a – c ≥ y + a – E. Average Lemma 3 over T, using concavity of B and mean row cost a. It gives Ld ≤ B(E) + O(E) once E is small.')
sub('Attaining the leading coefficient')
par('Use p = (1 – s,s/2,s/2), use W in row 1, and in either rare row put probability 1/4 on column 1 and 3/4 on the remaining allowed column. Average simultaneous relabelings. For this active description')
eq(r'A=s(J-L/4),\qquad m_s=d(p)+A,\qquad d(r)-\eta d(p)=B(A)/L+O(A).',14.7)
par('Indeed H(p) = h(s) + s and H(r) = h(s/4) + 1 – s/4. Use this description with probability λ = x/m<sub>s</sub>, otherwise give no information. Then m = x, a = λA and I(V;T) = λd(r). Set y equal to this last value. In the formula on page 2, y + b = m and x + y – J + c = x + a. Thus E ≤ a.')
par('Now Ld = B(a) + O(a) since λ tends to x/L. Continuity realizes every small d with a tending to zero. For small a, B(a) – C a increases for any fixed C, so Ld ≥ B(E) – O(E). The estimates are uniform away from x = 0,L. Exchange U and V to obtain the other side.',11.2,14.3,shade=True)
sub('Why the fraction 1/4 matters')
par('In a rare row, the column that used to be forbidden now becomes available. Avoiding it completely gives one full bit of row divergence. Using it with probability 1/2 makes the row divergence zero but spoils the desired increase in column information. The equality case of the Bernoulli bound selects the intermediate probability 1/4.',11.3,14.4)
end()

start('08    /    A genuine corner','The slope at the origin is one third')
par('Move along x = y = t with t small and positive. The prior π is uniform on the six unequal pairs. We first prove an inequality for an arbitrary law P on these pairs with marginals p,r. Write u for the uniform law on three colors.')
eq(r'D(p\Vert u)+D(r\Vert u)\leq \frac{3}{2}D(P\Vert\pi).',17)
sub('A six-edge inequality with an integer check')
par('For nonnegative f the averaging operator W of page 6 satisfies the following norm bound under u. To verify it, substitute f = (a²,b²,c²), cube both sides and clear denominators.')
eq(r'\|Wf\|_3\leq\|f\|_{3/2},\qquad 2\sum a^6+16\sum_{\{a,b\}}a^3b^3-9\sum_{a\ne b}^{\rm ordered} a^4b^2\geq0.',14.1)
par('The sums use indices, including cases where values coincide. Sort the square roots as a = c + t + s, b = c + t, c ≥ 0 with s,t nonnegative. Expand the polynomial. For each power of c the coefficients below are in descending powers of s, the remaining degree in t. All higher rows vanish.')
table(['Power of c','Coefficients of the homogeneous remainder'],
      [[str(i),',  '.join(str(z) for z in row)] for i,row in R['polynomial']],[120,386],20)
par('Hölder and the norm bound give mean at most one under π for the weight (3p(U))<super>2/3</super>(3r(V))<super>2/3</super>. Normalize the weighted prior and use nonnegative divergence from it. This proves the displayed entropy inequality. Averaging over T gives 2m – a – b ≤ 3m/2. Thus a + b ≥ m/2. The excess for any T is max(a,b,t + a + b – m), at least max(m/4,t – m/2) ≥ t/3.')
sub('An attaining direction')
par('Set f = (1,0,–1). Give each unequal pair probability [1 + s(f(U) – f(V))]/6 and average its simultaneous relabelings, keeping them in T. The marginal densities relative to uniform are 1 ± 3sf/2. Taylor expansion gives m = s²/ln 2 + O(s<super>4</super>) and equal marginal informations t = 3s²/(4 ln 2) + O(s<super>4</super>). Odd powers cancel by symmetry.')
par('Varying s realizes every sufficiently small positive t by continuity. Both a and b equal m – t, and so does t + a + b – m. This gives E = t/3 + O(t²). On extending to negative x = y the packets can send each new symbol in full, so the opposite slope is zero.',11.2,14.3,shade=True)
end()


start('09    /    Arbitrarily many colors','Which incidence constraints matter?')
par('Take any fixed q at least three in the full interval region 0 ≤ u,v ≤ D of page 5. Independence requires disjoint supports, so the zero-cost set is the downward closure in the square of the convex hull of')
eq(r'P_j=(\log j,\log(q-j)),\quad 1\leq j\leq q-1.',16.5)
par('Each vertex comes from a uniform complementary rectangle of sizes j and k = q – j. The points lie on a strictly concave decreasing curve. To see this, solve for the second coordinate as log(q – 2<super>u</super>) and differentiate twice. Define')
eq(r'a_j=\log\frac{k}{k-1}\quad(k>1),\qquad b_j=\log\frac{j}{j-1}\quad(j>1).',16.8)
par('For a point P and a positive normal n let its violation be n dotted with (u,v) – P. Form the following list, with k always determined by the base index j.')
table(['Constraint','Base point','Normal','Indices'],[
 ['Edge from j to j + 1','P at j','(a_j, b_{j+1})','1 through q – 2'],
 ['Corner at j','P at j','(a_j, b_j)','2 through q – 2']],[137,99,127,143],23)
par('Write Δ for the maximum of zero and all these violations. Edge normals alone locate the boundary. The extra corner normals price movement when both marginals grow near a single optimal rectangle. The normalization comes directly from how many colors each new row or column can meet.')
sub('Theorem 4. A uniform expansion for fixed q')
eq(r'\Delta=B(E)+O_q(E)\qquad\text{as }\Delta\downarrow0\ \text{from outside the zero-cost set}.',15.4)
par('<b>Lower bound on E.</b> At a maximizing vertex P<sub>j</sub> for a given normal (α,β), every outside row touches k – 1 of k columns, and every outside column touches j – 1 of j rows. Omit zero degrees. Thus the ratios in Theorem 2 are α/a<sub>j</sub> and β/b<sub>j</sub> when defined.')
par('For an edge normal, j and j + 1 are the maximizing vertices. At j the first ratio is one and the second at most one. At j + 1 the second is one and the first at most one. At a corner only j maximizes, and both ratios are one. Consequently K = 1 throughout the list. Apply the averaged upper bound on page 4 and add at most (α + β)(E – c) for the slack on page 5. This gives Δ ≤ B(E) + O<sub>q</sub>(E) for small E.',11.1,14.3,shade=True)
sub('Why the extra normals are necessary')
par('For q = 4 the middle vertex is (1,1). At u = v = 1 + t with t positive and small, each adjacent edge gives violation (1 + log(3/2))t. The corner gives 2t. Dropping the corner would predict the wrong leading coefficient despite locating the zero set exactly.',11.2,14.35)
end()

start('10    /    Matching the lower bound','Expanding the attainable polygon')
par('Start with the rectangle at P<sub>j</sub> and k &gt; 1. Choose V uniformly from its k colors. With probability 1 – s choose U uniformly from the other j colors. Otherwise choose U uniformly among the k – 1 colors on the V side different from V. The marginal on that side is uniform by symmetry. Hence')
eq(r'H(U)=\log j+h(s)+s\log(k/j),\qquad H(V)=\log k,\qquad I(U;V)=s a_j.',14.7)
par('After simultaneous relabeling, take s = e/a<sub>j</sub>. This gives a point at cost at most e displaced to the right of P<sub>j</sub> by B(e)/a<sub>j</sub> + O<sub>q</sub>(e). Interchanging the variables gives an upward displacement B(e)/b<sub>j</sub> + O<sub>q</sub>(e) whenever j &gt; 1. Convex mixtures and smaller coordinates fit at the same cost by page 5.')
sub('Why these displacements suffice')
par('Choose a fixed large C depending on q, and put z = B(e) – Ce. For small positive e every indicated right shift by z/a<sub>j</sub> and up shift by z/b<sub>j</sub> is covered. Join them in order of increasing first coordinate. Starting at the top edge of the square, the chain visits')
eq(r'P_1+(z/a_1,0),\quad P_2+(0,z/b_2),\quad P_2+(z/a_2,0),\quad\ldots,\quad P_{q-1}+(0,z/b_{q-1}).',12.9)
par('For q = 3 there are just the first and last points. Each inter-vertex segment has edge violation exactly z and each within-vertex segment has corner violation z. The first coordinates increase and the second decrease for z smaller than every a<sub>j</sub>b<sub>j+1</sub> on the edges. The absolute slopes of the alternating segment types increase because a<sub>j</sub> increases and b<sub>j</sub> decreases.')
par('Thus the downward hull of the chain is exactly the region Δ ≤ z inside the square. Indeed for each first coordinate between two consecutive points the corresponding constraint bounds the second coordinate by the segment, with the initial horizontal portion capped by D. Time sharing attains the segment and everything below it.')
sub('Invert the estimate')
par('Given small Δ &gt; 0 choose small e with B(e) – Ce = Δ. The construction gives E ≤ e, hence E tends to zero. As B(e) – Ce increases near zero, Δ ≥ B(E) – CE. Combining with page 9 proves Theorem 4. Dividing by E gives Δ/E = log(1/E) + O<sub>q</sub>(1). Substituting once yields',11.3,14.45)
eq(r'E=\frac{\Delta}{\log(1/\Delta)+\log\log(1/\Delta)+O_q(1)}.',17.4)
end()

start('11    /    Scope and verification','What does “almost always” mean?')
par('For a concrete ensemble, include each entry of an n by n allowed-pair table independently with fixed probability p strictly between zero and one. The chance that some two rows have no common column, some column is empty, or the table is full is at most')
eq(r'\binom{n}{2}(1-p^2)^n+n(1-p)^n+p^{n^2}.',16.3)
par('This tends to zero. Outside these exceptions the graph is connected and incomplete. By page 4, the first case of Theorem 2 holds with probability tending to one. Take the small-budget limit separately for each table. There is no uniform estimate in n here.')
par('Instead choose p = n<super>–7/4</super>. The edge count has mean n<super>1/4</super> and variance at most that mean. With probability tending to one there are at least two edges. The expected number of incident edge pairs is n²(n – 1)p², which tends to zero. Thus a matching and the linear case prevail.',11.2,14.2)
par('The minimum dependence has a horizontal tangent in the first ensemble and a nonzero right slope in the second. These statements concern the local problem. The storage results use a separate rate formula and a way to realize the prior. The four-stage switch rate of Note 8 [3] remains open.',11.1,14.2,shade=True)
sub('Reproducible checks')
par('Run python3 check.py and compare the printed JSON with results.json. Integer enumeration expands the polynomial on page 8 and classifies the 511 nonempty labeled three-by-three tables with equal weights. There are 49 rectangles, 78 cases with isolated maximizers and other edges, and 384 with a partial neighbor. No quotient by symmetry is taken.')
par('The remaining checks use 70-digit decimal arithmetic. They test the 900 normals for q from 3 through 32 and calculate the following ratios from the actual constructed pair laws. In order the limits are 1, 1 and 1/3. These illustrations check the constructions. The lower bounds and asymptotics use the proofs above.',11.3,14.4)
table(['s = 2 to power –n','Page 5, d / B(s)','Page 7, Ld / B(a), x = 1','Page 8, a / t'],
      [[str(z['n'])]+[z[k][:9] for k in ('face_ratio','side_ratio','tip_ratio')] for z in R['examples']],[114,121,163,108],18)
sub('References')
base='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'MathSlop. Two Switches and a Storage Gap. Note 6, Theorem 5 and pp. 14–16.',base+'Two-switches.pdf')
ref(2,'Y. Gu and Y. Polyanskiy. Non-linear Log-Sobolev inequalities for the Potts semigroup. Prop. 32.','https://arxiv.org/abs/2005.05444')
ref(3,'MathSlop. The Cost of Carrying a Choice. Note 8, pp. 3–4 and 16.',base+'Transport.pdf')
end()
if page!=11:raise ValueError(page)
c.save()

