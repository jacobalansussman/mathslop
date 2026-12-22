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
out=Path('Transport.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('The Cost of Carrying a Choice')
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
    text(x,28,'The Cost of Carrying a Choice',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    17'%page,9,'Helvetica-Bold',teal,True)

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


start('Note 08    /    Geometry of optimal representations','The Cost of Carrying a Choice')
par('A description can be cheap to choose and cheap to use, yet expensive to carry through a change of coordinates. Can we measure that expense before finding an optimal code?',13.4,17.3)
par('<b>Result for the single swap.</b> With four colors and two binary switches, the limiting peak storage rate R of Note 6 satisfies the following bounds, in bits per trace.',12.1,15.5,shade=True)
eq(r'\log_2 3 + 0.0000115 < R < 1.629394693.',20)
def bands():
    global y
    from math import log2
    y-=13
    left=x+103
    scale=(span-120)/.075
    for title,lo,hi,color in [('Note 7',1.5e-6,4/(4-log2(3))-log2(3),muted),('This note',.0000115,1.629394693-log2(3),teal)]:
        text(x,y-3,title,11,'Helvetica-Bold',color)
        c.setFillColor(color)
        c.rect(left+lo*scale,y-4,(hi-lo)*scale,8,stroke=0,fill=1)
        y-=24
    for v in (0,.025,.05,.075):
        text(left+v*scale-7,y+2,f'{v:.3f}',9,'Helvetica',muted)
    y-=14
    text(left,y,'Remaining interval for the extra bits per trace above log 3',10,'Helvetica',navy)
    y-=17
bands()
par('The uncertainty shrinks by about 38% from Note 7 [6]. The positive lower endpoint is smaller than one pixel at this scale. We do not know the exact rate.')
sub('Two independent calculations')
par('<b>From above.</b> An eight-label construction preserves a common choice through both switches. A finite calculation certifies its entropy budget to within one billionth of a bit. The precision applies to this construction. A better strategy may exist.')
par('<b>From below.</b> Consider every balanced split of the colors and all the ways the switches move it. Count distinct input pairs covered by an orbit only once. The resulting relative entropy minimization has value exactly 1/6 bit here. A quantitative inequality converts that obstruction into a lower bound on actual storage, allowing arbitrary block length and nonlinear encoding.')
par('The number 1/6 is larger than the entire possible storage penalty of 0.044433 bit. It detects a conflict exactly and measures it on a different scale. Simply adding it to the information bound would give a false conclusion.',11.55,14.7,shade=True)
par('AI-assisted draft for independent review. Pages 2–4 give the model and the obstruction. Pages 5–12 give the lower bound. Pages 13–15 give the code. Pages 16–17 cover implications, reproducibility and sources.',11.1,14)
end()

start('02    /    Setup','What the receiver knows')
par('Fix an even number N = 2k of colors, k at least two. The encoder knows n legal traces in advance. Each trace has four observations (A,B,C,D). The switches B and C have r and s settings respectively, with r positive and even and s positive. At cell b,c fix a permutation g<sub>bc</sub> of the colors. The first row and column are identities. The legal inputs satisfy')
eq(r'D\ne g_{BC}A,\qquad Y=g_{BC}^{-1}D,\qquad A\ne Y.',17)
par('The variable Y puts the last color into the same coordinates as the first. It is available to the encoder. At the receiver, each step sees only the current observation word, its saved label and that step’s packet. It must deliver the next word and an updated label. Start with A and a label. End with D alone.')
table(['Transition','Packet choices per trace','Four-color binary case'],[
 ['A to B','r / 2','1'],
 ['B to C','s','2'],
 ['C to D','k','2']],[147,187,172],24)
par('Raise packet counts to the n-th power. Public code descriptions and temporary workspace are free. Let K<sub>n</sub> be the minimum common cap on the number of saved labels. Require zero error on every input. Independent concatenation makes the limiting rate R the infimum of (log K<sub>n</sub>)/n. All logarithms are binary unless marked ln.')
sub('What needs to be explained')
par('At fixed A there are rs(N – 1) possible futures. Divide by the packet counts to obtain the baseline')
eq(r'\rho=\log_2\frac{N(N-1)}{k^2}.\qquad \text{Extra storage}=R-\rho.',16.2)
par('Note 6 [1] shows that the correlated one-copy bound from Note 3 [2] also equals ρ. One can draw a random half of the colors containing A and excluding Y, then apply the switches to that half. The unresolved question is how cheaply a real sequence of saved labels can realize the correlation.')
par('<b>Running example.</b> Take N = 4 and r = s = 2. The only potentially nontrivial permutation is g<sub>11</sub>. Swapping colors 1 and 2 gives the case on page 1. Swapping 3 and 4 as well restores equality. Here the table is normalized from the outset. See [1, p. 2] for the endpoint relabelings used with other tables.',11.25,14.4,shade=True)
end()

start('03    /    A finite obstruction','Count a covered pair once')
par('Write P for the uniform law of an ordered unequal pair (A,Y). For every k-set K form the rectangle K × K<super>c</super>. Group the sets into orbits o under the permutations generated by the table. Each orbit gives a measure on pairs.')
eq(r'S_o=\bigcup_{K\in o} K\times K^c,\qquad \mu_o(x)=\frac{\mathbf{1}\{x\in S_o\}}{|o|k^2}.',16.4)
par('The denominator counts with multiplicity. The numerator records membership once. An overlap therefore makes total mass less than one. For any measure Q of mass at most one use D(P || Q) = Σ P(x) log(P(x)/Q(x)), infinite if Q misses a positive entry.')
sub('Theorem 1. A relative entropy test with two certificates')
eq(r'\Lambda=\min_{\lambda\in\Delta}\ D\!\left(P\ \Vert\ \sum_o\lambda_o\mu_o\right)=\max_{z>0}\ \mathrm{E}_P\log_2 z(X),',16)
eq(r'\text{subject to}\qquad \sum_x\mu_o(x)z(x)\leq 1\quad\text{for every orbit }o.',14.9)
par('Here Δ is the probability simplex on orbits. A mixture gives an upper certificate. A positive weight on each ordered pair satisfying the displayed inequalities gives a lower certificate.')
par('<b>Proof.</b> For any mixture Q and feasible z, Jensen gives E<sub>P</sub> log(zQ/P) at most log Σ zQ, hence at most zero. A finite optimum exists by compactness since the full family covers every pair. At an optimal Q, differentiate toward each orbit measure along (1 – t)Q + tμ<sub>o</sub>. The nonnegative right derivative gives Σ μ<sub>o</sub>P/Q at most one. Thus z = P/Q is feasible with equality in the objective.')
sub('What zero means')
par('Zero requires Q = P, including full mass. Every orbit of positive weight must have disjoint rectangles. Two distinct k-sets that are not complements intersect, and so do their complements. Hence a full-mass orbit preserves a single unordered split. Such a mixture separates every unordered pair equally often.')
par('Conversely, orient each preserved split fairly. Its uniform rectangles give an orbit mixture. If all pairs are separated equally often this mixture is P. By Theorem 2 of [1], Λ vanishes exactly when R = ρ. Pages 5–8 also recover the necessary direction directly.',11.15,14.3,shade=True)
end()

start('04    /    Exact examples','Which pairs cause the obstruction?')
par('For two binary switches and four colors, take orbit weights |o|/6. In the table, set z = 2 on the marked ordered pairs and z = 1 elsewhere. The weights z and the orbit mixture attain the same value in Theorem 1. The check covers all 24 permutations, including relabelings.')
table(['Permutation','Orbit sizes','Pairs with weight two','Value of Λ'],[
 ['Identity','1,1,1,1,1,1','None','0'],
 ['Two swaps','1,1,2,2','None','0'],
 ['One swap','1,1,2,2','Both fixed colors','1/6'],
 ['Three-cycle','3,3','Include the fixed color','1/2'],
 ['Four-cycle','2,4','Opposite on the cycle','1/3']],[117,93,215,81],23)
sub('One swap, by hand')
par('Let the moved colors be 1 and 2. The halves {1,2} and {3,4} each have their own orbit. Each rectangle covers four cross pairs. The orbit of {1,3} includes {2,3}. These two rectangles share the pair (3,4). Seven distinct pairs remain from eight slots. Its companion orbit similarly repeats (4,3). Doubling the two fixed-color pairs exactly fills the deficits.')
# The two rows list all the slots of a single orbit, in reading order.
for half,items in [('{1,3}',('1,2','1,4','3,2','3,4')),('{2,3}',('2,1','2,4','3,1','3,4'))]:
    text(x+8,y-13,'Half '+half,10,'Helvetica-Bold',navy)
    for j,pair in enumerate(items):
        xx=x+99+j*102
        c.setFillColor(HexColor('#F9E5D3') if j==3 else pale)
        c.rect(xx,y-19,98,19,stroke=0,fill=1)
        text(xx+37,y-13,'('+pair+')',10,'Helvetica-Bold',rust if j==3 else teal)
    y-=21
y-=6
par('The mixture gives each ordinary pair mass 1/12 and each marked pair mass 1/24. Thus z = P/Q. Each of the two special pairs occurs with probability 1/12 under P, giving 1/6 bit. This identifies the loss even though the repeated pairs themselves do not move.')
sub('An infinite family where parity matters')
par('Let a single generator exchange m disjoint pairs on 2m colors with m odd, m at least three. Mix uniformly over the orbits choosing one color from each pair. Equivalently use independent fair orientations of all m pairs. Then Q assigns 1/(2m²) to a pair of partners and 1/(4m²) to any other ordered pair.')
eq(r'z_{\rm partners}=\frac{m}{2m-1},\qquad z_{\rm others}=\frac{2m}{2m-1},\qquad \Lambda=\log_2\frac{2m}{2m-1}-\frac{1}{2m-1}.',15)
par('Every orbit has two halves because m is odd. If a half contains u complete pairs it also misses u. The two rectangles overlap on 4u² entries. Their union contains 2(m – 2u) partner entries. Substitution in the weight constraint reduces it to 4u² at least 2u. This proves optimality. For even m the free action has an even orbit count, hence Λ = 0 by [1].',11.2,14.4,shade=True)
end()

start('05    /    Converse','What near-optimal storage forces')
par('Under independent uniform legal traces, use capitals for words unless indexed. Thus the switches are independent uniform words, independent of (A,Y). Let U and V be the two full receiver states including the visible B and C respectively. Use a deterministic code of normalized log cap ρ + ε. Zero-error coins on a finite domain can be fixed by intersecting all success events.')
sub('Entropy accounting')
eq(r'H(U\mid A)\leq n(\log_2(r/2)+\rho+\varepsilon),\quad H(V\mid U)\leq n\log_2 s,\quad H(D\mid V)\leq n\log_2 k.',13.9)
par('The words (A,U,V,D) and X = (A,B,C,D) determine one another. Subtract H(B,C,D | A) from the sum of the three conditional entropies. The chain rule gives')
eq(r'\Delta=I(A;V\mid U)+I(D;A,U\mid V)\leq n\varepsilon.',17)
par('Also H(U) is at most n(log r + ρ + ε). The sum H(U | A) + H(D | V) is at least n log(r(N – 1)) by the middle packet bound. Using H(A | U) = H(A) + H(U | A) – H(U) gives the second key inequality.')
eq(r'H(A\mid U)+H(D\mid V)\geq n(2\log_2 k-\varepsilon).',16.5)
sub('Two local predictions')
par('Take an independent uniform coordinate i and use p and q for the predictions of A and D respectively, with their own pasts. Use L for conditional law in the next formula.')
eq(r'p={\cal L}(A_i\mid U,A_{<i}),\quad q={\cal L}(D_i\mid V,D_{<i}),\quad W_i=(U,V,A_{<i},D_{<i}).',14.3)
par('The mean divergence of the actual conditional pair law given W<sub>i</sub> from p times q equals Δ/n. Indeed the summed log losses are H(A | U) + H(D | V) and the joint entropy subtracted is H(A,D | U,V). Subtraction gives exactly Δ. The product prediction puts mass w on the forbidden matching. The actual pair never lies there.')
eq(r'w=\sum_a p(a)q(g_{B_i C_i}a),\qquad \mathrm{E}w\leq\varepsilon\ln 2,\quad \mathrm{E}[H(p)+H(q)]\geq 2\log_2 k-\varepsilon.',14.7)
par('The divergence dominates –log(1 – w), at least w/ln 2, by grouping illegal outcomes. This part of the proof follows the predictor argument on pages 6–7 of [1]. No independence between coordinates of the code is needed.',11.1,14.3,shade=True)
end()

start('06    /    The two sets carried by the code','An error budget for transporting a split')
par('Let K<sub>i</sub> be the k largest entries of p, and T<sub>i</sub> the complement of the k largest entries of q. Use a fixed ordering to resolve ties. Put J<sub>i</sub> = g<sub>B_i C_i</sub>K<sub>i</sub>. Define zeta as the probability that J<sub>i</sub> and T<sub>i</sub> differ, and τ as the expected sum of the two probability tails outside the respective top halves. All averages include the uniform coordinate.')
eq(r'\zeta=\Pr[J_i\ne T_i],\quad \ell=\Pr[A_i\notin K_i]+\Pr[D_i\in J_i]\leq \tau+\zeta.',15.5)
par('Each tail equals its own mean prediction error by conditioning. Replacing T by J costs at most one mismatch probability. Write K,J,T for the words of halves. A mismatch flag and the remaining choices give H(J | T) and H(T | J) at most nf, where')
eq(r'f=h_2(\zeta)+\zeta\log_2\left(\binom{N}{k}-1\right).',17)
sub('Lemma 2. Both transported sets have small residual entropy')
eq(r'H(K\mid U)\leq n(\varepsilon+f),\qquad H(J\mid V)\leq n(\varepsilon+f).',16.3)
par('K is determined by (U,A). Thus I(K; V,D | U) is at most I(A; V,D | U), which is at most Δ. Given U,V,D we know T and the switch words. From J one could recover K, so H(K | U,V,D) is at most nf. Add the two bounds.')
par('For the second bound, J is determined by U,A,V. Consequently I(J; D | V) is at most I(U,A; D | V), at most Δ. Conditioning on V,D already gives T. Thus H(J | V,D) is at most nf directly. This avoids charging twice for the same mismatch.')
sub('Switch information that the labels could reveal')
par('Use E = (B,C,K), equivalently (B,C,J), for the edge word. Define d = [I(C; K | B) + I(B; J | C)]/n and e = H(A,D | E)/n – 2 log k. The edge is a function of X. Hence H(K | B,C)/n = ρ – e. The same holds for J. Lemma 2 and the storage cap give')
eq(r'\frac{H(K\mid B)}{n},\ \frac{H(J\mid C)}{n}\ \leq\ \rho+2\varepsilon+f,\qquad d\leq 4\varepsilon+2f+2e.',16.2)
par('The signed quantity e measures how much uncertainty about the endpoint colors remains beyond that of a full rectangle. Retaining its sign improves the comparison on page 7.',11.1,14.35,shade=True)
end()

start('07    /    A bound that holds for all block sizes','The graph of color splits')
par('For every possible triple (b,c,K) draw an edge between (b,K) on the left and (c,J) on the right, with J = g<sub>bc</sub>K. The two degrees are s and r. The identity row and column let us change either switch setting without changing the set by passing through zero settings. Walking through a cell and back through zero applies its generator. Thus components correspond exactly to orbits o and have m<sub>o</sub> = rs|o| edges.')
sub('One finite constant per graph')
par('For any edge law on a component write L and R′ for its left and right vertices and F for the edge. Take κ at least one such that for every such law')
eq(r'\log_2 m_o-H(F)\leq\kappa\,[\log_2 s-H(F\mid L)+\log_2 r-H(F\mid R^{\prime})].',15.4)
par('A finite choice is the square of the largest edge count [1, p. 9]. Pages 9–10 give smaller constants for binary switches. Write G for the entire word of components. Apply the inequality to each edge conditional on G and all earlier edges.')
eq(r'H(E\mid G)/n\ \geq\ \mathrm{E}\log_2 m_{G_i}-\kappa d.',16.5)
par('Indeed the sum of the left deficits is at most n log s – H(C | B,K). Conditioning on the entire left word and earlier C gives at least as much information as the component word, previous edges and current left vertex. Use the chain rule, then repeat on the right. The switches are independent and uniform, so the two deficits sum to at most nd.')
sub('Lemma 3. A bound on the loss inside each component')
par('Define the loss per trace by')
eq(r'L_G=\mathrm{E}\log_2(m_{G_i}k^2)-H(X\mid G)/n.',16.2)
par('The edge word is deterministic given X, and G follows from E. Therefore H(X | G) = H(E | G) + H(A,D | E). Substitute the edge bound, then the estimate for d from page 6.')
eq(r'L_G\leq\kappa d-e\leq\kappa(4\varepsilon+2f)+(2\kappa-1)e.',17)
par('All the code-specific uncertainty left on the right is now summarized by the excess ε, the mismatch cost f and the residual e. The left side can be tested with the pair weights from Theorem 1.',11.1,14.35,shade=True)
end()

start('08    /    Main quantitative theorem','Turning an obstruction into a rate bound')
par('Take any positive feasible pair weights z from Theorem 1. Define L(z) = E<sub>P</sub> log z. For t positive put u = 2<super>–t</super> and use the constants')
eq(r'B_z=\max_o\frac{\sum_{x\notin S_o}z(x)}{|o|k^2},\qquad b_k(u)=\log_2[1+2(1-1/k)u+u^2].',15.8)
sub('Theorem 4. A finite witness against every code')
eq(r'L(z)\leq\kappa(4\varepsilon+2f)+2\kappa t\ell+(2\kappa-1)b_k(u)+\log_2(1+B_z u).',15.5)
par('<b>Proof.</b> For a finite law and positive weights w, entropy is at most the log of their sum minus the expected log weight. This follows by divergence from normalized weights. Use the inequality twice.')
par('<b>At a single edge.</b> Give each pair weight u to the power of its number of membership failures. In aligned coordinates the two tests are A in K and Y outside K. Among legal pairs there are k² with no failures, 2k(k – 1) with one and k² with two. Sum the conditional entropy bounds given each edge and use subadditivity. This gives e at most b<sub>k</sub>(u) plus t times the mean number of failures.')
par('<b>At a component.</b> Give a trace with aligned pair x weight z(x) inside S<sub>o</sub> and uz(x) outside. Its total over the component’s possible switch settings and all legal pairs is at most m<sub>o</sub>k²(1 + B<sub>z</sub>u). The unconditional aligned pair is uniform. Leaving the union requires at least one failed membership test. Thus')
eq(r'L_G\geq L(z)-t\ell-\log_2(1+B_z u).',16)
par('Substitute both estimates into Lemma 3. The two membership charges add to twice κt times that same mean. Only one-coordinate weight computations remain, even for a code that mixes every coordinate.')
sub('Why this detects every conflict in the family')
par('If ε tends to zero, any limiting pair of predictors from page 5 has disjoint supports after alignment. Their entropy sum is at most 2 log k, with equality only for uniform complementary halves. The mean lower bound forces equality almost surely. Compactness and strict separation of the top k masses then give τ and ζ tending to zero. First let ε vanish at fixed t, then let t increase. Theorem 4 forces Λ = 0. This also proves necessity in the zero test on page 3.',11.2,14.45,shade=True)
sub('A numerical test for any even N')
par('Use aligned predictors p,q. Write T for the sum of their tails and Z for the mismatch indicator, including all tie orders. For positive α,β,j and nonnegative λ suppose that uniformly',11,13.8,4)
eq(r'H(p)+H(q)+\alpha T+\beta Z-\lambda\,p\cdot q\leq 2\log_2 k+\eta.',14,4)
par('Page 5 gives ατ + βζ at most η + (1 + λ ln 2)ε. Weight every incorrect half by 2<super>–j</super> and the correct one by 1 to bound f. Hence in Theorem 4 one can replace the sum of f and t times the mean failures by',11,13.8,5)
eq(r'\log_2\!\left(1+\left[\binom{N}{k}-1\right]2^{-j}\right)+\max\!\left(\frac{t}{\alpha},\frac{t+j}{\beta}\right)[\eta+(1+\lambda\ln 2)\varepsilon].',14.8,4)
end()

start('09    /    The eight-edge component','A sharper inequality on a cycle')
par('Binary switches give a cycle of 4j edges for each orbit of size j. A single swap gives four- and eight-cycles. On a four-cycle the endpoints are two bits, so subadditivity gives κ = 1.')
sub('Lemma 5. The sharp constant on the eight-cycle is 2 + √2')
par('Use uniform probability on the four vertices of each side. Let T average a left function at the two neighbors of each right vertex. Put p = 1 + 1/√2 and q = 1 + √2, conjugate exponents. We show that the q-norm of Tf is at most the p-norm of f.')
par('Write the left values in cyclic square order as f = a + bX + cY + dXY for independent uniform signs X,Y. The neighboring means are a ± b and a ± c, equivalently the values of a + b′X + c′Y with b′ = (b + c)/2 and c′ = (b – c)/2. The two-point bounds below give')
eq(r'\|Tf\|_q^2\leq a^2+(q-1)(b^2+c^2)/2=a^2+(p-1)(b^2+c^2)\leq\|f\|_p^2.',15)
par('<b>Two-point argument.</b> For t between one and two, the squared t-norm of a + bX is at least a² + (t – 1)b². For t above two the inequality reverses. To see this differentiate F(b) = (E|a + bX|<super>t</super>)<super>2/t</super> twice. With Z = a + bX and M = E|Z|<super>t</super>,')
eq(r'F^{\prime\prime}=2(t-1)M^{2/t-1}\mathrm{E}|Z|^{t-2}+\frac{2}{t}\left(\frac{2}{t}-1\right)M^{2/t-2}(M^{\prime})^2.',14.8)
par('Jensen gives a first term at least 2(t – 1) below t = 2 and at most that above it. The second term has the corresponding sign. Integrate from zero, using continuity of the first derivative at isolated zeros. The case a = 0 is immediate. Apply twice, nesting the two sign averages. The triangle inequality for nonnegative functions in exponent t/2 reverses below one by concavity after normalization. This gives the bounds displayed above, discarding a nonnegative d² term in the lower bound.')
sub('Convert to entropy')
par('For an arbitrary edge law let x and y be its vertex marginals. Apply Hölder and the norm bound to (4x)<super>1/p</super> and (4y)<super>1/p</super>. Their product has uniform edge mean at most one. Apply the entropy bound of page 8 with that product, restricting to positive entries. This gives H(F) at most 3 + [H(L) + H(R′) – 4]/p. Rearrange to obtain page 7 with κ = 1/(2 – p) = 2 + √2. See [3,4] for background.',11.1,14.2,shade=True)
sub('Why the constant cannot improve')
par('Index edges cyclically by i from 0 to 7. Put u<sub>i</sub> = cos(πi/4) and give edge i probability (1 + δu<sub>i</sub>)/8. To second order in δ, the entropy deficit is δ²Σu<sub>i</sub>²/(16 ln 2). The two conditional deficits sum to δ²Σ(u<sub>i</sub> – u<sub>i+1</sub>)²/(32 ln 2) to the same order, by expanding J on page 10. Thus their ratio tends to',11.2,14.5)
eq(r'\frac{2\sum_i u_i^2}{\sum_i (u_i-u_{i+1})^2}=\frac{1}{1-\cos(\pi/4)}=2+\sqrt{2}.',15.5)
end()

start('10    /    Other permutations','Passing from longer cycles to shorter ones')
par('Index consecutive edges around a cycle by i modulo m. Write a<sub>i</sub> for their masses. Define the following gap for two nonnegative numbers, using the convention 0 log 0 = 0.')
eq(r'J(a,b)=a\log_2 a+b\log_2 b-(a+b)\log_2((a+b)/2).',15.9)
par('The sum of J over consecutive edge pairs is exactly the two deficits on page 7 when the cycle is even. Let κ<sub>m</sub> be any constant bounding log m – H(a) by this multiple of the consecutive sum, also for odd m. For three entries, log 3 – H(a) is at most the sum of squared pair differences divided by ln 2, using ln x at most x – 1. Each J is at least (a – b)²/[2(a + b) ln 2] by the binary Pinsker bound. Hence κ<sub>3</sub> = 2 suffices.')
sub('Fold opposite edges together')
par('For even m at least six, add the probabilities of each opposite pair. The deficit decomposes by the chain rule into the deficit on this shorter cycle plus the sum of J on the opposite pairs. Joint convexity and homogeneity of J bound the shorter consecutive sum by the original one. To bound the opposite sum, use the representation in [6, p. 14].')
eq(r'J(a,b)=\frac{1}{2\ln 2}\int_0^\infty\frac{(e^{-ta}-e^{-tb})^2}{t^2}\,dt.',16.7)
par('Integration by parts reduces the integral to log ratios using the integral of (exp(–ut) – exp(–vt))/t, equal to ln(v/u) by integration in the parameter. Zeros follow by continuity. Thus J is a squared distance between functions, taking (exp(–ta) – 1)/t, with a common scaling.')
par('For a real sequence the sum of squared opposite differences counted once is at most 1/[2 sin²(π/m)] times the consecutive sum. Indeed discrete Fourier mode j has multipliers 0 or 2 for the opposite sum according to parity, and 4 sin²(πj/m) for the consecutive sum. Integrate this inequality to get')
eq(r'\kappa_m=\kappa_{m/2}+\frac{1}{2\sin^2(\pi/m)}\qquad\text{as a sufficient choice}.',16)
table(['Permutation','Component cycle lengths','Usable constant'],[
 ['Single swap','4, 8','3.415'],
 ['Three-cycle','12','11.5'],
 ['Four-cycle','8, 16','16.6']],[159,199,148],22)
par('The twelve-cycle uses the reductions through six and three. The sixteen-cycle uses the eight-cycle bound of page 9. All constants here are rounded upward.',11.1,14.2)
end()

start('11    /    Quantitative stability','How often can the predictions disagree?')
par('This page specializes to four colors. Align q with p by pulling it back through the switch permutation. Let tail(p) be the mass below its largest two entries. Let Z be one when the top halves of p and aligned q are not complementary and zero otherwise. Ties have their assigned ordering.')
sub('Lemma 6. A verified inequality on two probability simplexes')
eq(r'H(p)+H(q)+0.155[\mathrm{tail}(p)+\mathrm{tail}(q)]+0.36 Z\leq 2.000005+40\,p\cdot q.',14.6)
par('The program verify.py proves this with outward rational bounds. Here are the reduction and the covering argument, so that the computation can be independently implemented.')
par('<b>1. Order the two vectors.</b> Sort each decreasingly. When Z = 0 the smallest dot product pairs the q entries with p in order (4,3,2,1). For Z = 1 a lower bound uses order (4,2,3,1). For the latter claim expand both decreasing vectors as nonnegative sums of initial runs of ones. In an i by j initial rectangle the count must be at least max(0,i + j – 4), and at least one in the 2 by 2 rectangle. The stated orders attain the respective simultaneous minima.')
par('<b>2. Eliminate q.</b> For lower bounds l on the four sorted p coordinates, write σ for the chosen order. The terms involving q are bounded above by H(q) + Σ c<sub>j</sub> q<sub>j</sub>, where')
eq(r'c_j=0.155\,\mathbf{1}_{j>2}-40l_{\sigma(j)}.',16)
par('When two consecutive constant blocks have increasing coefficients, replace them by their common weighted average using their sizes. This can only increase the dot product with decreasing q. Continue until decreasing. The unrestricted entropy maximum is the log of the sum of 2 raised to these final coefficients.')
par('<b>3. Cover the remaining three dimensions.</b> Bisect boxes for p<sub>2</sub>, p<sub>3</sub>, p<sub>4</sub> starting with upper bounds 1/2, 1/2, 1/4 and lower bounds zero. Cap later upper bounds by earlier ones. Given lower bounds l,m,n and upper bounds L,M,N, use max(1/4,l,1 – L – M – N) as a lower bound on p<sub>1</sub>. Discard boxes excluded by ordering or 2l + m + n exceeding one.')
par('For the entropy and tail terms use the flattest probability vector below the caps (1,L,M,N). Starting with the last entry, take its cap or the equal share of remaining mass, whichever is smaller. Pairwise averaging proves the entropy claim. For the tail, p<sub>4</sub> is at most min(N,1/4) and p<sub>3</sub> at most min(M,(1 – p<sub>4</sub>)/3). Their sum bound increases with p<sub>4</sub> and the constructed vector attains it. Every retained box passes, including boundary ties. Page 17 records the arithmetic contract.',11.05,14.25,shade=True)
end()

start('12    /    Numerical lower bounds','Putting the estimates together')
par('Combining the two predictor estimates on page 5 with the verified inequality of page 11 gives')
eq(r'0.155\tau+0.36\zeta\leq 0.000005+(1+40\ln 2)\varepsilon.',16.8)
par('Taking mismatch weight 2<super>–13</super> on each of five incorrect alternatives gives the entropy bound f at most 13ζ + log(1 + 5/8192), by the same normalized-weight argument used on page 8. Put t = 10 and u = 1/1024. Theorem 4 then gives')
eq(r'\Lambda\leq 4\kappa\varepsilon+2\kappa(10\tau+23\zeta)+C,\qquad M=2\kappa\max\left(\frac{10}{0.155},\frac{23}{0.36}\right),',14.8)
eq(r'C=1.45\left[B_z u+(2\kappa-1)(u+u^2)+2\kappa\frac{5}{8192}\right].',16.2)
par('Here z is an optimal weight from page 4. The expression for C uses log(1 + x) at most 1.45x for x nonnegative. The total weight of all twelve ordered pairs is 14, 18 or 16 in the three cases. The covered weights equal the respective orbit capacities. Subtract those capacities and divide by them to get B<sub>z</sub>.')
eq(r'\varepsilon\geq\frac{\Lambda-C-0.000005\,M}{4\kappa+(1+40\cdot0.694)M}.',18)
table(['Nontrivial loss','Value of Λ','B for z','Excess exceeds'],[
 ['One swap','1/6','2.5','0.0000115'],
 ['Three-cycle','1/2','0.5','0.0000102'],
 ['Four-cycle','1/3','1','0.0000039']],[160,110,86,150],25)
par('The denominator uses ln 2 below 0.694. The exact rational comparisons in results.json leave strict slack before the displayed downward rounding. Every block length obeys the same bound. Taking an infimum therefore preserves the strict displayed margins.')
sub('What improved')
par('Note 6 [1] gave 10<super>–13</super> bit per trace. Note 7 [6, pp. 11–15] raised this to 0.0000015 by pricing prediction errors together and using a cycle bound of 4.5. Here pair weights measure the overlap exactly, the cycle constant drops to 2 + √2, and Lemma 2 saves a mismatch charge. We also retune the joint predictor inequality for the new charges.',11.25,14.45,shade=True)
end()

start('13    /    A constructive bound','How to carry a choice through the switches')
par('Take four colors, binary switches and a normalized switch permutation g. Use a finite distribution π<sub>ay</sub> on labels S for each aligned unequal pair. Let the group generated by g act on the labels, and let W be the orbit of the chosen label. Impose two conditions.')
par('<b>Symmetry.</b> Relabeling a,y by g must relabel the law of S by the same group action.<br/><b>Recoverability.</b> For each a,y at most one label per orbit has positive probability. Thus W and the aligned pair determine S.',11.6,15,shade=True)
par('After observing both switches the receiver replaces S by S′ = g<sub>BC</sub>S. The orbit W persists. Conditional on the whole trace, the new label has distribution π indexed by (g<sub>BC</sub>A,D). In particular the two labels can be carried by a common random description W and deterministic refinements locally updated at the switches.')
sub('Theorem 7. A finite entropy budget')
par('For a law P of (A,Y) take S from the channel π and set')
eq(r'h=I(A,Y;S),\qquad b=1+I(Y;S\mid A),\qquad v=H(Y\mid S).',15.8)
eq(r'R\leq U(\pi)=\max_P\left[\max(h,b)+(v-1)_+\right].',17.4)
par('<b>Proof.</b> Apply the shared-choice construction of [2, pp. 7–8] to any trace law. Use W at both switches, S at the first and S′ at the second, each with W as parent. Conditional on X and W the two children are deterministic, as required. A label identifies its own parent, so retaining W does not cost extra.')
par('Average the law of (A,Y) over simultaneous powers of g to obtain a symmetric law P. This is also the symmetrization of (g<sub>BC</sub>A,D), since each realization just moves inside its orbit. Both storage costs I(X;S | B) and I(X;S′ | C) are at most h for P, by conditioning and concavity of channel mutual information in the input law.')
par('At the first update the demand is H(B | A) + I(X;S | A,B), at most b. Indeed removing B from the first conditional output entropy only increases it, and I(Y;S | A) is concave in the pair law since it equals the concave H(S | A) minus the linear H(S | A,Y). The middle update sends C and changes S deterministically. The last demand H(D | C,S′) is at most v by the same symmetrization and conditional entropy concavity. All interval budgets therefore fit the displayed expression.',11.12,14.25,shade=True)
sub('Realizing the four costs')
par('For each empirical law of the n traces, round the conditional counts of W separately for each trace symbol, preserving zeros. The induced S and S′ are deterministic refinements. Rounding costs O(log n) bits in each block entropy estimate. Draw a list of n-letter W words uniformly and independently from this marginal type, of length a sufficiently large polynomial times 2 raised to nI(X;W).',11.15,14.3)
end()

start('14    /    Dual certificates for the construction','A check for every possible input law')
par('For x = (a,y) use reference distributions μ and ν<sub>a</sub> on labels, and w<sub>s</sub> on final colors. Bound the four terms of Theorem 7 separately using the following costs.')
eq(r'd_x(\mu)=D(\pi_x\Vert\mu),\quad e_x(\nu)=D(\pi_x\Vert\nu_a),\quad l_x(w)=-\sum_s\pi_x(s)\log_2 w_s(y).',14.25)
table(['Interval term','Upper certificate, maximized over the twelve pairs'],[
 ['h','d(x)'],
 ['b','1 + e(x)'],
 ['h + v – 1','d(x) + l(x) – 1'],
 ['b + v – 1','e(x) + l(x)']],[143,363],21)
par('Use separate references for each row. Ignore zero coefficients. A positive weight on a zero reference costs infinity. The largest of the four bounds suffices for U(π).')
sub('Proposition 8. Optimizing each row gives its exact worst case')
par('Average under P. Subtracting h, I(Y;S | A) and v from the expected d,e,l respectively leaves the divergences of the true laws of S, S given A and Y given S from their references, averaged over the conditioning variables. Their minima are zero.')
par('Require reference probabilities at least δ divided by alphabet size. Convex minimax [5] exchanges maximum and minimum on compact simplexes since the average is continuous, linear in P and convex in references. Maximizing now selects one pair. Mixing each optimal reference with δ uniform mass adds at most –2 log(1 – δ) per row. Let δ tend to zero.')
sub('Why this is a zero-error construction')
par('For each trace word, conditional type counts give a match probability at least 2 raised to –nI(X;W) divided by a polynomial. Make the expected count at least n². For each word of Z = B, C or (A,B), the mean compatible count M is at most a polynomial times 2 raised to nI(X;W | Z). By Markov applied to the exponential of this binomial count, the chance of exceeding 2M + n² is at most exp(–n²). A union bound gives a public list covering every trace and meeting all counts.',11.15,14.15)
par('Given Z,W, counting refinements adds at most nH(S | Z,W) bits, or the analogous term for S′. These entropies equal conditional mutual informations with X. Since each label reveals W, the exponents telescope. With Z = B or C we get the storage bounds. With Z = (A,B) first specify B given A, obtaining b. Send C verbatim. Index D within its type given C,S′. Carry any excess beyond n final bits from the start. Type indices and rounding take O(log n) extra saved bits. This realizes the four terms with zero errors.',11.08,14.05,shade=True)
end()

start('15    /    Eight labels','A certified budget for the single swap')
par('The companion file channel.json is part of the upper certificate. It contains only integer weights. Normalize each row by its own sum. Its twelve channel rows list the aligned pairs in lexicographic order excluding equality, with colors numbered from zero. The permutation exchanges 0 and 1. The action on the eight labels exchanges 0 with 1 and 2 with 3, fixing the rest.')
sub('The six possible shared choices')
table(['Orbit of labels','Allowed orientation on a given pair','Update if both switches fire'],[
 ['{0, 1}','At most one of 0, 1','Interchange 0 and 1'],
 ['{2, 3}','At most one of 2, 3','Interchange 2 and 3'],
 ['{4}, {5}, {6}, {7}','One label in each singleton','Leave unchanged']],[125,195,186],22)
par('For example on (0,1) the encoder can select labels 0, 3, 4, 5, 6 or 7. On (1,0) the possibilities are 1, 2, 4, 5, 6 or 7, with the corresponding probabilities. On (2,3) only the fixed labels occur. The verifier checks both conditions of page 13 on every row, including all 272 supported transitions across the 48 traces.')
sub('Pointwise upper bounds from the integer tables')
keys=R['channel']['interval_upper']
table(['Quantity','Reference rows in channel.json','Upper bound'],[
 ['h','cover',keys[0]],['b','initial',keys[1]],
 ['h + v – 1','cover_final and last_cover',keys[2]],
 ['b + v – 1','initial_final and last_initial',keys[3]]],[108,241,157],22)
par('The row named law supplies one distribution on the twelve pairs. Direct evaluation gives h at least '+R['channel']['fixed_channel_lower']+'. Consequently the entropy budget of this particular channel satisfies')
eq(r'1.629394692 < U(\pi) < 1.629394693.',17)
par('The upper endpoint is an achievable limiting budget. The lower endpoint concerns this particular formula for the chosen channel. It does not lower bound arbitrary codes. Page 12 supplies the universal lower bound. Numerical optimization found the channel and reference rows. The proof uses only the archived integers, independently checked by verify.py.',11.2,14.4,shade=True)
end()

start('16    /    What the obstruction measures','Where the two directions meet')
par('The two certificate problems have different roles. The first looks at the coverage that near equality would require. The second describes a particular way to realize correlated labels. The disagreement remaining between their implications is a measurable research target.')
table(['Quantity for one swap','Value or certified range in bits per trace'],[
 ['Correlated one-copy bound','log 3'],
 ['Orbit obstruction','1/6'],
 ['Actual storage excess','Greater than 0.0000115 and below 0.044433'],
 ['Budget U of the eight-label channel','Between 1.629394692 and 1.629394693']],[224,282],24)
sub('A product law for the obstruction')
par('For independent problems, take the dictionary of all products of their orbit measures, with the product input law. Permit arbitrary mixtures of these products, including correlated choices of orbit indices. The minimum divergence of Theorem 1 then adds exactly.')
eq(r'\Lambda(P_1\otimes P_2,\{\mu_i\otimes\nu_j\})=\Lambda(P_1,\{\mu_i\})+\Lambda(P_2,\{\nu_j\}).',15.3)
par('The product of optimal mixtures attains at most the sum. The product of optimal pair weights is feasible because every weight constraint factors, and its expected log gives the opposite inequality. The same argument works for any finite dictionary of nonnegative measures of mass at most one on a finite input support that they jointly cover.')
par('This additivity is for the specified dictionary. Arbitrary codes may invent representations that do not factor. Theorem 4 uses the component entropy bound to address such codes directly. A product formula for Λ alone would not justify the storage lower bound.')
sub('What to tackle next')
par('<b>Lower side.</b> The eight-cycle constant is sharp for arbitrary edge laws. Codes may produce a more restricted class. Page 11 charges every disagreement a fixed amount and page 12 converts each into a generic five-way correction. The actual set errors occur on the same small switch graph. Jointly bounding their conditional entropy and the orbit loss may remove much of the slack.')
par('<b>Upper side.</b> The eight labels are a tested candidate. Competing channels can have additional orbits or use several coordinates together. The next target is either a lower-cost construction or a universal lower bound accounting for the structure needed to carry those choices. The exact four-color storage cost remains open.',11.25,14.45,shade=True)
end()

start('17    /    Verification and sources','What can be reproduced')
par('Run <font name="Courier" size="10">python3 verify.py</font> next to channel.json and compare with results.json. No third-party packages are needed for the mathematics. The verifier uses integers and rational arithmetic, including one-sided bounds for logarithms and powers. The search that proposed the channel is outside the trusted calculation.')
table(['Probability boxes','Visited','Discarded','Certified','Max depth'],[
 [label]+[f"{R[key][name]:,}" for name in ('boxes','empty','accepted','depth')] for label,key in [('Aligned halves','aligned'),('Mismatch','mismatch')]],[144,89,91,87,95],23)
par('Every split bisects one interval at its exact rational midpoint. The file checks all 384 combinations of relative order and two initial-run lengths for page 11. It enumerates all 24 four-color switch permutations and the partner examples on 6, 10 and 14 colors. These finite checks complement the general arguments.')
sub('Arithmetic contract')
par('To bound 2 raised to x from above, round x upward to 48 binary places. Bound the factors for each fractional bit by repeated square roots, rounding upward on the grid of step 2<super>–80</super> with integer square roots. Multiply upward on this grid and apply the integer power of two exactly.')
par('For an upper bound on log x, scale the argument to [1,2) and round it upward on the same grid. Square upward, dividing upward by two and recording a one bit whenever the square reaches two. Each step bounds the previous log by half the recorded bit plus half the new log. After 48 steps replace the final log by one. Negative log bounds are obtained by taking the log of the reciprocal. The code checks the remaining rational margins, including the natural-log constants by the series for twice the inverse hyperbolic tangent of 1/3.')
sub('References')
base='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'MathSlop. Two Switches and a Storage Gap. Note 6, especially pp. 2–13.',base+'Two-switches.pdf')
ref(2,'MathSlop. Compression strategies in sequence. Note 3, pp. 2–8.',base+'Strategies-in-sequence.pdf')
ref(3,'R. O’Donnell. The Hypercontractivity Theorem. Analysis of Boolean Functions, lecture 16 (2007).','https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture16.pdf')
ref(4,'J. Liu, T. Courtade, P. Cuff and S. Verdú. Information-Theoretic Perspectives on Brascamp-Lieb.','https://arxiv.org/abs/1702.06260')
ref(5,'M. Sion. On general minimax theorems. Pacific Journal of Mathematics 8 (1958), 171–176.','https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf')
ref(6,'MathSlop. When neighboring states can be chosen separately. Note 7, pp. 11–15.',base+'Adjacent-states.pdf')
y-=6
par('References are clickable. This is a research draft, with no claim of priority or external verification.',10.95,14)
end()
if page!=17:raise ValueError(page)
c.save()
