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
out=Path('Rigidity.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Structural Rigidity and Phase Transitions')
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
    text(x,28,'Structural Rigidity and Phase Transitions',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    21'%page,9,'Helvetica-Bold',teal,True)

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



from math import log2

start('Note 10    /    Geometry of optimal representations','Structural Rigidity and Phase Transitions')
par('A forbidden combination may be repaired by using a rare symbol. What if that symbol is available only inside another rare choice? Each necessary step can add one logarithm to the law governing the cost.',13,16.8)
par('<b>Main result.</b> Take any fixed finite table of legal tuples on m coordinates. Give each coordinate a list of possible words. Count how many joint words from the table fit all the lists. In the limit over word lengths, a finite recursion classifies every straight approach from a point of zero loss.',11.9,15.4,shade=True)
eq(r'\Gamma(r^0+td)\quad\in\quad\left\{0,\quad (\sigma+o(1))t,\quad (\rho+o(1))\,\frac{t}{L_k(t)}\right\}.',18)
par('Here L<sub>1</sub>(t) = log<sub>2</sub>(1/t), each next L is the logarithm of the last, and positive coefficients depend on the problem and direction. The depth k is at most m – 1. Every allowed depth occurs, even with only pairwise constraints.')
sub('How far the conclusion reaches')
table(['Setting','What the draft proves'],[
 ['Arbitrary finite tuple tables','Complete directional classification for list loss'],
 ['Transitive zero-error broadcast','Same loss formula, with at most one logarithm'],
 ['General finite packet networks','Finite regions and a one-packet threshold theorem'],
 ['Unrestricted representations','No universal phase law is claimed']],[192,314],25)
sub('The structural rigidity hypothesis')
par('We distinguish three questions. Where can all local budgets be met? Which constraints must remain active at the next scale? What does it cost to cross the boundary? In the first model, optimal Cartesian products answer the first question. Recursively restricting the supporting inequalities answers the second. Entropy estimates and matching constructions answer the third.')
par('The universal claim about small witnesses needs qualification. Page 15 gives systems with identical bounded-order observations and different costs. Pages 16–18 cover general packet networks. Page 19 gives a sharp bound in terms of distance from compatibility, even for curved approaches.',11.3,14.6,shade=True)
par('Research draft for independent review. The paper gives mathematical proofs and finite checks. No priority claim or formal verification is asserted. All logarithms are binary unless stated otherwise.',10.95,14)
end()

start('02    /    An operational definition','What a local list can actually represent')
par('Fix a nonempty relation G in a product of m finite sets. A legal block consists of n tuples in G. Equivalently it has m coordinate words. Choose an arbitrary list of at most floor(2<super>nr<sub>i</sub></super>) words for coordinate i. Each rate r<sub>i</sub> is nonnegative. Let M<sub>n</sub>(r) be the largest number of legal blocks remaining in the Cartesian product of the lists.')
eq(r'M(r)=\lim_{n\to\infty}\frac{\log M_n(r)}{n},\qquad \Gamma(r)=\sum_i r_i-M(r).',16.7)
par('Concatenation makes the log counts superadditive, so the limit exists and equals their normalized supremum. The sum of rates is the unconstrained product benchmark. In tensor language the legal indicator of a block is a tensor power. The lists select a product of subsets of its indices, and M<sub>n</sub> counts the most ones that can be retained. The loss is nonnegative. For the compatibility interpretation take rates at most the individual alphabet log sizes and a sum at most log |G|. The formulas also price unused capacity beyond these bounds.')
sub('Proposition 1. The exact optimization over one tuple')
par('For a probability law p on G, let h<sub>i</sub>(p) be its i-th marginal entropy, H(p) its joint entropy, and C(p) = Σ h<sub>i</sub>(p) – H(p) its total correlation. This is the divergence from the product of the marginals. A bar denotes averaging over a finite mixture of such laws. There is no fixed prior in this list problem.')
eq(r'M(r)=\max_{\bar h\leq r}\overline{H},\qquad \Gamma(r)=\min\left\{\overline{C}+\sum_i(r_i-\bar h_i)_+\right\}.',17)
par('<b>Upper bound on the count.</b> Draw uniformly from an optimal intersection. Condition each tuple on all preceding tuples, and mix these conditional laws over the position and past. The chain rule gives normalized joint entropy exactly (log M<sub>n</sub>)/n. Conditioning each coordinate only on its own past can only raise its entropy sum, which is at most its log list size.')
par('<b>Attainment.</b> For each law use a separate segment of asymptotic length proportional to its weight. Round the joint counts within its support. Include all words of the corresponding marginal empirical distribution in each coordinate list. Multinomial counts give log sizes at most n times the mean marginal entropies plus O(log n), and at least n times the mean joint entropy minus O(log n) for the log joint count. Create strict slack at every positive rate first by mixing in a small point mass as a separate segment. At rate zero every segment already has a constant coordinate. Then let the slack vanish.')
par('The convex hull of (h,H) is compact. At most m + 2 laws suffice by Carathéodory. The second formula is justified on page 3. This method is related to type graph density bounds [5].',11.2,14.2,shade=True)
end()

start('03    /    Duality and the zero set','A polyhedron of compatible budgets')
par('For any mixture the penalized objective on page 2 is Σ max(r<sub>i</sub>, h<sub>i</sub> averaged) minus the mean joint entropy. If one mean marginal entropy exceeds its rate, split the mixture by revealing that coordinate with an independent probability chosen to remove exactly the excess. The mean joint entropy drops by the same amount. Other mean marginal entropies cannot rise. The objective therefore cannot increase. A pass over all coordinates proves the second formula. At negative intermediate rates we use only the penalized formula, without imposing impossible entropy caps.')
sub('Three consequences')
par('<b>1. Stability under grouping.</b> A law on n-tuples followed by the conditioning step of page 2 preserves joint entropy per position and weakly lowers the corresponding marginal entropies. Thus grouping coordinates into words cannot improve the penalized formula. Conversely products realize every one-tuple mixture on blocks. The mixture index is available in this comparison.')
par('<b>2. A dual obstruction.</b> Dualize each positive part with a price between zero and one. The compact convex hull on page 2 and the price cube permit bilinear minimax [6]. Thus')
eq(r'\Gamma(r)=\max_{0\leq w\leq1}\{w\cdot r-\psi(w)\},\qquad \psi(w)=\max_{p\ {\rm on}\ G}\{w\cdot h(p)-C(p)\}.',15.2)
par('This defines a convex, coordinatewise nondecreasing, continuous extension to all real vectors. It is 1-Lipschitz in the sum norm. We use the extension for intermediate directions, including negative coordinates.')
par('<b>3. Exact compatibility.</b> Call A = A<sub>1</sub> × ··· × A<sub>m</sub> a box if every side is nonempty and A lies in G. Put b(A)<sub>i</sub> = log |A<sub>i</sub>|. The zero set of the extended loss is')
eq(r'\mathcal{P}={\rm conv}\{b(A):A\subseteq G\ \mathrm{a\ box}\}-\mathbb{R}_+^m.',17)
par('Indeed C vanishes precisely at product laws, whose supports must be boxes. Uniform products maximize all their marginal entropies at once. Time sharing and downward closure give the converse.')
sub('Why the product benchmark matters')
par('The criterion distinguishes free mixing of independent choices from a joint constraint. For example, on a diagonal relation with only equal pairs every box is a point. For two equal budgets t below the alphabet log size, the best common list supports exponent t and loses t. For a complete relation the two lists can be chosen freely and the loss is zero.')
par('For a point r<super>0</super> in this polyhedron, a nonnegative vector w supports the zero set there if w · b(A) ≤ w · r<super>0</super> for every box. All supporting vectors have this sign by downward closure. These are the starting constraints for the recursion.',11.25,14.5,shade=True)
end()

start('04    /    The recursive test','Which directions become available next?')
par('Fix r<super>0</super> in the zero set. Start with the cone N<sub>0</sub> of all supporting vectors at r<super>0</super>. All subsequent cones are obtained by setting selected entries to zero. At step j perform these operations.')
sub('1. Keep the boxes tied under every remaining price')
eq(r'J_j=\{i:\exists w\in N_j,\ w_i>0\},\qquad \mathcal{A}_j=\{A:w\cdot(b(A)-r^0)=0\ \ \forall w\in N_j\}.',14.3)
par('A vector in the relative interior of N<sub>j</sub> has support J<sub>j</sub> and exposes exactly these boxes. A nonnegative linear slack vanishing in relative interior vanishes throughout the cone. If the cone is zero, stop.')
sub('2. Look for one new symbol')
par('For i in J<sub>j</sub> and a symbol y outside the i-th side of A, measure the fraction of choices on the other sides with which y is legal. Take the largest such fraction over A in the retained family and all y, with empty maximum zero.')
eq(r'f_{ji}=\max_{A,y}\frac{|\{x_{-i}\in A_{-i}:(x_{-i},y)\in G\}|}{|A_{-i}|}.',17.2)
par('Here the symbol is inserted at position i. The fraction cannot be one. Enlarging the side would improve the value of a positive price at i. Coordinates outside J<sub>j</sub> can be fixed to single symbols in this test. Among their slices at least one has at least the average fraction, and the box remains tied.')
sub('3. Recurse on the prices that survive')
eq(r'D_j=\{i\in J_j:f_{ji}>0\},\qquad c_{ji}=\log(1/f_{ji})\ \ (i\in D_j).',15.7)
eq(r'N_{j+1}=N_j\cap\{w:w_i=0\ \ \forall i\in D_j\}.',16.4)
par('If D<sub>j</sub> is empty, stop. Otherwise remove these prices and repeat. Each strict step loses at least one coordinate. A single surviving coordinate cannot admit a partial neighbor after the other coordinates are fixed. There are at most m – 1 strict steps.')
par('A step can erase more coordinates than those named in D. For example, if N is the ray through (1,1), requiring even its first entry to vanish leaves only the zero vector. This is why the recursion recomputes the support and the tied boxes after each restriction.')
par('Only finite incidence data, box sizes and supporting inequalities enter this test. It is a finite real-arithmetic description. We make no polynomial complexity claim or general claim about deciding exact comparisons of real input data.',11.25,14.3,shade=True)
end()

start('05    /    Main result','The directional rigidity theorem')
par('For a cone N write N° for all directions u with w · u ≤ 0 for every w in N. For t positive tending to zero, write L<sub>1</sub>(t) = log(1/t) and L<sub>j+1</sub>(t) = log L<sub>j</sub>(t). The depth is fixed before taking this limit. All assertions concern a straight ray r<super>0</super> + td. For operational list rates stay in the nonnegative orthant.')
sub('Theorem 2. Exactly three alternatives')
par('<b>Compatible.</b> If d is in N<sub>0</sub>° then the loss is identically zero for all sufficiently small t. This follows from the finite inequalities defining the polyhedron on page 3. Only the active inequalities can cut off an infinitesimal direction.')
par('<b>Logarithmic.</b> Otherwise let k be the first positive index for which d belongs to N<sub>k</sub>°, if such an index exists. Put j = k – 1. Then')
eq(r'\Gamma(r^0+td)=(\rho+o(1))\frac{t}{L_k(t)},\qquad 0<\rho<\infty.',18)
eq(r'\rho=\min_{\substack{z_i\geq0,\ i\in D_j\\d-\sum_i z_i e_i\in N_j^\circ}}\sum_i c_{ji}z_i=\max_{\substack{w\in N_j\\ w_i\leq c_{ji},\ i\in D_j}}w\cdot d.',15)
par('The sums in this display run over D<sub>j</sub>. The vectors e<sub>i</sub> are coordinate units. The coefficient is the value of a finite linear program. The polar of N<sub>j+1</sub> is the sum of N<sub>j</sub>° and the cone of these units, by separation of polyhedral cones. This proves feasibility. Ordinary linear programming duality gives the equality. The earlier failure of the test gives strict positivity. Concretely, a price separating d must have a positive entry on the removed coordinates. Scale it down until the caps hold.')
par('<b>Linear.</b> If the last surviving cone still separates d, then')
eq(r'\Gamma(r^0+td)=(\sigma+o(1))t,\qquad \sigma=\max_{\substack{0\leq w\leq1\\\psi(w)=w\cdot r^0}}w\cdot d>0.',16.6)
par('The formula for the derivative follows from the compact maximum on page 3. Active prices lower bound the difference quotient. Along a convergent subsequence of optimizing prices the limiting price is active and bounds the quotient from above. Positivity is proved on page 10.')
par('Thus the recursion distinguishes the order of every straight crossing. Computing the linear coefficient can still require a nonlinear entropy optimization. The logarithmic coefficients use the last newly available symbols and the remaining cone.',11.15,14.15,shade=True)
end()


start('06    /    Construction','How to pay for one more choice')
par('Take a box A and a new symbol y in coordinate i, legal on a fraction f strictly between zero and one of the other sides. Draw the other coordinates independently and uniformly in their sides. When y is allowed, choose it with probability s/f. Otherwise, or if this trial fails, draw uniformly in A<sub>i</sub>. Here 0 &lt; s &lt; f. Write h<sub>2</sub> for binary entropy.')
eq(r'h(p)=b(A)+g(s)e_i,\qquad g(s)=h_2(s)-s\log|A_i|.',15.8)
eq(r'C(p)=h_2(s)-f h_2(s/f)=s\log(1/f)+O(s^2).',16.6)
par('The other marginals and their independence are unchanged. The event of leaving the side has probability s, and conditional on remaining, the old symbol is uniform. Subtract the conditional entropy of coordinate i given all others to obtain C. Thus an increase x in that marginal entropy alone can be achieved for cost')
eq(r'(\log(1/f)+o(1))\,x/\log(1/x).',17)
par('Indeed g(s) = s log(1/s) + O(s) is increasing near zero. Inverting gives s asymptotic to x/log(1/x).')
sub('The smallest example in the family on page 11')
par('Allow every entry in a three-row, two-column table except the bottom right. Use the top two rows and both columns as the box. The new row can be used only in the left column. Here f = 1/2. The following are joint probabilities.')
table(['Row','Left','Right'],[['First','(1 – 2s)/4','1/4'],['Second','(1 – 2s)/4','1/4'],['New','s','0']],[190,158,158],19)
sub('Why a second logarithm appears')
par('Suppose that the box carrying this choice can occupy only a fraction M of the mixture. To buy a total increase t inside it now takes an increase t/M on that fraction. For t/M tending to zero, the cost becomes')
eq(r'M\cdot(\log(1/f)+o(1))\frac{t/M}{\log(M/t)}.',17.5)
par('If M is a small constant the denominator is asymptotic to log(1/t). If M/t is roughly log(1/t), up to factors with smaller logarithms, the denominator is asymptotic to log log(1/t). The next page supplies the necessary fraction of the mixture while preserving the other coordinates.')
par('This calculation is constructive. Each law specifies joint counts for a segment in the list construction on page 2. No randomness is required at decoding time. Block length tends to infinity for fixed t before t tends to zero.',11.25,14.4,shade=True)
end()

start('07    /    Induction from below','Making room for a new box')
par('Assume the upper bounds of Theorem 2 for all smaller depths. Let k, j = k – 1 and an optimal decomposition d = u + Σ z<sub>i</sub>e<sub>i</sub> be as on page 5, with u in N<sub>j</sub>°. For each positive z<sub>i</sub> choose a box A(i) and symbol attaining f<sub>ji</sub>. Write p<sub>i</sub> = b(A(i)).')
eq(r'w\cdot(r^0-p_i)=0\quad(w\in N_j),\qquad r^0-p_i\in N_j^\circ.',15.8)
par('This orthogonality pays for the rest of the mixture. Both u and the directions r<super>0</super> – p<sub>i</sub> are already available at depth at most j. If j = 0 they are feasible for free at small positive displacements. If j is positive then each such direction passes some earlier test or the test at j. Since successive logarithms are smaller, they cost at most O(v/L<sub>j</sub>(v)) for displacement v along any one of these fixed directions.')
sub('Choose a scale')
eq(r'M=1/L_1(t)\quad(k=1),\qquad M=tL_{k-1}(t)/L_k(t)^2\quad(k\geq2).',16.2)
par('In each case M tends to zero, M/t tends to infinity and log(M/t) is asymptotic to L<sub>k</sub>(t). For k at least two, L<sub>j</sub>(aM) is asymptotic to L<sub>j</sub>(t) for any fixed a positive. Thus M/L<sub>j</sub>(aM) is little-oh of t/L<sub>k</sub>(t).')
sub('Assemble the mixture')
par('Reserve weight M per chosen box. In each reserved portion use page 6 to reach p<sub>i</sub> + (tz<sub>i</sub>/M)e<sub>i</sub>. For each i also reserve a fixed small weight λ and target r<super>0</super> + (M/λ)(r<super>0</super> – p<sub>i</sub>). In one more weight λ target r<super>0</super> + (t/λ)u. Choose λ so the total is below one for small t. Fill the rest with r<super>0</super>.')
par('For a single index, the weighted deviations of the first two portions from the base point add as follows.')
eq(r'M(p_i-r^0)+tz_ie_i+\lambda\,(M/\lambda)(r^0-p_i)=tz_ie_i.',16)
par('The weighted targets sum exactly to r<super>0</super> + td. Convexity allows intermediate targets of either sign. The compensating portions cost little-oh of t/L<sub>k</sub>(t) by induction. The newly perturbed boxes cost in total at most')
eq(r'\left(\sum_i c_{ji}z_i+o(1)\right)\frac{t}{L_k(t)}.',17.4)
par('This proves the upper bound with the claimed coefficient. Our proof uses different mixture scales. Assigning every newly tied box a fixed positive weight could exceed the available budget.',11.15,14.3,shade=True)
end()

start('08    /    Obstruction at a single scale','Two local estimates inside a slice')
par('Fix a nonzero cone N<sub>j</sub> and w in its relative interior. Keep coordinates J = J<sub>j</sub>, and fix the remaining symbols. Use a law p on the resulting slice. Put a = C(p) and B(a) = a log(1/a) with B(0) = 0. A slice includes its fixed symbols when we evaluate h. Set')
eq(r'K_j(w)=\max_{i\in D_j} w_i/c_{ji}\quad\mathrm{with\ empty\ maximum\ zero}.',15.9)
sub('Lemma 3. One price and all surviving prices')
par('As a tends to zero, the positive part of w · (h(p) – r<super>0</super>) is at most (K<sub>j</sub>(w) + o(1)) B(a) + O(a). If K<sub>j</sub>(w) = 0 the bound is O(a). In a fixed small neighborhood of each product law maximizing the price at zero cost, every v in N<sub>j+1</sub> satisfies v · (h(p) – r<super>0</super>) ≤ O<sub>v</sub>(a). Use N<sub>j+1</sub> = N<sub>j</sub> if the test stops here. For laws with a bounded away from zero, the gain is always O(a) by bounded entropy.')
par('<b>Localize.</b> By compactness, at small a positive gain is possible only near the finitely many uniform products on tight boxes with fixed inactive symbols. Away from any chosen neighborhoods, w · (h – r<super>0</super>) is bounded above by a strictly negative constant when a is small. This also covers slices without a maximizing product.')
par('<b>Control outside masses.</b> Near such a box let s<sub>iy</sub> be the mass of each outside symbol, s<sub>i</sub> their sum on side i, and Q the product of the current marginals. Every outside symbol misses some tuple on the other sides by maximality at positive prices. The forbidden cases with exactly one outsider are disjoint and have Q-mass at least a fixed multiple of Σs<sub>i</sub>. Since a ≥ –log Q(G), Σs<sub>i</sub> = O(a).')
par('Grouping each old side into one event and using its log size as a conditional entropy bound gives')
eq(r'h_i(p)-\log|A_i|\leq\sum_{y\notin A_i}s_{iy}\log(1/s_{iy})+O(s_i).',15.7)
par('<b>Symbols with no neighbor.</b> If y has no legal partner inside the other sides, its occurrence forces a second outside symbol. The event of y together with another outsider has probability s<sub>iy</sub> under p and at most a constant times a s<sub>iy</sub> under Q. Binary grouping in the divergence gives')
eq(r'a\geq s_{iy}\log(1/a)-O(s_{iy}).',16.2)
par('Thus these symbols add at most O(a) to entropy. Use s log(1/s) = s log(1/a) + O(a) for 0 ≤ s ≤ O(a). Every surviving price ignores all coordinates with a partial neighbor. This proves the second estimate, and the first when the maximum is empty.',11.15,14.15,shade=True)
end()

start('09    /    Recursion from above','How much mixture can reach the next step?')
par('<b>Finish Lemma 3.</b> For each partially allowed outside symbol let f be its individual fraction in the limiting box. Give it weight 1/f. Give all other symbols weight one. Multiply the weights across coordinates and set the result W to zero off G. Along any sequence converging to that product law,')
eq(r'\mathrm{E}_Q W\leq 1+o(a),\qquad a\geq\mathrm{E}_p\log W-\log\mathrm{E}_Q W.',15.7)
par('Indeed on a single outside symbol the conditional mean multiplier given that specific outsider and no others is at most 1 + o(1), by convergence of inside marginals. Several outsiders have Q-mass O(a²) and bounded multipliers. For the second inequality normalize the weighted law. Hence Σ c<sub>ji</sub>s<sub>iy</sub> over partial symbols is at most a + o(a). The entropy gain is at most their weighted mass times log(1/a), plus O(a) by page 8. Indeed w<sub>i</sub> ≤ K<sub>j</sub>(w)c<sub>ji</sub> for each such symbol. This proves the claimed coefficient by compactness.')
sub('Lemma 4. The mass left after each test')
par('Write e = Γ(r<super>0</super> + td) &gt; 0 and take a minimizing mixture. Its mean C and the sum of coordinate shortfalls are together at most e. At each step keep some laws for further analysis and set others aside. Always retain their original mixture weights. Start with mass one. At step j refine the retained laws by conditioning on coordinates outside J<sub>j</sub>. If Z is their tuple and J the remaining indices, the identity')
eq(r'C(X)=C(Z)+\mathrm{E}\,C(X_J\mid Z=z)+\sum_{i\in J} I(X_i;Z)',15.4)
par('uses the average over z in the middle term. Thus the total cost never increases. Evaluating any present or future price, the loss from refinement is at most its largest coordinate times e per step. Already set-aside laws have total gain at most O(e) at each future price by Lemma 3.')
par('Assume the current mass is at most 1 if j = 0, and O(e L<sub>j</sub>(e)) otherwise. For a fixed relative-interior price w, apply Lemma 3 and concavity to the positive gains on this mass. Their weighted sum is at most')
eq(r'(K_j(w)+o(1))eL_{j+1}(e)+O(e).',16.4)
par('For detail, cut off individual costs above a small fixed threshold. They contribute O(e). On the rest use coefficient K plus any fixed tolerance. If mass is M and cost a total of b ≤ e, Jensen gives b log(M/b) ≤ e log<super>+</super>(M/e) + O(e). Then send the tolerance to zero. If K is zero, retain the O(e) bound alone.',11.1,14.2,shade=True)
end()

start('10    /    The matching bound','Why the process cannot skip a level')
par('We complete the induction on retained mass and prove the lower estimates in Theorem 2. The number of steps is fixed. Constants may depend on the direction, price and relation.')
sub('A separating price bounds the step size')
par('If d is outside N<sub>j</sub>°, choose a relative-interior w in N<sub>j</sub> with w · d positive. The shortfall budget, the conditioning identity and all previous set-aside estimates imply that the current signed gain is at least t w · d – O(e). The positive gain bound on page 9 gives')
eq(r't\,w\cdot d\leq(K_j(w)+o(1))e L_{j+1}(e)+O(e).',16.3)
par('If no new direction is available, use only O(e) on the right. This gives e at least a fixed positive multiple of t. The dual derivative on page 5 then proves the linear alternative.')
sub('Set aside the laws that cannot help later')
par('Otherwise keep the laws outside the fixed neighborhoods of the tight products in Lemma 3. Set the near ones aside. Their contribution to every later price is bounded by O(e), since the cones only shrink. Among the newly retained laws, those with large individual cost have total mass O(e). The others have a uniformly negative gain at w. The total weighted negative part is bounded by the total positive part plus O(e) since the signed gain is at least t w · d – O(e).')
par('Hence the next mass is O(e L<sub>j+1</sub>(e)), as required on page 9. The neighborhoods are fixed once at each step using the chosen interior price. Future conditioning is applied only to retained laws. This avoids charging for fluctuations inside a law already set aside.')
sub('Read off the coefficient')
par('At the last separating step j = k – 1 the displayed comparison holds for every fixed relative-interior price with w · d positive. The retained mass has already been bounded in earlier steps. The construction gives e = O(t/L<sub>k</sub>(t)), and the comparison gives t = O(e L<sub>k</sub>(e)). Together these imply L<sub>k</sub>(e) is asymptotic to L<sub>k</sub>(t), first by taking logarithms and then iterating.')
eq(r'\liminf_{t\downarrow0}\frac{e L_k(t)}{t}\geq\frac{w\cdot d}{K_j(w)}.',17)
par('Relative-interior prices approximate every price of the cone. The maximum defining K on page 8 is continuous with the same fixed D<sub>j</sub>. The supremum of these ratios therefore equals the dual linear program on page 5. This proves Theorem 2.',11.2,14.35,shade=True)
end()


start('11    /    Sharpness','Every depth occurs with pairwise constraints')
par('<b>Theorem 5.</b> For every h ≥ 1 there is a table on h + 1 coordinates, defined by tests on pairs, with base rates all one and direction increasing only the last rate. Its loss obeys',11.9,15.4,shade=True)
eq(r'\Gamma(\mathbf{1}+t e_h)\sim t/L_h(t)\qquad(t\downarrow0).',18.5)
sub('Build the table')
par('Number the coordinates 0 through h. Coordinate 0 is the anchor. Each symbol consists of a tag j from 1 through h and a value. All tags must match. Within tag j use the following rules.')
table(['Position within tag j','Allowed values'],[
 ['Anchor','0 or 1'],
 ['Position j','0 or 1, also 2 if the anchor is 0'],
 ['Position j – 1 when j > 1','0 only'],
 ['Every other position','0 or 1']],[224,282],23)
par('Each test can use the anchor and one other position. A box lies within a single tag because any mixed combination of tags is forbidden. In tag 1 the all-binary box gives the base point. Every negative displacement of the last coordinate down to rate zero is therefore free.')
sub('Determine the recursion exactly')
par('After l steps, with 0 ≤ l &lt; h, claim that the surviving coordinates are 0 and l + 1 through h. Test the price one on those coordinates and zero elsewhere. In tags j ≤ l the surviving sides have at most two symbols each. For j ≥ l + 1 the anchor and j together have area at most four. Giving j all three symbols forces a singleton anchor. A later tag j &gt; l + 1 also has a surviving singleton at j – 1.')
par('Thus the price supports the base, and equality requires all surviving sizes to be two. Tag 1 attains it. Finiteness implies small perturbations among these positive prices leave the same ties. The tested price is in relative interior within the specified coordinates. Initially these are all coordinates.')
par('Only tag l + 1 can offer a new symbol at a surviving side of a tied box. It offers value 2 there, with fraction exactly 1/2. Hence precisely price l + 1 is removed. This proves the induction. Finally only the anchor remains. The last direction is separated until step h. At step h – 1 the all-ones price on the survivors gives dual value one and z<sub>h</sub> = 1 gives primal value one. Apply Theorem 2.')
end()

start('12    /    The mechanism in numbers','One choice pays for the next')
par('For h = 2 the first tag has the all-binary box. The second tag fixes coordinate 1 to zero. To take a fraction q of the second tag, one must first find q extra bits on coordinate 1, or accept a shortfall. Using a rare third value in tag 1 creates that room. Within tag 2 a second rare value raises the rate of coordinate 2.')
sub('An explicit feasible mixture for any depth')
par('In tag j take the binary box with the prescribed singleton, if any. Modify coordinate j with probability parameter s<sub>j</sub> as on page 6. Its marginal entropy rises by g(s<sub>j</sub>), and the total correlation is b(s<sub>j</sub>). Take 0 &lt; s<sub>j</sub> &lt; 1/2 and set')
eq(r'g(s)=h_2(s)-s,\quad b(s)=h_2(s)-\frac{1}{2} h_2(2s),\quad q_1=1,\quad q_{j+1}=q_jg(s_j).',15.3)
par('Use weights q<sub>j</sub>/Q with Q the sum from 1 to h. Each gain except the last cancels the one-bit deficit of the next tag. All other rates stay exactly one. This proves')
eq(r't=\frac{q_h g(s_h)}{Q},\qquad \Gamma(\mathbf{1}+t e_h)\leq\frac{\sum_{j=1}^h q_j b(s_j)}{Q}.',17)
par('For h = 3 the script evaluates all tuple probabilities at s = (10<super>–30</super>, 0.026, 0.156). The target increase is about 6.9392 × 10<super>–30</super> bits and this construction costs about 6.2723 × 10<super>–30</super> bits. These are approximate values for one feasible mixture. The proof of the asymptotic optimum is on pages 6–11.')
sub('Independent enumeration of the boxes')
table(['Depth','Tuples','Maximal boxes','Removed positions in order'],[
 [a['depth'],a['tuples'],a['maximal_boxes'],', '.join(map(str,a['removed']))] for a in R['hierarchy']],[74,91,119,222],18)
par('The limit is for fixed depth. Iterated logarithms grow extremely slowly. A theorem at depth seven need not predict a useful numerical approximation at practical block lengths.',11.15,14.25,shade=True)
end()


start('13    /    Higher-order symmetry','When a second logarithm is impossible')
par('For a legal tuple x let a<sub>i</sub>(x) count the legal values of coordinate i with every other coordinate fixed to x. Say coordinate i has constant degree if this count is constant on G. A group of simultaneous symbol relabelings, one bijection per coordinate, is tuple transitive if it preserves G and can send any legal tuple to any other. Such a group forces constant degrees.')
sub('Theorem 6. Constant degrees end the recursion early')
par('If all coordinates have constant degree, at most one strict step occurs at any base. In fact it suffices that the coordinates still active after the first step have constant degree.',11.8,15.2,shade=True)
par('<b>Proof.</b> Suppose i remains active. In every initial tied box, every tuple on its other sides admits exactly the given i-th side. Otherwise an outside symbol touches that box and i is removed in the first step. The size of the side is therefore the constant degree a<sub>i</sub>.')
par('Write the base as a convex mixture of box vectors minus a nonnegative slack vector. A relative-interior supporting price forces each box of positive weight to be tied, and the slack at i to vanish. Consequently')
eq(r'r_i^0=\log a_i=\max_A b_i(A),\qquad e_i\in N_0.',17.4)
par('Since i survived, the unit price still belongs to the reduced cone. Every newly tied box must also have the full degree there. No partial neighbor can appear at i. This holds for every survivor, so the process stops. The surviving cone is generated by its coordinate units.')
sub('How to use symmetry before and after a restriction')
par('Consider a group preserving G and the base rates, allowing coordinate permutations as well. Each step is equivariant. The tied boxes, the set of newly available coordinates and the next cone are invariant as families. To find fractions, use orbits of the entire configuration (box, position, outside symbol). Once a box is fixed, use its stabilizer on the remaining choices. The numerator and denominator are constant along each orbit.')
par('When the group also preserves d, one may average an optimal dual price over it. The linear constraints and the objective are preserved. This also works for the linear slope since its active price set is convex by page 3. A single optimal box need not be invariant.')
par('This is the recursive strategy of [2, p. 6] applied to the obstruction itself. The recursion now keeps a cone of constraints. A direct search can still face a product of (2<super>|X<sub>i</sub>|</super> – 1) possible nonempty side choices over the coordinate alphabets.',11.15,14.35,shade=True)
end()

start('14    /    Transfer to a code','Covering every input changes the problem')
par('An encoder sees a legal block. It sends a common label and one private packet of rate r<sub>i</sub> to each receiver i, who must recover its own word with zero error. Let R be the limiting minimum log common alphabet size per tuple. Define E as the excess over the full-tuple count. This benchmark may be weaker than other subset counts.')
eq(r'E(r)=R(r)-\left(\log|G|-\sum_i r_i\right)\ \geq\ \Gamma(r).',17)
par('Each common label permits a list per coordinate of size at most its private packet alphabet. Hence a label covers at most M<sub>n</sub> blocks and concatenation gives the limit.')
sub('Proposition 7. Equality for tuple-transitive tables')
par('Act independently at each position by a uniform group element. A translate of an optimal list intersection covers each fixed legal word with probability M<sub>n</sub>/|G|<super>n</super> and preserves all list sizes. A union bound gives a public cover using at most')
eq(r'\left\lceil(1+n\ln|G|)\,|G|^n/M_n\right\rceil',16.3)
par('translates. Send the translate index and each private list index. Taking rates proves E = Γ. In the three-color unequal-pair example, the base (1/2, 1/2) has normal ray (1,1) and both partial fractions 1/2. Along d = (1/2, 1/2), the coefficient is one. The chain in [4, p. 5] is a different operational problem. Its far side has the same leading law at this midpoint. Here the lower bound permits arbitrary block lists and the covering argument supplies a broadcast code.')
sub('Proposition 8. A necessary condition even without symmetry')
par('At any base with E = 0, the list recursion has at most one strict step. To see this, encode the uniform block to within o(n) bits of the full count. Given its common label and past tuples, form the mixture of conditional tuple laws as on page 2. The mean joint entropy tends to the sum of rates, each mean marginal entropy is capped by its rate, and the average law is uniform. By compactness, preserving also the average law, the limit is a mixture of product laws attaining every rate.')
par('For a surviving i these products have tied supports and uniform i-th sides, by equality at an interior supporting price. As on page 13 each such side is the entire legal fiber. If U is uniform on G and V its projection dropping i, we obtain')
eq(r'r_i^0=\mathrm{E}_U\log a_i(X)=\log |G|-H(V)\ \leq\ \log |G|-\log|\mathrm{supp}\,V|.',14.9)
par('The inequality follows by counting the projected words using the common label and all other packets. Thus V is uniform, forcing constant degree at i. Apply Theorem 6. This rules out a direct transfer of the deep examples at a zero of E. It leaves open other mechanisms for the onset of E.',11.1,14.1,shade=True)
end()


start('15    /    A counterexample','Small projections can miss the transition')
par('<b>Proposition 9.</b> For every m ≥ 3 there are two tuple-transitive tables with the same size and identical uniform projections on every set of at most m – 2 coordinates. One has linear loss in the last coordinate from zero. The other stays free.',11.6,15.1,shade=True)
sub('Exactly the same local observations')
par('Use binary symbols and the two relations')
eq(r'G=\{x:x_1+\cdots+x_m=0\ (\mathrm{mod}\ 2)\},\qquad F=\{x:x_1+\cdots+x_{m-1}=0\ (\mathrm{mod}\ 2)\}.',15.3)
par('Both have 2<super>m–1</super> tuples. Flipping the coordinates in any legal word maps the table to itself and takes the all-zero word to that word. Fix any m – 2 positions. At least one unconstrained position remains in the parity equation. Hence every specification extends to exactly two tuples in each table. Smaller projections follow by summing.')
sub('Different cost, even for arbitrary blocks')
par('Give only the last coordinate a positive rate t ≤ 1. Every earlier word is fixed within the list product. In G there is at most one possible final word. In F fix a legal prefix and use every available final list entry. Therefore')
table(['Table','M','List loss','Common label rate'],[
 ['Parity on all m','0','t','m – 1'],
 ['Parity on the first m – 1','t','0','m – 1 – t']],[208,64,86,148],25)
par('The label column follows from page 14. In G the count on the first m – 1 coordinates already forces the higher rate. This example distinguishes the specified product benchmark and the actual rates. It does not defeat an observer allowed all subset counts.')
sub('How much can a real polynomial see?')
par('If a real polynomial of degree b with 2b &lt; m vanishes on G, its square has the same average on G as on the full Boolean cube. Indeed each monomial touches fewer than m positions, all uniformly distributed on G. The average is zero, so the polynomial vanishes on the entire cube. A family of such equations on the original bits cannot cut out G.')
par('Parity has a linear equation over the two-element field. Auxiliary variables also change what can be expressed. Any claim about low-degree explanations must specify the field, the variables, the admissible tests and whether the witness may grow with the instance.',11.2,14.4,shade=True)
end()

start('16    /    General packet networks','Only one conflict band for a single packet')
par('Return to the finite networks of [2]. At each vertex a receiver sees a specified value and saves a label. Together they must determine the required answers. Each action takes a nonempty tuple of vertex states plus a packet and must reproduce the requested joint states. Every vertex has one state per object, regardless of the route. The offline encoder sees the whole object. All words must work.')
sub('Theorem 10. Geometry relative to a finite counting bound')
par('Give packet e at most floor(2<super>nr<sub>e</sub></super>) values on n copies. Let R be the limiting minimum peak log label count per copy. Concatenation gives existence. Concatenating two schemes in fixed proportions gives convexity. Increasing a packet budget can only reduce storage. Cutting it by s requires at most s additional bits per copy in the limit.')
par('Indeed partition its old indices into groups of the new capacity. Store the group number at every vertex and send the within-group index. Some input always carries that number, so every output can copy it. Rounding adds O(1) bits per block. This Lipschitz bound extends rational time sharing to all proportions.')
eq(r'0\leq R(r)-R(r+s e_i)\leq s \quad(s\geq0).',16.6)
par('On a compact polytope of budgets take a lower bound L equal to the maximum of finitely many affine functions. On each closed cell where one branch wins, the excess R – L is convex. Its maximum occurs at some cell vertex. For any tolerance, its sublevel set within a cell is convex. Along a straight path each cell therefore contributes at most one interval of acceptable rates.')
sub('One packet in a chain')
par('For a chain of visible observations, the interval bound in [1] takes the maximum over intervals of the log largest number of possible continuation strings given the starting symbol, minus all intervening rates. Include zero. Fix all rates except one, u. Each interval either uses u or omits it. The bound becomes')
eq(r'L(u)=\max\{A,B-u\}.',17.2)
par('To the left of B – A the excess cannot decrease, by the Lipschitz bound. To its right it cannot increase, by monotonicity. Thus the worst point is B – A clipped to the budget range, and the set with excess strictly above any tolerance is a single interval or empty.',11.35,14.5,shade=True)
par('In particular, if the excess vanishes at the clipped switch, the counting bound is exact along the entire budget segment. This proof also works in any network with these two branch slopes. It permits plateaus, zero-slope contacts and nonlinear variation inside the conflict band. It makes no assumption of one-copy optimality.',11.25,14.3)
end()


start('17    /    Several budgets','A finite description of changes in topology')
par('<b>Theorem 11.</b> For the compact domain and bound on page 16, form a closed cell D<sub>j</sub> for each winning branch, allowing ties. For any nonempty subset S of branches define')
eq(r'F_S=\bigcap_{j\in S}D_j,\qquad \tau_S=\min_{r\in F_S}(R(r)-L(r)),\qquad \min\varnothing=+\infty.',16)
par('At tolerance ε, the budgets with excess at most ε have the homotopy type of the simplicial complex with faces S satisfying τ<sub>S</sub> ≤ ε. Indeed the accepted part of each cell is compact convex, as is every intersection. Apply the closed convex nerve theorem [7, Thm. 3.9] after deleting empty sets. The complex records exactly which intersections remain. Only finitely many threshold values can change this description. Some changes need not affect homotopy.')
sub('Example. A hole that survives until the peak')
par('Take three stages with unequal ternary endpoints and an independent unrestricted ternary middle symbol [3, pp. 14–16]. Put H = log 3, J = H – 1 and x = H – u, y = H – v for packet rates u, v in [0,H]. On this square drop the redundant zero term. The bound is max(x, y, x + y – J).')
def diagram():
    global y
    left=x+17
    low=y-137
    side=122
    a=side*(log2(3)-1)/log2(3)
    def pos(i,j):return (left+i,low+j)
    def poly(P,color):
        path=c.beginPath()
        path.moveTo(*pos(*P[0]))
        for z in P[1:]:path.lineTo(*pos(*z))
        path.close()
        c.setFillColor(color)
        c.setStrokeColor(muted)
        c.setLineWidth(.65)
        c.drawPath(path,stroke=1,fill=1)
    poly([(0,0),(side,0),(side,a),(a,a)],pale)
    poly([(0,0),(0,side),(a,side),(a,a)],HexColor('#E6EEF9'))
    poly([(a,a),(a,side),(side,side),(side,a)],HexColor('#F9EADB'))
    for i,j,label in [(0,-12,'0'),(a,-12,'J'),(side,-12,'H'),(-11,a-3,'J'),(-11,side-3,'H'),(79,18,'x'),(17,79,'y'),(61,81,'x + y – J')]:
        text(*pos(i,j),label,10,'Helvetica-Bold',navy)
    for i,j in [(0,0),(a,side),(side,a),(a,a)]:
        c.setFillColor(rust if (i,j)==(a,a) else teal)
        c.circle(*pos(i,j),3.4,fill=1,stroke=0)
    X=x+177
    text(X,y-23,'The three pairwise intersections',11,'Helvetica-Bold',teal)
    for k,s in enumerate(['The green points (0, 0), (J, H) and (H, J) have zero loss.', 'Thus all three edges appear at tolerance zero.']):
        text(X,y-42-15*k,s,10.2,'Helvetica',ink)
    text(X,y-85,'The only triple intersection',11,'Helvetica-Bold',rust)
    for k,s in enumerate(['The orange point (J, J) has the largest loss.','The triangle in the nerve fills when the tolerance','reaches this value. Colors show the winning counts.']):
        text(X,y-104-15*k,s,10.2,'Helvetica',ink)
    y-=166
diagram()
par('All remaining cell vertices also have zero loss by the tests in [3]. Thus convexity on the cells places the maximum at (J, J). Its excess P lies strictly between 0.21470094 and 0.21470097 bits by [3, p. 16].')
par('One can also retract the accepted budgets radially from (J, J) to the square boundary at every tolerance below P. Each outward segment stays in a winning cell, since its inequalities are homogeneous about the triple point. Convexity and maximality at the center make the excess nonincreasing outwards. Every boundary edge is accepted by convexity from its cell vertices.')
par('For every 0 ≤ ε &lt; P the accepted region has the homotopy type of a circle. At ε ≥ P it is the entire square. No formula for the curved level sets inside the cells is needed.',11.45,14.9,shade=True)
end()

start('18    /    Dual certificates','How many witnesses certify a transition?')
par('The thresholds on page 17 are finite in number, but their values can involve arbitrary block lengths. The next statement compresses the number of witnesses. It gives no general bound on the time needed to check one.')
sub('Recall the network dual from [2, pp. 4–5]')
par('A witness θ consists of a law P on the objects, vertex weights λ summing to one and action weights μ between zero and one. All weights are nonnegative. On k independent copies choose deterministic vertex states refining the required tuples. Let h<sub>v</sub> be their entropy conditional on the visible value, and b<sub>e</sub> the entropy of the joint output states given the joint input states, both divided by k. Put')
eq(r'a(\theta)=\inf_{k\geq1}\ \min_{\rm states}\{\lambda\cdot h+\mu\cdot b\},\qquad R(r)=\max_\theta\{a(\theta)-\mu\cdot r\}.',15.9)
par('The proof in [2] extends directly to real packet caps. The converse uses log floor(2<super>kr</super>) ≤ kr. The construction stores the suffix beyond floor(nr) packet bits at every vertex, which adds at most one rounding bit per packet beyond the calculated excess.')
sub('Theorem 12. At most d + 1 witnesses on a face of dimension d')
par('Take a nonempty F = F<sub>S</sub> and choose one winning affine branch l there. Define f<sub>θ</sub>(r) = a(θ) – μ · r – l(r). There exist at most d + 1 witnesses and probability weights p<sub>i</sub> such that')
eq(r'\tau_S=\min_{r\in F}\sum_i p_i f_{\theta_i}(r).',17)
par('<b>Proof.</b> Each finite block intercept is a minimum over finitely many partitions, hence continuous. Its infimum a is upper semicontinuous. Allow an auxiliary intercept between 0 and a. This gives a compact set of affine functions. Pass to its compact convex hull. Maximizing at any point still gives the same excess. Bilinear minimax [6] interchanges this maximum with the minimum on F.')
par('Take an optimal mixture and a minimizing point r*. They form a saddle pair. Every component with positive weight must attain the excess at r*, hence uses its full intercept. Project the slopes onto the d-dimensional space parallel to F. Carathéodory preserves the mean slope with d + 1 components. Since all agree at r*, the mixture is preserved on F.')
par('Using only block size n! gives decreasing continuous upper bounds by repetition. They converge pointwise by [2], uniformly on the compact domain by the common Lipschitz bound and a finite net. Therefore the approximate thresholds converge, and away from threshold values the complexes eventually agree. This does not supply an effective stopping rule.',11.1,14.25,shade=True)
end()


start('19    /    Uniform rigidity','How fast can any approach to zero be?')
par('A tangent path can hide the true order of vanishing. Measure its actual distance from compatibility. Let δ(r) be the maximum-norm distance to the polyhedron on page 3. Write its finitely many facet inequalities as w · r ≤ b<sub>w</sub> with w nonnegative and Σ w<sub>i</sub> = 1. Then')
eq(r'\delta(r)=\max_w (w\cdot r-b_w)_+,\qquad \Gamma(r)\leq m\,\delta(r).',16.8)
par('Subtracting δ from every entry suffices, and no smaller maximum displacement can satisfy the most violated facet. The upper bound follows from Lipschitz continuity. At nonnegative budgets the distance is unchanged by requiring the comparison point to be nonnegative. A point dominated by a mixture of box vectors remains dominated after clipping its negative entries to zero.')
sub('Theorem 13. A sharp bound independent of direction')
par('For each facet use its relative interior as base, so the normal cone is one ray. Let K be the largest K<sub>0</sub>(w) of page 8 over these normalized facet prices, using zero for an empty maximum. As e = Γ(r) decreases to zero through positive values, uniformly over the budgets,')
eq(r'\delta(r)\leq (K+o(1))\,e\log(1/e)+O(e).',17.6)
par('When K = 0 the bound is O(e). When K is positive its displayed leading constant is optimal. Equivalently, in that case the smallest possible loss at maximum-norm distance δ is asymptotic to δ divided by K log(1/δ).')
par('<b>Lower bound on cost.</b> For each facet take a minimizing mixture at r and run just step zero of pages 8–9. Conditioning outside the support of w and the coordinate shortfalls cost at most O(e). The remaining weighted gain above b<sub>w</sub> is bounded by Lemma 3 and Jensen on mass one. This proves the display simultaneously since there are finitely many facets. Invert the increasing small branch of e log(1/e).')
par('<b>Attainment.</b> Choose a maximizing facet, tied box A and partially allowed symbol at i so that K = w<sub>i</sub>/c<sub>0i</sub>. Use r = b(A) + u e<sub>i</sub>. The distance is at least w<sub>i</sub>u. Page 6 gives cost at most (c<sub>0i</sub> + o(1))u/log(1/u). Take u = δ/w<sub>i</sub> and, if necessary, reduce u continuously to attain exactly δ. The loss can only decrease.')
sub('What this says about smoothness')
eq(r'\lim_{\delta(r)\downarrow0}\frac{\Gamma(r)}{\delta(r)^{1+\alpha}}=+\infty\qquad(\alpha>0).',17.8)
par('On a straight crossing the most violated facet gives distance proportional to t. If the opposite side is compatible, the logarithmic cases have derivative zero at the crossing but no finite quadratic expansion. Even the flattest such straight crossing cannot be continuously differentiable with a positive Hölder exponent for its derivative.',11.25,14.4,shade=True)
end()

start('20    /    The larger program','What the theory now explains')
par('There are three separate questions behind the proposed rigidity principle. A finite test can locate the boundary. It can also predict the shape of the cost near that boundary. It may still be expensive to execute. The table separates those achievements for the five tracks of the research agenda.')
table(['Track','Established here or in the earlier notes','Remaining question'],[
 ['Representation','Finite states via joint partitions [2]','Efficient canonical forms'],
 ['Compatibility','Exact product region for every table','General packet boundaries'],
 ['Duality','Matching leading costs in Theorem 2','Practical slope computation'],
 ['Recursion','Sharp depth and symmetry bound','Other operational mechanisms'],
 ['Algorithms','Finite box and orbit tests','Certified block cutoffs']],[95,251,160],25)
sub('A limitation of any unrestricted claim')
par('Consider, separately, a real-valued representation with nonnegative states x<sub>0</sub> through x<sub>p</sub>. Require x<sub>0</sub> ≥ t. Each local output can be zero if it chooses its own free input, but the joint system must reuse the actual preceding state. Minimize x<sub>p</sub> under the transition inequalities')
eq(r'x_{j+1}\geq x_j^2\quad(0\leq j<p),\qquad \min x_p=(\max\{0,t\})^{2^p}.',16.4)
par('The equalities attain the iterated lower bound. These quadratic tests give arbitrarily high differentiability at the threshold. With no restrictions on the objective or allowed transitions, the proposed universal law has no such force. A statement about what happens “usually” also requires an ensemble and a scaling limit.')
sub('Three tests that could move the program forward')
par('<b>1. Covering versus lists.</b> For general broadcasts, decide whether the excess E at a full-count threshold always has a linear or single-logarithm onset along a straight crossing. Proposition 8 excludes one source of greater depth. It does not prove this dichotomy.')
par('<b>2. Actual codes.</b> For the four-color single swap of [8], the earlier bounds are log 3 + 0.0000115 &lt; R &lt; 1.629394693. Analyze which posterior laws the code can induce. The one-packet theorem locates a possible maximum of the penalty, without giving its value.')
par('<b>3. Effective certification.</b> Prove computable rates of approximation or a finite stopping criterion for the intercepts on page 18 in a specified family. A short list of all-block inequalities can still be hard to check.',11.4,14.7,shade=True)
end()

start('21    /    Verification and references','How to check the claims')
par('The accompanying archive contains the paper generator, a separate standard-library checker, pinned PDF dependencies and the expected output. The checker can be run without installing the PDF dependencies. Its explicit tests stay enabled under Python optimization.')
sub('Which parts the computation checks')
par('<b>Hierarchy.</b> For depths one through seven, the program enumerates maximal boxes separately within each tag. For every choice of the first m – 1 sides it takes the largest last side, then checks maximality in all coordinates. Extending a tight box cannot enlarge a positively priced side. Fixing the inactive symbols in each maximal extension therefore recovers the best possible partial fraction. The tests compare integer products and exact fractions.')
par('<b>Projection obstruction.</b> For m from 3 through 10, the script counts extensions on all %d choices of m – 2 positions. It checks both supports, both multiplicity tables and the final fiber sizes.'%R['parity_subsets'])
par('<b>Two-copy check.</b> At list size two on each coordinate, the script enumerates every full-size product of lists. The two small cases below are direct block counts.')
table(['Relation','List products','Legal blocks','Largest intersection'],[
 [s,a['boxes'],a['legal'],a['best']] for s,a in zip(['Unequal ternary pair','Even parity triple'],R['block'])],[164,101,102,139],22)
par('<b>Numerical illustration.</b> The program recomputes the joint and marginal entropies of the three-tag mixture on page 12 with 76-digit decimal arithmetic. This check uses tolerances. The classification, bounds and limiting statements rest on the analytic arguments.',11.05,14.3,shade=True)
sub('Sources and earlier results   /   click a title')
base='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'MathSlop, Note 3. Compression Strategies in Sequence. Interval counts and block duality.',base+'Strategies-in-sequence.pdf')
ref(2,'MathSlop, Note 4. The Geometry of Optimal Representations. Network model and dual, pp. 2–6.',base+'Optimal-representations.pdf')
ref(3,'MathSlop, Note 6. Two Switches and a Storage Gap. Three-color rates and peak, pp. 14–16.',base+'Two-switches.pdf')
ref(4,'MathSlop, Note 9. How a Compatibility Cost Vanishes. Partial neighbors and the triangle.',base+'Contact.pdf')
ref(5,'Yu, Anantharam & Chen. Graphs of Joint Types, Noninteractive Simulation, and Stronger Hypercontractivity.','https://arxiv.org/abs/2102.00668')
ref(6,'M. Sion. On general minimax theorems. Pacific Journal of Mathematics 8 (1958), 171–176.','https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf')
ref(7,'Bauer, Kerber, Roll & Rolle. A Unified View on the Functorial Nerve Theorem and its Variations, 3.9.','https://arxiv.org/abs/2203.03571')
ref(8,'MathSlop, Note 8. The Cost of Carrying a Choice. Single-swap bounds and transport costs.',base+'Transport.pdf')
end()
if page!=21:raise ValueError(page)
c.save()

