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
out=Path('Routing.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Learning to Choose a Representation')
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
    text(x,28,'Learning to Choose a Representation',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    19'%page,9,'Helvetica-Bold',teal,True)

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



demo=json.loads(Path('demo.json').read_text())
start('Note 11    /    Geometry of optimal representations','Learning to Choose a Representation')
par('When a proposed encoding fails, the input distribution on which it fails can guide the search for the next one. Here that feedback leads to a smaller certified storage budget for a four-stage problem.',13,16.9)
par('<b>Main result.</b> For the single swap of Notes 6–8, let R be the optimal asymptotic peak storage in bits per trace. Let B be the best worst-case value of a specified entropy bound for encoders that carry an orbit of labels through the switches, allowing the choice to depend on the input frequencies. We obtain',11.9,15.4,shade=True)
eq(r'\log_2 3+0.0000115<R\leq B<1.613840,\qquad B>1.61383975.',17.4)
par('The leftmost bound is from Note 8. The previous upper bound was 1.629394693. The new construction cuts the width of the uncertainty interval by about 35%. The much smaller interval of width 0.00000025 concerns B alone. A different kind of code could still do better.')
sub('What the learning analogy contributes')
par('Each input can use only certain labels. Fixing the reference probabilities makes the optimal local choice exactly a masked softmax. When we refit those probabilities, a spectrum of conditional expectation operators describes the local correction of errors. To justify the global storage claim, we certify an entire family of choices using inequalities on a two-dimensional square.')
table(['Pages','Question','Answer'],[
 ['2–3','Can the code adapt to the input?','Yes, via empirical frequencies'],
 ['4–5','What can a learning step recover?','An exact local minimizer'],
 ['6–8','How close is the construction to optimal?','Two distinct certified intervals'],
 ['9–10','When can we stop increasing block size?','An explicit broadcast bound'],
 ['11–14','Does a logarithmic transition need symmetry?','A proof using regular fibers'],
 ['15–17','When is it useful to change updates?','An exact switching threshold']],[62,249,195],22)
par('Pages 15–16 resolve a case of the update-order question in Learning Note 1. A sharp threshold there has a quadratic onset. The general broadcast question and the unrestricted switch optimum remain open.',11.45,14.7,shade=True)
par('AI-assisted research draft for independent review. Mathematical arguments and computer-assisted bounds are separated below. No priority or formal verification claim. Logarithms count bits except where natural logs are specified.',10.95,14.05)
end()

start('02    /    Four observations and three packets','The single-swap experiment')
par('Colors A and D take values in {0, 1, 2, 3}. Switches B and C are bits. In this section write g for the swap of colors 0 and 1. To avoid confusion between the switch B and the bound B, we denote the latter by B<sub>orb</sub> below. A trace is legal if')
eq(r'D\ne g^{BC} A,\qquad Y=g^{BC} D,\qquad X=(A,Y).',17)
par('Thus X is one of twelve unequal ordered pairs. The encoder sees the whole block of n legal traces. At first the receiver has A and a saved label. It must successively produce B, C and D, each time keeping only its latest observation and a saved label. The three packets provide 0, 1 and 1 bits per trace respectively. The last label may be empty. Every legal block must work.')
sub('What can be carried across the switches?')
par('A channel π chooses a finite label S from X. Let g also denote an involution on the labels. Impose both requirements below.')
eq(r'\pi_{gx}(gs)=\pi_x(s),\qquad |\mathrm{supp}(\pi_x)\cap O|\leq1\quad\mathrm{for\ each\ orbit}\ O.',15.5)
par('Let W be the orbit of S. The pair (X,W) determines S. After recovering C from the middle packet the receiver updates S to S′ = g<super>BC</super>S. This is a label from the same orbit with channel law indexed by (g<super>BC</super>A,D). A random choice shared across both switches thus requires only the parent W followed by local deterministic refinements.')
sub('The optimization we enclose')
par('Let P range over laws on unequal pairs invariant under g. For a given P and channel, define')
eq(r'h=I(X;S),\qquad b=1+I(Y;S\mid A),\qquad v=H(Y\mid S).',16.3)
eq(r'B_{\rm orb}=\sup_{P=gP}\inf_\pi\ \left[\max(h,b)+(v-1)_+\right].',17.8)
par('The channel may depend on P. In Note 8 [1] the same channel had to work in the displayed entropy estimate for every P. Here an input type tells the encoder which choice to use. The minimization still chooses one channel for all the budget constraints at a given P.',11.5,14.85,shade=True)
par('The colors and switch model are exactly those of [1], with zero-based indexing. The old arbitrary-code lower bound in that note carries over unchanged.')
end()

start('03    /    From one law to all words','Why an adaptive channel gives a valid code')
par('<b>Proposition 1.</b> R ≤ B<sub>orb</sub>. Furthermore, for fixed P one may optimize the weighted costs below first and then take the worst weighting.',11.75,15.2,shade=True)
sub('Two scalar prices')
eq(r'F_{\alpha,\gamma}=\alpha h+(1-\alpha)b+(1-\gamma)(v-1),\qquad 0\leq\alpha,\gamma\leq1.',16)
par('The maximum over the square is the objective on page 2. Choose a channel index independently of X and include that index in the label. All three quantities h, b and v then average exactly. The set of achievable triples is convex. Its closure is compact since the entries are bounded. Minimax [6] gives')
eq(r'\inf_\pi\max_{\alpha,\gamma}F_{\alpha,\gamma}=\max_{\alpha,\gamma}\inf_\pi F_{\alpha,\gamma}.',16.5)
par('For a finite library this is an ordinary linear program with four price corners. A different response to each price suffices to prove that a single mixture fits all four corners. The decoder need never observe a price.')
par('For a finite certificate use all four reference bounds on each candidate, averaged under P. Solve for a mixture minimizing the greatest of those four numbers. The script select_channel.py implements this step and checks its rounded weights with rational arithmetic. For a uniform pair law one run selects just three entries and gives an upper estimate of 1.613693371 bits.',11.15,14.25)
sub('Use one channel for each empirical trace law')
par('For a trace law Q average the induced law of X with its g-image to form P. The pair (g<super>BC</super>A,D) has the same average. Conditioning and concavity in the pair law bound the two label costs by h. For example I(trace;S | B) ≤ I(X;S), evaluated first under Q, then bounded by symmetrizing. The same argument applies to S′ given C. The first transition costs at most b since H(B | A) ≤ 1 and conditioning on B can only lower H(S | A). The last costs at most v by concavity of conditional entropy. The middle packet sends C.')
par('Use the conditional type construction of [1, pp. 13–14] separately for each trace type. A public list of W words covers that type. Given side information Z equal to B, C or (A,B), the number of compatible W words is at most a polynomial times 2 raised to nI(trace;W | Z). Specifying the local refinement adds its conditional entropy given W,Z. It is deterministic given the trace and W, so the exponents add to conditional mutual information. Carry the excess final bits in every label.')
par('There are polynomially many trace types. Communicate the type in the saved label. For uniform bounds on rounding, one can first use a finite library within any positive tolerance by continuity at each P and compactness of the invariant simplex. For the actual certificate the library is already finite. Conditional type rounding adds O(log n) bits for fixed alphabets. Let the tolerance tend to zero.',11.13,14.2,shade=True)
end()

start('04    /    Exact local optimization','Where the attention formula comes from')
par('Give a reference distribution μ on labels, ν<sub>a</sub> on labels for each first color, and v<sub>s</sub> on final colors for each label. We use v<sub>s</sub> only for probability vectors. The scalar v on page 2 remains an entropy. For x = (a,y) define')
eq(r'd_x=D(\pi_x\|\mu),\quad e_x=1+D(\pi_x\|\nu_a),\quad l_x=-\sum_s\pi_x(s)\log v_s(y).',15.4)
par('Averaging d, e and l under P upper bounds h, b and v respectively. Each difference is an average divergence from the corresponding true law. Choosing the true marginal and conditional laws makes all three exact. Zero terms are ignored. A positive mass on a zero reference gives infinite cost.')
sub('Theorem 2. The exact best response on a fixed mask')
par('Fix a nonempty set M<sub>x</sub> of allowed labels for each x satisfying the orbit rule. Assume that the mask and positive reference tables respect g. For prices in the square put')
eq(r'L_{xs}=\alpha\log\mu_s+(1-\alpha)\log\nu_a(s)+(1-\gamma)\log v_s(y).',16.1)
eq(r'\pi_x^*(s)=\frac{\mathbf{1}_{s\in M_x}\,2^{L_{xs}}}{\sum_{j\in M_x}2^{L_{xj}}}.',18.8)
par('The weighted reference cost αd<sub>x</sub> + (1 – α)e<sub>x</sub> + (1 – γ)(l<sub>x</sub> – 1) equals γ – α minus the log of the denominator, plus D(π<sub>x</sub> || π<sub>x</sub>*). Substitution proves the identity, uniqueness on the mask, and equivariance of the answer.')
par('The score is a dot product. Use a query made of a constant and the indicator vectors of a and y. A key stores the three corresponding blocks of weighted log probabilities for one label. Multiply by ln 2 and absorb the attention scale in the keys. Indicator values for the labels return the distribution itself. This realizes a masked attention operation [7] without a trained transformer.',11.4,14.6,shade=True)
sub('An exact descent guarantee')
par('For g-invariant P, with fixed prices and mask, alternate the exact row update with refitting the three reference tables to the new channel. The actual weighted cost decreases by at least the mean row divergence from the old channel to the new one. This follows by equality before the update and the upper bound after refitting. Use positive probabilities on the working support. A different adversary in the next round changes the objective.')
end()


start('05    /    Residuals and local convergence','What the spectrum predicts')
par('Take a fixed law P of full support and an interior fixed point of the update on page 4, relative to its allowed entries. Work in the space of square-integrable functions under P(x)π<sub>x</sub>(s). Write P<sub>Z</sub> for conditional expectation given Z and Π = I – P<sub>X</sub>. A tangent perturbation is π times a function f with P<sub>X</sub>f = 0. Restrict to equivariant perturbations when imposing symmetry.')
sub('Proposition 3. The linearized update')
eq(r'J=\Pi\left[\alpha P_S+(1-\alpha)P_{A,S}+(1-\gamma)(P_{S,Y}-P_S)\right]\Pi.',16.4)
par('This operator on the tangent space is self-adjoint and positive semidefinite. The Hessian of the refitted objective in natural units, evaluated along a straight perturbation, has quadratic form')
eq(r'\langle f,(I-J)f\rangle.',17.4)
par('<b>Proof.</b> Differentiate the natural logarithms of the fitted tables. The derivatives are P<sub>S</sub>f, P<sub>A,S</sub>f and P<sub>S,Y</sub>f – P<sub>S</sub>f, in order. Row normalization subtracts the conditional mean given X. This gives J. Each bracketed summand is a nonnegative multiple of a projection because the two spaces in the difference are nested. The first variation of the refitted cost is the inner product of f with log π minus the weighted natural-log scores. Derivatives through the fitted probabilities cancel by normalization. Differentiating once more along π(1 + tf) gives the displayed quadratic form.')
par('An eigenvalue below one contracts that mode to first order. A value near one means both weak curvature and slow local correction. Above one, a feasible eigenmode is unstable and gives negative curvature. At one the first-order test is inconclusive. These conclusions concern a fixed mask, law and price.')
par('<b>An unstable fixed point.</b> Take uniform unequal pairs and two fixed labels with equal probability on every pair. Refitting returns that same channel. Multiply the label sign by a(A) ± a(Y), where a = (1, 1, –1, –1). Conditional averaging of a over unequal colors multiplies it by –1/3. At α = γ = 31/256 the difference mode has eigenvalue 75/64 and the sum mode has 75/128. The first has negative curvature even though the update at the uniform channel is zero.',10.95,13.8,5)
sub('A controlled search at one price')
par('At α = γ = 31/256, start with three direct choices. Add one candidate per round with the same random starts across runs. The second and third searches fit to the worst remaining pair law of a finite linear program, symmetrized over color flips. The third mixes it equally with the uniform law.')
table(['Input for fitting','Start','10 rounds','30 rounds','60 rounds'],[
 [s]+['%.7f'%demo[t][str(i)] for i in (0,10,30,60)] for t,s in [('uniform','Uniform'),('raw','Worst remaining'),('damped','Half uniform')]],[146,90,90,90,90],20)
par('These are floating-point upper estimates for one price from learn.py. Their ordering changes with the round count. They illustrate discovery only. Pages 6–8 verify the global claims independently.',10.9,14)
end()

start('06    /    An upper certificate','How 50 cells cover every price')
par('For each candidate channel and its references, form the affine function of prices')
eq(r'G_x(\alpha,\gamma)=\alpha d_x+(1-\alpha)e_x+(1-\gamma)(l_x-1).',16.6)
par('If at each price some mixture gives an upper bound below T for all twelve pairs, then for every P the weighted cost can be made less than T. The uniform margin below will allow the supremum over P. Page 3 converts these price-dependent mixtures into a channel choice for each P.')
sub('Discard most of the square exactly')
par('Write u = (α + γ)/2, w = (α – γ)/2 and H = log 3. Constant S, S = A and S = Y have the following universal upper triples (h,b,v). They obey the orbit rule and use the natural label action.')
table(['Choice','h','b','v','Weighted bound'],[
 ['Constant','0','1','2','2 – 2u'],
 ['A','2','1','H','H + (2 – H)u + Hw'],
 ['Y','2','1 + H','0','H + (2 – H)u – Hw']],[112,49,60,50,235],21)
par('The constant works for u ≥ 1/5. For u ≤ 1/5 and |w| ≥ 1/25 take the cheaper of the other two. This leaves a rectangle, part of which lies outside the price square. We use the affine formulas on the entire rectangle and need the cost interpretation only at actual prices.')
sub('Certify the remaining rectangle')
par('Each cell has four corners z<sub>i</sub>. Assign a probability vector q<sub>i</sub> on the library to each corner. For any convex combination of the corners use the same combination of the four probability vectors. Write G<sub>x</sub> as a vector over library entries. The product of the two interpolations is a convex average of the ten coefficients')
eq(r'\frac{q_i\cdot G_x(z_j)+q_j\cdot G_x(z_i)}{2},\qquad 1\leq i\leq j\leq 4.',16.6)
par('The weights are the squared interpolation coefficients and twice their pairwise products. This explains why testing only the corners would be insufficient. The mixed coefficients also account for changing the strategy between corners.')
par('The integer certificate has 65 channels plus the three direct choices. It checks 50 cells × 10 coefficients × 12 pairs. The greatest upper bound, rounded upward, is %s. Thus B<sub>orb</sub> &lt; 1.613840. The numerical search is dispensable once this certificate is available.'%R['upper']['upper'],11.45,14.65,shade=True)
end()

start('07    /    A lower certificate','A bound independent of the label count')
par('We now bound B<sub>orb</sub> from below for any finite channel alphabet, with no uniform cap on its size. This step uses the two orbit requirements on page 2. It does not lower bound arbitrary block codes.')
sub('Fix one price and one input law')
par('Take α = γ = u = 31/256, k = 1 – u. Let Q be the posterior law of the aligned pair X = (A,Y) given an individual label. Expand the weighted cost in entropies.')
eq(r'F_{u,u}=H(P)-kH_P(A)-\mathrm{E}_S\left[H(Q)-kH_Q(A)-kH_Q(Y)\right].',15.65)
par('For positive edge weights W suppose every possible posterior satisfies')
eq(r'\sum_{a\ne y} W_{ay} Q_A(a)^k Q_Y(y)^k\,\mathbf{1}_{Q(a,y)>0}\leq1.',16.8)
par('The bracket is then at most the Q-average of –log W. Indeed the displayed terms form a subprobability, and divergence to that subprobability is nonnegative. Averaging cancels all posterior choices and yields a lower bound H(P) – kH<sub>P</sub>(A) + E<sub>P</sub> log W.')
table(['Kind of unequal pair','Weight','Number'],[
 ['Both colors moved by g','x = 0.919936341','2'],
 ['One moved and one fixed','y = 0.844258612','8'],
 ['Both fixed','z = 0.877076730','2']],[248,170,88],23)
par('Choose P so the two moved rows have total mass p = 0.534151, divided equally. The two fixed rows divide the rest equally. Within each row distribute mass in proportion to W. This law is invariant and has full support. The lower bound becomes')
eq(r'p\log(x+2y)+(1-p)\log(2y+z)+u\,(1+h_2(p)),',16.5)
par('where h<sub>2</sub> is the binary entropy. The rational lower enclosure is %s bits. Page 8 verifies the required inequality for all allowed posteriors.'%R['lower']['restricted_lower'])
par('This bound prices the specific entropy expression B<sub>orb</sub>. Even a code using orbit labels might admit a tighter analysis of its interval costs. The result does not imply that every implementation of those labels must pay this amount.',11.4,14.55,shade=True)
end()

start('08    /    A finite proof of the posterior inequality','Two small matrices control all labels')
par('Write c = 2<super>u</super>. For each of the following nonnegative matrices M we check that the sum of M<sub>ij</sub> times a<sub>i</sub><super>k</super>b<sub>j</sub><super>k</super> is at most one for all probability vectors a,b of the corresponding dimension.')
table(['Label type','First row','Second row','Third row'],[
 ['Two-label orbit','(x, cy)','(cy, 0)','—'],
 ['Fixed label','(c²x/2, cy, cy)','(cy, 0, z)','(cy, z, 0)']],[131,145,116,114],24)
par('<b>Two-label orbit.</b> No fixed pair of colors can appear, since equivariance would require both labels there. In each two-element orbit of inputs at most one pair can appear for this label, by equivariance and recoverability. Merge the moved rows into one mass and the fixed rows into another, likewise for columns. The sole moved-to-moved term is bounded by the merged product. For each fixed column only one moved row is possible. The two fixed column powers sum to at most c times their merged power by concavity. Apply the same argument to the reverse orientation.')
par('<b>Fixed label.</b> The posterior is invariant. The moved marginal mass is split equally between colors 0 and 1 on each side. Merge these two and keep both fixed colors separate. The two allowed moved-to-moved terms contribute factor 2<super>1–2k</super> = c²/2. Each mixed entry receives factor c. The fixed block has only the off-diagonal terms.')
sub('Eliminate one probability vector and bound the other')
eq(r'\max_b\sum_{ij}M_{ij}a_i^k b_j^k=\left[\sum_j\left(\sum_i M_{ij}a_i^k\right)^{1/u}\right]^u.',16.2)
par('This is Hölder with equality by taking b proportional to the inner sums raised to 1/u. In a simplex of a vectors, bound each concave power by its tangent at the centroid m, namely (u m<sub>i</sub> + k a<sub>i</sub>)m<sub>i</sub><super>–u</super>. Now the sum inside the brackets is convex in a. Checking the vertices suffices. Bisect the longest edge if that test fails.')
par('The verifier covers the segment with 45 leaves and the triangle with 11,968. Maximum depths are 15 and 37. It rounds every power bound outward using integer arithmetic. Thus all labels obey page 7, independently of the numerical fit and channel alphabet size.',11.35,14.6,shade=True)
end()


start('09    /    A separate model','Zero-error broadcast for every source type')
par('Let G be a finite set of N legal m-tuples. An encoder sees n tuples and sends one common label and a private packet of at most floor(2<super>nr<sub>i</sub></super>) values to each receiver i. Each receiver recovers its own word exactly. Write R<sub>n</sub> for the minimum log common label count divided by n, R for its limit by concatenation and E for the excess R – log N + Σ r<sub>i</sub>. The benchmark is the full-tuple count.')
sub('Proposition 4. A finite optimization for the limit')
par('Let X have law P on G. For a channel T given X, write h<sub>i</sub> = H(X<sub>i</sub> | T). Put K = N + m + 1 and take |T| ≤ K. Then')
eq(r'R=\max_P\min_T\left[I(X;T)+\sum_i(h_i-r_i)_+\right].',17.5)
par('This uses the structure of a lossless Gray–Wyner problem [4,5]. Here the criterion is exact recovery on every word at a fixed rate. We include a proof to isolate the quantifiers and the finite-block overhead.')
par('<b>Converse.</b> Run a code on independent tuples with law P. Let T consist of its common label, a uniform position and all preceding tuples. With X now the tuple at that position, the chain rule bounds I(X;T) by the common rate. Conditioning on all past tuples instead of just past symbols of i shows h<sub>i</sub> ≤ r<sub>i</sub>, since the private packet suffices given the common label. Carathéodory preserves the mean law, the m marginal entropies and the joint entropy of the posteriors with at most K labels. This gives the lower bound for every P.')
par('<b>Achievability.</b> For each empirical law choose a channel attaining the minimum, round its joint counts with that law held fixed and cover the type class by common descriptions. Each receiver can index its word among at most 2 raised to n times its rounded conditional entropy. Store any private overflow in the common label. Page 10 gives the rounding and covering estimates, uniform in the empirical law.')
sub('Keep the prior visible')
eq(r'E=\max_P\{\Gamma_P(r)-D(P\|U)\},\quad \Gamma_P(r)=\min_T\left[C+\sum_i(r_i-h_i)_+\right],',15.4)
par('Here U is uniform on G and C = Σ h<sub>i</sub> – H(X | T) is the mean total correlation of the posteriors. Expand the preceding formula. The list loss Γ of [2] minimizes the same expression without fixing P, so E ≥ Γ. The penalty for a difficult prior is its divergence from U. When using a larger finite description later, one can always compress its list of posterior laws by the same Carathéodory argument.',11.25,14.5,shade=True)
end()

start('10    /    Computational realizability','A stopping rule with an explicit error')
par('Let M = NK, δ = M/n and ω(s) = h<sub>2</sub>(s) + s log M. Assume n ≥ 2M. For distributions within total variation s ≤ 1/2, each entropy on at most M outcomes changes by at most ω(s). Couple their common mass identically. Conditional on disagreement use the log alphabet size, and add the binary flag entropy.')
sub('Theorem 5. A block length certificate')
eq(r'0\leq R_n-R\leq (2+2m)\omega(\delta)+\frac{(N+M)\log(n+1)+\log(2(1+n\ln N))+2m}{n}.',14.2)
par('The base case N = 1 is trivial. For each empirical law round channel counts within each source row, distributing the remaining units to fractional entries. Every joint frequency changes by at most 1/n, so total variation is at most δ. The marginal P stays fixed. Each conditional entropy and the mutual information change by at most 2ω(δ) by the entropy chain rule. Taking positive parts cannot magnify this error.')
par('For fixed input word choose a uniform common word of the rounded marginal type of T. The conditional type count divided by the marginal count is at least (n+1)<super>–M</super> times 2 raised to –nI for the rounded joint law. This follows by the multinomial type bounds applied row by row. For the lower type bound, its own count vector is a mode under the empirical multinomial law and there are at most (n+1) raised to the alphabet size possible vectors.')
par('Take the ceiling of (1 + n ln N)(n+1)<super>M</super> times 2 raised to nI independent trials. The probability of missing any word of this type is at most exp(–1) by the union bound. Fix a successful list. Include the type itself using at most (n+1)<super>N</super> choices. A private index beyond its packet capacity costs at most n(h<sub>i</sub> – r<sub>i</sub>)<super>+</super> + 2 common bits by grouping and rounding. These bounds give the display.')
sub('A computable grid for the limiting value')
par('For denominator b ≥ 2K, round P and each row of the channel separately on their probability simplexes. In either one-sided comparison the joint law moves by at most K/b. Mutual information uses three entropies, so a safe uniform error is (3 + 2m)ω(K/b). For the upper comparison restrict the adversary to the grid and round the best channel. For the lower comparison round the adversary and allow unrestricted channels.')
sub('How conservative is this certificate?')
par('For example, the prism on page 14 has N = 18, m = 2, K = 21. At n = 10<super>7</super> the displayed bound is below 0.007 bits per tuple. The cutoff controls worst-case rate error. Constructing or even storing the resulting codebook may be impractical.')
par('A finite calculation now bounds both the limiting rate and the required block length. To certify numerical values, enclose each entropy with directed logs and add its rounding error. The grid and the possible covering codes can be prohibitively large.',11.2,14.35,shade=True)
end()

start('11    /    Operational rigidity','A logarithmic crossing without transitivity')
par('Assume m ≥ 2. A fiber in direction i consists of all tuples obtained by fixing every other coordinate. Suppose every nonempty such fiber has the same size d<sub>i</sub> ≥ 2. Write L<sub>i</sub> = log d<sub>i</sub>. A box is a nonempty product of coordinate subsets contained in G. Impose a strict condition on every box A that varies in two or more coordinates.')
eq(r'\sum_i \log|A_i|/L_i<1.',17)
par('Thus the only boxes attaining equality are complete fibers, also called stars. For distinct i and j, pick a j-fiber, and replace its fixed i symbol by a different symbol. Let f be the fraction of this fiber whose modified tuples are legal. When f is positive it is less than one, since enlarging the box would violate the hypothesis.')
eq(r'C_*=\min_{\mathrm{such\ changes},\ f>0} L_i \log(1/f).',17)
par('There is at least one such change. Each point in a j-fiber has another legal choice at i. The finite minimum is strictly positive. The log size L<sub>i</sub> belongs to the coordinate that changes. The denominator in the fraction f is the size d<sub>j</sub> of the fiber supplying the choices.')
sub('Theorem 6. An interior point of the fiber face')
par('Choose positive numbers λ<sub>i</sub> summing to one. Take base rates r<sub>i</sub><super>0</super> = λ<sub>i</sub>L<sub>i</sub> and perturb to r = r<super>0</super> + t b. Write a = Σ b<sub>i</sub>/L<sub>i</sub>. If a ≤ 0 the full count is exact for sufficiently small t ≥ 0. If a &gt; 0 then',11.65,15.1,shade=True)
eq(r'E(r^0+t b)\ \sim\ C_*\,a\,\frac{t}{\log(1/t)}\qquad(t\downarrow0).',18)
par('<b>Lower bound.</b> Apply the list theorem [2, pp. 4–10] and E ≥ Γ. The zero set of Γ is the downward closure of the convex hull of box log sizes. Here it is the downward closure of the simplex on L<sub>i</sub>e<sub>i</sub>. At a relative-interior base the normal cone is the ray through (1/L<sub>i</sub>). Every available partial neighbor lies on a complete fiber. Removing its price annihilates the ray. The coefficient LP therefore scales this ray by the minimum C<sub>*</sub> above. Page 14 supplies a direct alternative proof of the list lower bound.')
par('The issue for the matching upper bound is that a different input law could be worse than uniform. We will control the entire simplex of laws, without assuming an action carrying any legal tuple to any other.',11.35,14.65,shade=True)
end()

start('12    /    Locating the difficult prior','Why the worst law must approach uniform')
par('For each law P define D = D(P || U) and D<sub>–i</sub> as the divergence of its projection omitting i from the corresponding projection of U. Regular fibers give')
eq(r'H_P(X_i\mid X_{-i})=L_i-D+D_{-i}.',17.8)
par('Choose the index i independently with probability λ<sub>i</sub>. Use T consisting of i and all coordinates except i. Every posterior is a product with at most one varying coordinate, so C = 0. The resulting h<sub>i</sub> is λ<sub>i</sub> times the displayed entropy. At the base point this gives')
eq(r'\Gamma_P(r^0)-D\leq-\sum_i\lambda_i D_{-i}\leq0.',17.3)
par('The same construction works at any smaller rates. The nonnegative excess then has to be zero. More generally any nonnegative vector satisfying Σ r<sub>i</sub>/L<sub>i</sub> ≤ 1 is dominated by a new choice of the λ. This proves the compatible case on page 11.')
sub('A strict inequality away from U')
par('Suppose P differs from U. If some D<sub>–i</sub> is positive the first inequality already gives strict improvement. Otherwise all the displayed conditional entropies have deficit D &gt; 0. All h<sub>i</sub> are then strictly below their base rates, by positivity of the λ. In this case use the mutual information formula on page 9.')
par('Replace T by an erasure with a small independent probability, including the flag. The conditional marginal entropies remain within their caps. Mutual information strictly decreases because before erasure the description reveals a projection of positive entropy. Indeed each projected law is uniform on a support of size at least two. Before erasure the cost equaled the full-count rate, so the new cost lies strictly below it.')
eq(r'\Gamma_P(r^0)-D(P\|U)<0\qquad(P\ne U).',17.35)
par('At U equality follows from nonnegativity. The objective minimized over a fixed finite channel alphabet on page 9 is continuous jointly in P and r by compactness. Therefore every sequence of maximizing laws for t tending to zero converges to U. In particular, all their entries are eventually bounded away from zero.',11.4,14.65,shade=True)
sub('Why this matters for the construction')
par('Adding a new symbol inside one fiber changes its input law slightly. For a full-support law we can undo that change first. The small cost of this correction must be controlled on the scale t/log(1/t). Merely knowing P tends to U gives no such rate. Page 13 keeps the term D until the final comparison.')
end()


start('13    /    A constructive change of law','Making the rare symbol affordable')
par('Fix a maximizing P as on page 12, a &gt; 0, and a change i,j,f attaining C<sub>*</sub>. The j-fiber is F and its eligible subset is F′. Put L = log(1/t), D = D(P || U). Introduce a small margin on all sides.')
eq(r'b_l^\prime=r_l+3D+t/L,\qquad T_0=L_i\left(\sum_l b_l^\prime/L_l-1\right).',15.9)
par('Choose weights q<sub>l</sub> = b′<sub>l</sub>/L<sub>l</sub> for l different from i, assigning the remaining weight to i. They converge to the positive base weights. At the uniform fiber entropies these allocations meet b′ everywhere except for a deficit T<sub>0</sub> at i. Write β = λ<sub>j</sub>U(F) and fix any η &gt; 0.')
eq(r's=\frac{(1+\eta)T_0}{\beta\log(1/T_0)}.',17.7)
sub('Adjust the source before modifying the posterior')
par('Use a channel M on tuples that moves each eligible point to its modified point with probability q<sub>j</sub>s/f and otherwise leaves it alone. It equals the identity plus O(s). Hence P′ = P M<super>–1</super> has sum one and differs from P by O(s). It is positive for all sufficiently small t by page 12. Near U the divergence has quadratic leading part proportional to the squared Euclidean distance. Taylor expansion and the squared triangle bound give')
eq(r'D^\prime=D(P^\prime\|U)\leq 2D+O(s^2)\leq 3D+t/L.',15.8)
par('For the last step T<sub>0</sub> is of order t + D. If D ≥ t, s² is little-oh of D. Otherwise it is little-oh of t/L. Sample under P′ and choose the independent fiber index with law q. Keep the original index and fiber as the description. Only for index j and fiber F, replace the i symbol on eligible points with probability s/f. The resulting tuple has law P exactly. The description can be sampled by conditioning this joint law on that tuple.')
sub('Charge the cost and cancel the prior penalty')
par('All original marginal budgets are met except possibly i, since q<sub>l</sub>D′ ≤ 3D + t/L. On F the eligible fraction f′ under P′ tends to f. The increase at i is q<sub>j</sub>P′(F)h<sub>2</sub>(f′s/f), asymptotic to (1 + η)T<sub>0</sub>. All other marginal entropies stay unchanged. The mean total correlation is')
eq(r'q_jP^\prime(F)\left[h_2(f^\prime s/f)-f^\prime h_2(s/f)\right]\sim (1+\eta)\log(1/f)\,\frac{T_0}{\log(1/T_0)}.',14.3)
par('Subtract D. If D ≥ t this would be negative eventually, impossible at a maximizer. Hence log(1/T<sub>0</sub>) is asymptotic to L. The O(D)/L contribution is absorbed by –D. Using T<sub>0</sub> = L<sub>i</sub>at + O(D + t/L) and sending η to zero proves Theorem 6.',10.95,14.05,shade=True)
end()

start('14    /    A direct converse and example','Where the coefficient comes from')
par('Here is a direct version of the lower bound in Theorem 6. For any single posterior q write e for its total correlation and G(q) for Σ H(q<sub>i</sub>)/L<sub>i</sub> – 1. As e decreases to zero,')
eq(r'G(q)_+\leq (1/C_*+o(1))\,e\log(1/e)+O(e).',16.9)
par('By compactness and the strict box assumption, a sequence with positive gain and vanishing cost can accumulate only on a uniform full fiber. Work near such a fiber. Let s<sub>iy</sub> be each marginal mass outside its side. Under the product Q of the marginals each outsider alone has at least a constant fraction of forbidden partners. These one-outsider events are disjoint. Since e ≥ –log Q(G), their total outside mass is O(e).')
par('If the symbol has no partner on the fiber, it forces a second outsider. This event has probability s<sub>iy</sub> under q and O(e s<sub>iy</sub>) under Q. Grouping divergence into the event and its complement gives s<sub>iy</sub> log(1/e) ≤ O(e). Thus its entropy gain is O(e). For each partial neighbor of fraction f<sub>iy</sub>, multiply Q by 1/f<sub>iy</sub> on that symbol, taking products across coordinates and zeroing forbidden tuples.')
par('The resulting measure has mass at most 1 + o(e). A single partial outsider has conditional multiplier averaging 1 + o(1), and two or more outsiders have mass O(e²). Divergence to its normalization gives Σ s<sub>iy</sub> log(1/f<sub>iy</sub>) ≤ e + o(e) over the partial outsiders. Each side gains at most the sum of s<sub>iy</sub> log(1/e) plus O(e) by grouping its original side. The definition of C<sub>*</sub> proves the display.')
par('Average the estimate using concavity of e log(1/e) on small costs, bounding large-cost terms by a constant times cost. Coordinate shortfalls contribute O(Γ). This gives the following estimate. Inversion proves the desired list lower bound.')
eq(r'a\,t\leq (1/C_*+o(1))\,\Gamma\log(1/\Gamma)+O(\Gamma).',15.9)
par('Here Γ is evaluated at the perturbed rates.')
sub('A table without tuple transitivity')
par('Take a vertex and an incident edge of a triangular prism. Its six vertices have degree three and its nine edges each have two endpoints. A pair of vertices shares at most one edge, so no nontrivial two-sided box exists. The variables are the vertex and the edge, in that order. An edge on a triangle cannot be carried to a vertical edge by incidence relabeling. Checking all 720 vertex permutations gives 12 automorphisms and splits the 18 tuples into orbits of sizes 6 and 12.')
par('At rates (1/2, (log 3)/2), increase only the vertex rate by t. A new vertex touches one out of three edges. A new edge touches one out of two endpoints. Both give C<sub>*</sub> = log 3. Hence the excess is asymptotic to (log 3)t/log(1/t).',11.25,14.4,shade=True)
end()


start('15    /    A question from the geometry of learning','When is a fixed update already optimal?')
par('Learning Note 1 [8, pp. 2–3, 10] asks when changing kernels during learning can beat the best fixed mixture. Its short-pulse test is necessary in general, sufficient for commuting kernels, and can fail in dimension three. Here is a different sufficient condition under which that test is exact, even for noncommuting kernels.')
sub('The model and the reachable directions')
par('Let a residual r in the plane solve dr/dt = –K(t)r for any measurable schedule from a compact convex family of symmetric positive semidefinite kernels. Minimize the area A = integral of the squared residual norm from zero to infinity. Include D = diag(d<sub>1</sub>,d<sub>2</sub>) with 0 &lt; d<sub>1</sub> &lt; d<sub>2</sub>. Take a target y with positive entries, r(0) = y and z<sub>0</sub> = y<sub>2</sub>/y<sub>1</sub>.')
par('Write the diagonal entries of each K as a and c, and its off-diagonal entries as –b. Assume for each allowed K that')
eq(r'b\geq0,\qquad b+(a-c)z_0-bz_0^2\leq0.',17.5)
par('The slope z = r<sub>2</sub>/r<sub>1</sub> has derivative b + (a – c)z – bz². The signs at the endpoints keep it in [0,z<sub>0</sub>]. The first coordinate stays positive at finite times by its scalar evolution. Every positive slope in that interval is visited by the fixed D trajectory, since its ratio decays exponentially.')
sub('Theorem 7. A necessary and sufficient test in this sector')
par('D minimizes area over all schedules exactly when, for each allowed K and each z in [0,z<sub>0</sub>],',11.7,15,shade=True)
eq(r'(1,z)D^{-1}(K-D)(1,z)^{\mathsf{T}}\leq0.',17.4)
par('To prove it set V(r) = r<super>T</super>D<super>–1</super>r/2. Under D this is the remaining area. Differentiate V along a schedule of finite area. Its residual tends to zero because its norm is nonincreasing. Integration gives the exact identity')
eq(r'A(D)-A(K(\cdot))=\int_0^\infty r(t)^{\mathsf{T}}D^{-1}(K(t)-D)r(t)\,dt.',16.2)
par('The sector test makes the integrand nonpositive. Conversely, a strict violation persists on nearby slopes by continuity. Follow D to one such slope, use the violating K briefly, then return to D. The integral is strictly positive. For a finite convex hull it suffices to test each generator and maximize a quadratic on an interval.')
end()

start('16    /    A sharp phase transition in learning','When one switch strictly beats every mixture')
par('Let y = (1,1)/√2, D = diag(1,2) and let M have diagonal entries 1 and 2 + q and both off-diagonal entries –1/4. Take 0 ≤ q ≤ 1. The allowed kernels are D + θ(M – D) for 0 ≤ θ ≤ 1. They are positive definite, preserve the sector of page 15, and D and M do not commute.')
sub('Theorem 8. Exact optimum over schedules')
par('The best fixed area is 3/8 for every q. Up to q = 3/4 no schedule improves on D. Above 3/4 an optimal schedule starts at M, switches to D when the residual slope reaches 3/(4q), and stays at D.',11.75,15.15,shade=True)
par('<b>Fixed mixtures.</b> The area for fixed K is half the quadratic form of its inverse on y. Convexity in K follows by maximizing y · w – w<super>T</super>Kw/2 over w. The derivative at θ = 0 is (1 – q)/16. Hence D is optimal among fixed mixtures. The integrand on page 15 is θ r<sub>1</sub>² f(z), with')
eq(r'f(z)=\frac{z}{2}(qz-3/4),\qquad -\dot z=z+\theta g(z),\qquad g(z)=qz+(z^2-1)/4.',16)
par('The test on page 15 proves the threshold. Suppose q &gt; 3/4 and write h = 3/(4q). Above h, g is positive and the slope decreases strictly. At h it still decreases for every control. Thus one cannot return above h. The largest possible gain after reaching h is zero, attained by D.')
par('<b>Optimize the positive part.</b> Use descending slope as the time variable on [h,1]. The gain is the integral from h to 1 of r<sub>1</sub>(z)² f(z)θ/(z + θg(z)). The mixing weight is now a function of slope. Its direct factor θ/(z + θg) increases with θ. Also')
eq(r'r_1(z)^2=\frac{1}{2}\exp\!\left[-2\int_z^1\frac{1-\theta(v)v/4}{v+\theta(v)g(v)}\,dv\right].',16.6)
par('The fraction inside decreases with θ. Thus the same choice θ = 1 maximizes both factors at every slope. This proves optimality among all measurable schedules.')
sub('The gain begins quadratically')
eq(r'A_{\rm fix}-A_{\rm opt}=\frac{2}{21}(q-3/4)^2+o((q-3/4)^2)\qquad(q\downarrow3/4).',16)
par('Indeed 1 – h is asymptotic to 4(q – 3/4)/3. Uniformly on this shrinking interval r<sub>1</sub>² tends to 1/2 and z + g tends to 7/4. The integral of f is asymptotic to (q – 3/4)²/3. This learning threshold has a smoother onset than the list crossings of [2].',11.15,14.2,shade=True)
par('The rational checks bound the gain divided by (q – 3/4)². They use 1 – 2(1 – h)/h ≤ 2r<sub>1</sub>² ≤ 1 and the endpoint bounds on z + g. For q = 0.7501 the quotient lies between 0.095190 and 0.095233, approaching 2/21.',11.1,14)
end()

start('17    /    Access to useful corrections','A guarantee for a feedback search')
par('How useful must a proposed correction be? Learning Note 1 [8, p. 13] frames this as access to a direction that reduces the current residual. The corresponding question for the finite encoding library has an additive answer. Unlike the linear flow, the residual here is a vector of accumulated budget overruns.')
sub('Proposition 9. An error bound at a fixed price')
par('Take a finite library of upper cost vectors G<sub>j</sub> on n inputs, with entries in an interval of length L. Fix one price. Write V for the least possible maximum coordinate of a mixture. Start with uniform weights on the inputs. After each step raise the relative weights of inputs on which previous choices have been costly.')
eq(r'p_t(x)\ \propto\ \exp\left(\eta\sum_{i<t}G_{j_i}(x)\right),\qquad \eta>0.',16.8)
par('Suppose the selected candidate satisfies p<sub>t</sub> · G<sub>j(t)</sub> ≤ min<sub>j</sub> p<sub>t</sub> · G<sub>j</sub> + e<sub>t</sub>. Then the uniform mixture of T selections has worst input cost at most')
eq(r'V+\frac{1}{T}\sum_t e_t+\frac{\ln n}{\eta T}+\frac{\eta L^2}{8}.',18.1)
par('<b>Proof.</b> Use the natural log of the sum of the unnormalized weights. Its increase per step is bounded by η times the mean cost plus η²L²/8. Indeed the second derivative in η of the log moment generating function is the variance under the tilted law, at most L²/4 by centering at the interval midpoint. Sum these bounds. The final log sum dominates η times the worst accumulated cost. Each exact minimum is at most V by averaging against the optimal mixture.')
par('Choosing η = √(8 ln n/T)/L for positive L gives excess at most the mean access error plus L√(ln n/(2T)). If all selected costs are shifted by the same threshold, the probabilities are unchanged. This permits an interpretation using violations of a proposed budget.',11.35,14.55,shade=True)
sub('Two different softmax operations')
par('Page 4 normalizes over legal labels for one input and minimizes an entropy-regularized cost exactly. Here we normalize over inputs to concentrate the search on accumulated errors. These choices face opposite directions. The bound above is the elementary exponential-weights argument. It requires access to a good response. A local refit alone supplies no certified e<sub>t</sub>.')
par('The actual search used a linear program for the adversarial weights. The interval proof on page 6 uses neither the convergence of those refits nor this online bound. The distinction matters when transferring a learning rule into a proof procedure.',11.25,14.45)
end()

start('18    /    The research program','What changed in the method')
par('The single swap makes three kinds of work distinguishable. Finding good tables is an optimization problem. Proving that some table works against every input is a problem of quantifiers. Running the resulting code is a separate task, with a separate cost.',11.8,15.2,shade=True)
sub('A finite stopping rule for the orbit objective')
par('Fix an invariant P. In a channel, group posterior labels by orbit. Each orbit gives a normalized component with a mean input law and three posterior entropies for X, A and Y. Their averages determine all three costs on page 2. The input law has eleven independent coordinates. Carathéodory thus retains at most fifteen orbits and at most thirty labels, keeping the costs unchanged. On zero-probability input rows add one fixed default label if needed. Each retained orbit is reweighted as a whole, preserving equivariance and its allowed orientations.')
par('This gives a compact finite search. Enumerate involutions and equivariant row supports on 31 labels. For each representative row of an input orbit round its probabilities to a common denominator b, and copy to the other row by the involution. A fixed input row can use only fixed labels. Round the masses of the seven input orbits in the same way. In each one-sided comparison the joint law changes by at most 31/b in total variation.')
eq(r'\left|B_{\rm orb}-B_{\rm grid}\right|\leq 6\left[h_2(31/b)+(31/b)\log(12\cdot31)\right]\quad(b\geq62).',14.3)
par('Indeed each displayed cost can be expanded using at most four entropy terms plus two for the final conditional entropy. Restrict the prior or the channel separately, as on page 10. The two small matrices provide a much more efficient lower certificate in this instance. The bound does not make the unrestricted switch optimum computable to a prescribed error.')
sub('What the next experiment must test')
par('<b>Single swap.</b> A substantial further improvement needs either a tighter accounting of the actual interval costs or a construction outside the bound on page 2. A possible first test is a joint update on two coordinates allowing the unresolved orientation of one label to be determined by the other. Its block states must be recovered consistently at both switches.')
par('<b>Broadcast.</b> Classify thresholds when boxes with several varying sides tie the fibers, when fiber degrees vary, or when a base weight vanishes. The proof on page 13 uses all three restrictions. The full operational dichotomy between linear and single-logarithm onset remains open.',11.2,14.35,shade=True)
end()

start('19    /    Reproduction guide','What to verify independently')
sub('The proof package')
par('<b>Upper bound.</b> The compressed JSON file stores integer weights. Normalize each probability row separately. Labels are numbered 0 to 9, with swaps (0,1) and (2,3). Pair rows list unequal ordered pairs lexicographically. The verifier checks equivariance, unique orientation in each orbit, and all affine inequalities on all twelve pairs. No symmetry is assumed for the reference tables in this check.')
par('For cell (i,j,d), put n = 2<super>d</super>. The u interval has endpoints i/(5n) and (i+1)/(5n). The w interval has endpoints j/(25n) – 1/25 and (j+1)/(25n) – 1/25. The verifier excludes overlaps of interiors by checking ancestor indices, and proves coverage by adding areas. It evaluates the ten coefficients on page 6 for each cell and pair. Off-square evaluations interpolate affine upper planes whose validity is needed only inside the square.')
par('<b>Lower bound.</b> The lower checker bisects the two simplexes on page 8. Powers of positive numbers are computed via base-two logs and powers of two. Repeated squaring with upward rounding bounds the normalized log. Successive integer square roots rounded up bound the binary fractional factors of the exponential. All final comparisons use rational arithmetic.')
par('<b>Discovery.</b> The full search used numerical constrained optimization of log references, refits against adversarial input laws, and linear programs for cell interpolation. The separate experiment learn.py illustrates the feedback step from scratch. It has no role in either certificate. The archive includes the final certificate and the checker. It omits the exploratory optimization history.')
sub('Sources   /   click a title')
base='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'MathSlop, Note 8. The Cost of Carrying a Choice. Switch converse and code, pp. 5–15.',base+'Transport.pdf')
ref(2,'MathSlop, Note 10. Structural Rigidity and Phase Transitions. List and broadcast models, pp. 2–14.',base+'Rigidity.pdf')
ref(3,'MathSlop, Note 6. Two Switches and a Storage Gap. Model and one-copy obstruction.',base+'Two-switches.pdf')
ref(4,'R. M. Gray and A. D. Wyner (1974). Source Coding for a Simple Network.','https://doi.org/10.1002/j.1538-7305.1974.tb02812.x')
ref(5,'S. Watanabe. Second-Order Region for Gray-Wyner Network. Type covering methods.','https://arxiv.org/abs/1508.04227')
ref(6,'M. Sion (1958). On general minimax theorems. Pacific Journal of Mathematics 8.','https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf')
ref(7,'A. Vaswani et al. (2017). Attention Is All You Need. Section 3.2.1.','https://arxiv.org/abs/1706.03762')
ref(8,'MathSlop, Learning Note 1. The Geometry of Learning. Fixed costs, ordered products and access.','https://github.com/jacobalansussman/mathslop/blob/d574f697648650ee9cafe43f8c3ae01073aa0097/papers/geometry-of-learning/Learning-geometry.pdf')
par('The script examples.py checks the projection modes, the incidence orbits on page 14 and rational bounds on the area improvement. For q = 1 it gives a strictly positive lower bound even before taking the limit.',11.15,14.15)
par('The link between residual correction and a spectrum of projections motivated the calculation on page 5. It describes a local refit under a fixed law. Neither a general convergence theorem for neural networks nor an equivalence between learning and mathematical proof follows.',11.2,14.35,shade=True)
end()
if page!=19:raise ValueError(page)
c.save()

