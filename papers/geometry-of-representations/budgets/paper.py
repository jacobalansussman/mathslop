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
out=Path('Two-switches.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Two Switches and a Storage Gap')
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
    text(x,28,'Two Switches and a Storage Gap',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    18'%page,9,'Helvetica-Bold',teal,True)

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


start('Note 06   /   The geometry of optimal representations','Two Switches and a Storage Gap')
par('Can two adjacent summaries coordinate their choices as efficiently in a real code as in a calculation on one random input? A four-stage example gives a negative answer for the relaxation of Note 3.',13.5,17.3)
par('<b>The example.</b> A device sees a color, a switch, another switch and a final color. There are four colors. The last color must differ from the first, with one twist. When both switches are on, first exchange colors 1 and 2 before applying the rule. No message arrives at the first step. One bit arrives at each of the other two steps.',12.1,15.6,shade=True)
table(['What the switches do together','One-copy prediction','True limiting rate'],[
 ['Leave all colors alone','log 3','log 3'],
 ['Exchange 1 and 2','log 3','Strictly above log 3'],
 ['Exchange 1 with 2 and 3 with 4','log 3','log 3']],[245,121,140],24)
par('Rates are bits of peak supplementary storage per trace. The true rate in the middle row is at least log 3 + 10<super>–13</super> and at most 1.656289. The small numerical margin proves strictness. Its size is a feature of the estimates. The actual excess is unknown.')
sub('What the proof has to rule out')
par('Failure of a short code would leave the possibility that grouping more inputs could remove the loss. We allow arbitrary joint encoding, including nonlinear rules, over any number of traces. Near equality forces two descriptions of a balanced split of the colors. Tracking those splits through the switches reveals a constraint that the one-copy calculation misses.')
par('<b>Pages 2–5</b> give the model, classification and a direct encoder.<br/><b>Pages 6–10</b> prove the converse for every block size by studying the possible splits themselves.<br/><b>Pages 11–13</b> classify the symmetries, quantify the separation and bound the true rate.<br/><b>Pages 14–16</b> solve a related budget question for the earlier three-color example.<br/><b>Pages 17–18</b> give reproducibility details, references and limits.')
par('AI-assisted research draft for independent review. The negative result concerns one precisely defined information bound. It leaves other possible finite descriptions of the optimal rate open.',11.2,14.3,shade=True)
end()

start('02   /   The experiment','Four observations and three messages')
par('Use N = 2k colors with k at least two. Switch B has r settings and switch C has s settings. Let r be positive and even and s positive. At each pair b,c fix a permutation P<sub>bc</sub> of the colors. A legal trace X = (A,B,C,D) satisfies one restriction.')
eq(r'D\ne P_{BC}(A).',18)
par('An offline encoder knows n legal traces. At time zero the receiver has the initial color word and a saved label. Each update uses only the current observation word, its label and a fresh packet. It must produce the next word and its new label. Codes are public. Earlier symbols disappear. The last label is empty. Every legal input must work.')
table(['Step','Packet choices per trace','Receiver must output'],[
 ['Initial color to B','r / 2','B and a label'],
 ['B to C','s','C and a label'],
 ['C to final color','k','D']],[168,153,185],23)
par('At block length n the packet counts are raised to the n-th power. Write K<sub>n</sub> for the smallest common label cap at times zero, one and two. Concatenation gives the limiting rate R = inf (log K<sub>n</sub>)/n. All logarithms are base two. A fixed initial color admits rs(N – 1) futures. Divide by the product of the packet counts to obtain')
eq(r'R\geq \rho=\log_2\frac{2(N-1)}{k}=\log_2\frac{N(N-1)}{k^2}.',16.4)
sub('Changing the names of the colors')
par('Distinguish a setting 0 for each switch. Permutations compose from right to left. Define')
eq(r'L_b=P_{00}^{-1}P_{b0},\quad M_c=P_{0c}^{-1},\quad g_{bc}=M_c P_{bc}L_b^{-1}.',16)
par('The normalized table g has identity first row and first column. Put a = L<sub>b</sub>A and d = M<sub>c</sub>D. The restriction becomes d different from g<sub>bc</sub>a. All relabelings are local at the time they are used. The first update recovers B before computing a. The last update still knows C when undoing the relabeling of D.')
par('Under the uniform law on the legal traces, B and C are independent uniform switches. Given b,c the pair (a,d) is uniform over N(N – 1) possibilities. In particular the starting color is independent of the switch pair, as is the final color separately.',11.15,14.4,shade=True)
end()

start('03   /   The proposed lower bound','What the one-copy calculation predicts')
par('For one random trace allow any jointly distributed finite states T<sub>1</sub>, T<sub>2</sub> given X. Each determines its visible observation. Set T<sub>0</sub> = A and T<sub>3</sub> = D. With A<sub>i</sub> denoting observation i, Note 3 [1] defines storage and transition costs')
eq(r'h_i=I(X;T_i\mid A_i),\qquad b_i=I(X;T_{i+1}\mid T_i).',16)
par('Write p<sub>i</sub> for the log packet counts on page 2. Charge an interval [u,v] the cost')
eq(r'F_{uv}=h_u+\sum_{i=u}^{v-1}(b_i-p_i).',16.5)
par('A weighted average uses a probability law λ on intervals. Let L be its infimum over these random states at a fixed input law. Note 3 shows that maximizing L over laws and prices lower bounds R. Its exact block formula replaces L by the infimum over block lengths of the corresponding deterministic entropy costs per copy.')
sub('Proposition 1. Every switch table gives the same prediction')
par('Given a trace, draw a uniform k-element set K containing a and excluding the pulled-back final color g<sub>bc</sub><super>–1</super>d. Set J = g<sub>bc</sub>K. Use (B,K) and (C,J) as the two states. For any law the two storage costs are at most')
eq(r'\log_2\binom{N}{k}-\log_2\binom{N-2}{k-1}=\rho.',16.6)
par('At the first step, once A and B are known only sets containing the specified a are possible. Hence')
eq(r'b_0\leq\log_2 r+\log_2\binom{N-1}{k-1}-\log_2\binom{N-2}{k-1}=p_0+\rho.',15.2)
par('Given the first state, C determines the second, so b<sub>1</sub> is at most log s. The final color has at most k choices given the second state. Thus every interval costs at most ρ.')
par('Conversely take the uniform law and the full interval. Conditioning the middle cost additionally on A only reduces it because A is a function of X. The final cost H(D | T<sub>2</sub>) can only fall when conditioned further on A and T<sub>1</sub>. The chain rule now bounds the sum of the three transition costs below by I(X; T<sub>1</sub>, T<sub>2</sub>, D | A) = H(X | A), since the states reveal B and C. Subtracting the packet credits leaves ρ. This is the full-interval case of the visible-history bound in [2].')
par('The resulting value is exactly ρ even if the order is changed to minimize the largest interval payment at each law. The calculation subtracts random-choice entropy separately at the two stages. Can one set of actual labels attain these savings?',11.1,14.3,shade=True)
end()

start('04   /   Main theorem','Which symmetries preserve the optimum?')
par('Let H be the group generated by the normalized permutations g<sub>bc</sub>. A balanced split is a division of the colors into two sets of size k. Call it preserved if each element of H either preserves both halves or interchanges them. The halves need no fixed orientation.')
sub('Theorem 2. Exact classification of equality')
par('The following three conditions are equivalent.')
par('<b>1.</b> The limiting zero-error storage rate equals ρ.<br/><b>2.</b> There is a probability distribution on preserved balanced splits that separates every distinct pair of colors with the same probability.<br/><b>3.</b> The group H is elementary abelian of exponent dividing two, acts freely on colors, and has either one orbit or an even number of orbits.',11.85,15.9,shade=True)
par('The trivial group is included. The group condition means that the permutations commute and square to the identity. Freeness means that no nonidentity group element fixes even a single color. An orbit is the set of colors reachable from a given color by these permutations.')
sub('The four-color picture')
def matchings():
    global y
    c.setFillColor(pale)
    c.rect(x,y-127,span,127,stroke=0,fill=1)
    for i,(pair,label) in enumerate([((1,2),'stays the same'),((1,3),'becomes split III'),((1,4),'becomes split II')]):
        mid=x+span*(i+.5)/3
        head=['Split I','Split II','Split III'][i]
        text(mid-fonts.stringWidth(head,'Helvetica-Bold',11)/2,y-18,head,11,'Helvetica-Bold',navy)
        for j in range(4):
            xx=mid+(j%2-.5)*39
            yy=y-42-(j//2)*35
            c.setFillColor(teal if j+1 in pair else rust)
            c.circle(xx,yy,14,fill=1,stroke=0)
            text(xx-3.2,yy-4,str(j+1),11,'Helvetica-Bold',white)
        text(mid-fonts.stringWidth(label,'Helvetica',10.5)/2,y-113,label,10.5,'Helvetica',navy)
    y-=137
matchings()
par('Effect of exchanging colors 1 and 2. Only split I survives. It cannot separate 1 from 2. By contrast, exchanging 1 with 2 and 3 with 4 simultaneously preserves all three splits. Their uniform distribution separates any two colors with probability 2/3.')
par('With binary switches only g<sub>11</sub> can be nonidentity. On four colors the good possibilities are the identity and the three double transpositions. The same list applies entry by entry to larger normalized switch tables on four colors, since these four permutations form a group.')
par('Proof map. Page 5 proves 2 implies 1. Pages 6–10 prove 1 implies 2. Page 11 proves the equivalence with 3. The argument distinguishes the existence of a compatible representation from the cost of computing one.',11.2,14.4,shade=True)
end()

start('05   /   Construction','One public list works for every input')
par('Suppose condition 2 holds. Each balanced split separates exactly k² unordered pairs. Counting pairs gives their common separation probability')
eq(r'p=\frac{k^2}{\binom{N}{2}}=\frac{k}{N-1},\qquad 1-\log_2 p=\rho.',16.5)
sub('Cover all strings of unequal pairs')
par('Draw one split per coordinate independently. For any two words differing everywhere, this separates them in every coordinate with probability p raised to n. Use')
eq(r'M=\left\lceil \frac{n\ln(N(N-1))+1}{p^n}\right\rceil',16)
par('independent entries. The probability of missing a fixed pair of words is at most exp(–M p<super>n</super>). There are (N(N – 1))<super>n</super> ordered pairs of words to consider, so a union bound gives a list covering all of them. Fix such a list and an orientation of each split. The choice of list is made before any input arrives.')
sub('Run the decoder')
par('<b>Initially.</b> The encoder chooses an index separating the two words a and g<super>–1</super>d, with the switch permutation applied coordinatewise. Express each B symbol as a bit and one of r/2 values. Save the bit word and the index. The first packet sends the remaining B values.')
par('<b>At B.</b> Recover B while the initial colors are visible. Replace the bit word by the side of each selected split containing the relabeled starting color a. Keep the list index. Send C directly in the next packet.')
par('<b>At C.</b> Both switches are available during this update. Flip each side bit exactly when g<sub>bc</sub> exchanges the two halves. The bits now identify the halves containing g<sub>bc</sub>a. The relabeled final colors are in the opposite halves. Save the updated side bits and the index.')
par('<b>At the end.</b> The last packet selects one of k colors in each opposite half. Undo M<sub>c</sub> to recover the required final color word.')
par('The cap is 2<super>n</super>M. Its normalized logarithm tends to ρ, matching the counting bound. The index survives all changes of representation. Only the orientation bits change.',11.15,14.35,shade=True)
sub('Polynomial time at a vanishing rate penalty')
par('For a fixed table use subblocks of length h = max(1, floor(log n)). In each round pick a split word covering the most uncovered pairs. Averaging over random words shows that it covers at least a fraction p raised to h of them, so the same list bound holds at length h. Enumerating all candidate words and pairs and repeating this many rounds costs only polynomial time in n. Use a separate list for the remainder. Charging O(log(h + 1)) extra bits per subblock gives a rate at most ρ + O(log log n / log n). The polynomial degree depends on the alphabet.',11.05,14.15)
end()

start('06   /   Converse, step 1','Near equality leaves little room for error')
par('Use n independent uniform legal traces. On pages 6–12 capital A,B,C,D denote entire words unless indexed. Let U and V be the actual full states at the two switches, including B and C respectively. The code can be taken deterministic. If a randomized finite-domain scheme succeeds with probability one on every input, one may fix its coins on the intersection of the success events.')
par('Write the normalized log label cap as ρ + ε. The packet constraints and the storage bound imply')
eq(r'H(U\mid A)\leq n\log_2(r/2)+n(\rho+\varepsilon),\quad H(V\mid U)\leq n\log_2 s,\quad H(D\mid V)\leq n\log_2 k.',13.6)
eq(r'H(U)\leq n(\log_2 r+\rho+\varepsilon),\qquad H(V)\leq n(\log_2 s+\rho+\varepsilon).',15.1)
par('The words (A,U,V,D) determine (A,B,C,D) and conversely. Thus the sum of the first three conditional entropies exceeds H(B,C,D | A) = n log(rs(N – 1)) by the nonnegative quantity')
eq(r'\Delta=I(A;V\mid U)+I(D;A,U\mid V)\leq n\varepsilon.',16.2)
par('Also H(A | U) = H(A) + H(U | A) – H(U). Use H(U | A) + H(D | V) at least n log(r(N – 1)), obtained by subtracting the middle packet cap. It follows that')
eq(r'H(A\mid U)+H(D\mid V)\geq n(2\log_2 k-\varepsilon).',16)
sub('Inspect one coordinate without assuming independence of the code')
par('Use a<sub>i</sub> and d<sub>i</sub> for the relabeled colors at coordinate i. Entire relabeled words are a and d. The relabelings are invertible given U on the left and V on the right. Define local predictions and the fuller conditioning information by')
eq(r'p_i={\cal L}(a_i\mid U,a_{<i}),\quad q_i={\cal L}(d_i\mid V,d_{<i}),\quad W_i=(U,V,a_{<i},d_{<i}).',14.2)
par('Let E denote expectation including a uniformly chosen coordinate i. By expansion of cross-entropy,')
eq(r'\mathrm{E}\,D_{\rm KL}\!\left({\cal L}(a_i,d_i\mid W_i)\,\Vert\,p_i\otimes q_i\right)=\Delta/n.',15.6)
par('Indeed the two marginal log losses sum to H(A | U) + H(D | V). Subtract H(A,D | U,V) and apply the chain rule. The mean of H(p<sub>i</sub>) + H(q<sub>i</sub>) is at least 2 log k – ε. These are simultaneous bounds on the same two predictors.',11.1,14.2,shade=True)
end()

start('07   /   Converse, step 2','The predictors must select opposite halves')
par('The actual pair never lies on the forbidden matching. The product prediction assigns that matching probability')
eq(r'w_i=\sum_{x=1}^N p_i(x)q_i(g_{B_i C_i}x).',17)
par('Grouping the two outcomes legal and forbidden gives a divergence at least –log(1 – w<sub>i</sub>). Since –ln(1 – w) is at least w, page 6 yields E w<sub>i</sub> at most ε ln 2.')
sub('Lemma 3. Stability of the largest legal rectangle')
par('Consider any sequence of codes with ε tending to zero and fixed alphabets. Let K<sub>i</sub> consist of the k most likely colors of p<sub>i</sub> and let T<sub>i</sub> be the complement of the k most likely colors of q<sub>i</sub>. Break ties by a fixed ordering. Put J<sub>i</sub> = g<sub>B_i C_i</sub>K<sub>i</sub>. Then the following mean probabilities tend to zero.')
eq(r'\Pr(T_i\ne J_i),\qquad \Pr(a_i\notin K_i),\qquad \Pr(d_i\in J_i).',15.7)
par('<b>Proof.</b> The predictors are points in two compact simplexes. Along any subsequence take a further weak limit of their joint law with the two switch settings. By continuity and the bound on w, the limiting product predictors give no mass to forbidden pairs. Their supports after alignment are disjoint. If their sizes are x and y then')
eq(r'H(p)+H(q)\leq\log_2(xy)\leq2\log_2 k,\qquad x+y\leq 2k.',16)
par('Equality requires two uniform distributions on complementary sets of size k. The limiting mean entropy meets the upper bound by page 6. Therefore equality holds almost surely. At every such pair there is a strict separation between the k-th largest mass and the next one. The chosen halves are locally constant there, so the mismatch probability tends to zero.')
par('The mean mass outside each predicted top half is the actual mean prediction error for that half. This follows by conditioning on the information that defined each predictor. Those masses tend to zero by continuity. Replacing T by J costs at most the mismatch probability. The argument applies to every subsequence.')
par('The histories in the predictors are analytical tools. No decoder is granted extra observations. The next step shows that the resulting sequences of sets are almost determined by the actual states, in entropy per trace.',11.15,14.35,shade=True)
end()

start('08   /   Converse, step 3','Moving from colors to the sets of colors')
par('Let K,T,J now denote the words of sets on page 7. The word K is determined by (U,A) and T by (V,D). J is exactly gK, so it is known from K and the two visible switch words. If z is the mean mismatch probability of T and J, define')
eq(r'f=h_2(z)+z\log_2\left(\binom{N}{k}-1\right).',16.8)
par('Here h<sub>2</sub> is binary entropy. A mismatch flag and the remaining alternatives give H(T | J) and H(J | T) at most nf, by subadditivity and concavity. Both vanish per trace in the limit.')
sub('The same label must carry nearly all of its predicted sets')
eq(r'H(K\mid U)\leq n(\varepsilon+f),\qquad H(J\mid V)\leq n(\varepsilon+2f).',15.5)
par('For the first inequality, I(K ; V,D | U) is at most I(A ; V,D | U), which is at most Δ by expanding the two terms on page 6. Given U,V,D the right predictor T is known and inverting g leaves at most nf bits of uncertainty about K. For the second inequality first bound H(T | V) by Δ + nf using (U,A), then add H(J | T).')
sub('The two switches must each look uniform from the other side')
par('Use E = (B,C,K) as a word of edge symbols, equivalently (B,C,J). A roman E preceding a quantity denotes expectation. Let w bound both mean membership errors of page 7, taking w at most 1/2 for sufficiently small ε. Given E, the correct half on each side is known up to these errors. Thus')
eq(r'H(A,D\mid E)\leq n(2\log_2 k+2h_2(w)),\qquad H(K\mid B,C)\geq n(\rho-2h_2(w)).',14)
par('The second bound follows because K is a deterministic function of the trace and H(A,D | B,C) = n log(N(N – 1)). On the other hand, H(K | B) is at most n(ρ + 2ε + f) by the label cap and the first inequality above. The corresponding bound for J given C has 2f instead. Consequently')
eq(r'\frac{I(C;K\mid B)+I(B;J\mid C)}{n}\leq d_0=4\varepsilon+3f+4h_2(w).',15.5)
par('We will also need the reverse estimate H(A,D | E)/n at least 2 log k – 2ε – f. Subtract the upper bound for H(K | B) from log(N(N – 1)) per trace. In particular both the left and right descriptions of the sets exhaust essentially the same storage budget.',11.1,14.2,shade=True)
end()

start('09   /   Converse, step 4','A graph on possible representations')
par('Build a bipartite graph with left vertices (b,K) and right vertices (c,J), where K and J range over all k-element sets. For each triple e = (b,c,K) draw the edge')
eq(r'(b,K)\ \longleftrightarrow\ (c,g_{bc}K).',17)
par('Left degree is s and right degree is r. Because the first row and column are identities, each component corresponds to one orbit of k-sets under H. Indeed at the zero settings one can move unchanged to any desired row or column. Traversing a nonzero cell and returning through zero settings applies its generator. Reverse paths apply inverses. An orbit of size l therefore gives rs l edges.')
sub('Lemma 4. Entropy within a component')
par('Let G be the word of components of the edges E, and let M be the maximum component edge count. With |G<sub>i</sub>| denoting its edge count,')
eq(r'H(E\mid G)\ \geq\ \sum_i \mathrm{E}\log_2 |G_i|-nM^2d_0.',16.6)
par('<b>One edge.</b> Fix any law p on the edges of one component of size m. Its left deficit d<sub>L</sub> is log s minus the entropy of the column given the left vertex. Equivalently this is the divergence from p to the law obtained by averaging p on each left star. Define d<sub>R</sub> analogously. Pinsker’s inequality bounds the sum of absolute changes in the two averaging operations, both starting at p, by')
eq(r'\sqrt{2\ln 2\,d_L}+\sqrt{2\ln 2\,d_R}\ \leq\ 2\sqrt{\ln 2\,(d_L+d_R)}.',15.7)
par('Follow a shortest path of adjacent edges from a maximum to a minimum mass. At each shared vertex the mass difference is bounded by the two deviations from that vertex average. A shortest path uses each shared vertex at most once, so the range is at most the displayed bound. Using ln x at most x – 1 and variance at most range squared over four gives')
eq(r'\log_2 m-H(p)\leq\frac{m}{\ln 2}\sum_e(p_e-1/m)^2\leq m^2(d_L+d_R).',15.2)
par('<b>Many edges.</b> Apply this result conditionally on G and the earlier edges. The sum of the left deficits is at most n log s – H(C | B,K), since conditioning further on the entire left word gives the chain rule for C and already determines G. Similarly the right deficits sum to at most n log r – H(B | C,J). Page 8 bounds their sum, proving the lemma.',11.1,14.25,shade=True)
end()

start('10   /   Converse, step 5','When an orbit loses information')
par('For a component o with orbit size l, each of its edges (b,c,K) permits a rectangle of relabeled color pairs')
eq(r'K\times(g_{bc}K)^c.',17)
par('Here the superscript denotes a set complement. Each rectangle has k² entries. Let N<sub>o</sub> count the union of the legal quadruples contributed by the edges in this component, retaining b,c. Then N<sub>o</sub> is at most |o|k². Define its loss by')
eq(r'\gamma_o=\log_2\left(|o|k^2/N_o\right).',17)
par('Two distinct, noncomplementary k-sets intersect, as do their complements. Thus their rectangles overlap for the same b,c. The loss is zero precisely when every set in the orbit is equal to the starting set or its complement. Those are exactly the preserved splits.')
sub('An entropy comparison that survives repetitions')
par('Since E is a deterministic function of the input and G a function of E, we have H(X<super>n</super> | G) = H(E | G) + H(A,D | E). The lower estimates on pages 8 and 9 apply. For an upper bound, flag any coordinate where either membership test fails. The mean flag probability is at most 2w. Without a flag there are at most N<sub>o</sub> choices given the component. With a flag there are at most rsN(N – 1), at most four times N<sub>o</sub>. For w at most 1/4 this gives')
eq(r'\frac{1}{n}\sum_i\mathrm{E}\,\gamma_{G_i}\leq M^2 d_0+2\varepsilon+f+h_2(2w)+4w.',16)
par('Therefore, along any sequence approaching ρ, the chance of a positive-loss component at a uniform coordinate tends to zero. The graph is fixed and finite.')
sub('Extract the required distribution')
par('Take a subsequential limit of the law of one uniformly selected coordinate with its edge. In this limit membership always holds. Conditional entropy of the two colors given the edge is at least 2 log k by page 8, since this single-coordinate entropy dominates H(A,D | E)/n. It is also at most 2 log k by membership. Each positive edge thus carries a uniform rectangle.')
par('Condition on b = c = 0. The color pair is uniform on all ordered unequal pairs. Its mixture of uniform rectangles gives probability k²/(N(N – 1)) that a drawn K contains a specified first color and excludes a specified second color. Add the reverse orientation. The resulting split separates all distinct pairs equally often. Only preserved splits occur. This proves condition 2 of Theorem 2.',11.15,14.35,shade=True)
end()

start('11   /   Classifying the symmetry','A group test for the existence of a code')
sub('From a distribution of splits to a group action')
par('Give each preserved split a sign vector v with k entries +1 and k entries –1. Either orientation gives the same outer product. Condition 2 fixes the matrix of correlations between signs. Writing 1 for the all-ones column, we obtain')
eq(r'\mathrm{E}\,vv^{\mathrm{T}}=\frac{N}{N-1}I-\frac{1}{N-1}\mathbf{1}\mathbf{1}^{\mathrm{T}}.',17)
par('Indeed the diagonal is one and each off-diagonal is one minus twice the separation probability on page 5. In particular the sign vectors of positive weight span the whole zero-sum subspace. Every group element sends each such vector to itself or its negative. Adjoin the constant vector. We have a spanning family of simultaneous eigenvectors with eigenvalues ±1. The group elements therefore commute and square to the identity.')
par('If a permutation has a fixed color, its eigenvalue on each sign vector must be +1 by inspecting that coordinate. It is then the identity on a spanning set. This proves freeness. Every color orbit has the same size h = |H|. Suppose there are m = N/h orbits. A sign vector flipped by some permutation sums to zero within each orbit. An invariant one is constant on each orbit.')
par('If m is odd and greater than one, no balanced invariant sign vector exists. The other sign vectors cannot span the nonzero, zero-sum vectors constant on each orbit. This excludes precisely the extra parity obstruction in condition 3.')
sub('From the group back to a distribution')
par('Identify the colors with pairs (j,x), where j labels an orbit and x is an element of H. Choose a base color in each orbit. Freeness identifies each element with a distinct translate. Write H as a vector space over the two-element field and use its h sign characters, the functions taking values ±1 obtained by exponentiating linear forms with base –1.')
par('Give each nonconstant character probability m/(N – 1). Multiply its values by independent fair signs on the different orbits. With the remaining probability (m – 1)/(N – 1), take a uniform balanced assignment of signs to the m orbits. Omit this last branch when m = 1. All results are balanced splits preserved by H.')
par('On two distinct colors of the same orbit, the nonconstant character products sum to –1. The mean sign product is therefore (–m + m – 1)/(N – 1). On different orbits only the constant-character branch contributes, with conditional mean –1/(m – 1). Both give –1/(N – 1), as required. This completes Theorem 2.',11.1,14.3,shade=True)
end()

start('12   /   Making the contradiction explicit','A positive margin for every block length')
par('Take N = 4 and r = s = 2. Let g<sub>11</sub> be any permutation outside the four good cases. Suppose a block code has ε at most 10<super>–13</super>. We give all numerical estimates with spare room. The function constants() in check.py verifies the rational comparisons.')
sub('A quantitative version of page 7')
par('Put θ = 1/256. Call a mass high if it is at least θ. Except with probability β at most ε/θ², the high sets of p and the pulled-back q are disjoint, since any overlap contributes at least θ² to the forbidden probability. If they are disjoint but their sizes are not both two, the product of their sizes is at most three. Each predictor has tail at most 3θ outside its high set. The entropy sum is then bounded by')
eq(r'\log_2 3+2\left[h_2(3\theta)+6\theta\right]<2-0.18.',15.7)
par('If the high sets are disjoint and have size two, each tail is at most the forbidden probability divided by θ, since the other predictor has high mass there. Each entropy is at most one plus the binary entropy of its tail. Extend these tails by zero off this event. Their means are at most ε/θ. In the overlap event use the trivial sum bound four.')
par('The lower mean entropy 2 – ε therefore bounds the probability of being outside the disjoint two-by-two case by')
eq(r'B=\frac{\varepsilon}{\theta^2}+\frac{\varepsilon+2\varepsilon/\theta^2+2h_2(\varepsilon/\theta)}{0.18}.',16)
par('The mismatch probability z is at most B. The unconditional top-half error of either predictor is its mean tail, at most B + ε/θ. Moving from the right prediction T to the transported set J can add at most B. Thus w = 2B + ε/θ suffices for both membership errors. No independence of the error events is assumed.')
sub('Convert these estimates to bits')
par('Use h<sub>2</sub>(x) at most x log(3/x) for positive x. At ε at most 10<super>–13</super>, we have B below 10<super>–7</super> and w below twice that. Thus f is at most 28 times 10<super>–7</super>, and h<sub>2</sub>(w) at most 48 times 10<super>–7</super>. The sum d<sub>0</sub> on page 8 is below 0.00003. In particular the whole error estimate survives the factor M² on page 10.',11.1,14.3,shade=True)
end()

start('13   /   The four-color example','How large could the actual penalty be?')
sub('Finish the numerical lower bound')
par('The graph has 24 edges in total, so M is at most 24. A positive-loss component has at least one overlapping rectangle entry at each switch pair, out of at most 24 entries counted with multiplicity there. Its loss is at least log(24/23), greater than 1/18.')
par('A bad permutation preserves at most one of the three balanced splits. Indeed, fixing two would fix all three, and the image of color 1 would then determine the images of its three partners. These four possibilities already occur in the good group. Fix that split, or any one if none survives. With probability 1/3 the two unequal colors a and g<super>–1</super>d lie on the same side of it. If both membership tests pass, their selected split must then belong to a positive-loss component. The lower and upper bounds on the mean component loss are incompatible.')
eq(r'\frac{1/3-2w}{18}\ \leq\ \mathrm{E}\,\gamma_{G_i}\ \leq\ 24^2 d_0+2\varepsilon+f+h_2(2w)+4w.',15.4)
par('The left side exceeds 0.018. The right side is below 0.018 by page 12. Thus every actual code has ε greater than 10<super>–13</super>, and the limiting rate is at least log 3 plus this constant. This bound establishes a positive margin. It does not predict the size of the actual gap.')
sub('A universal upper bound for the binary switches')
par('Write <i>l</i> for log 3. Save all B bits initially. Divide coordinates into three types of fractions a, b and c. For type a, retain the relabeled first color after decoding B. For type b, preload the index of the pulled-back last color among the three alternatives to the relabeled first color. Decode that index once B is available and retain the pulled-back color. For type c retain nothing. At the middle step send all C bits. Apply g to the retained colors while both switches are known. Undo the final relabeling when delivering D.')
par('The last packet needs log 3 bits per type a, zero per type b and two per type c. The initial storage is 1 + b <i>l</i> and intermediate storage is 2(a + b). Set')
eq(r'c=\frac{2-\ell}{4-\ell},\qquad a=\frac{1-2c}{\ell},\qquad b=1-a-c,\qquad R\leq\frac{4}{4-\ell}<1.656289.',15)
par('Round the counts of types a and c downward and assign the remainder to b. The last packet still fits by counting joint choices. The initial rate increases by at most a vanishing amount. For a single trace four labels suffice by carrying B and one bit of D initially. Three labels fail since each B value needs two labels to cover six possible (C,D) pairs.',11.05,14.3,shade=True)
end()

start('14   /   A separate three-stage result','Where does compatibility cost the most?')
par('Return to three observations (U,M,V). The endpoints are unequal colors from q choices with q at least three. Every middle symbol from an alphabet of size t is allowed. The two packets have rates u and v. For real rates use the integer parts of 2 raised to nu and nv as block capacities. The rate exists by concatenation. The argument below first uses integer packet alphabets. The last paragraph justifies real rates.')
eq(r'H=\log_2 q,\quad D=\log_2(q-1),\quad I=H-D,\quad x=\log_2 t-u,\quad y=H-v.',15.5)
par('The largest interval count after packet credits is R<sub>0</sub> = max(0, x, y, x + y – I). Under the uniform law, M is independent of (U,V) and the endpoints have mutual information I. This law is worst by transitivity, using [1, p. 14]. For a random description T of the pair define the three tension coordinates of [4], with the first two ordered here as follows.')
eq(r'a=I(V;T\mid U),\qquad b=I(U;T\mid V),\qquad c=I(U;V\mid T).',15.8)
eq(r'm=I(U,V;T)=I+a+b-c.',16.3)
sub('Theorem 5. An exact rate and the largest excess')
eq(r'R=\min_T\max\{0,x+a,y+b,x+y-I+c\}.',17)
par('<b>Proof.</b> The exact three-stage formula [1, pp. 6–8, 14] initially adds m to this maximum. Indeed the middle storage costs m, and the transitions net of packet credits cost x + a and H(V | T) – v. Adding the second transition to m or to x + a gives y + b or x + y – I + c. Include the independent middle symbol in T if it is used to choose the channel. Conversely any such channel can ignore M. The minima exist by preserving the prior and three posterior entropies with at most q(q – 1) + 3 outputs.')
par('Let W be the displayed maximum for a fixed T. If m exceeds W, reveal T with independent probability W/m and otherwise erase it. Include the flag. Now m becomes W, a and b decrease weakly, and c increases by at most m – W since I – c is at most m. This fits the slack because')
eq(r'm+(x+y-I+c)=(x+a)+(y+b)\leq 2W.',15.5)
par('In particular, R – R<sub>0</sub> is at most the minimum over T of max(a,b,c). At x = y = I the three nonzero interval terms all tie, so equality holds. This budget is feasible with t = q and q – 1 choices for each packet. For a fixed smaller t the balanced point need not be feasible.',11.25,14.4,shade=True)
par('For real rates group h positions into one symbol with rounded-down packet sizes. The grouped optimum per position differs from the true rate by at most 2/h. Indeed over n groups one can carry at most n missing bits per packet from the start. The grouped formula reduces to the individual formula at the rounded rates by using product channels in one direction and a uniform coordinate with all earlier pairs in the other, as on page 16. This preserves normalized m by the chain rule. The normalized conditional marginal entropies can only decrease, so a and b can only decrease, and hence c also, by the identity for m. Let h grow and use continuity.',10.9,14.0)
end()

start('15   /   The full range of budgets','Exactly when the interval count suffices')
par('Let η = I/H. Select any branch attaining the largest interval count R<sub>0</sub>. Apply its test below. At ties all applicable tests give the same answer. The description covers negative x or y as well, corresponding to packets that exceed the size of a visible alphabet.')
table(['Largest term','Criterion for equality R = R0'],[
 ['0','Always'],
 ['x','y at most the product of eta and x'],
 ['y','x at most the product of eta and y'],
 ['x + y – I','A mixture of rectangle sizes passes the test below']],[158,348],24)
sub('One transition determines the cost')
par('If zero dominates, take T constant. If x dominates, equality in the original formula including m forces a = 0 and m at most x. Thus T depends only on U, in the sense that T and V are conditionally independent given U. Also m = I(U;T). The whole interval requires y at most I – c = I(V;T).')
par('Given U, the color V is uniform over all other colors. The relative entropy contraction coefficient of this channel at the uniform law is η by Gu and Polyanskiy [5, Prop. 32]. Apply their bound to each conditional law of U given T and average. This gives')
eq(r'y\leq I(V;T)\leq\eta I(U;T)\leq\eta x.',16.5)
par('Conversely reveal U with independent probability min(1,x/H) and include the flag. This yields m at most x and I(V;T) = min(I,ηx), at least y since x dominates. The whole interval thus fits, and y + b fits because b = m – I(V;T). The y branch follows by interchanging U and V in Theorem 5 and in the formula including m.')
sub('The entire interval determines the cost')
par('Here x and y are each at least I. In Theorem 5 we need c = 0. Conditional on each T, the two colors must then be independent. Their supports are disjoint because equality of the colors is forbidden. Now a = D – H(V | T) and b = D – H(U | T), so the remaining requirements are H(U | T) at least H – x and H(V | T) at least H – y.')
eq(r'\exists\ (s_1,s_2)\in\mathrm{conv}\{(\log_2 j,\log_2(q-j)):1\leq j<q\},\quad s_1\geq H-x,\quad s_2\geq H-y.',13.8)
par('This test is necessary by bounding each entropy by the log of its support size and enlarging to complementary sets. For sufficiency take uniform independent colors on the selected sets, and average over all simultaneous relabelings. This reproduces the uniform unequal-pair law. Include the chosen sets in T. The resulting conditional entropies are exactly the two mixture coordinates.',11.2,14.35,shade=True)
end()

start('16   /   Reading the budget diagram','Three colors give a triangle of strict loss')
par('For q = 3 the two rectangle points are (0,1) and (1,0). Within the square shown below, the whole-interval test is x + y at least H + I. The other two boundaries are y = ηx and x = ηy. All three boundary lines bounding the peach triangle belong to the equality region.')
def triangle():
    global y
    from math import log2
    L=log2(3)
    I=L-1
    side=226
    X=x+26
    Y=y-side-11
    u=X+side
    v=Y+side
    d=side*I/L
    def pt(a,b):
        return X+side*a/L,Y+side*b/L
    c.setFillColor(pale)
    c.setStrokeColor(edge)
    c.setLineWidth(1)
    c.rect(X,Y,side,side,stroke=1,fill=1)
    p=c.beginPath()
    p.moveTo(X,Y)
    p.lineTo(u,Y+d)
    p.lineTo(X+d,v)
    p.close()
    c.setFillColor(HexColor('#FBE3D3'))
    c.setStrokeColor(teal)
    c.setLineWidth(1.35)
    c.drawPath(p,stroke=1,fill=1)
    c.setStrokeColor(muted)
    c.setLineWidth(.65)
    c.setDash(2,3)
    c.line(X,Y+d,u,Y+d)
    c.line(X+d,Y,X+d,v)
    c.setDash()
    for a,tag in [(0,'0'),(d,'I'),(side,'H')]:
        text(X+a-3,Y-15,tag,10,'Helvetica-Bold',navy)
        text(X-9,Y+a-3,tag,10,'Helvetica-Bold',navy,True)
    text(u+10,Y-3,'x',11,'Helvetica-Bold',navy)
    text(X-3,v+10,'y',11,'Helvetica-Bold',navy)
    for a,b,tag in [(I,I,'A'),(1,I,'B'),(1,0,'C')]:
        ax,ay=pt(a,b)
        c.setFillColor(navy)
        c.circle(ax,ay,3.4,stroke=0,fill=1)
        text(ax+5,ay+5,tag,10,'Helvetica-Bold',navy)
    for tx,ty,tag,col in [(12,151,'Exact',teal),(153,15,'Exact',teal),(166,186,'Exact',teal),(93,115,'Extra cost',rust)]:
        text(X+tx,Y+ty,tag,11,'Helvetica-Bold',col)
    xx=x+285
    for i,(tag,one,two) in enumerate([('A     Highest extra cost','Two packets of one bit each','with three middle symbols.'),
                                     ('B     Earlier example','A free binary middle symbol','and packets of zero and one bit.'),
                                     ('C     A larger last packet','Same as B with log 3 bits at','the last step. One saved bit fits.')]):
        yy=v-18-i*64
        text(xx,yy,tag,11,'Helvetica-Bold',navy)
        text(xx,yy-16,one,10.5,'Helvetica',muted)
        text(xx,yy-30,two,10.5,'Helvetica',muted)
    text(xx,Y+12,'H = log 3      I = H – 1      eta = I / H',10,'Helvetica-Bold',teal)
    y=Y-28
triangle()
par('At B, Note 5 [2] bounds the additional cost between 0.10358757 and 0.10358758 bits. Hold x = 1 and increase the final packet rate v. The penalty disappears exactly at v = H – η, about 1.216 bits, before reaching C. With integer packet alphabets, three choices suffice.')
sub('The maximum penalty lies between 0.21470094 and 0.21470097 bits')
par('At A, impose H(V | T) at most one using the last-packet form of the three-stage formula [1, p. 14]. Put J = H(U,V | T) and M<sub>1</sub> = H(U | T). The objective is max(H + 1 – J, I + 1 – J + M<sub>1</sub>). This is precisely the per-pair optimization in [2, Prop. 5, Case II] after reducing its two independent pairs to one.')
par('Indeed independent copies of any single-pair channel give the same per-pair costs. Conversely choose a random pair index and include it, the two-pair auxiliary and earlier pairs in the new description. The chain rule preserves normalized J. Conditioning on complete earlier pairs can only decrease the two normalized marginal entropies. Thus the two optima agree. Halve the enclosure on page 12 of [2] and subtract I to get the stated interval.',11.15,14.3,shade=True)
end()

start('17   /   Reproducibility','A fast decision and finite checks')
sub('Decide equality without enumerating all splits')
par('Normalize the table. Reject a generator that fails to square to the identity, or a pair that fails to commute. There are at most rs generators and the pair tests take O((rs)²N) elementary operations on color labels. Start the subgroup with the identity. Each new generator outside the subgroup doubles its size. Check every new permutation for fixed colors.')
par('A free action on N colors has group size at most N, since all translates of one color are distinct. Every extension begins with at most N permutations, and the total number generated before termination is at most 2N. A list with direct permutation comparisons already gives a polynomial algorithm. Finally divide N by the group size and check the orbit count. Constructing the encoder has a separate complexity bound on page 5.')
par('<b>Why the last check matters.</b> The six-color switch (12)(34)(56) generates a free group of order two. The three orbits violate the parity condition. The preserved sign vectors span only three dimensions out of the required five. An order test and a fixed-point test alone would both pass.',11.3,14.55,shade=True)
sub('What the accompanying program checks')
r=R['four']
d=R['codes']
g=R['group_checks']
table(['Computation','Count','Scope'],[
 ['Raw switch tables',f"{r['tables']:,}",'All four-color binary switch tables'],
 ['Attain the bound',f"{r['good_raw']:,}",'Four of 24 normalized permutations'],
 ['One-copy choices',f"{r['one_copy_choices']:,}",'Two per normalized legal trace'],
 ['One generator',sum(g['single_generator_types'].values()),'All cycle types for N = 4, 6, 8, 10, 12'],
 ['Two generators',sum(g['two_generators'].values()),'Seeded examples and explicit actions'],
 ['Decoded blocks',f"{d['exhaustive']:,}",'All good normalized cases, n = 1, 2, 3'],
 ['Additional decodings',d['raw_relabelings'],'Relabeled good cases, n = 4']
 ],[160,78,268],22)
par('The comparison enumerates balanced splits, computes their exact rational sign rank and checks rational weights in the positive cases. Greedy covering lists have sizes '+', '.join(str(t) for t in d['cover_sizes'].values())+' for lengths one through seven. These are examples of the subblock method on page 5. The lists need not be shortest.')
par('Run <font name="Courier" size="10">python3 check.py</font> in the budgets directory and compare with results.json. The program uses integer and rational comparisons for the contradiction on pages 12–13. The displayed decimal reference rates in the output are for convenience. The finite runs test the constructions and calculations. The argument for unbounded block lengths is analytic.',11.15,14.25,shade=True)
end()

start('18   /   Implications and sources','What changes for the research program?')
sub('The random-state lower bound can miss an unbounded number of bits')
par('Group t independent positions into a single alphabet symbol, with all legal combinations allowed and packet alphabet sizes raised to t. Any code on n grouped symbols is exactly a code on tn original positions. By convergence of the original rates, the grouped limiting cost is tR.')
par('For the one-copy calculation draw each set independently conditional on its own trace. The support counts and conditional choice counts of page 3 multiply even for correlated input laws, and the uniform full interval still gives equality. The prediction is therefore tρ. For the bad four-color switch, the additive gap is at least t times 10<super>–13</super>. This scales the alphabet. It gives no growing ratio.')
par('By the exact price formula of [1], a strict gap also implies that some input law and some weights on intervals yield a strict difference between the one-copy lower bound and the infimum of deterministic block costs. The exact block formula itself survives this example.')
sub('How the two directions met')
par('From above, trace counting fixes a target. Near that target, entropy forces local predictors to identify balanced splits. The next objects to examine are those splits and how they can move through the switches. A connected component with overlapping rectangles loses choices. From below, a distribution on the surviving splits gives a covering list, and one list index can persist across the entire computation.')
par('<b>Open problem.</b> Determine the exact rate for the single transposition on four colors. A useful intermediate goal is a computable correction to the random-state lower bound that charges for transporting correlated choices and that vanishes for the tables classified as attainable. Other finite formulas may still be exact. The argument does not establish a general obstruction to all one-copy descriptions.',11.35,14.5,shade=True)
sub('Sources and context')
base='https://github.com/jacobalansussman/mathslop/blob/main/papers/geometry-of-representations/'
ref(1,'MathSlop. Compression strategies in sequence. Note 3, pp. 2–8 and 14.',base+'Strategies-in-sequence.pdf')
ref(2,'MathSlop. When Interval Counts Suffice. Note 5, pp. 2–6 and 9–12.',base+'When-intervals-suffice.pdf')
ref(3,'MathSlop. When do local compressions compose? Note 2, pp. 7–11. Three-stage model.',base+'When-compressions-compose.pdf')
ref(4,'V. M. Prabhakaran and M. M. Prabhakaran. Assisted Common Information. arXiv 1206.1282.','https://arxiv.org/abs/1206.1282')
ref(5,'Y. Gu and Y. Polyanskiy. Non-linear Log-Sobolev inequalities for the Potts semigroup. Prop. 32.','https://arxiv.org/pdf/2005.05444#page=35')
ref(6,'V. Harangi, X. Niu and B. Bai. Conditional graph entropy as an alternating minimization problem.','https://arxiv.org/abs/2209.00283')
y-=4
par('The references are clickable. Reference [6] offers context on a related compression problem. No claim of priority or independent formal verification is made.',10.9,13.8)
end()
if page!=18:
    raise ValueError(page)
c.save()
