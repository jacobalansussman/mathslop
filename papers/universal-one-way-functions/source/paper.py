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
out=Path('Symmetry-and-universality.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('Symmetry in a universal one-way function')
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
    text(x,755,'MATHSLOP     /     RECURSIVE ATG',9,'Helvetica-Bold',teal)
    text(x+span,755,'RESEARCH DRAFT     /     22 DEC 2026',9,'Helvetica-Bold',muted,True)
    rule(744)
    text(x,718,section.upper(),10,'Helvetica-Bold',rust)
    z=25 if page>1 else 26
    if fonts.stringWidth(title,'Times-Bold',z)>span:
        raise ValueError(title)
    text(x,685,title,z,'Times-Bold',navy)
    y=670
    rule(46)
    text(x,28,'Symmetry in a universal one-way function',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    07'%page,9,'Helvetica-Bold',teal,True)

def end():
    print('page',page,'bottom',round(y))
    if y < 40: print('OVERFLOW')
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
    if w>span: raise ValueError(tex)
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

start('01   /   Main results','Symmetry in a universal one-way function')
par('Can a universal construction spend its input budget on genuinely different computations? We study this question for a family of finite programs with a work tape. We remove redundant descriptions by recursively matching states, then allocate independent input blocks to the remaining representatives.',13,17)
par('<b>Result.</b> The construction is asymptotically one-way if any one-way function exists. Its forward evaluator uses linear total simulated time and admits a linear word-RAM implementation. The proof relativizes. It supplies no deployment parameters and leaves Trevisan’s question open.',shade=True)
sub('What the symmetry removes')
par('A state that consumes four fresh bits has 16 possible labels. With four possible destinations, its labelled transition table has 4<super>16</super> possible settings. The multiset of destinations has only 969 settings. We prove that these identifications remain valid across loops, even when future reads depend on earlier labels. This count applies to a single row. In the full two-state experiment, reducing one row can create further matches in later rounds.')
table(['Scope','Before','After','Equivalence used'],[
['One four-bit row','4,294,967,296','969','Label permutations'],
['Two states, reads up to two bits','7,744','4,054','Recursive refinement'],
['Separating family, four tags','256','256','All input and output permutations']],[166,88,55,197])
sub('What even global relabelling leaves behind')
par('For every power of two r at least two, we give r<super>r</super> programs with fewer than 12r states. Their output probability lists are all different even after sorting. Relabelling the entire input and output spaces cannot merge any pair. The difference also survives tensoring both sides with the same independent distribution. The example is a counting result about representations. It makes no claim of computational hardness.')
sub('Why this matters for the proposed method')
par('The recursion acts on the transition rules themselves. Higher-order symmetry enters a second time through moments of the output probabilities on several independent copies. The two calculations separate a useful local saving from a global obstruction to this particular approach. Neither requires a new assumption about a deployed cryptosystem.')
par('This AI-assisted mathematical draft is open for review. The underlying ideas include Levin universality, parallel combiners, probabilistic bisimulation and prefix coding [1–5]. No claim of priority is made.',10.6,13.4)
end()

start('02   /   Model and local symmetry','A recursive quotient of the forward program')
par('A table has s states with a designated start state. For t ticks it receives t independent fair bits. A binary work tape starts at the first symbol of unary-length-prefixed binary t, with zeros elsewhere. Each emitted bit joins a stream. At timeout we pad the stream on the right with zeros to length t. There are three instructions.')
par('<b>Read h.</b> Consume the next h random bits and follow one of 2<super>h</super> labelled edges. This takes h ticks. If fewer remain, stop. The tape stays fixed. Here 1 &lt;= h &lt;= H.<br/><b>Emit b.</b> Append the constant bit b, take a fixed edge and leave the tape unchanged. This takes one tick.<br/><b>Tape.</b> For the scanned bit, write a fixed bit, move one cell left or right and take the corresponding edge. The two cases are ordered. This takes one tick.')
sub('Partition refinement')
par('Delete states unreachable in the underlying graph. Initially give every state one color. In a round, refine each color by the instruction, its local actions, and the colors of its successors. Use a multiset of child colors for a read. Keep the order for a tape step. Use canonical lexicographic color names, retaining the old color as the first key. Stop on stability, within s rounds including the last check. Replace each color class by a state and sort read targets. This specializes probabilistic bisimulation [4] to uniform bits with explicit timing.')
eq(r'\#\{\mathrm{read\ rows}\}\ :\quad s^{2^h}\quad\longrightarrow\quad \binom{s+2^h-1}{s-1}.')
par('A read row can also be viewed as a symmetric tensor. If c<sub>j</sub> edges lead to color j, its orbit is recorded by the monomial with exponents c<sub>j</sub>. The counts sum to 2<super>h</super>. Each refinement round computes these exponents on the preceding partition. This is the precise role of recursion here.')
sub('Lemma 1. A change of random coordinates')
par('For a table P and its quotient Q there is a bijection on the t input bits, efficiently computable in both directions, for which the outputs coincide at every time budget.')
par('At each original read state, pair labels in the original and quotient rows by the rank of the label among those reaching the same color. Multiplicities agree. Translate the next block using this local permutation. The histories then have the same tape, head, stream, remaining time and state color. Every other transition preserves these invariants. To reverse the translation, track the original state from the start, undo each local permutation and leave unused bits unchanged. Induction on elapsed ticks covers adaptive reads and cycles. For a fixed table, either pass takes linear time on a word RAM.')
par('For example, if two emission states have the same bit and successor, a read pointing to them with counts (1, 2) is indistinguishable at the next round from one sending all three labels to their common class. Any other label can be left fixed.')
par('<b>Scope.</b> Fresh independent bits are essential. The argument makes no claim that a permutation on reused data is harmless. It also does not preserve the entire joint output of a product with duplicate factors removed.',10.6,13.3,shade=True)
end()

start('03   /   Construction','Allocating the input across representatives')
par('Write N for the positive input length and L for its base-two logarithm rounded down. Visit pairs (s,H) by increasing s + 2<super>H</super>, then increasing H. Enumerate all s-row tables, allowing repetitions of rows and sorted read targets only. Within each pair, use the order specified in the accompanying code. All tables have start state zero.')
par('Examine the first 2<super>floor(L/2)</super> tables. Give each distinct canonical table its index j starting at one, in order of first occurrence. The indices do not change as the budget grows. Write b for the bit length of j. Give representative j an independent block of t<sub>j</sub> uniform input bits, skipping blocks below one bit.')
eq(r'b=1+\lfloor\log_2 j\rfloor,\qquad \ell_j=b+2\lfloor\log_2 b\rfloor,\qquad t_j=2^{L-\ell_j}.',15)
par('Run each representative for its own block length and concatenate its padded stream. Copy the unused suffix unchanged. The output has exactly N bits. The schedule is independent of every input bit.')
sub('Lemma 2. The total budget fits')
par('The lengths are those of Elias delta codes [5]. A direct check groups indices first by b and then by the bit length of b. There are 2<super>b–1</super> indices of bit length b. Within the group 2<super>a</super> &lt;= b &lt; 2<super>a+1</super>, the sum of their code weights is 2<super>–a–1</super>. Summing over a gives one. Consequently')
eq(r'\sum_{j\ \mathrm{active}} t_j \leq 2^L\leq N,\qquad t_j\geq\frac{N}{4j b^2}\quad (j\ \mathrm{active}).')
par('For fixed j the active block therefore grows linearly with N. Constants depend on j. Its first appearance depends separately on the position of its earliest table in the enumeration.')
sub('Cost on a word RAM')
par('The first B tables lie in shells of size O(log(B+2)). Indeed the sublist with H = 1 alone includes at least two row choices at every state, hence at least 2<super>s</super> tables at size s. A sorted read row has length at most the shell size. Generate combinations with repetition by incrementing a sorted tuple, and use a mixed-radix counter across rows. A candidate, its refinement and a dictionary lookup by a binary trie all cost a polynomial in log(B+2).')
par('With B at most the square root of N, this preprocessing is o(N) asymptotically. The evaluator uses direct table lookup and at most t cells of travel in each direction per block. Reading h bits and building an index takes O(h) operations. Total cost is O(N) operations and O(N) words with word length proportional to log(N+2), including output. The reference Python code favors clarity and materializes a row pool. The bound describes the streaming enumeration.')
par('<b>Implementation detail.</b> Each table is a tuple of instructions and integer targets. The interpreter simulates only these operations. It does not execute arbitrary source code. Its outputs are research examples with no recommended security level.',10.8,14,shade=True)
end()
start('04   /   Conditional security','What universality buys at a fixed length')
par('<b>Theorem 3.</b> In the classical uniform model, the length-preserving family on page 3 is one-way if any polynomial-time one-way function exists. The same statement holds with consistent nonuniform conventions.',shade=True)
sub('The fixed component')
par('Use strong one-wayness on uniform inputs, with the input length supplied. Success means finding any preimage of the specified length. Success probabilities for every probabilistic polynomial-time algorithm must be negligible, meaning eventually smaller than every inverse polynomial. Fix a one-way function g and an ordinary binary tape program for it.')
par('A finite table can read its budget t from the tape. For a fixed integer d, choose k as below. The table consumes k fresh bits z, computes g(z), emits unary-length-prefixed g(z), then stays silent. The time needed, including the single-tape simulation, header and output, is at most C times a fixed power of k + log(t+2). The exponent can be fixed before d, since d is a constant in the length computation. Choose d larger than that exponent.')
eq(r'k=2^{\lfloor (\log_2 t)/d\rfloor},\qquad \frac{1}{2}t^{1/d}< k\leq t^{1/d}.')
par('For sufficiently large t the entire prefix fits. A one-tape binary machine suffices by the usual fixed-block encoding of a finite alphabet. A read of one bit can branch into the two states that store that bit. A silent tail uses tape steps with no further emissions. The header is public. Nothing after the encoded string depends on the computation except the zero padding.')
sub('Why the standard closure facts apply')
par('The remaining random coins in this component are ignored. Injective output formatting, independent padding and efficient bijective changes of the input preserve one-wayness. Lemma 1 covers the sorted reads and the canonical quotient. Its index j is fixed for this table and eventually active. The other blocks and suffix are independent of it, so the parallel combiner property [2,3] applies.')
par('For clarity about uniformity, the selected length k is a known function of N for this fixed j and d. Eventually N &lt; 4jb<super>2</super>(2k)<super>d</super>. Thus each k has only polynomially many possible N, in an effectively bounded range. Averaging nonnegative success over that range loses at most this polynomial factor. Infinitely many exceptional N would give infinitely many exceptional k. This is the usual polynomial reindexing argument. The converse is immediate since this family would itself be one-way.')
sub('Two different quantifiers')
par('The proof first fixes g. Neither the index j nor its first active length is bounded here by a polynomial in the program description. Even the asymptotic definition alone is unchanged by replacing any finite initial segment of a function family. It cannot certify a particular 256-bit instance.')
end()

start('05   /   A global limit','Many programs survive every relabelling')
par('Use the sorted list of output probabilities on a uniform input, including zeros, as an invariant. Arbitrary permutations of the input and output spaces preserve that list. Conversely equal lists let us match equal-size fibers, so this invariant is complete for unrestricted permutations at a fixed finite length. No efficiency claim is needed for that converse.')
par('<b>Theorem 4.</b> For r = 2<super>k</super>, k at least one, there are r<super>r</super> tables with at most 12r – 7 states, all reading one bit at a time. At every t at least 4k + 3, distinct tables in this family have total variation distance at least 1/(4r<super>3</super>) even after optimal output relabelling.',shade=True)
sub('Encode an arbitrary map in the output masses')
par('Choose a map i to j<sub>i</sub> on the r labels numbered zero through r – 1. Emit a uniform k-bit tag i, followed by a random bit with conditional probability p<sub>i</sub> of one. All further bits are zero. Write x<sub>a</sub> for digit a of the k-bit binary expansion, most significant first. Set')
eq(r'u(x)=\sum_{a=1}^{k}x_a4^{-a},\qquad p_i=\frac{1+2u(i)+u(j_i)}{4}.',16)
par('The base-four digits of 4p<sub>i</sub> – 1 are precisely twice the digits of i plus the corresponding digits of j<sub>i</sub>. There is no carry. Each p<sub>i</sub> lies in [1/4, 1/2). Thus the r smaller positive masses p<sub>i</sub>/r recover the unordered set of ordered pairs (i, j<sub>i</sub>). Distinct spectra have entries on a grid of spacing 1/(4r<super>3</super>). Equal total mass forces at least one positive and one negative discrepancy under any matching, proving the distance claim.')
sub('A shared construction of the biased coins')
par('Let B<sub>0</sub> emit zeros forever and B<sub>1</sub> emit one, then enter B<sub>0</sub>. Let R(A,B) read one fair bit and select A or B. For a binary fraction with digit string bw, use D(bw) = R(B<sub>b</sub>,D(w)), with D(empty) = B<sub>0</sub>. Its probability of emitting one first is the binary fraction 0.bw. The suffix states can be shared.')
par('Let V<sub>i</sub> use digits i<sub>1</sub>,0,i<sub>2</sub>,0,... and U<sub>j</sub> use 0,j<sub>1</sub>,0,j<sub>2</sub>,... . These have probabilities 2u(i) and u(j). After the tag, select the following state.')
eq(r'P_i=R\left(R(B_0,B_1),\ R(V_i,U_{j_i})\right).',16)
par('The two fair choices give exactly p<sub>i</sub>. A balanced binary tag tree spends one read and one emission per level. After at most two more reads, the suffix uses at most 2k reads and one emission. This explains the 4k + 3 tick bound. Only emitted bits are visible in the output.')
par('<b>Finite verification.</b> For r = 4, all 256 maps were evaluated before and after reduction on all 2,048 eleven-bit strings. The 1,048,576 runs matched the formula. The closest sorted spectra were exactly 1/256 apart in total variation. All 256 remained distinct after tensoring with (1/4, 1/4, 1/2).',10.9,14,shade=True)
end()

start('06   /   Higher-order symmetry','Counting states and tensoring the example')
sub('Completing the state count in Theorem 4')
par('The tag tree uses three states per internal vertex, one read and two emissions. The choices P<sub>i</sub> use two states each in addition to the shared fair coin. For suffixes of even length 2a there are at most 2<super>a</super> possibilities per family. For length 2a – 1 there are at most 2<super>a</super> in U and 2<super>a–1</super> in V. Summing over a from 1 through k costs at most 7(r – 1) suffix states. The total, including the two terminal emitters and the fair coin, is')
eq(r'3(r-1)+2r+7(r-1)+3=12r-7.')
par('For fixed H a row has a constant number of instruction types, each with a bounded number of destinations. Thus there are at most 2<super>O(s log s)</super> labelled tables with s states. Taking the largest allowed power of two r gives a matching order in the exponent for tables with at most s states, at a common sufficient horizon. Even an approximate catalogue that covers every output law up to relabelling needs all r<super>r</super> centers at radius strictly below 1/(8r<super>3</super>). This follows by the triangle inequality on permutation orbits.')
sub('Independent copies and a common auxiliary distribution')
par('For a finite probability vector p, define its a-th power sum. It equals the probability that a independent outputs all agree. Tensoring with the same independent distribution b multiplies the power sums by strictly positive factors.')
eq(r'M_a(p)=\sum_i p_i^a,\qquad M_a(p\otimes b)=M_a(p)M_a(b)\quad(a=1,2,\ldots).',15)
par('If the two tensor products agree after arbitrary permutations, their power sums agree at every order. Cancel the factors from b. For the separating family the first 2r power sums determine the 2r positive masses by Newton’s identities. Hence the original spectra already agree. No common independent tensor factor collapses distinct members exactly. This argument does not promise the same quantitative distance after tensoring with an arbitrary b.')
sub('How many moments can agree?')
par('Put D = 4r<super>3</super>. Every mass is a multiple of 1/D, so M<sub>a</sub> has at most D<super>a</super> + 1 possible values. The first A moments partition the family into at most the product of these counts. If A grows more slowly than the square root of r, the logarithm of the number of classes is bounded by O(A<super>2</super> log r) = o(r log r). Thus some class still contains at least r<super>(1–o(1))r</super> distinct spectra.')
par('At r = 4 the maps (0,0,2,1) and (0,1,0,2) agree through order three. Scaling M<sub>a</sub> by 256<super>a</super> gives 9,178 and 356,800 at orders two and three for both. At order four the values are 14,656,258 and 14,643,010. The paired masses have fixed sum 1/r, so the third moment here is already determined by the second.')
par('<b>Limit of the result.</b> One representative per spectrum is a restrictive design. A security proof may discard computations for reasons unrelated to their output laws. Even a public family with exponentially many distinct distributions could have a very short description. The theorem bounds the number of exact representatives, with no general lower bound on circuit size or cryptographic security.',10.9,14,shade=True)
end()

start('07   /   Evidence and boundary','Checks, practicality and the oracle test')
sub('Reproducible finite checks')
par('The checker tests every labelled two-state table for two read limits on every four-bit input. It compares each complete output histogram with its quotient and checks that canonicalization is idempotent. Separate nine-tick tests cover 12 permutations of a looping read, a recursive merge and a control with ordered tape branches.')
table(['Read limit','Labelled tables','Sorted rows only','Canonical tables'],[
 [str(a['H'])+' bit'+('s' if a['H']>1 else ''),f"{a['ordered']:,}",f"{a['local']:,}",f"{a['canonical']:,}"] for a in R['catalogue']],[117,121,126,142])
sub('Where the schedule actually gets')
table(['Input bits','Active tables','Simulated ticks','Largest state count'],
 [[f"{a['input_bits']:,}",f"{a['slots']:,}",f"{a['ticks']:,}",str(a['max_states'])] for a in [R['schedule'][i] for i in (0,2,3,5)]],
 [116,114,129,147],21)
par('At 256 bits the schedule reaches only one-state programs. At 2<super>28</super> bits it still reaches only two-state programs. Ordering matters. A dedicated first slot could prioritize an existing candidate, but any concrete assurance from doing so would depend on that candidate. The table reports simulated ticks, excluding preprocessing and copying. It is not a timing benchmark.',11.2,14)
sub('Why the proof still relativizes')
par('Extend the language by a query instruction with a specified tape interface and ordered reply branches. Include the instruction and interface in the color. With a common deterministic oracle the two matched configurations have identical queries and receive identical replies. Enumeration, padding and independent products still work in the extended model. The proof uses no property that fails in Trevisan’s oracle world [6]. His fully uniform, fully polynomial security requirement remains out of reach.',11.2,14)
sub('References   /   select a title to open')
ref(1,'L. Levin. The Tale of One-Way Functions. 2000 preprint.','https://arxiv.org/abs/cs/0012023')
ref(2,'S. Arora and B. Barak. Computational Complexity, draft chapter 9, Levin’s construction.','https://www.cs.princeton.edu/courses/archive/spr08/cos598D/cryptochap.pdf')
ref(3,'D. Harnik et al. On Robust Combiners for Oblivious Transfer and other Primitives, Lemma 3.1.','https://omereingold.wordpress.com/wp-content/uploads/2014/10/robust.pdf')
ref(4,'K. Larsen and A. Skou. Bisimulation through probabilistic testing. 1991.','https://doi.org/10.1016/0890-5401(91)90030-6')
ref(5,'P. Elias. Universal codeword sets and representations of the integers. 1975.','https://doi.org/10.1109/TIT.1975.1055349')
ref(6,'L. Trevisan. The Program-Enumeration Bottleneck in Average-Case Complexity Theory, §3. 2010.','https://eccc.weizmann.ac.il/report/2010/034/download/')
end()
c.save()
