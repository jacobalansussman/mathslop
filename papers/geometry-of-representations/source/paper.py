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
out=Path('What-must-survive.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('What must survive the next operation?')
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
    text(x,28,'What must survive the next operation?',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    04'%page,9,'Helvetica-Bold',teal,True)

def end():
    print('page',page,'bottom',round(y))
    if y < 48: raise ValueError('Page overflow')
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

start('Note 01   /   The geometry of mathematical representations','What must survive the next operation?')
par('A measurement can answer one question exactly and lose information that the next question needs. We give a way to count the extra bits that must survive the first measurement. The same count supplies an encoding and a proof that a shorter one would fail.',13.6,18)
sub('A choice that changes the answer')
par('Suppose a device records a probability distribution only through the first three power sums. For order a the power sum is the probability that <i>a</i> independent draws all agree. Consider the following sorted distributions. Divide every entry by 256.')
eq(r'P=(48,46,37,36,28,27,18,16)/256,\qquad Q=(48,45,40,34,30,24,19,16)/256.',13.7)
par('Both give a sum of 256, a sum of squares of 9,178 and a sum of cubes of 356,800 before normalization. Any query for these three power sums receives the same correct answer for P and Q.')
par('<b>A new question.</b> Can two outcomes together carry at least 94/256 of the probability? For P the answer is yes. For Q the two largest entries sum to only 93/256. No function of the three saved numbers can give both correct answers.',shade=True)
sub('What has to be retained?')
par('Consider all 256 distributions in the four-tag example on page 3. The old summary consists of the first three power sums. The new task is to answer, for any k and threshold t chosen later, whether the k largest outcomes have total mass at least t.')
par('The summary takes 190 distinct values. Its largest class contains five distributions. The new task distinguishes all five. Two extra bits provide just four labels, so at least one pair would be confused. Three extra bits can index every possible member of every class. The labels can be reused because the decoder already has the old summary.')
sub('Where the duality fits')
par('The task determines what the summary must preserve. Once the task and cost model are fixed, one quantity can sometimes do two jobs. It tells us how to compress and certifies the limit of compression. The three-bit example is such a match. The broader question asks how the cost changes when later operations, available information or admissible representations change.')
par('<b>Scope.</b> This AI-assisted draft treats finite sets, deterministic summaries, exact answers and fixed-length storage. It claims no new field or priority. The model gives no bound on the time required to compute a label or translate between two representations.',10.9,14.1,shade=True)
end()

start('02   /   A finite model','Counting what a later task needs')
par('Let X be a nonempty finite set. A task specifies a collection of future questions on X. The signature B(x) is the list of answers to all of them. Two inputs are equivalent if their signatures agree. The questions may be infinite in number, but only finitely many distinct signatures occur.')
sub('What makes the definition recursive?')
par('If a question can be asked after a sequence of allowed transformations, include that composite question. At a node in a finite acyclic computation, form the signature from the local answers and the successor signature for every allowed outgoing operation. Backward induction shows that this identifies exactly the inputs that agree on all legal continuations. Every operation then acts unambiguously on equivalence classes.')
par('This is the familiar idea of equivalence under future contexts [1]. For adaptive choices include the observations used for branching and compare the same permitted continuations. A change of task can change the equivalence relation.')
sub('Proposition 1. Exact supplementary storage')
par('Let A(x) be the retained value. Before x is discarded, an encoder sees x and may save an additional fixed-length binary string. Given this string and A(x), a decoder must be able to answer any question in B. Define')
eq(r'd(A,B)=\max_{a\in A(X)}\,|\{B(x)\,\mid\,A(x)=a\}|,\qquad b(A,B)=\lceil\log_2 d(A,B)\rceil.',15)
par('<b>Claim.</b> The minimum number of extra bits is b(A,B). For the lower bound, fix a value attaining the maximum. Two different answer lists given the same string would force a wrong answer to at least one question. For the upper bound, order the distinct lists separately for each value of A and transmit the local index. The decoder knows which list of indices applies. This is a direct counting argument. In contrast, decoder-only side information can require graph coloring [2].')
par('Taking A constant gives the cost from scratch. Taking d = 1 characterizes lossless conversion to task B from A alone. In general the quantity is directional. If B refines A strictly, B suffices for A while A alone fails for B.')
sub('Proposition 2. Successive tasks and independent copies')
eq(r'd(A,C)\leq d(A,B)d(B,C),\qquad d(A\times A^{\prime},B\times B^{\prime})=d(A,B)d(A^{\prime},B^{\prime}).',14.6)
par('Each A-class meets at most d(A,B) B-classes and each such class meets at most d(B,C) C-classes. For the product, assume the full Cartesian input set and require both answer lists. The possible pairs within a fixed pair of old classes form a Cartesian product. The two maximizing classes can be chosen independently. These are counts of distinctions, with no assumption of a fast decoder.')
end()

start('03   /   Application','How many bits do moments leave unresolved?')
par('Take r = 2<super>k</super> for k at least one. The example from [3] assigns one distribution to each map i to j<sub>i</sub> on the r labels from zero through r – 1. For the k binary digits of x, read from most significant to least, put')
eq(r'u(x)=\sum_{a=1}^{k} x_a4^{-a},\quad p_i=\frac{1+2u(i)+u(j_i)}{4},\quad P=\left(\frac{p_i}{r},\frac{1-p_i}{r}\right)_{0\leq i<r}.',15)
par('The smaller mass of each pair is strictly below 1/(2r), the larger strictly above. From each smaller mass recover the k base-four digits of 4p<sub>i</sub> – 1. Each digit stores one bit of i and one bit of j<sub>i</sub>. Hence the sorted masses distinguish all r<super>r</super> maps. Every mass is a multiple of 1/D for D = 4r<super>3</super>.')
sub('A sufficient family of yes-or-no questions')
par('Let B ask whether the sum of the largest l masses reaches t, for every l and every grid threshold t. These answers determine all prefix sums, and adjacent differences recover the sorted list. Thus B has r<super>r</super> signatures. Let A retain the power sums of orders 1 through m. Order one is fixed. At order a, scaling by D<super>a</super> gives an integer between zero and D<super>a</super>. By the pigeonhole principle and Proposition 1,')
eq(r'r\log_2 r-\sum_{a=2}^{m}\log_2(D^a+1)\ \leq\ b(A,B)\ \leq\ r\log_2 r.',16)
par('For the upper bound save the map itself. When m grows more slowly than the square root of r, the sum is o(r log r). Even with the moments already available, the worst case still needs a fraction tending to one of the bits needed from scratch. This conclusion concerns exact threshold queries on this particular family.')
sub('Exact enumeration for four tags')
table(['Orders retained','Distinct summaries','Largest class','Extra bits'],[
    [str(a['order']) if a['order']==1 else '1 through '+str(a['order']),str(a['classes']),str(a['largest']),str(a['extra_bits'])] for a in R['cases']['4'][:4]
],[144,144,119,99],21)
par('For p independent four-tag distributions with their first three moments retained separately, there are 5<super>p</super> possibilities in the largest joint class. The exact cost is the ceiling of p log<sub>2</sub> 5 bits. Joint encoding therefore costs about 2.322 bits per copy in the limit, compared with three bits for each copy encoded separately.',11.4,14.7,shade=True)
end()

start('04   /   Connections','What transfers between problems?')
sub('A duality must keep the task fixed')
par('The EndBit study [4] uses the same cut data for an upper bound and a lower bound on a specific tree representation cost. Its repeated-table result allows disjoint branches to use different trees. It also draws a crucial boundary. A cost for representing a whole table of translated answers is a statement about the table. Computing one requested answer permits different operations and requires less output.')
par('The finite model explains the direction of the implication. Deleting questions can only coarsen the answer partition. A summary that answers every question suffices for one selected question. A large lower bound for the larger task need not survive that deletion. This observation alone makes no claim about the computational time for either task.')
sub('Resolve one question or prepare for all of them')
par('Suppose the original datum is an n-bit string and the user asks for one coordinate. If its index is specified before compression, one bit suffices. If the index is chosen only after the string has been discarded, any two different strings are separated by a possible query. An exact summary must then retain n bits. In either version the final answer has length one.')
sub('Compatibility and the cost of changing descriptions')
par('The shared-factor example in [5] concerns another distinction. Two individually useful compressions may impose incompatible requirements on the same underlying object. In the finite model the joint signature is the pair of answer lists. In a tensor problem one also has to realize that pair using the allowed subspaces and maps. The exact finite labels in Proposition 1 carry no such guarantee.')
par('<b>Next question.</b> Given a sequence of representations, can near-minimal summaries at adjacent stages be converted into one another within a specified time and space budget? A useful answer should price the conversion, account for information shared between stages and identify which future queries remain available.',11.4,14.8,shade=True)
sub('Checks and references')
par('The accompanying script enumerates the two- and four-tag cases and checks the composition and product formulas on every ordered triple and quadruple of partitions of a four-element set. These are finite checks. The proofs above carry the general claims.',10.7,13.2)
ref(1,'Comon et al. Tree Automata Techniques and Applications, section 1.5.','https://www.eecs.harvard.edu/~shieber/Projects/Transducers/Papers/comon-tata.pdf')
ref(2,'H. S. Witsenhausen. The zero-error side information problem and chromatic numbers, 1976.','https://doi.org/10.1109/TIT.1976.1055607')
base='https://github.com/jacobalansussman/mathslop/blob/main/papers/'
ref(3,'Symmetry in a universal one-way function, pp. 5–6. Probability examples.','%suniversal-one-way-functions/Symmetry-and-universality.pdf'%base)
ref(4,'Compression and lower bounds from the same cuts, pp. 1 and 16. EndBit note 6.',base+'endbit/EndBit-duality.pdf')
ref(5,'Lifting two filtrations through a shared tensor factor. Recursive ATG note 38.',base+'recursive-atg/Bridge.pdf')
end()
c.save()
