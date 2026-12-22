"""Render the research note. Install Lora, Lato and DM Mono or place the corresponding
static TTFs in a fonts directory. See README.md for details."""
from pathlib import Path as File
import os, math, json
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
import matplotlib as mpl
from matplotlib.textpath import TextPath
from matplotlib.path import Path
from matplotlib.font_manager import FontProperties

mpl.rcParams.update({'mathtext.fontset':'stix'})
os.chdir(File(__file__).resolve().parent)
def font(name,base,variant,alt):
    folder=File('/usr/share/fonts/truetype/artifacts')/base
    options=[File('fonts')/variant,File('fonts')/alt,folder/variant]
    f=next((s for s in options if s.exists()),None)
    if f is None: raise RuntimeError('Supply fonts/'+alt)
    fm.registerFont(TTFont(name,str(f)))
font('Body','lato','Lato_400Regular.ttf','Lato-Regular.ttf')
font('Strong','lato','Lato_700Bold.ttf','Lato-Bold.ttf')
font('It','lato','Lato_400Regular_Italic.ttf','Lato-Italic.ttf')
font('Title','lora','Lora_400Regular.ttf','Lora-Regular.ttf')
font('Tbold','lora','Lora_700Bold.ttf','Lora-Bold.ttf')
font('Mono','dm-mono','DMMono_400Regular.ttf','DMMono-Regular.ttf')
fm.registerFont(TTFont('Greek',str(File(mpl.get_data_path())/'fonts/ttf/DejaVuSans.ttf')))
def glyphs(s):
    for c in '‖δΔλ':
        s=s.replace(c,'<font name="Greek">'+c+'</font>')
    return s
fm.registerFontFamily('Body',normal='Body',bold='Strong',italic='It',boldItalic='Strong')
W,H=612,792
L=47; R=W-L; A=R-L
INK='#122940';BODY='#203950'; TEAL='#006D65'; SOFT='#E9F4F0';GREY='#496176'; PALE='#EFF3F7'
LINE='#D2DEE4'; RUST='#A24522'; GOLD='#F8EEE6'; WHITE='#FFFFFF'; BLACK='#0F243A'
C=Canvas('MathSlop-Swarm.pdf',pagesize=(W,H),pageCompression=1)
C.setTitle('A mathematical research swarm | How to choose the next proof attempt')
C.setAuthor('MathSlop • AI-assisted research design for Jacob A. Sussman')
col=HexColor
def rect(x,y,w,h,fill):
    C.setFillColor(col(fill));C.rect(x,H-y-h,w,h,stroke=0,fill=1)
def rule(x1,y1,x2,y2,color=LINE,lw=.7):
    C.setStrokeColor(col(color)); C.setLineWidth(lw); C.line(x1,H-y1,x2,H-y2)
def label(x,y,s,f='Body',size=11,color=INK,align='left'):
    C.setFillColor(col(color)); C.setFont(f,size)
    {'left':C.drawString,'center':C.drawCentredString,'right':C.drawRightString}[align](x,H-y,s)
def par(y,s,x=L,w=A,size=11.35,lead=15.4,color=BODY,f='Body',gap=9):
    p=Paragraph(glyphs(s),ParagraphStyle('p',fontName=f,fontSize=size,leading=lead,textColor=col(color),
                spaceBefore=0,spaceAfter=0,splitLongWords=False))
    _,h=p.wrap(w,H);p.drawOn(C,x,H-y-h)
    return y+h+gap
def eq(y,s,sz=16,clr=INK,gap=12):
    path=TextPath((0,0),'$'+s+'$',size=sz,prop=FontProperties(family='DejaVu Sans'))
    b=path.get_extents();k=min(1,(A-16)/b.width)
    C.saveState();C.translate(W/2-(b.x0+b.x1)*k/2,H-y-b.y1*k);C.scale(k,k)
    p=C.beginPath()
    for a,t in path.iter_segments(curves=True,simplify=False):
        if t==Path.MOVETO: p.moveTo(*a);q=a
        elif t==Path.LINETO: p.lineTo(*a);q=a
        elif t==Path.CURVE3:
            v=a[:2];u=a[2:];p.curveTo(*((q+2*v)/3),*((u+2*v)/3),*u);q=u
        elif t==Path.CURVE4: p.curveTo(*a);q=a[4:]
        elif t==Path.CLOSEPOLY:p.close()
    C.setFillColor(col(clr));C.drawPath(p,stroke=0,fill=1,fillMode=1);C.restoreState()
    return y+b.height*k+gap
def subtitle(y,s):
    label(L,y+16,s,'Tbold',14.2,TEAL)
    return y+25
def panel(y,hd,s,bg=SOFT,accent=TEAL):
    p=Paragraph(glyphs(s),ParagraphStyle('pn',fontName='Body',fontSize=11.25,leading=15.1,textColor=col(INK)))
    _,h=p.wrap(A-32,H);rect(L,y,A,h+42,bg);rect(L,y,3,h+42,accent)
    label(L+15,y+17,hd,'Mono',9.15,accent);p.drawOn(C,L+15,H-y-29-h)
    return y+h+55
def start(i,hd,title=None,sub=None):
    global num
    num=i
    C.bookmarkPage('p'+str(i));C.addOutlineEntry(title or 'A mathematical research swarm','p'+str(i),0,False)
    label(L,32,'MATHSLOP    /    RESEARCH DESIGN', 'Mono',9,TEAL)
    label(R,32,hd.upper(),'Mono',9,GREY,'right');rule(L,43,R,43)
    y=60
    if title:
        sz=min(24.7,A/fm.stringWidth(title,'Title',1))
        label(L,83,title,'Title',sz); y=98
    if sub:y=par(y,sub, size=12.35,lead=16.8,color=GREY,gap=13)
    return y
def finish(y):
    print(num,'end',round(y,1),'clearance',round(742-y,1))
    rule(L,747,R,747)
    label(L,765,'WORKING NOTE     /     FOR JACOB A. SUSSMAN     /     22 DEC 2026','Mono',8.35,GREY)
    label(R,765,('%02d   /   10'%num),'Mono',9,TEAL,'right');C.showPage()
def table(y,heads,widths,rows,sz=10.5,lead=13.05,pad=6):
    assert sum(widths)==A
    for n,row in enumerate([heads]+rows):
        styles=[ParagraphStyle('tt',fontName=('Strong' if n==0 or k==0 else 'Body'),
            fontSize=sz if n else 9.75, leading=lead,textColor=col(WHITE if not n else (TEAL if k==0 else BODY))) for k in range(len(widths))]
        cells=[Paragraph(s,st) for s,st in zip(row,styles)]
        hs=[p.wrap(w-16,700)[1] for p,w in zip(cells,widths)]
        h=max(hs)+pad*2
        rect(L,y,A,h,INK if not n else (PALE if n%2==1 else WHITE))
        x=L
        for p,w,hh in zip(cells,widths,hs):
            p.drawOn(C,x+8,H-y-pad-hh);x+=w
        y+=h
    rule(L,y,R,y)
    return y+11
def link(y,txt,href,x=L):
    label(x,y,txt,'Strong',10.5,TEAL)
    C.linkURL(href,(x,H-y-3,x+fm.stringWidth(txt,'Strong',10.5),H-y+10),relative=0)
def arrow(x,y,xx,yy,color=GREY):
    rule(x,y,xx,yy,color,1.05);a=math.atan2(yy-y,xx-x)
    for t in (a+.47,a-.47):rule(xx,yy,xx-5*math.cos(t),yy-5*math.sin(t),color,1.05)

start(1,'Strategy  /  01')
label(L,95,'A mathematical research swarm','Title',30.8)
label(L,128,'How to choose the next proof attempt','Title',21.5,TEAL)
y=par(151,'Give the agents one shared map of what a proof still needs. Train a router to predict which pieces they can obtain, then let explicit mathematics decide which pieces fit together.',size=13.45,lead=18.2,color=INK,gap=14)
y=subtitle(y,'The decision that changes the search')
y=par(y,'Suppose one proof needs A and B. A second proof needs B and C. An agent can work on a beautiful argument for A, a difficult lemma B, or an easy version of C. A useful scheduler sees that B unlocks both routes. It also checks whether the two routes really use the same B.')
def diagram(y):
    rect(L,y,A,151,PALE)
    label(L+14,y+21,'CHECKED PIECES','Mono',8.9,GREY)
    label(L+210,y+21,'VALID JOINS','Mono',8.9,GREY)
    label(L+413,y+21,'TARGET','Mono',8.9,GREY)
    for i,t in enumerate(('A','B','C')):
        yy=y+47+i*38
        rect(L+34,yy-13,61,26,TEAL if t=='B' else WHITE);label(L+65,yy+4,t,'Strong',12,WHITE if t=='B' else INK,'center')
    for i,st in enumerate(('A and B','B and C')):
        yy=y+64+i*42
        for j in [i,i+1]:arrow(L+97,y+47+j*38,L+200,yy,TEAL if j==1 else GREY)
        rect(L+203,yy-14,91,28,WHITE);label(L+248,yy+4,st,'Strong',11,INK,'center')
        arrow(L+297,yy,L+398,y+85)
    rect(L+401,y+69,91,32,INK);label(L+446,y+89,'Either route','Strong',11,WHITE,'center')
    return y+162
y=diagram(y)
y=par(y,'If A and C rely on different coordinates for B, ask for the change of coordinates or a witness that rules it out. That translation may be the most valuable assignment in the entire swarm.')
y=panel(y,'WHAT THE SMALL EXPERIMENT FOUND','In a four-color certificate task, a neural scheduler retaining the links between pieces averaged <b>63.33%</b> completion. Erasing those links gave <b>46.86%</b>. Exact planning gave <b>63.49%</b>. The network learned a scheduling task with known probabilities. No language-model swarm was run.')
y=par(y,'<b>How to read this note.</b> Pages 2–4 specify the proposed system. Pages 5–6 test a finite model. Pages 7–8 give a separate proof about switching in the learning paper. Pages 9–10 describe a first research campaign and how to evaluate it.',size=10.75,lead=14.2)
y=par(y,'AI-assisted design and proof draft for Jacob A. Sussman. The arguments are open for independent review. No claim of priority or formal verification.',size=9.9,lead=13.1,color=GREY)
finish(y)

y=start(2,'Architecture  /  02','One proof graph, several ways in','Start with four simultaneous assignments and a separate checking process. Change the assignments when evidence changes which routes are worth pursuing.')
y=table(y,['First assignment','Question the worker must answer','What enters the graph'],[114,190,214],[
('Work backward','What would suffice for the exact claim? Which constraint is necessary?','A reduction, explicit quantifiers and the complete list of remaining obligations.'),
('Build forward','What can be constructed under those assumptions?','A witness or lemma, its cost and a replayable test on the smallest cases.'),
('Change representation','Can two descriptions refer to one object? Which relabelings preserve both?','A map, domain, required inverse or lift, and the precise information it loses.'),
('Try to break it','What is the smallest instance that separates two claims?','A checked counterexample or an explicit scope of unsuccessful search.')],10.5,13.3,6)
y=par(y,'The <b>controller</b> chooses batches. It is a program when the choices are enumerable. A <b>checker</b> validates evidence against the frozen statement and assumptions. A language model can suggest repairs, but agreement among models carries no proof status.')
y=subtitle(y,'What the shared record contains')
y=par(y,'Each claim has a stable ID, exact statement, binders, hypotheses and version. Each inference records every required parent, a rule or proof object, shared witness IDs, side conditions and a replay command. Competing inferences into one claim are alternatives. Each inference needs all its parents.')
y=par(y,'Keep <b>proposed</b>, <b>tested on a stated domain</b>, <b>proved under assumptions</b>, <b>kernel-checked</b> and <b>refuted</b> distinct. A counterexample invalidates only the statement it contradicts and dependent uses. Mark stale descendants, retain independent routes and replay the surviving derivation.')
y=panel(y,'THE MOST DANGEROUS JOIN','A proof of “some x satisfies P” and a proof of “some x satisfies Q” can use different witnesses. To infer a shared x, require a common witness or a valid gluing lemma. In the linear case, test simultaneous membership in the joint image. A rejected join is itself a useful new question.',GOLD,RUST)
y=par(y,'For circular dependencies, require an explicit induction or fixed-point rule with its side conditions checked. An empty queue means the budget or current ideas ran out. It cannot certify impossibility.',size=10.7,lead=14.2)
finish(y)

y=start(3,'Representation  /  03','What can the swarm safely forget?','A summary is good enough only relative to the questions the next worker may ask. This is where the geometry of optimal representations becomes a memory rule.')
y=subtitle(y,'An exact rule for a frozen library')
y=par(y,'Let each C in a finite family be a sufficient set of checked artifacts for the target. Artifacts can be reused, and every join inside a set has already been justified. Given the acquired set S, save the inclusion-minimal missing sets.')
y=eq(y,r'\mathcal{R}(S)=\min_{\subseteq}\{C\setminus S:C\in\mathcal{C}\}.',17)
y=par(y,'<b>Proposition.</b> Two histories answer every future completion query identically if and only if their remaining families are equal. A future acquisition T completes the proof precisely when it contains a member of the family. The minimal successful T recover the family in return. After a new result, subtract it from each remaining set and minimize again.')
y=par(y,'This proves minimality in the number of distinguishable states when every subset T is a permitted query. For scheduling, also preserve action availability, costs and the distribution of successor states. Histories with the same logical answers can have very different prospects for discovery.')
y=subtitle(y,'How to apply recursive arithmetic tensor geometry')
y=par(y,'Represent feasible choices by a Boolean table over shared variables. One factor can test the basis, another the witness, another the budget. Multiply indicators to impose all constraints and take a maximum over private variables to ask whether any assignment survives. To minimize additive cost, use addition for joins and minimization for alternatives, with infinity for an impossible entry.')
y=par(y,'Pass a table on the variables shared with the rest of the proof. Eliminate a variable only after every factor that needs it is present. Charge shared work once. Store the attaining assignments for replay. A boundary of width w with d choices per variable may require a table of size d to the power w. If that grows too large, use partial bounds and preserve access to the full record.')
y=panel(y,'RECURSE ON THE FAILURE','For routes AB and BC the minimal sets hitting every route are {B} and {A,C}. If B fails under one proposed representation, record exactly which versions of B fail. Ask whether the failures share a cause, such as a missing compatibility map. Try to prove that common cause or separate two failures by a counterexample. A timed-out attempt rules out no route.')
y=par(y,'<b>Symmetry rule.</b> Relabel the goal, witnesses, factors, costs and pending actions together. Cache a representative and the map back. Fix the context already chosen. Relabeling each worker’s output independently can turn incompatible choices into a spurious match.',size=10.9,lead=14.2)
finish(y)

y=start(4,'Scheduling  /  04','Train on what an action unlocks','Let a neural model forecast the outcomes of work. Give a separate planner the job of combining those outcomes with the known proof dependencies.')
y=subtitle(y,'A transformer-style interface')
y=par(y,'Encode an open obligation as a query. Index evidence by its conclusion, hypotheses, mathematical objects, transformations and past checks. Use separate attention heads for direct entailment, structural analogies, missing shared witnesses and counterexamples. Each retrieved value points to the full record. A soft match suggests a job. The verifier checks every use.')
y=par(y,'Sample jobs from different mathematical approaches. Each job names a claim, a representation, an operation, a tool and a budget. Estimate the joint distribution of results, including failures, delays and the discovery of new routes. Calls using the same model and lemma may fail together.')
y=subtitle(y,'Decide at the level of a batch')
y=par(y,'Let V be the best probability of a checked resolution before the budget expires. A state s includes the graph, the evidence log, pending jobs and beliefs about which actions are accessible. For a batch a with deterministic charge c and random outcome o, the finite ideal is')
y=eq(y,r'V_b(s)=\max_{a:\,c(a)\leq b}\ \sum_o P(o\mid s,a)\,V_{b-c(a)}\!\left(T(s,a,o)\right).',16.3)
y=par(y,'Set V to one for a verified proof or a verified disproof, and zero at an unresolved deadline. Include verification and communication in the charge. With uncertain cost, include its realized value in the outcome. Solve small subgraphs exactly. For large ones, simulate a few rounds, compare to a simple policy and reserve exploratory jobs for representations outside the current graph.')
y=subtitle(y,'Credit for an unlikely combination')
y=par(y,'In a frozen graph, let F(p) be the probability of a completed proof when artifacts arrive independently with probabilities p. For a route requiring A and B, F = p<sub>A</sub> p<sub>B</sub>. Both first derivatives vanish at zero. The mixed derivative equals one. More generally, the lowest-degree terms list the shortest routes because intersections between distinct minimal routes require more pieces.')
y=panel(y,'A TRAINING SIGNAL WITH LIMITS','Train the scorer on the estimated change in eventual completion probability. Replay a successful proof with a candidate artifact withheld, including substitute paths. For shared failures, replay whole groups. Log randomized exploration and actual cost to check selection bias. Treat these estimates as scheduling evidence only.')
finish(y)

y=start(5,'Finite experiment  /  05','How often should workers regroup?','A small task isolates the benefit of feedback. Its four colors come from Representation Note 8. The search process and objective below are separate from that paper’s storage problem.')
y=par(y,'Choose two of four colors. The checked piece 12 separates every ordered pair whose first color lies in {1,2} and whose second lies outside. The target is to separate all 12 ordered pairs. The six pieces form three complementary pairs.')
for k,ab in enumerate([('12','34'),('13','24'),('14','23')]):
    x=L+k*177
    rect(x,y,164,42,SOFT)
    label(x+12,y+25,'ABC'[k],'Tbold',13,TEAL)
    for idx,u in enumerate(ab):
        xx=x+44+idx*62
        rect(xx,y+7,46,28,WHITE);label(xx+23,y+26,u,'Mono',14,INK,'center')
    rule(x+90,y+21,x+106,y+21,TEAL,1.4)
y+=54
y=par(y,'<b>A cover needs at least two complete pairs, and any two suffice.</b> Any two different partitions distinguish every color by two bits. Both orientations give both ordered directions. Conversely, with at most one complete pair, a collection extends to four pieces with one pair complete and one member from each of the others. Its two omitted halves intersect in one color and both omit another. Only those two halves could separate that ordered pair.')
y=par(y,'For independent individual piece arrivals, write a, b and c for the probabilities of completing the three pairs. Then F = ab + ac + bc − 2abc. Each pair probability is a product of two piece probabilities. The first informative terms at the origin have degree four.')
y=table(y,['Eight attempts in total','Feedback opportunities before the end','Best completion'],[166,227,125],[
('One batch of eight','None. Check all 1,287 allocations.','81/256 = 31.64%'),
('Two batches of four','One regrouping','143/256 = 55.86%'),
('Four batches of two','Three regroupings','163/256 = 63.67%'),
('Eight single attempts','Seven regroupings','163/256 = 63.67%')],10.65,13.1,5)
y=par(y,'Each attempt independently returns its requested checked piece with probability 1/2. Success persists. Repeats are permitted. Communication and verification cost zero here. The table uses rational arithmetic and exhaustive optimization, with a second check for batches of two.',size=10.35,lead=13.6,color=GREY)
y=subtitle(y,'Why two workers can attain the sequential optimum')
y=par(y,'For any fixed monotone certificate family, let k be the fewest missing pieces on any route. Under the same assumptions with common probability p and B attempts, at least k successes are necessary. Pick a shortest route. Request two distinct missing pieces at a time. With only one left, both workers try it. Until completion every success counts, except a possible surplus final success. An odd last attempt works the same way. This attains the binomial tail probability of at least k successes.')
y=par(y,'With just one route of k pieces, 2k attempts and p = 1/2, the best fixed allocation gives each piece two attempts by diminishing log returns. Its success is (3/4)<super>k</super>. Paired feedback achieves at least 1/2. This separation depends on independent retries and the deadline objective.',size=10.55,lead=14.05)
finish(y)

y=start(6,'Neural experiment  /  06','Teach a small network to schedule','The controlled change was whether the model could see which pieces belong together. Both networks received the same number of inputs and the same training labels.')
y=par(y,'Now each piece has its own known success rate from 0.2, 0.4, 0.6 or 0.8. Keep four rounds of two attempts. There are ten unordered rate pairs and 220 unordered triples of such pairs. Hold out 55 entire symmetry classes, training on the remaining 165. Score each class equally.')
y=subtitle(y,'Mean probability of a complete certificate')
out=json.load(open('router-results.json')); au=json.load(open('audit-results.json'))
stats=[('Exact planner',out['optimum'],INK),('Neural, links kept',out['results']['linked']['mean'],TEAL),('Best-route heuristic',au['untrained_route_mean'],'#568383'),('Greedy coverage',out['greedy'],'#8398AB'),('Neural, links erased',out['results']['erased']['mean'],RUST)]
for i,(txt,v,color) in enumerate(stats):
    ty=y+25*i
    label(L,ty+13,txt,'Strong' if i in (1,4) else 'Body',10.9,INK)
    rect(L+125,ty+2,325,12,PALE);rect(L+125,ty+2,325*v/.7,12,color)
    label(R,ty+13,('%0.2f%%'%(v*100)),'Mono',10.4,color,'right')
y+=127
for k in range(8):label(L+125+325*k/7,y+5,str(k*10)+'%','Mono',8,GREY,'center')
y=par(y+15,'Bars start at zero. All policies receive the correct rates. The two neural results average three training seeds. Each policy’s outcome is evaluated by summing its possible transitions, without sampling games.',size=10.15,lead=13.55,color=GREY,gap=9)
y=subtitle(y,'What was learned')
y=par(y,'For each proposed batch, a 19-input network receives the remaining horizon and six triples of attempt count, completion flag and rate. The linked encoding sorts within pairs, then sorts pairs. The erased encoding sorts all six triples together. Two ReLU layers of 48 and 32 units predict five times the gap Q − V from exact dynamic programming. Choose the highest score, splitting ties uniformly.')
y=par(y,'The best-route rule scores the expected largest product of missing-piece rates on any one route after this batch. Greedy coverage scores the expected number of ordered pairs already separated. Both receive the true structure. The model retaining links beats these two rules on average in this test.')
y=panel(y,'AN EXACT COLLISION IN THE ERASED INPUT','Suppose 12, 34 and 13 are known. With one round left and all rates 1/2, two attempts at 24 succeed with probability 3/4. Two at 14 give zero chance of completion. Erasing the pairing gives those actions identical features. More training cannot recover the missing distinction.',GOLD,RUST)
y=par(y,'All six fits reached their 60-epoch cap. The linked means ranged from 63.28% to 63.36%. The experiment tests one six-piece structure with supplied probabilities. It does not estimate how often a language model proves a theorem, or show that a neural scheduler is needed for this small state space.',size=10.4,lead=13.65)
finish(y)

y=start(7,'Learning theory  /  07','When is switching useless for every target?','Learning Note 1 asks when changing the mixture of linear updates helps. Here is an answer for a finite dictionary when equality must hold for every starting residual.')
y=par(y,'Work in a finite-dimensional real Euclidean space. Let M<sub>1</sub>, …, M<sub>m</sub> be symmetric positive semidefinite matrices with ranges spanning the space. Allow any measurable K(t) in their convex hull. Compare the infimum of integrated squared residuals with the best constant mixture for each y.')
y=eq(y,r'\dot r=-K(t)r,\qquad r(0)=y,\qquad A=\int_0^\infty\!\Vert r(t)\Vert^2\,dt.',16.4)
y=par(y,'<b>Theorem.</b> Switching gives no strict improvement for any y if and only if one original matrix D is positive definite and passes the following test for every dictionary member M. In that case the same D works for every target, even though the best fixed mixture was allowed to depend on y.')
y=eq(y,r'J_D(M):=D^2-\frac{DM+MD}{2}\succeq 0.',19,TEAL)
y=subtitle(y,'Sufficiency by an energy bound')
y=par(y,'Write E(r) = ½ r<super>T</super>D<super>−1</super>r. The test holds for every mixture by linearity. Substituting r = Dw gives −dE/dt = w<super>T</super>KDw ≤ ‖r‖². Any finite-area trajectory has norm tending to zero since its squared norm is nonincreasing. Integrate to get A ≥ E(y). The constant D attains equality.')
y=subtitle(y,'Necessity begins with a tie')
y=par(y,'Fix a vector w. Suppose M and N both maximize w<super>T</super>Kw over the dictionary. Write u = Mw, v = Nw, and set D<sub>t</sub> = (1 − t)M + tN for 0 &lt; t &lt; 1. Start at y = D<sub>t</sub>w. Then D<sub>t</sub> is an optimal fixed mixture. Indeed for any constant K the area is')
y=eq(y,r'A_K(y)=\sup_z\ \left\{\langle z,y\rangle-\frac{1}{2}\langle z,Kz\rangle\right\}.',16.7)
y=par(y,'Diagonalization proves the formula, including infinite cost for an unchanging null component. Evaluating the supremum at w bounds every fixed cost below by ½ w<super>T</super>D<sub>t</sub>w. The choice D<sub>t</sub> achieves it.')
y=par(y,'Use M or N, denoted by L, for a short time h and then hold D<sub>t</sub>. Both preserve the range of D<sub>t</sub>, since its kernel is their common kernel. On that range differentiate the pulse cost plus the quadratic tail. The derivative at zero is')
y=eq(y,r'\Vert y\Vert^2-\langle y,Lw\rangle.',16.2)
y=par(y,'If u and v differ, choose t with (u − v) · y nonzero. This affine expression has nonzero slope. One of u · y and v · y then strictly exceeds their weighted mean ‖y‖². Its pulse improves the fixed optimum. Thus every maximizing tie must give <b>the same vector</b> at w.',size=11.1,lead=14.9)
finish(y)

y=start(8,'Learning theory  /  08','Why a single matrix must win','The key step uses finiteness of the dictionary.')
y=subtitle(y,'From local ties to global dominance')
y=par(y,'Remove duplicates and any matrix dominated in positive semidefinite order by another. This preserves the maximum quadratic form at every vector. For two distinct remaining matrices M and N, the difference is indefinite. Its kernel has codimension at least two. Outside the finite union of those kernels the maximizing index is unique by the tie argument, so it is locally constant.')
y=par(y,'That complement is path connected. To join two points, choose an intermediate point outside every span of one endpoint with one excluded kernel. These are finitely many proper subspaces, and neither line segment then meets an excluded kernel. In dimension one the matrices already form a chain. Consequently one D maximizes everywhere by continuity. Thus D dominates every original matrix and is positive definite by the spanning assumption.')
y=par(y,'Now D is optimal among all fixed choices by the supremum formula on page 7. Pulse an arbitrary original M at y = Dw and return to D. The first derivative is w<super>T</super>J<sub>D</sub>(M)w. Its nonnegativity for all w gives the claimed test and finishes the proof.')
y=subtitle(y,'Two noncommuting checks')
y=par(y,'Each row pairs D = diag(1, 4) with a symmetric M. Both satisfy D ≥ M in matrix order.')
y=table(y,['M diagonal','Off-diagonal','det J','Consequence'],[103,99,75,241],[
('1/2, 3','1/4','103/64','J is positive definite. D always suffices.'),
('1/2, 7/2','−1/2','−9/16','At w = (2, −1), the pulse derivative is −1.')],10.6,13.3,5.8)
y=par(y,'Finiteness matters. With all rank-one orthogonal projectors in dimension at least two, choose the projector along the initial residual. No mixture can decrease squared norm faster than exponential rate two. Every target has an optimal fixed choice and no single projector dominates.')
y=panel(y,'ONE PRESCRIBED TARGET','If a unit target y is an eigenvector of a positive definite mixture D with eigenvalue λ &gt; 0, holding D is globally optimal for y exactly when y<super>T</super>My ≤ λ for every M. For necessity apply the pulse formula with w = y/λ. For sufficiency write r = xy + z with z perpendicular to y. Symmetry cancels the cross terms in the derivative of (x² − ‖z‖²)/2, giving −x² y<super>T</super>Ky + z<super>T</super>Kz ≥ −λ‖r‖². Integration gives the sharp cost 1/(2λ).')
y=par(y,'These are linear flow results. The unrestricted single-target question remains open in this analysis.',size=10.35,lead=13.65,color=GREY)
finish(y)

y=start(9,'First campaign  /  09','Give four workers a shared target','Use the dimension-nine numerical profile at the end of Recursive ATG Note 46. It passes that draft’s scalar tests. Whether any actual tensor realizes it is a separate question.')
y=par(y,'<b>Target.</b> Exclude this profile or construct a tensor realizing it. State the field. Preserve the invertible flattening, joint rank requirement, layer definitions and all shared subspaces.')
y=par(y,'Use s = 9, b = c = 200, with first and second input increments 1656 and 144. The output increments are 64 and 511 on each side. The scalar upper bound R on lift dimension after normalization is 187/192.',size=10.9,lead=14.3)
y=subtitle(y,'A common unit for comparing proposals')
y=par(y,'In the notation of Theorem 9, use the B-side upper bound in (12) with m = 2. The profile requires a residual rank fraction of 9/10. The excess allowed by the bound is')
y=eq(y,r'\frac{13}{16}\left(\frac{187}{192}-\frac{1}{90}\right)+\frac{27}{400}\cdot\frac{511}{200}-\frac{9}{10}=\frac{315509}{5760000}.',16.65)
y=par(y,'This is about 0.054776. If only R improves, it must drop by <b>strictly more</b> than 315509/4680000, about 0.067416, to exclude the profile by this test. For a second saving δ, the total (13/16)ΔR + δ must beat the excess. Add savings only if they hold together without double counting.')
y=table(y,['Worker','Specific deliverable','What could go wrong?'],[93,224,201],[
('Output side','Bound the dimension of the space of common lifts on the shared factor D. Record equality cases.','The improved bound depends on a basis incompatible with the input proof.'),
('Input side','Bound how much of that space can carry the residual through the leading subspaces on C.','The apparent gain already counts the lost output dimensions.'),
('Compatibility','Write the joint incidence conditions. Derive a tradeoff between output size and input concentration.','The two marginal descriptions do not come from the same slice or tensor.'),
('Adversarial','Search small coordinate and noncoordinate examples. Test equality assumptions in both directions.','A finite search can refute a claimed universal lemma. A miss proves little.')],10.35,13.1,5)
y=panel(y,'THE NEXT ASSIGNMENT AFTER A STALL','If each bound separately approaches equality, ask what one near-equality forces in the other proof’s variables. Return the admissible tradeoff curve or a separating example. That object becomes the next shared constraint. A weak scalar test is evidence about the test alone.')
y=par(y,'The arithmetic above is checked in audit.py. No tensor is constructed or excluded here. Resolving this profile would leave other dimension-nine profiles to examine.',size=10.25,lead=13.45,color=GREY)
finish(y)

y=start(10,'Evaluation  /  10','How to run the first real trial','Start with exact planning on small proof graphs and simple rules elsewhere. Train a larger router only after collecting evidence that it improves the use of a fixed budget.')
y=subtitle(y,'A proposed operating cycle')
y=par(y,'<b>1. Freeze the task.</b> Record a target, allowed assumptions, trusted tools, resolution criteria and budget. Check that a formal statement captures the intended mathematics. Assign the first four approaches independently before sharing conjectural conclusions.')
y=par(y,'<b>2. Collect evidence.</b> Each worker returns one scoped statement, its prerequisites, the shared objects it uses, a checkable artifact and one suggested next test. Record failed searches separately from contradictions. Merge exact duplicates and tag related attempts with their common assumptions.')
y=par(y,'<b>3. Replan.</b> After a verified result or a completed batch, invalidate broken routes and recompute missing pieces. Keep one exploratory assignment while the model is poorly calibrated. On a repeated conflict, task a worker with a lemma about the conflict itself. Return to the original target after a fixed sub-budget.')
y=par(y,'<b>4. Replay.</b> Rebuild the root argument from clean inputs. For Lean, inspect the theorem, axioms, toolchain and dependencies and reject placeholders. For computation, preserve input domain, code and arithmetic precision. Stop at a checked resolution or the declared budget. Return the strongest verified partial result and the smallest concrete unresolved issue.')
y=subtitle(y,'What would justify a larger swarm?')
y=par(y,'Use held-out families of closed problems with independently checkable answers. Compare a single long run, independent restarts, the same workers sharing a graph with a simple scheduler, and learned routing. Match total cost, impose a common deadline and include tool, verification and planning overhead. Prevent leakage through relabelings, equivalent theorems or retrieved solutions.')
y=par(y,'Measure checked resolutions per budget, wall time, calibration, repeated work, failed joins and incorrect acceptances. Report paired differences across problems and seeds. Remove symmetry handling, shared-witness checks from the proposal stage, and recursive conflict search one at a time. Always retain final verification. Keep an open-problem pilot separate from the scored benchmark.')
y=subtitle(y,'Sources and reproduction')
base='https://github.com/jacobalansussman/mathslop/'
links=[
('Research goal',base+'blob/main/RESEARCH-GOAL.md','Representation series, Notes 1, 4, 8 and 10',base+'tree/main/papers/geometry-of-representations'),
('Recursive ATG, Notes 38, 45 and 46',base+'tree/main/papers/recursive-atg','Learning Note 1, especially pp. 10–13 and 15',base+'blob/geometry-of-learning/papers/geometry-of-learning/Learning-geometry.pdf'),
('HyperTree Proof Search · Lample et al.', 'https://arxiv.org/abs/2205.11491','Attention Is All You Need · Vaswani et al.','https://arxiv.org/abs/1706.03762'),
('DeepSeek-Prover-V2 · Ren et al.','https://arxiv.org/abs/2504.21801','Structure functions and minimal path sets · Marichal','https://arxiv.org/abs/1401.0803')]
for a,b,d,e in links:
    link(y+10,a,b);link(y+10,d,e,L+235);y+=17
y=par(y+5,'The accompanying archive includes the exact planner, neural training code, recorded outputs and independent checks. The links above provide the research context. The experiments and switching proof are developed here.',size=10.2,lead=13.5,color=GREY)
finish(y)
C.save()
