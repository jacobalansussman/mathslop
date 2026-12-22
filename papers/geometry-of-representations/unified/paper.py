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
out=Path('Optimal-representations.pdf')
W,H=612,792
x,span=53,506
c=canvas.Canvas(str(out),pagesize=(W,H),pageCompression=1,invariant=1)
c.setTitle('The Geometry of Optimal Representations')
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
    text(x,28,'The Geometry of Optimal Representations',9,'Helvetica',muted)
    text(x+span,28,'%02d    /    19'%page,9,'Helvetica-Bold',teal,True)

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


start('Note 04   /   A common model for finite tasks','The Geometry of Optimal Representations')
par('A representation has a job to do. It must answer particular questions, survive particular changes and sometimes combine with another representation. How much information must it retain to do all three?',13.6,17.6)
par('<b>Central result.</b> For a finite network of exact tasks, the best asymptotic peak storage equals the strongest lower bound in a game over source laws and resource prices. Its strategies are compatible systems of partitions. The formula takes a limit over block sizes. A family of recombination problems shows why the block size matters.',12,15.6,shade=True)
sub('The smallest example to keep in mind')
par('Store the same object in three summaries. Any two summaries must recover it. With two independent bits x and y, the three labels x, y and x + y modulo two suffice. One bit per summary stores two source bits. Now try to predict the cost from a model that only sees one source bit at a time.')
table(['Description of the three summaries','Bits per summary per source bit'],[
    ['Arbitrarily correlated one-copy information bound','0'],
    ['Exact joint coding rate','1/2'],
    ['One-copy shared variables with exact recovery','2/3']],[307,199],24)
par('The three numbers describe different optimizations. The first lets hidden randomness carry information in a correlation without charging enough for it. The last imposes a structure on how randomness is shared. The operational answer lies strictly between them. We prove all three statements and find the minimum block size that closes the gap for any number of summaries.')
sub('Guide to the argument')
par('<b>Pages 2–4.</b> A representation theorem, a compatibility theorem and their exact optimization dual.<br/><b>Pages 5–7.</b> Zero-error coding, recursion on the strategy space, symmetry and lower bounds.<br/><b>Pages 8–10.</b> A finite description of the shared-variable construction and a bounded approximation to the one-copy lower bound for chains.<br/><b>Pages 11–15.</b> Sharp recombination examples, the required block size and the geometry of equality.<br/><b>Pages 16–17.</b> A reduction for private and shared storage, with a five-cycle example.<br/><b>Pages 18–19.</b> Computations, scope and references.')
par('AI-assisted research draft for independent review. The name is a working title for a research program. No claim of priority, formal verification or general lower bound on computation time is made.',10.9,14.1)
end()

start('02   /   The representation theorem','Which distinctions must survive?')
par('Fix a finite nonempty set X of possible objects. At each vertex v of a finite network the receiver sees A<sub>v</sub>(x) without charge and must be able to answer a specified family of questions. Let B<sub>v</sub>(x) be the tuple of that visible value and all required answers. Only the induced partition matters, so even an infinite family of questions reduces to finitely many different tuples on X.')
par('Say that U refines V if U determines V. Equivalently, every cell of the partition U lies inside one cell of V. The joint observation of a set of vertices is the tuple of their observations. For any U,V define')
eq(r'd(U,V)=\max_{u}\left|\{V(x):x\in X,\ U(x)=u\}\right|.',15.5)
sub('Theorem 1. Representation by a refinement')
par('A full local state S<sub>v</sub> answers the required questions and preserves the visible value exactly when it refines B<sub>v</sub>. The least number of supplementary labels needed to realize a prescribed S<sub>v</sub> is d(A<sub>v</sub>,S<sub>v</sub>). In isolation the coarsest valid choice is B<sub>v</sub>. Its optimal fixed width in bits is the ceiling of the binary logarithm of d(A<sub>v</sub>,B<sub>v</sub>).')
par('<b>Proof.</b> If two objects have the same state they must give the same visible value and all the same answers. Conversely the cell determines that tuple. Inside each fixed visible class the distinct state cells need distinct labels. Number them locally, reusing the numbers in other visible classes. This attains the count. Any further refinement can only increase it.')
sub('When future questions are part of the task')
par('For a finite system of deterministic operations, close each current list of questions under pulling back any question that can be asked after one allowed operation. Repeat, retaining the current partition at each round. An operation with a restricted domain must also record whether it is legal. Two objects agree after round j exactly when every legal experiment of length at most j gives the same answers and legalities. This follows by induction on the first operation.')
par('Every strict round splits some cell, so the process stabilizes after at most the number of vertices times (|X| – 1) strict rounds. At the fixed point the operations act on the cells themselves. This gives the least simultaneous refinement for deterministic, single-input, packet-free updates. Pages 3–4 address paid updates and combinations of inputs.')
par('<b>Cost convention.</b> We count persistent storage and fresh messages. A small partition can be expensive to compute. No time bound follows from its number of cells. The partition order is the classical information-lattice viewpoint [2].',11.1,14.3,shade=True)
end()

start('03   /   The compatibility theorem','Which local choices can coexist?')
par('An action e has a nonempty set L<sub>e</sub> of input vertices and a nonempty set J<sub>e</sub> of requested vertices. The receiver has precisely the input states and a fresh message with at most q<sub>e</sub> choices. It must produce the complete requested states for the same underlying x, including their visible values. Write S<sub>L</sub> for a tuple of states. All q are positive integers.')
par('An offline encoder sees x and may initialize any state. It chooses a fixed state at each vertex for that object and a message for each action. Codes are public. A vertex must have the same state however it is reached. This allows branching, simultaneous reads, joint outputs and cycles. It excludes path-dependent state unless that history is included in the task definition.')
sub('Theorem 2. Simultaneous compatibility')
par('A code with at most K<sub>v</sub> supplementary labels at each vertex exists exactly when there is one system of partitions satisfying all the following conditions.')
eq(r'S_v\succeq B_v,\qquad d(A_v,S_v)\leq K_v,\qquad d(S_{L_e},S_{J_e})\leq q_e.',15.6)
par('<b>Proof.</b> Given a code, take each partition to be the visible value and its saved label. At a fixed tuple of input states, a deterministic decoder has at most q<sub>e</sub> possible outputs. Conversely, use the numbering in Theorem 1. For each tuple of input cells, enumerate the distinct joint output tuples attained among compatible objects. The message selects the correct tuple. Because every occurrence of a vertex uses the same partition and numbering, all paths reconstruct the same states.')
sub('A recursive test with an obstruction witness')
par('Give each vertex the finite domain of valid partitions fitting its storage budget. Each action gives a table of allowed assignments on the union of its inputs and outputs. To remove v, collect all tables containing v. On the remaining vertices of those tables keep exactly the assignments that admit a common choice of v. Save one witness per retained assignment. Replace the collected tables by the new table.')
par('The new relation is the projection of the joint constraints. Induction proves that an empty table certifies impossibility. Otherwise reversing the eliminations lifts a feasible assignment. A failed row can be justified by recording one rejected constraint per candidate value of v, recursively down to original tables. The width of the retained boundaries controls table size [3].')
par('An isolated step can choose whatever refinement suits it. A shared intermediate vertex cannot silently change the meaning of its labels between steps. This quantifier change is the compatibility obstruction.',11.2,14.5,shade=True)
end()

start('04   /   The duality theorem','What is the optimal price of compatibility?')
par('Take n parallel copies. Every input in X<super>n</super> must work. Every action gets q<sub>e</sub><super>n</super> message choices. Let K<sub>n</sub> be the smallest possible maximum label count over vertices. Use base-two logarithms and write r<sub>e</sub> = log q<sub>e</sub>. Concatenation gives K<sub>a+b</sub> at most K<sub>a</sub>K<sub>b</sub>, so the limiting rate R exists.')
par('For block size k choose a law P on X and use k independent copies. Optimize over all deterministic systems S on X<super>k</super> refining the required tuples B<sub>v</sub><super>k</super>. No budgets are imposed within this optimization. With H denoting Shannon entropy, define')
eq(r'h_v=\frac{1}{k}H(S_v\mid A_v^k),\qquad b_e=\frac{1}{k}H(S_{J_e}\mid S_{L_e}).',15.5)
par('Let C<sub>k</sub>(P) be the convex hull of their cost vectors. The positive part of a real number z is written [z]<sub>+</sub>. Define the cost of storing all excess message bits at every vertex by')
eq(r'F(h,b)=\max_v h_v+\sum_e[b_e-r_e]_+,\qquad G_k=\max_P\min_{(h,b)\in C_k(P)}F(h,b).',14.4)
sub('Theorem 3. Construction and impossibility have the same limit')
eq(r'R=\lim_{n\to\infty}\frac{\log K_n}{n}=\inf_{k\geq 1}G_k=\max_{P,\lambda,\mu}\ \inf_{k\geq 1} c_k(P,\lambda,\mu),',15.8)
eq(r'c_k(P,\lambda,\mu)=\min_S\left[\sum_v\lambda_v h_v+\sum_e\mu_e (b_e-r_e)\right].',15.5)
par('The vertex weights λ form a probability vector. Each action weight μ ranges independently from 0 to 1. The minimum in c<sub>k</sub> is over single partition systems. One common law and one common set of weights suffice to certify R against all block sizes. A computation at a single k need not be such a certificate.')
par('<b>First inequality.</b> Any actual k-copy code gives a candidate S. Its h values are at most log K<sub>k</sub> / k, and every b is at most the corresponding packet rate, by Theorem 2. This holds under every law. Hence G<sub>k</sub> is at most log K<sub>k</sub> / k.')
par('Page 5 proves R at most G<sub>k</sub> for each k. Therefore G<sub>k</sub> converges to R even if it is not monotone. Storing excess bits everywhere is a deliberately simple construction. Actual block codes have no excess, which is why this construction loses nothing in the limit.',11.1,14.3,shade=True)
par('<b>Recovering Note 3.</b> Take a chain of actions, each reading one vertex and producing the next. Let X be the set of allowed traces and make the visible coordinate the only local requirement. The initial state can hold the initial label. At the last vertex one may discard the label. This recovers the same operational problem. The interval scheduling formula of Note 3 can give a tighter construction at a fixed block size. The two limiting values agree.',11.1,14.3)
end()

start('05   /   Proof of Theorem 3','Making every input work at once')
sub('A. Turn the entropy costs into a zero-error code')
par('Fix k. For each empirical distribution P of n inputs, take an optimal mixture of systems from page 4, with weights θ<sub>l</sub>. The list of all systems is finite for fixed k. In the segment for system l prescribe the following number of copies of each k-tuple u.')
eq(r'N_{\ell,u}=\left\lfloor(n/k)\theta_\ell P^{\otimes k}(u)\right\rfloor.')
par('Before rounding, each source letter a occurs nP(a) times across all positions. Rounding down leaves a bounded number of leftover letters. Put these in a fixed order at the end and store them directly. Permuting blocks within each segment gives an arranged set of words of size at least 2 raised to nH(P) divided by a polynomial in n. Indeed segment multinomial log counts sum to nH(P) up to O(log(n+1)). Every one of finitely many counts changes by O(1) in rounding, changing its x log x term by at most O(log(n+1)).')
par('A uniform coordinate permutation of any word of type P is uniform in that type class, whose size is at most 2 raised to nH(P). The chance of landing in the arranged set is therefore inverse polynomial or better. A polynomial list of independent permutations misses a particular word with probability below 1/(2|X|<super>n</super>) if chosen long enough. A union bound supplies a public list covering the class. The type and a working permutation index take O(log(n+1)) bits [4].')
par('For arranged words, the block type in every segment is fixed. Conditional multinomial counts allow indexing a vertex cell given its visible value in at most n h<sub>v</sub> + O(log(n+1)) bits, and a joint output given its inputs in at most n b<sub>e</sub> + O(log(n+1)) bits. Use the mixture averages here. Fix the index widths and orderings by type.')
par('Put the type, permutation, leftover letters and every message suffix beyond the floor of n r<sub>e</sub> bits into one common header stored at every vertex. At least one input is always present. Its header completes the packet and is copied to the outputs. The receiver can reorder visible words as needed. All states agree on all paths. Peak storage is at most nG<sub>k</sub> + O(log(n+1)) bits. Constants may depend on the network and k.')
sub('B. Prove the dual identity')
par('Finite minimax [5] exchanges mixture of systems and prices, since maximizing a linear payment over λ,μ gives F. Thus G<sub>k</sub> = max c<sub>k</sub>. For fixed prices and P, concatenation gives c<sub>dk</sub> at most c<sub>k</sub>. Take maximizers for factorial block sizes and a convergent subsequence in the compact domain. For each fixed k, all late factorials are multiples of k. By continuity, c<sub>k</sub> at the limit is at least R. The reverse inequality follows from c<sub>k</sub> at most G<sub>k</sub>.',11.15,14.35)
end()

start('06   /   Recursion and symmetry','Compress the search without losing a solution')
sub('From partitions to tables of possible continuations')
par('For fixed k, law and prices, c<sub>k</sub> is a sum of local costs. Use the same elimination order as in Theorem 2. The table at a boundary now records the minimum cost of the eliminated interior for each fixed assignment of the boundary partitions. Collect every table touching the next vertex, sum the costs and minimize over its candidates. Keep a minimizing witness. Induction gives the correct value because no untouched term depends on the eliminated choice.')
eq(r'M(a)=\min_s\ \sum_{f:\,v\in\mathrm{scope}(f)} f\left((a,s)|_{\mathrm{scope}(f)}\right).',15.6)
par('One can retain a complete tradeoff rather than one price. Replace sums of costs by sums of attainable vectors and minimization by union followed by removal of coordinatewise dominated vectors. All surrounding costs add the same vector for a fixed boundary, so removing a dominated vector cannot hurt. The convex hull is needed only when taking mixtures.')
sub('Treat the boundary assignments themselves as objects')
par('The table depends on a boundary assignment only through its induced subproblem. For example, any permutation of the k-copy sample space that preserves the law, the visible and answer partitions of the subproblem, and all its table values under simultaneous relabeling, takes completions bijectively to completions. Hence its orbits can be represented by single rows. Store a permutation to transport a witness back. Once a boundary is fixed, use its stabilizer on the remaining choices.')
par('More generally, to merge two assignments for all subsequent tests, retain their separate names on the outside and share their identical attainable interior cost sets on the inside. Applying the same principle to the next boundary is a recursion on strategies. It is useful when the number of distinct tables is small. It need not be small in the worst case.')
sub('Symmetry of a problem does not force invariant solutions')
par('Take four input objects and three constant-view storage vertices. Any two vertices must determine the object. The three partitions into two pairs work together and need two labels each. Every permutation of the four objects preserves the task. Yet a partition fixed by every permutation is either constant or discrete. With only such partitions available, two labels cannot work.')
par('The correct reduction preserves orbits of whole configurations and the relative positions of their partitions. Choosing the same canonical two-pair partition independently three times destroys recovery. Page 12 gives the three compatible partitions explicitly.',11.3,14.4,shade=True)
end()

start('07   /   Lower bounds from one copy','What the correlations have to obey')
par('Fix a law P. Use X also for the random object. Allow arbitrary jointly distributed finite variables T<sub>v</sub> given X, each determining B<sub>v</sub>. Define a set function and one-copy costs by')
eq(r'f(U)=I(X;T_U),\quad h_v=f(\{v\})-H(A_v),\quad b_e=f(L_e\cup J_e)-f(L_e).',14.6)
sub('Proposition 4. A necessary condition stronger than mutual information')
par('In a lower-bound optimization we may require f to be a normalized entropy vector in the following sense. It must lie in the closure of positive rescalings of entropy vectors, and in particular must be monotone, vanish at the empty set and satisfy submodularity.')
eq(r'f(U)+f(W)\ \geq\ f(U\cup W)+f(U\cap W).',15.4)
par('Indeed take any deterministic k-block system S and an independent uniform index j. At every vertex use the same earlier objects and the same index. With the source on the left now the selected copy, the chain rule gives, for every nonempty U,')
eq(r'T_v=(j,X_{<j},S_v),\qquad I(X_j;T_U)=\frac{1}{k}I(X^k;S_U)=\frac{1}{k}H(S_U).',15.1)
par('The empty set gives zero. These identities preserve every normalized cost on page 4. Thus minimizing weighted costs over one-copy variables with these additional inequalities is a valid lower bound. Dropping the inequalities is still a lower bound, potentially much weaker. The example on page 11 separates them.')
sub('A quick test for an action that combines inputs')
par('If a set L of constant-view vertices recovers a full one-bit source with no message, f(L) is one. Subadditivity forces the singleton costs to sum to at least one. Without this requirement two random variables can each be independent of X while their pair determines X.')
sub('Which law and which prices?')
par('If a group acting transitively on X preserves every individual visible and answer partition, uniform P is worst at each block size and price vector. The minimum of nonnegatively weighted conditional entropies over systems is concave in the joint block law. Average over independent group actions on the k copies. They permute the strategies and turn any product law into the uniform product law.')
par('At a fixed invariant law, averaging prices over symmetries of the task network is also safe. The minimum of linear costs is concave in the prices. These two averaging arguments are separate. Joint concavity in the law and prices is not assumed.',11.1,14.3,shade=True)
end()

start('08   /   An achievable class','Build the summaries from shared choices')
par('A directed acyclic graph of finite auxiliary variables Y describes choices made once and reused. Generate each node from X and its parents, independently of other nondescendants given those variables. A vertex v retains the variables in a set D<sub>v</sub> that contains all ancestors of its members. The full state in the one-copy calculation is')
eq(r'T_v=(B_v,Y_{D_v}),\qquad P(y\mid x)=\prod_a P(y_a\mid x,y_{\mathrm{pa}(a)}).',15.5)
sub('Proposition 5. The one-copy costs are achievable asymptotically')
par('For fixed P each such vector from page 7 can be approached from above in normalized deterministic block entropy costs. The construction generalizes the chain case in Note 3 [1]. Fix an empirical input law Q on k objects. Round the induced joint law to a joint type while preserving the input counts, rounding within each value of X. Entropy changes by O(log(k+1)/k) for fixed alphabets. Use the unrounded Q law for exponents.')
par('<b>Cover.</b> For each node a and admissible parent word tuple, draw independently from the conditional type class given its parents. Make the list size a sufficiently large polynomial in k times 2 raised to k I(X ; Y<sub>a</sub> | parents), rounded up. A draw extends a fixed admissible full prefix in topological order with probability at least the reciprocal exponential divided by a polynomial, by the ratio of conditional type counts. The exponent follows from the factorization. The chance of missing any fixed prefix can be made at most exp(–k²).')
par('<b>Count.</b> Fix any tuple E of visible or required words and nondescendant nodes including the parents but excluding a. Compatibility with this marginal type has probability at most a polynomial times 2 raised to –k I(E ; Y<sub>a</sub> | parents). The expected count has exponent')
eq(r'I(X;Y_a\mid\mathrm{pa})-I(E;Y_a\mid\mathrm{pa})=I(X;Y_a\mid E).',15)
par('For count Z of mean M, the exponential moment at one is at most exp((e – 1)M) by independence. Hence Z exceeds 2M + k² with probability at most exp(–k²). A union bound over exponentially many fixed word tuples gives public lists meeting both requirements. Select the first valid extension at each node.')
par('<b>Decode.</b> From the available states, first enumerate the required B words of the requested vertices. Retain all common nodes and add the missing ones in topological order. No missing node has a descendant already held, by ancestor closure. The exponents add to b<sub>e</sub> by the chain rule. Starting instead with A<sub>v</sub> gives h<sub>v</sub>. Include the empirical type at logarithmic cost. Averaging over empirical types of independent P draws gives the claimed entropy bounds by continuity.',11.25,14.5,shade=True)
end()

start('09   /   A finite description','One auxiliary per connected set suffices')
par('Make an undirected graph on the vertices by joining every pair that occurs together in L<sub>e</sub> union J<sub>e</sub> for some action. Let F be the family of distinct nonempty scopes used on page 7. It contains the vertex singletons, the input sets and the unions of inputs and outputs. Each is a clique in this graph.')
sub('Theorem 6. A bounded form for the construction on page 8')
par('Every attainable vector of costs in that construction has an equivalent realization with at most one node per nonempty connected vertex subset C. The node is held exactly on C. Its permitted parents are nodes held on strict supersets. Its alphabet size can be bounded by')
eq(r'|\mathcal{Y}_C|\ \leq\ |X|+|\{U\in\mathcal{F}:U\cap C\ne\varnothing\}|.',16)
par('For a path on v vertices the possible supports are just the v(v+1)/2 nonempty intervals. The alphabet bound is at most |X| + 2v – 1. Endpoints fixed to their visible values can be excluded. This resolves the size of the search within the shared-variable class.')
sub('Proof, step 1. Split disconnected uses')
par('Delete unused nodes. The support of a parent contains the support of its child. Split a node into one copy for each connected component of its support, using the original conditional channel. Each copy takes as parents the copies on the unique parent components containing its own component. Use conditionally independent draws for these copies.')
par('For any required scope U, all its vertices using a particular node are in a single component, since U is a clique. The same holds for all parents, with matching component choices. Thus the entire ancestor-closed collection seen in U has precisely its old joint law with X, up to renaming. Every entropy used in a cost is preserved, even though correlations between distant scopes can change.')
sub('Step 2. Merge equal supports')
par('Group the variables with the same support into a tuple. Generate these tuples in order of decreasing support size, keeping the original conditional order inside each tuple. Every external parent is on a strict superset. Including unused strict supersets as parents does not change the channel. This produces a fixed finite graph once the task network is known.')
par('The important symmetry here is the ability to change the internal description of a shared choice while preserving the law seen by every action. Keeping only singleton laws would fail at a recombination. Step 3 uses precisely which groups of variables each action can see.',11.2,14.5,shade=True)
end()

start('10   /   Removing excess auxiliary values','What survives a change of description?')
sub('Step 3. Compress one conditional alphabet at a time')
par('Consider the tuple Y on support C. Include all strict superset nodes as parents and fix one positive-probability parent value p. Any scope meeting C sees Y and all those parents. A scope missing C sees neither Y nor any of its descendants. For each possible y at p, keep a vector consisting of the conditional law of X given p,y with one coordinate omitted, and the numbers')
eq(r'H(X\mid T_U,\,Y=y,\,\mathrm{parents}=p),\qquad U\in\mathcal{F},\ U\cap C\ne\varnothing.')
par('Carathéodory preserves the average vector using at most the number of values in Theorem 6. More explicitly, multiply each conditional probability of y given x,p by the ratio of the new and old weights of y given p. Preserving the conditional law of X makes these probabilities sum to one on the support. Use any normalized channel at null inputs. Keep descendant kernels unchanged.')
par('The joint law within each retained p,y slice is unchanged after conditioning. Thus all entropies in scopes meeting C are preserved on averaging. Marginals of scopes missing C are unchanged by summing out the node and its descendants. The surviving y values can be renumbered separately at each p, because every user and descendant knows p. Adjust the affected channels accordingly. Iterate over the finite graph.')
par('<b>Consequence.</b> The resulting space of channels is compact, with finitely many bounded alphabets. Time sharing is allowed by giving all vertices the same flag, independent of X, to select the scheme and applying the reduction again. Hence the cost set for fixed P is convex as well. This is a finite-dimensional upper-bound optimization. Its dimension can still be very large.',11.15,14.3,shade=True)
sub('A bounded approximation on the lower-bound side')
par('Suppose every action has one input vertex. For the unrestricted one-copy relaxation of page 7, merge values of each T<sub>v</sub> with the same B<sub>v</sub> and the same coordinatewise rounded posterior law of X. Round down to a grid of spacing 1/N. This uses at most |range B<sub>v</sub>| times (N + 1) raised to d values, d = |X|. Each posterior differs from its merged average by total variation at most ε = d/(2N).')
par('For d at least two and N at least d, the loss in singleton information is at most')
eq(r'\delta=h_2(\varepsilon)+\varepsilon\log_2(d-1).',15)
par('Couple the two laws by matching their common mass and bound the conditional entropy by the mismatch flag and the remaining alternatives. Joint information cannot increase under merging. Thus h never rises and b rises by at most δ for a single input. Weighted error is at most δ times the sum of action prices. This argument does not preserve extra entropy-cone constraints or control a joint input by singleton posteriors.',11.05,14.2)
par('<b>How to use both bounds.</b> Fix a law and prices. Minimizing the payment over arbitrary descriptions gives a lower bound on the infimum in Theorem 3. Minimizing over the shared choices of page 8 gives an upper bound by Proposition 5. Taking the supremum over laws and prices in each bound brackets R.',11.05,14.2)
end()

start('11   /   Splitting and recombination','One bit, three different answers')
par('Let m storage vertices have constant visible values and no local questions. A separate terminal has visible value X, a bit. Each allowed team of storage vertices must reconstruct the terminal with no packet. Let D be the nonempty family of teams and let t be the minimum team size, at least two. The one-copy costs below use a fair bit. Upper constructions also satisfy the corresponding bounds for any source law.')
sub('Theorem 7. Which correlations can a coding model afford?')
table(['Model','Optimum peak rate'],[
 ['Arbitrary finite random descriptions, information alone','0'],
 ['Actual exact codes over many copies','1 / t'],
 ['One-copy shared-variable construction, exact recovery','Minimum peak hitting probability']],[311,195],22)
par('<b>Arbitrary correlations.</b> For each team separately choose independent fair bits at all but one of its members. Choose the final bit to give parity X. Use fresh randomness for every team. Each vertex sees a tuple independent of X, but every team recovers X. Thus charging just singleton mutual information suggests zero. Page 7 rules this out for operational codes.')
par('<b>Operational answer.</b> A smallest team must distinguish all binary words, so the sum of its log label counts is at least n. Conversely take a field of size q = 2 raised to b with q + 1 at least m. Regard tb bits as t coefficients of a polynomial of degree less than t. Give each vertex one evaluation at a different field point, allowing the leading coefficient as the point at infinity. Any t recover by interpolation. If infinity is used, subtract the known leading term first. The peak rate is exactly 1/t.')
par('<b>Shared variables.</b> A hitting set meets every team. Let ν range over probability distributions on hitting sets. The optimum for page 8 with zero edge information is')
eq(r'\tau=\min_\nu\max_i\Pr_{H\sim\nu}(i\in H)=\max_{\lambda\in\Delta_m}\ \min_{H\ \mathrm{hitting}}\quad\sum_{i\in H}\lambda_i.',15.6)
par('For the upper bound, draw a common flag H independently of X. Include X in the local variable at each selected vertex, with a constant elsewhere. For the lower bound, page 12 shows that at each realization the vertices that individually determine X must hit every team. Information at a vertex is at least the probability it determines the fair bit. Finite minimax proves the displayed dual.')
par('For all teams of size t, a hitting set has at least m – t + 1 members. Uniformly rotating a minimum one attains equal loads, giving τ = (m – t + 1)/m. At m = 3, t = 2 this is 2/3. For t near m/2 the factor over the operational optimum grows without bound.',11.1,14.3,shade=True)
end()

start('12   /   The support obstruction','How shared choices restrict the answers')
par('For any realized local state s<sub>i</sub>, let C<sub>i</sub>(s<sub>i</sub>) be the set of source values that can produce it with positive probability. For a jointly realized tuple of states under the shared-variable construction of page 8, the possible sources are exactly')
eq(r'\mathrm{supp}(X\mid T_J=s_J)=\bigcap_{i\in J} C_i(s_i).',16.2)
par('<b>Proof.</b> The forward inclusion holds for any random descriptions. Conversely take a source value in every set. The deterministic answers agree with it. The observed auxiliary variables are consistent on overlaps because the tuple was realized. Their union contains every parent of every observed node. Each local channel factor is positive for the proposed source, as witnessed at a vertex seeing that node. Their product is positive. Unseen descendants sum out. This proves the reverse inclusion.')
par('With a binary source, each local support at a realization is either the actual singleton or both possibilities. If the team recovers the bit, some member must have a singleton. For a fair bit, one minus the mean posterior entropy at a vertex is at least its probability of a singleton. This completes the proof on page 11.')
sub('The first block where geometry helps')
par('On two source bits, each local support can instead have two elements. These three partitions have singleton intersections across any two different columns. The labels give x, y and their parity.')
def partitionpicture():
    global y
    ph=147
    c.setFillColor(HexColor('#F1F6F8'))
    c.rect(x,y-ph,span,ph,stroke=0,fill=1)
    for i,caption in enumerate(('First bit','Second bit','Parity')):
        x0=x+span*(i+.5)/3
        top=y-39
        text(x0-fonts.stringWidth(caption,'Helvetica-Bold',11)/2,y-18,caption,11,'Helvetica-Bold',navy)
        for j,k in [(0,0),(0,1),(1,0),(1,1)]:
            cx=x0+(k-.5)*57
            cy=top-j*44-8
            a=(j,k,j^k)[i]
            c.setFillColor(teal if not a else rust)
            c.roundRect(cx-23,cy-17,46,34,6,stroke=0,fill=1)
            text(cx-7,cy-4,str(j)+str(k),12,'Helvetica-Bold',white)
        if i<2:
            c.setStrokeColor(edge)
            c.line(x0+span/6,y-12,x0+span/6,y-ph+12)
    caption='Within a panel, points of the same color share a label.'
    text(x+(span-fonts.stringWidth(caption,'Helvetica',10))/2,y-ph+13,caption,10,'Helvetica',muted)
    y-=ph+10
partitionpicture()
par('Any two colors read at their respective panels identify exactly one point. The three panels are equivalent under relabeling the four inputs. Their relative arrangement carries the information that is lost if we choose a representative of each orbit independently.',11.15,14.4,shade=True)
par('<b>Could we pay for residual uncertainty?</b> For all pairs set b<sub>ij</sub> = H(X | T<sub>i</sub>,T<sub>j</sub>) / k for k fair bits. The identity on page 13 gives h<sub>i</sub> + h<sub>j</sub> at least 1 – b<sub>ij</sub> even without recovery. Averaging, F is at least 1/2 plus the sum of b<sub>ij</sub> minus half their mean. Equality at 1/2 requires every residual to vanish. By compactness on page 10 the penalized minimum in this class is strictly above 1/2 below the block size on page 13.',11.05,14.2)
end()

start('13   /   An exact block-length theorem','How many copies are necessary?')
par('Take m at least three and require every pair of storage vertices to recover the input. Use k fair source bits as one symbol with Q = 2 raised to k possible values. For the shared-variable class, ask for zero residual information on each recovery and peak mutual information at most k/2. This is a question about the inner block size of the entropy construction. The actual deterministic code below also works at that exact length.')
sub('Theorem 8. The first optimal block for all pairs')
eq(r'k_{\min}(m)=2\left\lceil\log_2(m-1)\right\rceil.',19)
table(['Summaries m','3','4','5','6','9','10','17','257'],[['Minimum k']+[R['threshold']['min_blocks'][str(t)] for t in (3,4,5,6,9,10,17,257)]],[122]+[48]*8,21)
par('The interpolation code of page 11 with t = 2 gives the upper bound. For the lower bound we allow all the stochastic choices on page 8. Take two vertices i,j and let W be the tuple of all their common auxiliary nodes. Their other variables are independent given X,W. Indeed the common set contains its ancestors, and the two private parts have no dependencies on one another after conditioning. The factorization then gives')
eq(r'I(X;T_i)+I(X;T_j)-I(X;T_i,T_j)=I(X;W)+I(T_i;T_j\mid W).',14.1)
par('The pair recovers k bits. The left side is at most zero, the right side at least zero. Thus W is independent of X, and the two descriptions are independent given W. For a realized pair and its unique source value x, Bayes’ rule and the two conditional independences imply')
eq(r'1=\Pr(x\mid T_i,T_j)=Q\,\Pr(x\mid T_i)\Pr(x\mid T_j).',15.6)
par('Apply this simultaneously to every pair at the same realization. With at least three vertices, all the posterior probabilities of the realized x must equal 1 divided by the square root of Q. Every positive local posterior entry occurs in some realization, so each local support is uniform on exactly q elements, where q is the square root of Q. In particular k must be even.')
par('Each support contains the realized point. Two of them share no other point, by page 12 and exact recovery. Count the other points to get')
eq(r'm(q-1)\leq q^2-1,\qquad m\leq q+1.',16)
par('This is the familiar direction count of an affine plane [7,8]. The posterior argument explains why arbitrary hidden random choices subject to the parent rule cannot evade it. A deterministic k-bit code with label counts at most 2 raised to k/2 is a special case.',11.2,14.4,shade=True)
end()

start('14   /   Recursing on a recovery requirement','From arbitrary teams back to pairs')
par('Take m greater than t, with t at least two. Require every t summaries to recover the k fair bits. Use the same shared-variable model, now with at most k/t bits of information per summary. Write Q = 2 raised to k and q = Q raised to 1/t.')
sub('Theorem 9. Rigidity at the optimum')
par('Then t divides k, and m is at most q + t – 1. For each s from one through t, every realized s-tuple has a uniform posterior on exactly q raised to t – s possible sources. For triples, the exact first block is')
eq(r'k_{\min}(m,3)=3\left\lceil\log_2(m-2)\right\rceil\qquad (m\geq 4).',17)
par('<b>Group a team into two parts.</b> The union of the nodes known to a group contains all their ancestors. The identity on page 13 therefore applies to a group and the next member. Adding members one by one, joint information cannot exceed the sum of individual costs. A t-team recovers k bits, so every step is an equality in every order. Each common tuple is independent of X and the two parts are independent given it.')
par('Fix a realization and its true source x. Write p<sub>J</sub> for the posterior probability of x given the labels of J. The Bayes calculation now gives p<sub>J</sub> = Q p<sub>J minus i</sub> p<sub>i</sub> when J has two to t members and contains i. In particular,')
eq(r'1=Q^{t-1}\prod_{i\in J}p_i\quad (|J|=t),\qquad p_i=q^{1-t},\qquad p_J=q^{|J|-t}.',15.6)
par('Indeed swapping one member of a t-team makes every p<sub>i</sub> equal, since m exceeds t. Apply the formula to each positive posterior entry. Taking t – 1 summaries shows q is an integer, so t divides k.')
par('<b>Fix t – 2 summaries.</b> They leave q² sources, with the empty tuple allowed. Each of the remaining m – t + 2 summaries leaves q points inside that set. By the intersection identity on page 12 these sets are disjoint outside x. Counting gives (m – t + 2)(q – 1) at most q² – 1, as claimed. This extends the elementary direction count from orthogonal arrays [10] to this stochastic class.')
sub('Triples attain the bound')
par('Over the field of even order q, take the q + 2 rows below and give each vertex the dot product of its row with the three source symbols. Use any m rows of this classical hyperoval construction [11].')
eq(r'(1,a,a^2)\quad(a\in\mathbb{F}_q),\qquad (0,0,1),\qquad (0,1,0).',15.5)
par('Three ordinary rows form a Vandermonde matrix. With one special row, the determinant is the difference of the two distinct parameters or of their squares. Squaring is injective here. With both special rows it is a unit. Thus any three suffice. Taking the smallest power of two at least m – 2 gives the formula. The general count alone need not give the sharp answer for larger teams.',11.1,14.2,shade=True)
end()

start('15   /   Beyond the complete graph','When only some pairs must recover')
par('Let a connected nonbipartite graph G specify the allowed pairs. The actual asymptotic optimum is still 1/2. Put Q = 2 raised to k. In the shared-variable class suppose the fair k-bit source is recovered exactly on every edge with at most k/2 bits of information per vertex.')
sub('Proposition 10. A finite geometric characterization')
par('Such variables exist exactly when Q = q² for an integer q and the following data exist. At each vertex i choose a probability distribution ν<sub>i</sub> on q-element subsets of a common Q-element set. Require')
eq(r'\Pr_{C\sim\nu_i}(x\in C)=1/q\quad\mathrm{for\ every}\ x,\qquad |C\cap D|=1')
par('where the last condition applies to every pair of positive-weight sets from adjacent vertices.')
par('<b>Necessity.</b> On any realized tuple the logarithms of the posterior probabilities at the ends of an edge sum to –k by page 13. An odd cycle forces the value –k/2 at every vertex on it. Connectivity propagates that value. Every local posterior is therefore uniform on q points.')
par('Remove the terminal from the auxiliary graph. Its state can be taken to be X, as recovery already gives X. Split the remaining uses into connected components as on page 9, using the graph G. This preserves every joint law required on an edge, together with the source. We may now work with the split realization.')
par('After this split every nonsingleton node belongs to the common part of some edge. Order these shared nodes topologically. For each node its ancestors and itself are independent of X by page 13 on that edge. Its conditional law given its parents is thus independent of X. Consequently the entire shared tuple is independent of X. Fix any positive value of that tuple. The remaining private channels are independent given X and their local shared parents. Additional shared values do not alter a local posterior.')
par('Under that conditioning, two adjacent local states are independent. Indeed their conditional entropies of X are both k/2, their pair recovers X and the private draws are independent given X. The identity on page 13 now has zero common term. Every pair of positive local supports on an edge occurs, and its intersection is a singleton. Averaging each uniform posterior gives inclusion probability 1/q.')
par('<b>Sufficiency.</b> Given x, sample C independently at each i with probability q ν<sub>i</sub>(C) on sets containing x and zero elsewhere. The inclusion equation normalizes the channel. The posterior is uniform on C, and the pair intersection uniquely recovers x. This uses only private auxiliary nodes.',11.1,14.3,shade=True)
par('<b>A coloring test.</b> Fix a realized tuple and draw a uniform source point other than the actual one. Vertices whose supports contain it form an independent set. Each vertex appears with probability (q – 1)/(q² – 1) = 1/(q + 1). Scaling these probabilities on independent sets by q + 1 gives a fractional coloring of total weight q + 1. Conversely, a proper coloring with q + 1 colors suffices by assigning one evaluation direction to each color. Bipartite graphs with an edge already attain the information bound on one bit by a common fair flag choosing which side reveals it.',11.1,14.15)
end()

start('16   /   An application to shared storage','Can a clever private summary beat a prefix?')
par('Take d independent messages, with all binary strings of the prescribed lengths legal. One shared vertex holds a label C visible to all receivers. Receiver i has selected other messages as side information, and an additional private label Z<sub>i</sub>. From those states it must recover its own message. Both kinds of labels may depend on all messages. This is a special case of Theorem 2 with one recovery action per receiver and no packet.')
par('Write a<sub>i</sub> for the message rates, z<sub>i</sub> for the private storage budgets and D for the directed side-information graph. Let β<sub>D</sub>(a) denote the least asymptotic shared rate with no private labels, the usual index coding cost at message rates a [9]. Budgets are in bits per copy, with rounding and sublinear overhead allowed. Define the cost at real rates by continuity. Padding by sending missing bits directly gives the sum of absolute rate differences as a Lipschitz bound.')
sub('Theorem 11. An exact reduction for private labels')
eq(r'\mathrm{minimum\ shared\ rate}=\beta_D\left((a-z)_+\right).',16.4)
par('For achievability, keep as much of the requested message as fits locally, then use a shared code on the remaining suffixes. Each receiver knows the corresponding suffixes of all its side messages. The converse allows arbitrary joint processing at every private vertex.')
sub('Proof by restricting the input alphabets')
par('At finite length let M<sub>i</sub> be the number of possible values of message i and K<sub>i</sub> the largest private alphabet allowed there. Fix C and the side messages seen at i. There are at most K<sub>i</sub> different requested values among all compatible inputs. Any larger list would contradict recovery.')
par('Independently choose a uniform subalphabet of the following size in each coordinate.')
eq(r'N_i=\max\left\{1,\left\lfloor M_i/(4dK_i)\right\rfloor\right\}.',15.2)
par('Condition on a fixed input tuple surviving. For each receiver, the chance that a competing symbol on its old list also survives is at most (K<sub>i</sub> – 1)(N<sub>i</sub> – 1)/(M<sub>i</sub> – 1), at most 1/(4d). Singleton alphabets have no conflict. The conditioning leaves the other members of its subalphabet uniform. The old list was fixed before restriction.')
par('By a union bound and averaging there are subalphabets on which at least three quarters of the product tuples have no surviving competitor at any receiver. The same shared label recovers each of those tuples using side information alone. It remains to cover the other quarter at negligible cost.',11.2,14.3,shade=True)
end()

start('17   /   Completing the reduction','A five-cycle with an exact storage price')
par('Permute each restricted alphabet independently. Any fixed input lands in the good set with probability at least 3/4. A public list of O(1 + log of the product size) such permutations covers the whole product by a union bound. The encoder chooses a successful one and appends its index to C. Each receiver permutes its side information, decodes within the known good set and inverts its own permutation. Only O(log(n+1)) extra bits are needed at length n for fixed rates.')
par('The log of the restricted alphabet size is at least the positive part of log M<sub>i</sub> minus log K<sub>i</sub>, up to a constant depending only on d. Restrict further to powers of two if needed. Divide by n and use continuity to prove Theorem 11. The argument depends on the full product domain and access to complete side messages. Arbitrarily correlated source supports need a different proof.')
sub('Shared and private labels under the same cap')
par('For unit message rates let β be the usual equal-rate broadcast cost. With a common peak budget R, Theorem 11 and homogeneity require R at least β times (1 – R) when R is at most one. The construction meets equality. Hence')
eq(r'R=\frac{\beta}{1+\beta}.',18)
par('On the five-cycle each receiver sees its two neighbors. The known index coding rate is β = 5/2 [9]. The resulting peak is 5/7. Here is a direct seven-bit implementation of the upper bound.')
def cyclepicture():
    global y
    import math
    center=(x+84,y-70)
    points=[(center[0]+59*math.sin(2*math.pi*i/5),center[1]+59*math.cos(2*math.pi*i/5)) for i in range(5)]
    c.setStrokeColor(teal)
    c.setLineWidth(2)
    for j,a in enumerate(points):
        c.line(*a,*points[(j+1)%5])
    for j,(u,v) in enumerate(points):
        c.setFillColor(navy)
        c.circle(u,v,11,stroke=0,fill=1)
        text(u-3,v-3.5,str(j),10.4,'Helvetica-Bold',white)
    tx=x+182
    for i,(head,body) in enumerate([
        ('Keep five bits locally','Reserve the other two, one for each incident edge.'),
        ('Store five shared bits','For each edge, save the parity of its two reserved bits.'),
        ('Read the two incident parities','Each neighbor’s message gives its contribution. Remove'),
        ('','that contribution to recover the requested bit.')]):
        top=y-17-i*43+(30 if i==3 else 0)
        if head: text(tx,top,head,11,'Helvetica-Bold',teal)
        text(tx,top-14,body,10.4,'Times-Roman')
    y-=151
cyclepicture()
par('In this model a private label encoding a complicated function of all five messages can offer no asymptotic improvement over storing the first five requested bits. The converse proves the optimality of the simple allocation. The input value 5/2 is an established result, independent of this reduction.',11.2,14.4,shade=True)
end()

start('18   /   Computational checks','How to reproduce and challenge the claims')
par('The accompanying Python programs use only the standard library for the mathematical tests. Run <b>python3 check.py</b> from the unified directory. Compare the JSON with results.json. The report generator separately requires ReportLab and Matplotlib. All counts below refer to finite examples.')
table(['Experiment','Count','Comparison'],[
 ['Partition domains',R['partition_domains'],'All maps up to five inputs, modulo renaming'],
 ['Finite task networks',R['networks']['instances'],'Exhaustive search against elimination'],
 ['Elimination orders',f"{R['networks']['order_tests']:,}",'Witness recovery and direct validity'],
 ['Local support equalities',f"{R['support']['intersection_checks']:,}",'Direct joint support and intersections'],
 ['Threshold families',R['coalitions'],'All hitting sets for each tested pair of sizes'],
 ['Exhaustive decodes',f"{R['threshold']['exhaustive_decodes']:,}",'All data and teams in small field examples'],
 ['Hyperoval decodes',f"{R['triples']['exhaustive_decodes']:,}",'All inputs and triples over fields of size 2, 4 and 8'],
 ['Posterior cells',f"{R['triples']['posterior_cells']:,}",'Sizes after each prefix of those ordered triples'],
 ['Larger seeded decodes',f"{R['threshold']['seeded_decodes']:,}",'Fields through 256 elements, up to six inputs'],
 ['Five-cycle recoveries',f"{R['pentagon']['recoveries']:,}",'All ten reserved bits and all receivers'],
 ['Subalphabet pairs',R['restriction']['subgrids'],'Good fraction in a small private-label code']
],[153,62,291],20)
sub('What the programs do')
par('<b>finite.py</b> generates each admissible partition by adding one object at a time. It tests a fixed storage and packet budget, and either returns actual state partitions or reports infeasibility. A separate brute-force mode enumerates their Cartesian product. Among the 675 seeded task networks, 393 were feasible. An independent map enumeration checks the partition domains used in both searches.')
par('<b>designs.py</b> constructs binary extension fields by polynomial arithmetic and selects evaluation directions, including infinity. It decodes by elimination and implements the five-cycle construction. The experiments check all 35 binary basis vectors of that linear scheme in addition to the table above.')
par('<b>check.py</b> also tests the support identity for a shared parent and three private children. The private-label example has two eight-symbol messages, shared difference of their high parts and one private low bit each. With two symbols chosen in each alphabet, the exact average fraction of conflict-free tuples is 36/49. This is a small illustration of the conditional counting argument, with a different subalphabet size from the theorem.')
par('The code does not optimize the full auxiliary-variable problem or formally verify the proofs. The finite examples can catch mistakes in a construction. They cannot by themselves certify a general entropy limit.',11.2,14.3,shade=True)
end()

start('19   /   Scope and references','What has been unified?')
par('The same partition system is the object in all three theorems. Its local cells answer questions. Its joint cells must satisfy every permitted action. The weighted entropy cost of these same systems supplies the dual. This is a theory of exact finite tasks with a fully informed encoder and specified access rules.')
sub('The outstanding distinction')
par('Theorem 6 bounds the description of the one-copy shared-variable construction. Page 10 also gives a finite approximation for a one-copy relaxation when every action has only one input. The two bounds need not agree in networks with recombination. Theorem 8 shows that even the most general allowed shared auxiliaries can require growing blocks as the network grows.')
par('For a simple chain, whether the unrestricted one-copy information bound equals the optimal rate remains open in this draft. The multi-input examples cannot decide that question. They also do not rule out other finite descriptions of the general optimum. A promising next step is to compare the bounded descriptions at the first pair of adjacent hidden stages, retaining their common choices explicitly.')
par('The recursive ATG idea used here means applying the distinction test again to strategy tables, auxiliary supports and obstructions. The actual proofs use finite partitions, type counting, conditional independence, symmetry and finite geometry. They assume no general ATG principle. Transferring the results to proof lengths or computational running times would require new reductions preserving those costs.',11.1,14.3,shade=True)
sub('References and related results')
root='https://github.com/jacobalansussman/mathslop/tree/main/papers/geometry-of-representations'
ref(1,'Geometry of Mathematical Representations, notes 1–3. Definitions and the chain model.',root)
ref(2,'S. Hunt, D. Sands and S. Stucki. Reconciling Shannon and Scott with a Lattice of Computable','https://arxiv.org/abs/2211.10099')
text(x+21,y-7,'Information. Background on the order of information partitions.',9.6,'Helvetica',navy)
y-=16
ref(3,'M. Wainwright and M. Jordan. Graphical Models, Exponential Families, and Variational Inference.','https://www.cs.columbia.edu/~blei/fogm/2023F/readings/WainwrightJordan2008.pdf')
ref(4,'I. Csiszár. The Method of Types. IEEE Transactions on Information Theory 44, 1998.','https://doi.org/10.1109/18.720546')
ref(5,'A. Karlin and Y. Peres. Game Theory, Alive. Theorem 2.3.1 on finite minimax.','https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf')
ref(6,'T. H. Chan and A. Grant. Network Coding Capacity Regions via Entropy Functions.','https://arxiv.org/abs/1201.1062')
ref(7,'K. Meagher. Covering Arrays on Graphs. Background on qualitative independence.','https://arxiv.org/abs/math/0701553')
ref(8,'Graphs for Orthogonal Arrays and Projective Planes of Even Order. SIAM J. Discrete Math.','https://doi.org/10.1137/100809155')
ref(9,'A. Blasiak, R. Kleinberg and E. Lubetzky. Index Coding via Linear Programming. Section 5.','https://arxiv.org/abs/1004.1379')
ref(10,'K. A. Bush. Orthogonal Arrays of Index Unity. Annals of Mathematical Statistics 23, 1952.','https://doi.org/10.1214/aoms/1177729387')
ref(11,'Z. Heng and C. Ding. The Subfield Codes of Hyperoval and Conic Codes.','https://arxiv.org/abs/1804.06003')
par('Entries above are linked. The literature already contains entropy characterizations for networks [6], and the field construction is standard. The proposed synthesis and the additional reductions warrant separate review against prior work.',10.7,13.7)
end()
c.save()
