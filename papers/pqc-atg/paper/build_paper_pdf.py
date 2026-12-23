#!/usr/bin/env python3
"""
Build PQCATG-Paper.pdf using ReportLab (matching the crisp mathslop typographic style).
No external TeX installation required; runs cleanly with Python 3 + ReportLab.
"""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph, Table, TableStyle

OUT = Path(__file__).resolve().parent / "PQCATG-Paper.pdf"
W, H = 612, 792
X, SPAN = 53, 506

NAVY = HexColor("#142941")
TEAL = HexColor("#006960")
MUTED = HexColor("#496074")
PALE = HexColor("#E9F5F1")
PALE_WARM = HexColor("#FAF3EC")
EDGE = HexColor("#CBDAD9")
RUST = HexColor("#9A481E")
INK = HexColor("#172533")
WHITE = HexColor("#FFFFFF")

c = canvas.Canvas(str(OUT), pagesize=(W, H), pageCompression=1, invariant=1)
c.setTitle("Machine-Verified Algebraic, Side-Channel, and Representation-Geometric Boundaries for PQC and ECDLP")
c.setAuthor("Jacob A. Sussman | mathslop")

page = 0
TOTAL_PAGES = 22
y = 0


def text(x0, y0, txt, size=10, font="Helvetica", color=INK, right=False):
    c.setFont(font, size)
    c.setFillColor(color)
    (c.drawRightString if right else c.drawString)(x0, y0, txt)


def rule(y0):
    c.setStrokeColor(EDGE)
    c.setLineWidth(0.65)
    c.line(X, y0, X + SPAN, y0)


def start(section, title):
    global page, y
    page += 1
    c.bookmarkPage(f"p{page}")
    c.addOutlineEntry(title, f"p{page}")
    text(X, 756, "MATHSLOP   /   PQC-ATG & OPTIMAL REPRESENTATIONS", 8.5, "Helvetica-Bold", TEAL)
    text(X + SPAN, 756, "VERIFIED RESEARCH DRAFT   /   22 DEC 2026", 8.5, "Helvetica-Bold", MUTED, True)
    rule(745)
    text(X, 722, section.upper(), 9.5, "Helvetica-Bold", RUST)
    p = Paragraph(title, ParagraphStyle("h1", fontName="Times-Bold", fontSize=20 if page == 1 else 18,
                                        leading=24 if page == 1 else 22, textColor=NAVY))
    h = p.wrap(SPAN, 200)[1]
    p.drawOn(c, X, 712 - h)
    y = 702 - h
    rule(46)
    text(X, 28, "Machine-Verified Algebraic, Side-Channel & Representation Boundaries (PQCATG)", 8.5, "Helvetica", MUTED)
    text(X + SPAN, 28, f"{page:02d}  /  {TOTAL_PAGES:02d}", 8.5, "Helvetica-Bold", TEAL, True)


def end():
    if y < 52:
        raise RuntimeError(f"Page {page} overflow! bottom y={y:.1f}")
    c.showPage()


def par(s, sz=10.6, lead=14.2, gap=7, shade=False, warm=False):
    global y
    pad = 10 if shade else 0
    p = Paragraph(
        s,
        ParagraphStyle("p", fontName="Times-Roman", fontSize=sz, leading=lead,
                       textColor=NAVY if shade else INK, spaceAfter=0),
    )
    h = p.wrap(SPAN - 2 * pad, 700)[1]
    if shade:
        y -= 3
        c.setFillColor(PALE_WARM if warm else PALE)
        c.rect(X, y - h - 14, SPAN, h + 14, fill=1, stroke=0)
        c.setFillColor(RUST if warm else TEAL)
        c.rect(X, y - h - 14, 2.5, h + 14, fill=1, stroke=0)
        y -= 7
    p.drawOn(c, X + pad, y - h)
    y -= h + gap + (7 if shade else 0)


def sub(title):
    global y
    y -= 10
    text(X, y, title, 11.5, "Helvetica-Bold", TEAL)
    y -= 7


def table(data, col_widths, font_sz=8.6, pad=4):
    global y
    styled_rows = []
    for r_idx, row in enumerate(data):
        st = ParagraphStyle(
            f"t{r_idx}",
            fontName="Helvetica-Bold" if r_idx == 0 else "Times-Roman",
            fontSize=font_sz,
            leading=font_sz + 2.6,
            textColor=WHITE if r_idx == 0 else INK,
        )
        styled_rows.append([Paragraph(str(cell), st) for cell in row])
    t = Table(styled_rows, colWidths=col_widths)
    t.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), NAVY),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [WHITE, HexColor("#F4F8F7")]),
        ("GRID", (0, 0), (-1, -1), 0.4, EDGE),
        ("TOPPADDING", (0, 0), (-1, -1), pad),
        ("BOTTOMPADDING", (0, 0), (-1, -1), pad),
        ("LEFTPADDING", (0, 0), (-1, -1), 5),
        ("RIGHTPADDING", (0, 0), (-1, -1), 5),
        ("VALIGN", (0, 0), (-1, -1), "TOP"),
    ]))
    _, h = t.wrap(SPAN, 600)
    t.drawOn(c, X, y - h)
    y -= h + 10


# ================= PAGE 1: TITLE, ABSTRACT & HONEST VERDICT =================
start("01 / Overview & Verification Standard",
      "Machine-Verified Algebraic, Side-Channel, and Representation-Geometric Boundaries for PQC and ECDLP")

par("<b>Author:</b> Jacob A. Sussman (AI-assisted research draft, <font name='Courier'>mathslop/papers/pqc-atg</font>). "
    "All core theorems are kernel-verified in Lean 4 (<font name='Courier'>v4.37.1</font>, Mathlib <font name='Courier'>58f6e1ab</font>) "
    "across <b>68 submodules + root export (9,570 lines, 335 audited theorems)</b> with zero <font name='Courier'>sorry</font>, "
    "zero custom axioms, strict <font name='Courier'>-DautoImplicit=false -DwarningAsError=true</font>, and fresh replay via "
    "<font name='Courier'>leanchecker --verbose --fresh PQCATG</font>. All 71 Python 3.9+ stdlib experiments (+ 2 compiled C99 benchmarks) pass.",
    sz=10.3, lead=13.8, gap=8)

par("<b>Honest Security Verdict.</b> None of the active NIST Round 2/3 public-key parameter sets we audited "
    "(<b>MAYO-1/2/3/5</b>, <b>QR-UOV</b>, <b>SNOVA Round 3 odd-prime</b>, generic <b>MEDS</b>, generic <b>ALTEQ</b> n &ge; 13, "
    "unmasked <b>SQIsign2D / FESTA</b>, or <b>secp256k1 ECDLP</b>) are broken by these results. Rather than claiming an attack, "
    "this work delivers machine-verified algebraic proofs, exact weak-key and side-channel failure boundaries, live reference-code "
    "hardening guidance, and unconditional information-theoretic storage barriers.",
    shade=True, warm=True)

sub("Five Pillars Unified in PQCATG")
table([
    ["Pillar", "Targets Audited", "Key Verified Outcome", "Lean Modules"],
    ["1. Exterior & Divided Powers", "MAYO, UOV, SNOVA, QR-UOV",
     "Cartan bifurcation; char-2 Polar-Incidence collapse; Alt2 nilpotency & O(&rho;) Darboux DP2; Weak Froberg oil excess &amp; UOV-to-PKE.",
     "7 modules (30 thms)"],
    ["2. Equivalence PQC", "MEDS, ALTEQ",
     "GL-equivariant slope filtrations; shrunk-subspace ker M &le; U recovery even with trivial SpaceAdj; ALTEQ centroid conjugacy & n=6 split.",
     "1 module (6 thms)"],
    ["3. Kummer Side-Channel", "SQIsign2D, SQIsignHD 4D, FESTA",
     "H4 covariance, deg-8/16 break (K=2), Molien+S4 collapse (68 pts), &amp; 4D 64x collapse; zero-mult K=6/15 &amp; 4D H_k (+4.2%) shields.",
     "6 modules (29 thms)"],
    ["4. DL-SCA, ZK Hashes &amp; Relational ML", "CF-TVLA, Shamir, Poseidon2, HNP, SAT",
     "Universal CF-TVLA (catches 5th-ord comb + Shamir s^2 cosine), tools/ct audit, 10/10 HNP sieve, Poseidon2/Anemoi, Lyapunov (+95.5% SAT).",
     "20 modules (102 thms)"],
    ["5. Optimal Rep., ECC &amp; L[1/2,2] Walls", "secp256k1, P-521, FAEST', MPCitH, QAE",
     "EC phase, 58.3% FAEST' SRAM DP + Husky fault audit, 4-island sim wall, C99 secp256k1 bench, non-CM 4D P-521 (-22..-45b) &amp; Tripwire risk.",
     "34 modules (168 thms)"],
], [106, 108, 212, 80], font_sz=8.2)

par("<b>Literature Attribution.</b> Characteristic-2 exterior/wedge attacks and divided-power / Schur-Macaulay extensions on UOV, MAYO, SNOVA, "
    "and QR-UOV belong to an active 2025-2026 frontier pioneered by Lars Ran, Simon-Philipp Merz, Peigen Li &amp; Siyong Tao, Hiroki Furue &amp; "
    "Yasuhiko Ikematsu, and Ward Beullens. Level-2 theta (2,2)-isogenies follow Dartois-Maino-Pope-Robert; matrix-space shrunk subspaces follow "
    "Ivanyos-Qiao-Subrahamanyam; dual cut-width certificates adapt Oum-Seymour. Our contribution is kernel-checked formal synthesis, live-code "
    "hardening boundaries, and end-to-end reproducible checks.", sz=9.8, lead=13.2)
end()

# ================= PAGE 2: MULTIVARIATE PQC (MAYO/UOV/SNOVA/QR-UOV) =================
start("02 / Multivariate PQC",
      "Cartan Bifurcation, Divided-Power Wedges, QR-UOV, and SNOVA")

par("Let Q &isin; K<sup>n&times;n</sup> define a public quadratic form x<sup>T</sup>Qx with polar form (Q+Q<sup>T</sup>)x and alternating "
    "contraction &iota;<sub>&Omega;</sub> : &Lambda;<sup>r</sup>V &rarr; &Lambda;<sup>r-2</sup>V. In <font name='Courier'>ExteriorOperators.lean</font> "
    "and <font name='Courier'>ExteriorCartanSyzygies.lean</font>, we formalize the exact Cartan magic identity governing all characteristic regimes:")

par("<b>Theorem 2.1 (Universal Cartan Bifurcation &amp; Char-2 Collapse).</b> For every Q, x, &omega;:<br/>"
    "&nbsp;&nbsp;&nbsp;&nbsp;&iota;<sub>(Q+Q<sup>T</sup>)x</sub>(x &and; &omega;) + x &and; &iota;<sub>(Q+Q<sup>T</sup>)x</sub>(&omega;) = (2&middot;x<sup>T</sup>Qx)&omega;.<br/>"
    "&bull; <i>Odd characteristic (2 &ne; 0, QR-UOV &amp; SNOVA Round 3):</i> Polar=0 and Incidence=0 force (x<sup>T</sup>Qx)&omega;=0 "
    "(<font name='Courier'>snova_odd_prime_quad_redundancy</font>). Quad adds +0 equations; Alt2/DP2 vanish.<br/>"
    "&bull; <i>Characteristic 2 (2 = 0, UOV, MAYO, SNOVA Round 2):</i> The RHS vanishes identically (<font name='Courier'>char2_cartan_exact_syzygy</font>). "
    "On W<sub>0</sub> = ker(Alt2), Polar collapses identically into Incidence: &iota;<sub>(Q+Q<sup>T</sup>)x</sub>(&omega;) = &iota;<sub>&Omega;</sub>(x &and; &omega;) "
    "(<font name='Courier'>char2_polar_incidence_collapse</font>), and &iota;<sub>&Omega;b</sub>&iota;<sub>&Omega;a</sub>(x &and; &omega;) = 0 explains the C(m,2)n second-filtration syzygies.",
    shade=True)

sub("Char-2 Alt2 Nilpotency and O(rank) Darboux Divided Squares")
par("In <font name='Courier'>DividedPowerWedge.lean</font>, we prove that ordinary Alt2 satisfies &iota;<sub>&Omega;</sub>&sup2; &equiv; 0 over "
    "<font name='Courier'>CharP K 2</font> (<font name='Courier'>char2_alt2_sq_eq_zero</font>), creating m fake syzygies with series (1+z)<sup>n</sup>/(1+z&sup2;)<sup>m</sup>. "
    "Decomposing &Omega; = &Sigma;<sub>s=1..&rho;</sub> &alpha;<sub>s</sub> &and; &beta;<sub>s</sub> (T<sub>s</sub> = &iota;<sub>&alpha;s</sub>&iota;<sub>&beta;s</sub>), "
    "we prove (&Sigma;T<sub>s</sub>)&sup2; = 0 and the exact O(&rho;) Darboux recursion e<sub>2</sub>(T<sub>0</sub>..T<sub>&rho;</sub>) = e<sub>2</sub> + e<sub>1</sub>&middot;T<sub>&rho;</sub> "
    "(<font name='Courier'>darboux_elemSym2_recursion</font>), avoiding dense C(v+4,4) Pfaffian row blowup while restoring the Euler divided-power series (1+z)<sup>n</sup>(1-z&sup2;)<sup>m</sup> "
    "(7/7 exact at r=4; crushing planted r=6 UOV from dim 29&rarr;2 and 2&rarr;1).")

table([
    ["Scheme", "Parameters (n, m, o, q)", "Alt2 Only", "Alt2 + DP2", "NIST Gate Target"],
    ["UOV-Ip (char 2)", "(112, 44, 44, 256)", "r=18, 2^133.6 ops", "r=17, 2^128.7 ops (-4.6b)", "143 gates (L1)"],
    ["UOV-III (char 2)", "(184, 72, 72, 256)", "r=26, 2^199.9 ops", "r=24, 2^189.7 ops (-9.8b)", "207 gates (L3)"],
    ["MAYO-2 (char 2)", "(86, 64, 13, 16)", "b*=5 (cols 2^45.2)", "b*=4, ~2^143.2 field ops", "143 gates (L1)"],
    ["QR-UOV / SNOVA R3", "Odd prime (q=127 / odd)", "No Alt2 / DP2", "Cartan closes Quad (+0)", "Holds strong"],
], [100, 108, 96, 122, 80], font_sz=8.3)

sub("QR-UOV Companion Intertwiner & Singular UOV Collapse")
par("In <font name='Courier'>UOVCrossCutAttack.lean</font> and <font name='Courier'>QRUOVCompanionSplit.lean</font>, the cross-cut 4-tensor "
    "C = &Sigma;<sub>a</sub> M<sub>a</sub> &otimes; M<sub>a</sub> breaks singular UOV (o &gt; v) in one linear solve (dim ker C &ge; o&sup2; - v&sup2;) "
    "and saturates at n&sup2; for all balanced keys (v &ge; o). For every trace-symmetrized QR-UOV key over F<sub>127</sub>[t]/(f) (<i>l</i>=3), we prove "
    "(D<sup>T</sup>&otimes;D<sup>T</sup>)C = C(D&otimes;D) (<font name='Courier'>qruov_crossCut_companion_intertwiner</font>), splitting C into <i>l</i>&sup2; "
    "Galois blocks that saturate at full rank (81/81, 144/144). Attacking MAYO's unwhipped base P strictly beats whipped P* (rank 174 vs 153 at N=10, O=4, r=4).")
end()

# ================= PAGE 3: MEDS & ALTEQ =================
start("03 / Equivalence-Based PQC",
      "MEDS & ALTEQ under Matrix-Space Slope Filtrations and Centroids")

par("NIST Round 2 signatures <b>MEDS</b> (Matrix Code Equivalence: X' = A X B for secret A &isin; GL<sub>m</sub>, B &isin; GL<sub>n</sub>) and "
    "<b>ALTEQ</b> (Alternating Trilinear Form Equivalence: &phi;'(u,v,w) = &phi;(gu,gv,gw)) operate directly on matrix spaces and 3-tensors&mdash;the "
    "exact native domain of <font name='Courier'>Compatible.pdf</font> (&sect;3 canonical slope filtrations) and <font name='Courier'>Bridge.pdf</font> "
    "(commutant splittings).")

par("<b>Theorem 3.1 (MEDS Equivariance, Kernel Containment &amp; ALTEQ Centroid Conjugacy; <font name='Courier'>MEDSAlteqFiltration.lean</font>).</b><br/>"
    "1. <i>Slope-filtration equivariance:</i> Under any MEDS equivalence (A, B), X'(B<sup>-1</sup>U) = A(X(U)) with identical finrank "
    "(<font name='Courier'>meds_equiv_img_eq</font>, <font name='Courier'>meds_equiv_img_finrank</font>).<br/>"
    "2. <i>Shrunk-subspace kernel containment:</i> If M : V &rarr; W sends U into V<sub>0</sub> and induces an injection V/U &rarr; W/V<sub>0</sub>, "
    "then <b>ker(M) &le; U</b> identically (<font name='Courier'>meds_shrunk_kernel_contained</font>).<br/>"
    "3. <i>Intertwiner &amp; centroid conjugacy:</i> Strict MEDS intertwiners conjugate as (A E A<sup>-1</sup>, B<sup>-1</sup> F B) "
    "(<font name='Courier'>meds_strict_intertwiner_conjugate</font>); every ALTEQ slice kills its own vector (&phi;(v,v,w)=0, <font name='Courier'>alteq_self_kernel</font>); "
    "and Cent(g&middot;&phi;) = g<sup>-1</sup> Cent(&phi;) g (<font name='Courier'>alteq_centroid_conjugate</font>).",
    shade=True)

sub("Empirical Audit: Random NIST Keys vs. Structured / Weak Keys (bridge1)")
table([
    ["Instance Family (over F_17)", "Intertwiner / Centroid Dim", "Outcome & Exact Recovery"],
    ["Generic square MEDS (n=4,5,6)", "SpaceAdj=2, StrictAdj=1 (trivial)", "Holds strong; trivial 1-layer filtration & scalar centroid."],
    ["Shrunk-flag MEDS (dU=3,dV=2 & 4,2)", "SpaceAdj=2 (INVISIBLE to adj!)", "Max-rank kernel span blindly recovers exact secret (B^-1 U, A V)!"],
    ["Block-diagonal MEDS (3 &oplus; 3)", "SpaceAdj=3 (&gt; 2)", "Eigenspace of SpaceAdj blindly recovers exact 3D secret block."],
    ["Generic ALTEQ (n=5, 7, 8)", "dim Cent(&phi;) = 1 (trivial)", "Holds strong; confirms ALTEQ n=13, 20, 25 scalar rigidity."],
    ["Generic ALTEQ (n=6)", "dim Cent(&phi;) = 2 (ALWAYS!)", "Reproduces Schouten/Hitchin generic 3 &oplus; 3 split (why n &ge; 9 needed)."],
    ["Reducible ALTEQ (n=8 = 5 &oplus; 3)", "dim Cent(&phi;) = 2 (generic=1)", "Centroid eigenspaces blindly recover BOTH 5D and 3D secret summands."],
], [168, 128, 210], font_sz=8.3)

par("<b>Takeaway.</b> Theorem 3.1 separates two qualitatively different weak-key surfaces: commutant/centroid algebras instantly split reducible "
    "direct-sum MEDS and ALTEQ keys (and every generic n=6 ALTEQ key), while shrunk-subspace kernel spans recover non-split upper-triangular MEDS "
    "flags (d<sub>V</sub> &lt; d<sub>U</sub>) even when the intertwiner algebra SpaceAdj is completely trivial. Properly sampled random NIST MEDS "
    "and ALTEQ keys evade both.", sz=10.0, lead=13.5)
end()

# ================= PAGE 4: SQISIGN2D / FESTA KUMMER SIDE-CHANNEL =================
start("04 / Isogeny Side-Channel Audit",
      "SQIsign2D / FESTA Kummer Sp4(F2) Blinding Boundary & Live Code Audit")

par("Fast genus-2 (2,2)-isogeny implementations (NIST Round 2 <b>SQIsign</b> and <b>FESTA</b>) evaluate internal 4-tuples (x,y,z,t) on a secret "
    "Kummer quartic K(F,G,H,E). When hardware/embedded engineers add horizontal (single-trace) power/EM masking, a critical question arises: "
    "<i>which coordinate-blinding groups actually prevent multi-point surface recovery?</i>")

par("<b>Theorem 4.1 (Exact Kummer Frame-Covariance, Involution &amp; Per-Call Defense; <font name='Courier'>BlindKummerIsogeny</font>, <font name='Courier'>KummerSymplecticDefense</font>).</b> "
    "Let H<sub>4</sub>(x,y,z,t) = (x+y+z+t, x+y-z-t, x-y+z-t, x-y-z+t) &isin; Sp<sub>4</sub>(F<sub>2</sub>) and C<sub>0</sub> = 4 + 2E - 2(F+G+H) &ne; 0 (2 &ne; 0):<br/>"
    "1. <i>Projective, sign &amp; V<sub>4</sub> blinding fail:</i> Squaring eliminates all signs, scaling, and V<sub>4</sub> swaps "
    "(<font name='Courier'>kummer_blind_v4_sign_scale_invariant</font>); 10 leaked points recover (F,G,H,E&sup2;) and dual theta null squares (A&sup2;:B&sup2;:C&sup2;:D&sup2;) in O(1).<br/>"
    "2. <i>Static / cached H<sub>4</sub> fails:</i> K(F',G',H',E'; H<sub>4</sub> P) = (256/C<sub>0</sub>)&middot;K(F,G,H,E; P) "
    "(<font name='Courier'>hadamard4_kummer_frame_covariance</font>), with exact involution C<sub>0</sub>&middot;C<sub>0</sub>' = 256 and (F'',G'',H'',E'') = (F,G,H,E) "
    "(<font name='Courier'>hadamard4_consts_involution</font>). Recovering the static dual surface immediately recovers the secret surface!<br/>"
    "3. <i>Per-call 2-frame {I<sub>4</sub>, H<sub>4</sub>} STILL FAILS at degree 8/16 (<font name='Courier'>UnionKummerAttack.lean</font>):</i> "
    "Although 2-frame switching beats degree-4 linearization (<font name='Courier'>per_call_symplectic_breaks_fixed_quartic</font>), every point lies on "
    "K<sub>1</sub>&middot;K<sub>2</sub>=0 (15-dim V<sub>4</sub> space: <b>14 pts recover exact (F,G,H,E)</b>, 3/3 trials!), and even with random (&plusmn;1)<sup>4</sup> "
    "sign flips, scaling &amp; V<sub>4</sub> swaps, every point vanishes on a fixed <b>46-monomial degree-16</b> polynomial "
    "(<font name='Courier'>union_kummer_2frame_hadamard_break</font>, broken in &le;45 &lt;&lt; 128 pts!). Since C(5+4,4)=126 &lt; 128 &lt; 210=C(6+4,4) "
    "(<font name='Courier'>kframe_monomial_count_threshold</font>), defending a 128-pt <font name='Courier'>theta_DBL_iter</font> loop requires <b>K &ge; 6 non-abelian Sp<sub>4</sub>(F<sub>2</sub>) frames</b>!<br/>"
    "4. <i>Diagonal Sp<sub>4</sub>(F<sub>2</sub>) Molien+S<sub>4</sub> double collapse (<font name='Courier'>SQIsignSp4Masking.lean</font>):</i> "
    "Even the 8-frame diagonal subgroup &lt;D<sub>1</sub>,D<sub>2</sub>,D<sub>3</sub>&gt; (naive 495 &gt;&gt; 128) acts by abelian V<sub>4</sub>&times;Z<sub>2</sub> sign flips "
    "(collapsing to 85 Molien monomials) and satisfies the universal P&sup3; degree-4 syzygy S<sub>4</sub>(P<sub>0</sub>..P<sub>4</sub>)=0 "
    "(<font name='Courier'>universal_p3_kummer_syzygy_S4</font>), dropping to dim <b>69</b> &mdash; broken in <b>68 pts</b> (3/3 trials)! "
    "Non-abelian mult-free {I<sub>4</sub>,H<sub>4</sub>,H<sub>x</sub>,H<sub>y</sub>,D<sub>1</sub>H<sub>4</sub>,D<sub>2</sub>H<sub>4</sub>} escapes (dim 195; 1,036 sign-blind) "
    "at +36.4% (+5.5% over broken K=2; K=15 +45.4%) with 0 fp2_mul in compiled 256-bit constant-time C!",
    shade=True, sz=9.1, lead=12.4)

sub("Live Reference Code Audit (SQIsign/the-sqisign & Theta-Rust, 22 Dec 2026)")
table([
    ["Repository & Location", "Observed Implementation Behavior", "Hardening Implication"],
    ["SQIsign/the-sqisign (2026-12-16)<br/>src/hd/ref/lvlx/theta_structure.h:31-48",
     "theta_hadamard implements exact linear H4 (up to V4 swap of coords 2,3). Timing CT enforced via ct_eq_mask & CT_TESTING_MAKE_PUBLIC.",
     "No timing bug; unmasked reference code (does not claim DPA masking yet)."],
    ["SQIsign/the-sqisign<br/>src/hd/ref/lvlx/theta_isogenies.c:150-168",
     "Caches one theta_structure_t (step.codomain) across theta_DBL_iter for n/2 (~64-128) doublings of thetaQ1, thetaQ2 (128+ points on ONE secret surface in sign.c:329).",
     "TRAP FOR EMBEDDED MASKING: caching a random Sp4(F2) frame in theta_structure_t is 100% broken; must refresh per doubling!"],
    ["ThetaIsogenies/two-isogenies<br/>Theta-Rust/src/theta.rs:174-217, 649-723",
     "Same cached ThetaStructure (self.null_point) reused across doubling loops and to_hadamard in FESTA/SQIsign2D Rust engine.",
     "Same per-call symplectic refresh requirement for masked FESTA decryption."],
], [160, 195, 151], font_sz=8.2)

par("<b>Quaternion Covering Companion (<font name='Courier'>QuaternionCoveringBarriers.lean</font>).</b> For SQIsign's Hurwitz maximal order O<sub>Hur</sub> = D<sub>4</sub> "
    "(base curve E<sub>0</sub>) vs. Lipschitz Z<sup>4</sup>, we also machine-verified the exact 50.0% raw-norm / 29.3% volume-normalized covering advantage "
    "(1/&radic;2 vs 1.0, <font name='Courier'>hurwitz_beats_lipschitz_covering_constant</font>).", sz=9.2, lead=12.2)
end()

# ================= PAGE 5: ENDBIT PROBING, CANCELLATION & COLD-BOOT =================
start("05 / Compressibility-Impossibility Duality",
      "Adaptive Probing Bounds, Overlapping Cancellation & Cold-Boot Recovery")

par("Importing <font name='Courier'>EndBit-duality.pdf</font> and <font name='Courier'>EndBit-spectrum.pdf</font> into cryptography yields a "
    "sharp two-sided toolkit: adaptive probing lower bounds on high-cut-width masking gadgets and dense MQ, alongside a fast exact Fourier solver "
    "for sparse nonlinear cold-boot key schedules.")

par("<b>Theorem 5.1 (Disjoint &amp; Overlapping-&kappa;&sup2; Adaptive Probing Duality; <font name='Courier'>EndBitLeakageDuality.lean</font>).</b><br/>"
    "1. <i>Overlapping-branch cancellation bound:</i> For ANY cut-grouped sum G = &Sigma;<sub>s</sub> G<sub>s</sub> (even overlapping, with cancellation energy "
    "E = &Sigma;||G<sub>s</sub>||&sup2; = &kappa;&sup2;||G||&sup2;), &lt;F, G&gt;&sup2; &le; ||F||&sup2;&middot;(&Sigma;||G<sub>s</sub>||&sup2;)&middot;(&Sigma;P<sub>s</sub>) "
    "(<font name='Courier'>endbit_overlapping_branch_corr_bound</font>).<br/>"
    "2. <i>Flat-spectrum &amp; adaptive d-parity probing bound:</i> For disjoint branches on flat cut spectra (width w), relative error &epsilon; &lt; 1 forces "
    "C &ge; (1-&epsilon;&sup2;)2<sup>w</sup> (<font name='Courier'>flat_spectrum_branch_cost_lb</font>), and d adaptive global parity probes + bond-D trees satisfy "
    "&lt;F, G&gt;&sup2; &le; ||F||&sup2;||G||&sup2;(2<sup>2d</sup> D&middot;2<sup>-w</sup>) (<font name='Courier'>adaptive_parity_probing_corr_bound</font>).",
    shade=True)

sub("Masking Architecture Separation & Semaev Cut-Width Audit (bridge2 & bridge5)")
table([
    ["Cryptographic Target", "All-Tree Width w_0", "Key Finding"],
    ["Boolean-masked AND (ISW, t=5, n=10)", "w_0 = 1 (cut A|B = 1)", "Safe against t-1 single wires, collapses in 1 global parity probe."],
    ["Inner-Product Masking (IPM, t=5, n=10)", "w_0 = 1 (cut A|B = 5)", "High A|B cut, but pairing (a_i,b_i) drops all-tree w_0 to 1."],
    ["Expander-Coupled Quad (n=10 / n=12)", "w_0 = 3 / w_0 = 4", "Resists global parity probes across ALL trees (&ge; ceil(w_0/2) probes)."],
    ["Semaev xy+yz+zx over F_8^3 (9 bits)", "var-cut = 3, bit-tree = 2", "rank_F2(K_3)=2 lets bit-slice grouping save 1/3; still &Omega;(k)."],
    ["n=7 Crossing Pairings (overlapping)", "P_0+P_1 = 6/7 &lt; 1", "Disjoint bound fails, but &kappa;&sup2;=7/6 makes &kappa;&sup2;(P_0+P_1)=1.000 exact!"],
], [185, 110, 211], font_sz=8.2)

sub("Dual-Space Cut-Width Submodularity: Cold-Boot Solver vs. Dense MQ Certifier (bridge3)")
par("In <font name='Courier'>DualCutWidthDuality.lean</font>, we prove symmetry, Grassmann identity, and exact submodularity "
    "&lambda;(A&cap;B) + &lambda;(A&cup;B) &le; &lambda;(A) + &lambda;(B) of &lambda;(S) = dim(U<sub>S</sub> &cap; U<sub>S<sup>c</sup></sub>) "
    "(<font name='Courier'>dual_cut_width_submodular</font>), Fourier unique-solution extraction (<font name='Courier'>fourier_unique_solution_exact</font>), "
    "and Proposition 6 weighted-centroid certificates (<font name='Courier'>weighted_centroid_lower_certificate</font>). In <font name='Courier'>bridge3</font>, "
    "Fourier tree contraction recovers <b>100% of 12-, 20-, and 32-bit secret keys</b> from purely nonlinear NLFSR/Feistel constraints with b=3 and peak table "
    "size <b>5 &le; 2<sup>3</sup></b> (crushing 2<sup>32</sup> brute force), tracks a 16-bit SPN phase transition (1-round b=4 &rarr; 4-round min balanced cut 15), "
    "and exhaustively certifies <b>b &gt; 3 across all 2,027,025 trees</b> on dense 10&times;10 MQ/UOV.")
end()

# ================= PAGE 6: LINEAR SCHEDULES & MOMENT BLINDNESS =================
start("06 / Representation Geometry for Crypto",
      "Optimal Linear/Torsion Compression & Side-Channel Moment Blindness")

par("From <font name='Courier'>geometry-of-representations</font> Notes 1-2 (<font name='Courier'>What-must-survive.pdf</font>, "
    "<font name='Courier'>When-compressions-compose.pdf</font>), we extract two direct cryptographic engineering theorems: optimal multi-stage "
    "transcript/torsion scheduling and 3rd-order TVLA moment-blindness.")

par("<b>Theorem 6.1 (Optimal Multi-Stage Linear &amp; p-Group Scheduling; <font name='Courier'>LinearScheduleCompression.lean</font>).</b><br/>"
    "1. <i>Disjoint-interval lower bound:</i> Any pairwise-disjoint family of transition intervals [a<sub>k</sub>, b<sub>k</sub>) &sube; [0, m) certifies "
    "&Sigma;<sub>k</sub> w(a<sub>k</sub>,b<sub>k</sub>) &le; &Sigma;<sub>t&lt;m</sub> r<sub>t</sub> for EVERY feasible schedule r (<font name='Courier'>schedule_disjoint_interval_lb</font>).<br/>"
    "2. <i>Exact O(m&sup2;) DP construction:</i> The forward DP P(0)=0, P(j+1)=max<sub>i&le;j</sub>(P(i)+w(i,j+1)) is monotone (<font name='Courier'>dp_schedule_mono</font>), "
    "its increments r<sub>t</sub>=P(t+1)-P(t) satisfy every interval demand (<font name='Courier'>dp_schedule_meets_demands</font>), and &Sigma;r<sub>t</sub> = P(m) "
    "(<font name='Courier'>dp_schedule_total_eq</font>).<br/>"
    "3. <i>Abelian p-group torsion tower:</i> For F &le; H &le; G, [H:F]&middot;[G:H] = [G:F] (<font name='Courier'>pgroup_coset_index_tower</font>), extending exact "
    "interval scheduling to Z/2<sup>k</sup>Z torsion &amp; ARX coset progressions.",
    shade=True)

par("In <font name='Courier'>bridge4</font>, backward adapted bases decode 40/40 random 6-round linear transcripts (d=10 over F<sub>17</sub>) 100% losslessly "
    "at the certified global optimum <b>8</b> (local 1-step sum = <b>3</b>; tight disjoint certificate [(0,2,2), (2,5,6)]), schedule (Z/8Z)&sup2; torsion cosets "
    "with 1-bit SRAM at exact optimum <b>4 bits</b> (r=[0,1,3]), and contrast with the nonlinear 3-stage conflict (K<sub>1</sub>=3, K<sub>2</sub>&ge;6, persistent "
    "asymptotic gap +0.05188 bits/copy).")

sub("Side-Channel Moment-Order Blindness against TVLA Certification (bridge5)")
par("In <font name='Courier'>MomentLeakageAmbiguity.lean</font>, we formalize exact supplementary-storage lower bounds (<font name='Courier'>supplementary_storage_pigeonhole_lb</font>) "
    "and composition/product laws (<font name='Courier'>fiber_card_composition_le</font>, <font name='Courier'>fiber_card_prod_eq</font>), plus TWO explicit "
    "machine-verified counterexamples proving that identical 1st-, 2nd-, and 3rd-order statistical/collision moments DO NOT certify worst-case guessing security:")

table([
    ["Distribution Pair", "Matched Moments (1, 2, 3)", "Hidden Security Gap Separated"],
    ["8-outcome (What-must-survive &sect;1)<br/>P=(48,46,37,36,28,27,18,16)/256<br/>Q=(48,45,40,34,30,24,19,16)/256",
     "m1 = 256<br/>m2 = 9,178<br/>m3 = 356,800 (IDENTICAL!)",
     "Top-2 guessing mass: 94/256 vs. 93/256;<br/>4th moment differs (14,656,258 vs. 14,643,010).<br/>Lean: moment3_blindness_top2_separation."],
    ["4-outcome PTE-3 Min-Entropy Pair<br/>P'=(12, 8, 5, 1)/26<br/>Q'=(11, 10, 3, 2)/26",
     "m1 = 26<br/>m2 = 234<br/>m3 = 2,366 (IDENTICAL!)",
     "Top-1 guessing / min-entropy H_&infin; strictly differs:<br/>12/26 (1.1155 bits) vs. 11/26 (1.2410 bits)!<br/>Lean: moment3_blindness_min_entropy_separation."],
], [176, 124, 206], font_sz=8.2)
end()

# ================= PAGE 7: ECDLP 4/3 BARRIER & THRESHOLD CUSTODY =================
start("07 / Optimal Representations for ECDLP & Custody",
      "The 4/3 Elliptic-Curve Ambient Storage Barrier & Hyperoval Custody")

par("Applying the newest synthesis papers (<font name='Courier'>Strategies-in-sequence.pdf</font> &amp; <font name='Courier'>Optimal-representations.pdf</font>) "
    "to our flagship <b>Elliptic Curve Discrete Logarithm (ECDLP / secp256k1)</b> track uncovers a sharp, unconditional representation-storage barrier.")

par("<b>Theorem 7.1 (Uniform Elliptic-Curve Translation Overlap &le; 4; <font name='Courier'>EllipticCurveStorageBarrier.lean</font>).</b> "
    "Over ANY field K with 2 &ne; 0 and 3 &ne; 0, for ANY short Weierstrass elliptic curve E : y&sup2; = x&sup3; + ax + b and ANY nonzero affine shift "
    "(u, v) &ne; (0, 0), algebraic elimination yields a nonzero polynomial of degree &le; 4 (or degree 2 in x with &le; 2 y-roots when v = 0), proving:<br/>"
    "&nbsp;&nbsp;&nbsp;&nbsp;<b>|E &cap; (E + (u, v))| &le; 4</b> &nbsp;&nbsp;"
    "(<font name='Courier'>ec_translate_overlap_le_four_v_ne_zero</font>, <font name='Courier'>ec_translate_overlap_le_four_v_eq_zero</font>).",
    shade=True)

sub("Bidirectional Budget-Phase Diagram & Critical Repair Threshold (bridge6 & bridge8)")
par("Combining our Lean-proved &mu;(E) &le; 4 with a matching bottom-up 3-job streaming encoder (<font name='Courier'>EllipticCurvePhaseDiagram.lean</font>: "
    "fractions (&alpha;/3, 1-2&alpha;/3, &alpha;/3) for 1 &le; &alpha; &le; 3/2 and (1/2, 0, 1/2) for &alpha; &ge; 3/2) closes the bidirectional sandwich "
    "<b>L(&alpha;) &le; C*(&alpha;) &le; U(&alpha;)</b> to within <b>U - L &le; 2/3 bits/copy everywhere</b> (<font name='Courier'>ec_bidirectional_uncertainty_le_two_thirds</font>), "
    "with exact compatibility cost <b>max(0, (3-2&alpha;)/3)&middot;log<sub>2</sub>p</b> vanishing sharply at <b>&alpha;* = 3/2</b> (384 bits/copy on secp256k1; "
    "verified end-to-end across 25/25 traces on y&sup2;=x&sup3;+7 over F<sub>101</sub>)!")

table([
    ["secp256k1 Packet Rate &alpha;", "Top-Down LB L(&alpha;)", "Bottom-Up 3-Job U(&alpha;)", "Uncertainty U-L", "Compatibility Cost"],
    ["&alpha; = 1.000 (256.0 b/copy)", "340.67 bits/copy", "341.33 bits/copy (4/3x)", "0.67 bits", "+85.33 bits/copy"],
    ["&alpha; = 1.250 (320.0 b/copy)", "298.00 bits/copy", "298.67 bits/copy (7/6x)", "0.67 bits", "+42.67 bits/copy"],
    ["&alpha; = 1.500 (CRITICAL &alpha;*)", "256.00 bits/copy", "256.00 bits/copy (1.0x)", "0.00 bits (EXACT)", "+0.00 bits (REPAIRED!)"],
    ["&alpha; = 2.000 (512.0 b/copy)", "256.00 bits/copy", "256.00 bits/copy (1.0x)", "0.00 bits (EXACT)", "+0.00 bits"],
], [134, 92, 110, 82, 88], font_sz=8.1)

sub("Optimal-Rate Binary Custody & Universal K-Curve Pool Metatheory (bridge6 & bridge9)")
par("In <font name='Courier'>EllipticCurveStorageBarrier.lean</font>, affine-plane &amp; OA rigidity (<font name='Courier'>threshold_pair_direction_bound</font>, "
    "<font name='Courier'>threshold_t_team_direction_bound</font>) certifies <b>k<sub>pair</sub>=2&middot;ceil(log<sub>2</sub>(m-1))</b> (136/136 pairs) and "
    "<b>k<sub>triple</sub>=3&middot;ceil(log<sub>2</sub>(m-2))</b> (816/816 GF(16) hyperoval triples). In <font name='Courier'>OptimalRepMetatheory.lean</font>, "
    "we unify Bridges 7-8 into a single domain-independent schema (<font name='Courier'>universal_orbit_repair_thresholds</font>, "
    "<font name='Courier'>bidirectional_critical_threshold</font>): instantiating m=3 simultaneously breaks precomputed <b>K=21 curve pools</b> "
    "across <b>Short Weierstrass</b>, <b>Montgomery</b>, and <b>Twisted Edwards</b> in &le;252 &lt; 256 unlabeled points (sharp repair threshold <b>K*=22</b>, dim 276 &gt; 256)!",
    sz=9.5, lead=12.8)
end()

# ================= PAGE 8: TRANSFORMER-META ECC SYNTHESIS (BRIDGES 11-14) =================
start("08 / Transformer-Meta ECC Synthesis",
      "Multi-Head Representation Audit Across Four ECC & Abelian Tracks")

par("Viewing ECC through a transformer residual-stream lens &mdash; where parallel attention heads probe distinct symmetry quotients "
    "(Jacobian weighted degree, C<sub>3</sub> GLV, cyclic C<sub>d</sub> Molien invariants, Kummer x-only quotient, Semaev symmetric polynomials, "
    "and arbitrary dimension-g diagonal theta kernels) while the residual stream tracks the minimal surviving state &mdash; yields four new "
    "kernel-verified ECC results (<b>Bridges 11&ndash;14</b>, 18 Lean 4 theorems, 4 end-to-end Python audits):")

par("<b>1. Secp256k1 Jacobian/GLV C<sub>3</sub> &amp; Cyclic-C<sub>d</sub> 1-Point Collapse (<font name='Courier'>Secp256k1GLVMask.lean</font>, <font name='Courier'>bridge11</font>).</b> "
    "Fresh per-step Jacobian Z-blinding (&lambda;&sup2;X, &lambda;&sup3;Y, &lambda;Z), negation &plusmn;Y, and C<sub>3</sub> GLV (&beta;X, Y, Z) "
    "merely scale Y&sup2;&minus;X&sup3;&minus;bZ<sup>6</sup> by &lambda;<sup>6</sup> (<font name='Courier'>secp256k1_glv_c3_invariant</font>). "
    "Because a=0 drops secp256k1 to m=2 generators (Y&sup2;&minus;X&sup3;, Z<sup>6</sup>), generic pools break linearly up to K=255 (50/50 curves recovered in 50 pts). "
    "Worse, ANY cyclic-subgroup C<sub>d</sub> pool (b<sub>k</sub>=&omega;<sup>k</sup>b) collapses to <b>2 monomials</b> "
    "(Y&sup2;&minus;X&sup3;)<sup>d</sup>&minus;b<sup>d</sup>Z<sup>6d</sup>=0 (<font name='Courier'>secp256k1_cyclic_cd_one_point_collapse</font>) &mdash; "
    "breaking d=25, 101, 250 curves from <b>ONE SINGLE point</b>! On NIST P-256 (a&ne;0), C<sub>d</sub> Molien invariance collapses C<sub>25</sub> "
    "(351&rarr;15, 14 pts) and C<sub>101</sub> (5,253&rarr;53, 52 pts, <b>99.1&times; collapse</b>)!", shade=True, sz=9.2, lead=12.4)

par("<b>2. Kummer-Line x-Only vs. Affine Overlap &amp; Montgomery Residual Stream (<font name='Courier'>ECCKummerAndGroupLaw.lean</font>, <font name='Courier'>bridge12</font>).</b> "
    "Quotienting {&plusmn;1} jumps translate overlap from affine &le;4 to ~p/4 (zero translate tax!). Exact y-free biquadratic sum &amp; product "
    "identities (<font name='Courier'>kummer_biquadratic_sum_identity</font>, <font name='Courier'>kummer_biquadratic_prod_identity</font>) plus strict "
    "2-to-1 fiber separation x<sub>+</sub>&minus;x<sub>&minus;</sub>=&minus;4y<sub>1</sub>y<sub>2</sub>/(x<sub>1</sub>&minus;x<sub>2</sub>)&sup2;&ne;0 "
    "(<font name='Courier'>x_only_addition_fiber_ambiguity_iff</font>) derive Montgomery's 2-register ladder (x(kP), x((k+1)P)) as the minimal residual stream.", sz=9.2, lead=12.4)

par("<b>3. Semaev Compatibility Barrier &amp; Grokking Spectral Dichotomy (<font name='Courier'>SemaevCompatibilityBarrier.lean</font>, <font name='Courier'>bridge13</font>).</b> "
    "Semaev f<sub>3</sub> equals a 5-term S<sub>3</sub>-symmetric form (<font name='Courier'>semaev_f3_symmetric_form</font>, groks in 4 samples!) with exact "
    "quadratic fiber &le;2 (<font name='Courier'>semaev_f3_fiber_card_le_two</font>), yet prime-field elimination explodes super-exponentially "
    "(W<sub>3</sub>=35 &rarr; W<sub>6</sub>=2,760,681 &rarr; W<sub>7</sub>=1,329,890,705; <font name='Courier'>semaev_macaulay_degree_explosion</font>). "
    "On prime-order secp256k1-type E(F<sub>967</sub>) (|E|=907 prime), modular arithmetic groks instantly (max DFT=1.000, entropy=0.000), while ECDLP "
    "x(kG) phase &amp; LSB sit dead-flat at <b>0.97&times; and 1.06&times; the Welch noise floor</b> (entropy 0.932, 0.934)!", sz=9.2, lead=12.4)

par("<b>4. Higher-Dimensional Abelian Varieties g &ge; 1 (<font name='Courier'>HigherDimThetaMasking.lean</font>, <font name='Courier'>bridge14</font>).</b> "
    "In EVERY dimension g &ge; 1, all C(g,2) off-diagonal entries of B &isin; Sym<sub>g</sub>(F<sub>2</sub>) vanish identically on squared theta coords "
    "&theta;<sub>a</sub>&sup2; (<font name='Courier'>diag_sp2g_offdiag_kills_on_squares</font>), collapsing |D<sub>g</sub>|=2<sup>g(g+1)/2</sup> by "
    "<b>2<sup>C(g,2)</sup></b> down to 2<sup>g</sup> patterns (g=2: 8&rarr;4; g=3: 64&rarr;8; <b>g=4 SQIsignHD: 1,024&rarr;16, 64&times;</b>!), while "
    "multiplication-free partial Hadamards satisfy H<sub>k</sub>&sup2;=2I in every dimension g (<font name='Courier'>partial_hadamard_dim_g_involution</font>).",
    shade=True, sz=9.2, lead=12.4)
end()

# ================= PAGE 9: DEEP-LEARNING SIDE-CHANNEL & NEURAL-HNP ECDSA =================
start("09 / Deep-Learning Side-Channel Analysis",
      "5th-Order TVLA Bypass, Noisy Masking SNR & End-to-End Neural-HNP ECDSA Break")

par("Connecting <font name='Courier'>mathslop</font>'s neural-net / transformer parallels directly to physical side-channel analysis "
    "(noisy power/EM traces, Boolean d-share masking, TVLA certification, and ECDSA partial-nonce lattice attacks) yields three "
    "machine-verified DL-SCA breakthroughs (<b>Bridges 15&ndash;17</b>, 15 Lean 4 theorems, 3 end-to-end pure-Python audits):")

par("<b>1. Boolean d-Share Noise Amplification, Single-Rail d! Leakage &amp; MLP Grokking (<font name='Courier'>NoisyDLSCACollapse.lean</font>, <font name='Courier'>bridge15</font>).</b> "
    "Averaging over uniform 3-share maskings (x<sub>1</sub>x<sub>2</sub>x<sub>3</sub>=s) annihilates all 1st- and 2nd-order marginals "
    "(<font name='Courier'>boolean_3share_1st_2nd_order_tvla_zero</font>), while exact d-share product variance satisfies (1+v)<sup>d</sup>&minus;1 &ge; v<sup>d</sup> "
    "(<font name='Courier'>d_share_noisy_product_variance_exact</font>; empirical 0.953 vs exact 0.953 at &sigma;=0.5). Crucially, on a single shared power rail "
    "R=x<sub>1</sub>+x<sub>2</sub>+x<sub>3</sub>, &Sigma;R=0 and &Sigma;R&sup2;=12 (TVLA-blind), yet &Sigma;R&sup3;=24s=4&middot;3!&middot;s leaks s directly "
    "(<font name='Courier'>boolean_3share_single_rail_factorial_leakage</font>). A trained 2-layer MLP groks 3-share noisy traces from 69%&rarr;<b>100.00%</b> "
    "while 1st/2nd-order TVLA both pass (|t|=0.54, 2.35 &lt; 4.5)!", shade=True, sz=9.4, lead=12.8)

par("<b>2. Exact 5th-Order TVLA Bypass (TV=1.0) Surviving Arbitrary Thermal Noise (<font name='Courier'>MomentAttackBypass.lean</font>, <font name='Courier'>bridge16</font>).</b> "
    "The disjoint odd/even leakage laws D<sub>0</sub>={&plusmn;1,&plusmn;3} (weights 16,48,48,16/128) and D<sub>1</sub>={0,&plusmn;2,&plusmn;4} (weights 3,36,50,36,3/128) "
    "have <b>identical moments for ALL orders k=1..5</b> (0, 3, 0, 21, 0; <font name='Courier'>tvla5_bypass_exact_moments_match</font>) &mdash; and we prove "
    "<b>arbitrary independent thermal noise preserves all 5 matched moments identically</b> (<font name='Courier'>additive_noise_preserves_matched_moments</font>). "
    "Yet an explicit 8-neuron ReLU network <font name='Courier'>combReLU</font> separates D<sub>0</sub>(&minus;1) from D<sub>1</sub>(+1) at <b>100% single-trace accuracy</b> "
    "(<font name='Courier'>tvla5_bypass_relu_piecewise_perfect</font>), and a trained noisy ReLU MLP hits <b>94.5% / 83.5%</b> single-trace and <b>100.0% in 10 traces</b> "
    "(&sigma;=0.25, 0.35) while ALL 1st&ndash;5th-order TVLA pass (|t| &le; 1.24 &lt; 4.5)!", sz=9.4, lead=12.8)

par("<b>3. End-to-End Neural DL-SCA + Softmax Attention Filtering + LLL ECDSA Key Recovery (<font name='Courier'>ECDSALatticeNeuralSCA.lean</font>, <font name='Courier'>bridge17</font>).</b> "
    "Formalizing ECDSA-to-HNP reduction (<font name='Courier'>ecdsa_hnp_linear_relation</font>), Kannan lattice containment "
    "(<font name='Courier'>hnp_target_short_vector_in_lattice</font>), short-vector norm bound (m+2)(nB)&sup2; (<font name='Courier'>hnp_short_vector_norm_bound</font>), "
    "and Bernoulli clean-batch bound 1&minus;m&delta; &le; (1&minus;&delta;)<sup>m</sup> (<font name='Courier'>attention_filtering_clean_batch_bound</font>), "
    "our 3-layer pipeline chains a 3-head calibrated ReLU nonce decoder (breaking 5th-order TVLA-blind 4-bit noisy nonce traces; fixing unbounded ReLU tail overconfidence!) "
    "&rarr; attention top-28 filtering (lifting batch purity from 87% to 96.4&ndash;100%) &rarr; pure-Python LLL to recover the <b>exact 64-bit ECDSA private key d</b> "
    "in <b>3/3 trials (1&ndash;2 draws)</b>, whereas unfiltered 22-trace batches fail!", shade=True, sz=9.4, lead=12.8)

table([
    ["Bridge 17 Trial (64-bit ECDSA, 4-bit 5th-order TVLA-blind noisy nonce)", "Raw Pool (240)", "Unfiltered 22", "Attention Top-28", "LLL Key Recovery"],
    ["Trial 1 (sigma=0.22, 1st..5th TVLA = 0)", "209/240 (87.1%)", "20/22 (FAILS)", "27/28 (96.4%)", "EXACT d (2 draws)"],
    ["Trial 2 (sigma=0.22, 1st..5th TVLA = 0)", "217/240 (90.4%)", "19/22 (FAILS)", "28/28 (100.0%)", "EXACT d (1 draw)"],
    ["Trial 3 (sigma=0.22, 1st..5th TVLA = 0)", "209/240 (87.1%)", "21/22 (FAILS)", "28/28 (100.0%)", "EXACT d (1 draw)"],
], [202, 74, 72, 76, 82], font_sz=7.9, pad=3.5)
end()

# ================= PAGE 10: FUNCTOR WALLS & 10-GEOMETRY METAL DETECTOR =================
start("10 / Functor Impossibility & Geometric Metal Detector",
      "Why No Metamathematical Analog Breaks secp256k1 (Bridges 18-19)")

par("<b>Bridge 18: No-Synthetic-Side-Channel Functor Impossibility (<font name='Courier'>NoSyntheticSideChannel.lean</font>, <font name='Courier'>bridge18</font>).</b> "
    "Physical leakage hands an attacker World-B integer bits for free; synthesizing them algebraically hits four proved functor walls: "
    "1-bit univariate poly |S| &le; 2&middot;deg(f) (<font name='Courier'>poly_bit_synthetic_sidechannel_degree_lb</font>), bivariate K[E] "
    "|S<sub>c</sub>| &le; deg(N<sub>c</sub>) (<font name='Courier'>bivariate_ec_bit_sidechannel_degree_lb</font>), <i>l</i>-bit poly "
    "|S| &le; 2<sup><i>l</i></sup>&middot;deg(f) (<b>deg &ge; 2<sup>251</sup></b> for 4-bit leakage on secp256k1 vs. 65 physical traces!), "
    "MOV ord<sub>n</sub>(p) | k (<font name='Courier'>mov_pairing_embedding_degree_lb</font>), and s-sparse Parseval energy &le; s&middot;B&sup2; "
    "(<font name='Courier'>spectral_flatness_sparse_energy_lb</font>). On E(F<sub>967</sub>) (|E|=907), 1-bit/4-bit/dlog ALL hit maximal deg "
    "<b>452/452</b>, ord=453, and 50% energy requires <b>92/453 attention heads</b>!", shade=True, sz=9.1, lead=12.4)

par("<b>Bridge 19: Multi-Scale 10-Geometry &ldquo;Metal Detector&rdquo; &amp; SQ Gradient Wall (<font name='Courier'>GeometricSQBarrier.lean</font>, <font name='Courier'>bridge19</font>).</b> "
    "To test whether <i>any</i> geometric embedding &Psi; : E(F<sub>p</sub>) &rarr; M creates a persistent constructive signal for neural nets "
    "(MLP, Transformer, GNN, Diffusion), we calibrated a multi-scale detector (Welch ratio, spectral entropy, linear |r|, held-out MLP accuracy) "
    "on an <b>anomalous curve positive control</b> (y&sup2;=x&sup3;+14x+4 mod 503, |E|=503, Smart p-adic lift) and swept <b>10 candidate geometries</b> "
    "across 3 growing prime-order secp256k1-type curves (p=967/n=907, p=4159/n=4243, p=16879/n=17107; <b>18&times; scale jump</b>). "
    "We prove exact negation-involution cancellation for every even embedding (<font name='Courier'>involution_even_embedding_zero_odd_corr</font>, "
    "explaining exact 0.00&sigma; rows), the paradigm-independent SQ batch-size wall <b>B &ge; (&sigma;/&epsilon;)&sup2;</b> "
    "(<font name='Courier'>sq_flat_gradient_batch_lb</font>), and positive-control homomorphism spike (<font name='Courier'>homomorphism_embedding_positive_corr</font>).",
    sz=9.1, lead=12.4)

table([
    ["Candidate Geometric Embedding Psi(P)", "Welch Ratio (3 scales)", "Linear |r| (sigma)", "Held-Out MLP (3 scales)", "Verdict"],
    ["POSITIVE CONTROL: Smart p-adic lift (|E|=p=503)", "5.64x (Ent 0.268)", "22.40 sigma!", "100.0% (EXACT!)", "FIRES AT 100%!"],
    ["1. Affine x(P) [even]", "0.99x / 1.03x / 0.96x", "0.00 / 0.00 / 0.00", "50.5% / 51.8% / 50.5%", "White noise (exact 0)"],
    ["2. Slope y(P)/x(P) [odd]*", "1.11x / 1.37x / 1.35x", "4.35 / 0.09 / 0.75", "57.5% / 50.8% / 56.3%*", "White noise (6-curve: 51.5%)"],
    ["3. Doubling x(2P)/x(P) [even]", "1.08x / 1.11x / 1.01x", "0.17 / 0.92 / 0.80", "50.5% / 51.5% / 51.0%", "White noise"],
    ["4. Chord jet lambda(P, G)", "1.03x / 1.07x / 1.05x", "0.00 / 0.04 / 0.00", "45.2% / 51.0% / 53.0%", "White noise"],
    ["5. GLV C3-invariant x(P)^3 [even]", "0.96x / 1.17x / 1.01x", "0.00 / 0.00 / 0.00", "46.5% / 51.8% / 52.3%", "White noise (exact 0)"],
    ["6. Legendre pair ((x/p), ((x-Gx)/p))", "0.96x / 0.94x / 0.87x", "0.00 / 0.00 / 0.00", "50.5% / 51.8% / 49.0%", "White noise (exact 0)"],
    ["7. Div-poly psi_3(P)/(4y^2) [even]", "1.03x / 1.15x / 0.97x", "0.00 / 0.00 / 0.00", "50.5% / 51.8% / 51.8%", "White noise (exact 0)"],
    ["8. Hensel p-adic digit (non-anom)", "1.11x / 1.23x / 1.28x", "0.84 / 2.37 / 0.53", "45.8% / 52.3% / 44.4%", "White noise (odd parity)"],
    ["9. 3-pt curvature d^2 x(P)", "1.07x / 1.03x / 1.06x", "0.02 / 0.04 / 0.03", "51.8% / 51.8% / 54.0%", "White noise"],
    ["10. Velu 3-isogeny x + 28/x^2 [even]", "1.12x / 0.99x / 0.89x", "0.00 / 0.00 / 0.00", "49.8% / 51.8% / 51.3%", "White noise (exact 0)"],
], [164, 88, 76, 88, 90], font_sz=7.2, pad=2.6)

par("<i>*Honest follow-up on Slope y/x:</i> An apparent 57.5% fluctuation at p=967 was independently audited across 6 prime-order curves "
    "(p=967, 1831, 2503, 4159, 8191, 16879) &times; 3 seeds: 58.97%, 48.74%, 51.94%, 51.60%, 49.33%, <b>48.48%</b> (grand mean 51.51%), "
    "confirming finite-size noise; the ~1.3x Welch ratio on odd-y embeddings is purely Hermitian conjugate symmetry &Psi;(&minus;P)=&minus;&Psi;(P).",
    sz=8.4, lead=11.2)
end()

# ================= PAGE 11: META-RELATIONAL FRONTIERS A, B & C (BRIDGES 20-22) =================
start("11 / Meta-Relational Learning Across Unfinished Branches",
      "Frontiers A-C: Pigeonhole Fails, Local Islands & Wagner Collinearity (Bridges 20-22)")

par("<b>Frontier A (Bridge 20): Failed Tries Already Hold the Key &amp; Relational Learning Wins Where a Potential Exists "
    "(<font name='Courier'>RelationalBranchLearning.lean</font>).</b> We prove that in ANY finite group G with |G| &lt; 2<sup>M</sup>, "
    "ANY batch of M failed tries ALREADY contains two distinct subsets with identical sum (<font name='Courier'>pigeonhole_subset_sum_collision_in_fails</font>): "
    "<b>5/5 trials recover exact k from ONLY M=11 fails</b> on E(F<sub>967</sub>), and just <b>M=257 fails</b> determine 100% of a secp256k1 key! "
    "Where a real Lyapunov potential exists, we prove exact S-poly cancellation (<font name='Courier'>buchberger_spoly_leading_cancel</font>) "
    "and cos(&theta;) &gt; 1/2 lattice-sieve descent (<font name='Courier'>lattice_sieve_angle_norm_drop_iff</font>): a learned relational S-pair scorer "
    "cuts poly-adds <b>+50.3% vs FIFO / +7.9% vs Normal</b> (1103.5&rarr;595.3&rarr;548.4), and a self-supervised whitened Set-Attention Siever "
    "recovers <b>12/12 secret short vectors</b> in &lt;0.85% of pairs (vs. raw cosine 4/12, random 0/12)!", shade=True, sz=8.9, lead=12.0)

par("<b>Frontier B (Bridge 21): Exact Real-Line Kazhdan Rigidity vs. Local Compatibility Islands "
    "(<font name='Courier'>LocalIslandObstruction.lean</font>).</b> We prove that ANY globally &epsilon;-additive real potential &Phi;: G &rarr; R "
    "on ANY finite group collapses to <b>|&Phi;(x)| &le; &epsilon; everywhere</b> (<font name='Courier'>global_approx_hom_real_zero_on_finite_group</font>). "
    "Thus attacks MUST exploit a <i>local compatibility island</i> F &sub; G. Positive controls fire dramatically: F<sub>16879</sub>* 13-smooth NFS core "
    "hits <b>100% closure (18.43&times; enrichment)</b>; anomalous E(F<sub>503</sub>) hits <b>4.93&times;</b> AND our zero-label S<sup>1</sup> contrastive "
    "learner blindly rediscovers it at <b>coherence +0.9958 / 6.08&times; enrichment</b>! Yet on prime-order secp256k1-type curves, ALL 8 coordinate islands "
    "(0.97&ndash;1.01&times; at n=17107) and zero-label contrastive search (+0.0166, 0.95&times;) hit quasirandomness due to deg-4 Weierstrass wrap-around "
    "(<font name='Courier'>ec_doubling_rational_numerator_identity</font>).", sz=8.9, lead=12.0)

par("<b>Frontier C (Bridge 22): Sub-&radic;n 3-Point Collinearity &amp; Unified Wagner k-Tree Collapse "
    "(<font name='Courier'>CollinearityWagnerBarrier.lean</font>).</b> Across n=907, 4243, 17107, ONLY <b>M=22, 36, 57</b> failed tries "
    "(<b>0.73&times;, 0.55&times;, 0.44&times; of &radic;n</b>!) already contain an exact Semaev f<sub>3</sub>=0 rank-3 Veronese collinear triple "
    "(199/199 exact, <font name='Courier'>semaev_f3_rank3_veronese_dot</font>) solving k in one inversion (<font name='Courier'>ec_collinear_triple_linear_key_recovery</font>). "
    "Naive pair search pays M&sup2; &ge; n<sup>2/3</sup> &gt; &radic;n (<font name='Courier'>three_way_naive_pair_cost_exceeds_sqrt</font>), isolating the exact "
    "o(M<sup>3/2</sup>) incidence barrier. Running the identical 4-way Wagner k-tree preserves top-4 zero bits at <b>74.93% (6.08&times;)</b> on (Z/17107Z, +) "
    "(<font name='Courier'>wagner_zn_centered_window_closure</font>), vs. <b>12.83% (1.03&times;, uniform)</b> on E(F<sub>16879</sub>) &mdash; unifying Frontiers B &amp; C!",
    shade=True, sz=8.9, lead=12.0)

table([
    ["Frontier / Target Audited (Bridges 20-22)", "Positive Control / Potential-Rich Regime", "Prime-Order secp256k1-Type E(F_p)", "Lean 4 Law"],
    ["A1. Pigeonhole Fails (M=11 / 257)", "5/5 exact k from M=11 fails (2^11 > 907)", "257 fails hold 100% of 256-bit key!", "pigeonhole_subset_sum"],
    ["A2. Groebner / Lattice Relational ML", "S-pair +50.3%/+7.9%; Attn-Sieve 12/12 vs 4/12", "Requires Lyapunov potential Phi", "lattice_sieve_angle_iff"],
    ["B1. Local Island Closure (8 islands)", "F_16879* NFS core: 18.43x | Anom: 4.93x", "ALL 8 coord islands: 0.97-1.01x", "global_approx_hom_real"],
    ["B2. Zero-Label S^1 Contrastive Net", "Anomalous: coh +0.996, 6.08x enrichment!", "E(F_967): coh +0.017, 0.95x (flat)", "ec_doubling_num_id"],
    ["C1. 3-Way Collinearity (M << sqrt(n))", "M=22, 36, 57 (0.44x sqrt(n)) crack exact k!", "Naive search M^2 >= n^(2/3) > sqrt(n)", "three_way_naive_exceeds"],
    ["C3. Wagner 4-Way k-Tree (top-4 bits)", "(Z/17107Z, +): 74.93% (6.08x enrichment!)", "E(F_16879): 12.83% (1.03x = uniform!)", "wagner_zn_window_clos"],
], [134, 144, 128, 100], font_sz=7.0, pad=2.6)
end()

# ================= PAGE 12: LOSS-LEVEL STICKY ISLANDS & BSG SPILLOVER (BRIDGE 23) =================
start("12 / Loss-Level Sticky Islands & BSG Spillover",
      "3D-LLL Projective Loss, Soft-Island Grokking & BSG Spillover Energy (Bridge 23)")

par("Transferring neural-network &ldquo;information in the loss / grokking / spillover&rdquo; directly onto the sticky-island level tests "
    "four deeper non-binary mechanisms (<font name='Courier'>SoftIslandBSGBarrier.lean</font>, <font name='Courier'>bridge23</font>), "
    "each calibrated against a sharp positive control where structure genuinely exists:")

par("<b>1. Unconditional Projective-Lift Exponent Collision (1/4 &lt; 1/3) &amp; 3D-LLL GCD Tail (<font name='Courier'>projective_lift_exponent_collision</font>).</b> "
    "Eliminating affine modular division via division-free projective addition (<font name='Courier'>projective_weierstrass_add_matches_affine</font>) "
    "still requires p &le; B&sup3; (non-empty 3D box) yet B<sup>4</sup> &le; p (wrap-free degree-4 sum), which we prove is <b>contradictory for every p &gt; 1</b>! "
    "While genuine global Q-points on y&sup2;=x&sup3;+17 stay 10/10 wrap-free (70% GCD&gt;1), on prime-order E(F<sub>p</sub>) the 3D-LLL wrap-free GCD tail "
    "decays <b>0.85% &rarr; 0.18%</b> (4.9&times; drop across a 4.3&times; jump in p), and continuous post-addition loss has <b>ZERO correlation</b> "
    "(Corr(L<sub>in</sub>, L<sub>out</sub>) = &minus;0.017 / &minus;0.007)!", shade=True, sz=9.0, lead=12.1)

par("<b>2. Grokking a Soft Sticky Island via Smooth Convolution Loss &minus;&lt;w*w, w&gt; (<font name='Courier'>soft_island_convolution_bounds</font>).</b> "
    "Optimizing a smooth membership function w<sub>&theta;</sub>(P) directly on &lt;w*w, w&gt; = &Sigma; w<sub>hat</sub>(&chi;)&sup3; "
    "groks a <b>3.75&times;</b> Bohr island unconstrained in Z/251Z and a <b>4.53&times;</b> island (<b>BSG=3.74&times;</b>, out of 5.00&times; Bohr max!) "
    "with a coordinate MLP on anomalous E(F<sub>503</sub>). The exact same MLP on prime-order E(F<sub>967</sub>) (with affine + slope + 3D-LLL features) "
    "stays dead flat at <b>0.98&times;</b> (<b>BSG=0.98&times;</b>)!", sz=9.0, lead=12.1)

par("<b>3. Balog-Szemeredi-Gowers (BSG) Spillover Energy &amp; 5&times;5 Stratum Mixing (<font name='Courier'>additive_energy_cauchy_schwarz_lb</font>).</b> "
    "Even when direct closure P+Q &isin; F is literally <b>0.00%</b> (<font name='Courier'>shifted_island_zero_direct_closure_and_spillover</font>), "
    "BSG spillover energy E(F) = ||1<sub>F</sub>*1<sub>F</sub>||&sup2;<sub>2</sub> &ge; |F|<sup>4</sup>/n catches a shifted interval [300..409] in Z/907Z "
    "at <b>4.78&times;</b>! Yet ALL 7 prime-field EC islands (including Lowest-15% 3D-LLL projective lifts at <b>1.014&times;</b>) sit at <b>0.970&ndash;1.037&times;</b>, "
    "and all 25 transitions in the 5&times;5 3D-LLL height-stratum matrix on E(F<sub>4159</sub>) stay within <b>0.048</b> of uniform 1.000&times;!",
    shade=True, sz=9.0, lead=12.1)

table([
    ["Bridge 23 Mechanism (Loss-Level Sticky Island)", "Positive Control (Fires!)", "Prime-Order secp256k1-Type E(F_p)", "Outcome"],
    ["D1. 3D-LLL Projective Loss &amp; GCD Tail", "Q-curve y^2=x^3+17: 10/10 exact (0 wrap)", "Corr=-0.007; wrap-free 0.85%->0.18%", "Confirms 1/4 < 1/3 wall"],
    ["D2a. Unconstrained Soft-Island Grokking", "Z/251Z: 1.00x -> 3.75x Bohr island!", "N/A (unconstrained exponent space)", "Loss groks Bohr sets"],
    ["D2b. Coordinate-MLP Soft-Island Grokking", "Anom E(F_503) MLP: 4.53x (BSG=3.74x)!", "E(F_967) MLP + 3D-LLL: 0.98x (BSG 0.98x)", "Zero grokking on E(F_p)"],
    ["D3. BSG Spillover Energy (0%-closure test)", "Shifted [300..409]: 0.00% direct -> 4.78x!", "All 7 islands (incl. 3D-LLL): 0.97-1.04x", "No hidden shifted island"],
    ["D4. 5x5 3D-LLL Height Stratum Chain", "Chained tilt requires M[i->j] > 1.05x", "E(F_4159) max dev = 0.048 (0.95-1.05x)", "Pure uniform mixing"],
], [144, 138, 136, 88], font_sz=7.1, pad=2.6)
end()

# ================= PAGE 13: 2-POINT ISLANDS & PRACTICAL TRANSFERS (BRIDGES 24-27) =================
start("13 / Surviving Cracks & Practical Transfers",
      "2-Point Slope Islands, ZK Hashes, Post-TVLA, FunSearch & Proof Pairing (Bridges 24-27)")

par("<b>Bridge 24: 100%-Wrap-Free 2-Point Small-Slope Island vs. T &ge; &radic;p Wall (<font name='Courier'>RelationalIslandAndLift.lean</font>).</b> "
    "Unlike every 1-point island, pairs (P, Q) with small secant slope &lambda; &le; B<sub>&lambda;</sub> (B<sub>&lambda;</sub>&sup2; &lt; p) form an "
    "<b>exact 100%-wrap-free 2-point sticky island</b> (<font name='Courier'>two_point_small_slope_wrap_free_exact</font>; verified 183/183, 2,691/2,691, "
    "and <b>22,287/22,287 = 100.0% wrap-free</b> across p=967, 4159, 16879!). Dual-intercept hashing (<font name='Courier'>dual_intercept_collinearity_iff</font>) "
    "finds pairs <b>15.7&times; faster than M&sup2;/2</b>, yet we prove p &le; B<sub>&lambda;</sub>M&sup2; forces total work T = B<sub>&lambda;</sub>M &ge; &radic;p "
    "(<font name='Courier'>small_slope_dual_hash_sqrt_lb</font>), alongside GLV C<sub>3</sub> 3-orbits (200/200) and O(p<sup>1.93</sup>) direct Z-lift blowup.",
    shade=True, sz=8.6, lead=11.6)

par("<b>Bridge 25: ZK-Friendly Poseidon/MiMC Subspace-Island &amp; Relational Groebner Audit (<font name='Courier'>ZKHashRelationalAudit.lean</font>).</b> "
    "Proving Poseidon partial rounds collapse to exact degree-1 affine-linear subspace islands (<font name='Courier'>poseidon_partial_round_linear_subspace_invariant</font>), "
    "we verify the exact F<sub>101</sub> degree ladder (Full: 3, 9, 27, 81, 99 vs. Partial-only: 1, 3, 9, 27, 81 &mdash; 1 full round behind!). "
    "Our Bridge 23 BSG spillover detector catches 1 partial round at <b>2.40&times;</b> (vs. 4 full rounds <b>0.94&times;</b>), and our relational S-pair scorer "
    "cuts ZK Poseidon CICO poly-adds <b>+66.5% vs FIFO &amp; +23.1% vs Classical Normal</b> (1694.7 &rarr; 738.7 &rarr; 567.8)!", sz=8.6, lead=11.6)

par("<b>Bridge 26: Post-TVLA Dual-Chip Hardware Auditor &amp; 32-Bit ECDSA HNP Whitened Sieve (<font name='Courier'>PostTVLAAndHNPSieve.lean</font>).</b> "
    "Proving exact scale-invariance of covariance whitening (<font name='Courier'>whitened_inner_product_scale_invariant</font>), 2D XOR checkerboard "
    "1D-TVLA blindness (<font name='Courier'>bivariate_xor_checkerboard_marginals_tvla_zero</font>), and isotropic HNP norm &le; d, our auditor breaks "
    "BOTH Chip A (5th-order TVLA-blind comb, |t|=2.06) and Chip B (2D dual-rail XOR, |t|=1.74) at <b>95.8% / 99.8% 1-trace &amp; 100.0% 10-trace</b>, "
    "and recovers <b>10/10 real 32-bit biased-nonce ECDSA secret keys d</b> in &lt;0.85% of pairs (vs. Raw Cosine 0/10, Random 0/10)!",
    shade=True, sz=8.6, lead=11.6)

par("<b>Bridge 27: FunSearch Evolutionary Symbolic Search &amp; +95.5% Relational Proof-Pairing (<font name='Courier'>SymbolicSearchAndProofPairing.lean</font>).</b> "
    "Proving resolution soundness (<font name='Courier'>resolution_pivot_elimination_sound</font>), exact overlap width-drop (<font name='Courier'>resolution_width_strict_drop_of_overlap</font>), "
    "and elitist monotonicity (<font name='Courier'>evolutionary_elitism_monotone</font>), FunSearch automatically discovers hidden <font name='Courier'>psi_padic</font> "
    "among 7 distractors (1.12&times;&rarr;<b>3.68&times;</b>) while 360 evolved formulas on E(F<sub>967</sub>) stay at 1.17&times;. On 25 overlapping-core UNSAT proof pools, "
    "Relational-ML solves <b>25/25 in 18.0 avg steps (+95.5% speedup</b> vs. BOTH FIFO 0/25 &amp; Classical Shortest 0/25)!", sz=8.6, lead=11.6)

table([
    ["Bridge / Domain (24-27)", "Practical Win / Positive Control", "Honest Boundary / Target Result", "Lean 4 Module"],
    ["24. 2-Pt Small-Slope &amp; Lift", "22,287/22,287 = 100.0% wrap-free; 15.7x hash", "Dual-hash still hits T >= sqrt(p); O(p^1.93) lift", "RelationalIslandAndLift"],
    ["25. ZK Poseidon / MiMC Hash", "BSG catches partial rd 2.40x; S-pair +23.1% vs Norm", "4 full rounds mix to 0.94x (deg 81/100)", "ZKHashRelationalAudit"],
    ["26. Post-TVLA &amp; 32-bit HNP", "Both TVLA-blind chips 100% (10-tr); 10/10 ECDSA d!", "Raw Cosine 0/10, Random 0/10 on anisotropic HNP", "PostTVLAAndHNPSieve"],
    ["27. FunSearch &amp; Proof-Pairing", "Finds psi_padic 3.68x; UNSAT 25/25 (18 steps, +95.5%)", "360 evolved E(F_967) formulas stay at 1.17x noise", "SymbolicSearchAndProofPairing"],
], [110, 148, 134, 114], font_sz=6.9, pad=2.5)
end()

# ================= PAGE 14: REAL-WORLD ADVANCES & ECC SANDWICH CLOSURE (BRIDGES 28-32) =================
start("14 / Real-World Advances & ECC Sandwich Closure",
      "CF-TVLA, 4D SQIsignHD, Lyapunov/ZK, Embedded MPCitH & O(p^(2/5)) Triples (Bridges 28-32)")

par("<b>Bridge 28 (CF-TVLA Universal Certification, <font name='Courier'>CFTVLACertification.lean</font>).</b> "
    "We prove the unconditional Bayes / all-neural-network accuracy ceiling Acc &le; 1/2 + (1/4)&Sigma;|p<sub>i</sub>&minus;q<sub>i</sub>| "
    "(<font name='Courier'>bayes_optimal_accuracy_le_half_plus_half_tv</font>), exact max CF separation 2 on 5th-order TVLA-blind combs and 2D XOR "
    "checkerboards, Gaussian damping monotonicity, and discrete Plancherel L<sup>1</sup>&ndash;L<sup>2</sup> energy. Empirically catches Chip A at "
    "<b>|z|=104.8</b> (TVLA 1.88) &amp; Chip B at <b>|z|=215.1</b> (TVLA 1.48), certifies secure chip safe (|z|=1.77), and matches exact damping "
    "(95.71% &rarr; 51.83% across &sigma;=0.25..1.00).", shade=True, sz=8.3, lead=11.1, gap=5)

par("<b>Bridge 29 (4D SQIsignHD Zero-Mult Sp<sub>8</sub>(F<sub>2</sub>) Masking, <font name='Courier'>SQIsignHD4DMasking.lean</font>).</b> "
    "Proving exact <b>64&times; diagonal collapse</b> (1,024&rarr;16), all four single-axis involutions H<sub>k</sub>&sup2;=2I<sub>16</sub>, "
    "pairwise commutativity &amp; H<sub>16</sub>&sup2;=16I<sub>16</sub>, and 4D union-variety thresholds (K=4: 126 &lt; 128 &lt; 252: K=5; "
    "K=16: <b>20,349</b>), diagonal-invariant 4D quartics leak <b>100/100</b> under all 1,024 diagonal frames yet shatter to <b>0/100</b> under "
    "per-call H<sub>k</sub> with <b>0 extra fp2_mul</b> (+4.2% 1-axis / +8.3% 2-axis)!", sz=8.3, lead=11.1, gap=5)

par("<b>Bridge 30 (Unified Lyapunov Metatheory &amp; Production ZK Hashes, <font name='Courier'>LyapunovBranchMetatheory.lean</font>).</b> "
    "Proves universal &le;&Phi;(s<sub>0</sub>) termination (<font name='Courier'>lyapunov_strict_descent_terminates_in_phi0</font>) and decoy-immune "
    "speedup bounds: as decoys scale D=0..64, Size-Only blows up (14&rarr;350&rarr;TIMEOUT) while Lyapunov overlap stays flat at <b>18 steps</b>! "
    "Audits production ZK hashes over F<sub>101</sub>: <b>Poseidon2</b> linear slice (BSG 2.40&times;), <b>Anemoi</b> deg-67 forward vs. "
    "<b>10,201/10,201 exact implicit cubic</b>, and <b>Griffin</b> mixed 67/3/1 lanes (BSG 2.40&times;).", shade=True, sz=8.3, lead=11.1, gap=5)

par("<b>Bridge 31 (Embedded NIST Round 2 MPCitH Streaming DP, <font name='Courier'>MPCitHTranscriptSchedules.lean</font>).</b> "
    "Proves Store-All upper bounds, exact multi-party VOLE linear aggregation, GGM seed-tree compression (3.8&times;/31.9&times;/<b>341.2&times;</b> "
    "at d=4,8,12), and exact 8-round SRAM optimality: schedule [2,3,1,3,2,3,2,3] cuts SRAM by <b>52.5%</b> (40&rarr;19 elems, tight dual <b>19==19</b>, "
    "<b>50/50</b> lossless backward decode) for FAEST / MQOM / SDitH microcontrollers!", sz=8.3, lead=11.1, gap=5)

par("<b>Bridge 32 (O(p<sup>2/5</sup> log p) y-Sorted Wrap-Free Triples &amp; secp256k1 Twists, <font name='Courier'>P25WindowAndTwists.lean</font>).</b> "
    "Sorting centered F={|x| &le; 1.6 p<sup>2/5</sup>} by y across p=16,879&rarr;65,539&rarr;262,147 finds <b>12, 18, and 6</b> exact 100%-wrap-free "
    "closed 3-way relations P+Q+R=O with <b>0 modular divisions</b>, scaling <b>1.71&times; &amp; 1.75&times;</b> per 4&times; jump in p (matching "
    "4<sup>2/5</sup>=1.74&times;, up to <b>13.7&times;</b> faster than M&sup2;/2), while we prove a full matrix forces B<sub>x</sub> &ge; p<sup>2/3</sup> "
    "&gt; &radic;p (<font name='Courier'>p25_full_index_calculus_forces_p23</font>). Also verifies E/&mu;<sub>6</sub> linearization and positive-rank twist "
    "2y&sup2;=x&sup3;+7 (P=(1,2), 6/6 exact mod-4159 secp256k1 iso, quadratic height h/k&sup2; ~ 1.13)!", shade=True, sz=8.3, lead=11.1, gap=5)

table([
    ["Bridge (28-32)", "Headline Breakthrough / Live Result", "Proved Boundary / Cost", "Lean 4 Module"],
    ["28. CF-TVLA Cert", "Catches Comb (|z|=104.8) &amp; XOR (215.1); Safe (1.77)", "Caps ALL NNs <= 1/2 + TV/2", "CFTVLACertification"],
    ["29. 4D SQIsignHD", "64x diag collapse; H_k breaks quartic 100/100->0/100", "0 fp2_mul (+4.2%), K=16->20,349", "SQIsignHD4DMasking"],
    ["30. Lyapunov &amp; ZK", "D=0..64: Size TIMEOUT vs Lyap 18; Anemoi 10201/10201", "Poseidon2/Griffin BSG 2.40x", "LyapunovBranchMetatheory"],
    ["31. MPCitH DP", "8-rd SRAM 40->19 (-52.5%), dual 19==19, 50/50 exact", "GGM tree 341.2x (d=12)", "MPCitHTranscriptSchedules"],
    ["32. p^(2/5) &amp; Twist", "12/18/6 wrap-free closed triples (13.7x, 4^(2/5)=1.74x)", "Full matrix >= p^(2/3); h~k^2", "P25WindowAndTwists"],
], [84, 186, 126, 110], font_sz=6.8, pad=2.3)
end()

# ================= PAGE 15: L[1/2, 2] ECC NEURAL-NET STEELMAN SUITE (BRIDGES 33-36) =================
start("15 / L[1/2, 2] ECC Neural-Net Steelman Audit",
      "Attacking Our Subexponential L[1/2, 2] Engine: FP8, Pfaffian ODE, WHT Chaos & Batching (Bridges 33-36)")

par("Aiming four neural-net &amp; optimal-representation steelmen directly at the exact remaining walls inside our "
    "December 2026 subexponential <b>L<sub><i>l</i></sub>[1/2, 2]</b> ECDLP engine (<font name='Courier'>ec-dlog-lhalf2-lean</font>, "
    "<font name='Courier'>ec-dlog-palomar</font>, <font name='Courier'>complex-orthant-ode</font>) yields four sharp, machine-verified findings:",
    sz=8.6, lead=11.4, gap=5)

par("<b>Bridge 33 (Steelman #1 — FP8 Precision Floor vs. Real FWHT Barrier, <font name='Courier'>LHalf2PrecisionFloor.lean</font>).</b> "
    "On secp256k1's exact Eisenstein CM period &tau;=exp(i&pi;/3), M=16 shifted stochastic FP4 probes crush random quantization noise "
    "to exact zero-hyperplane recovery (<b>|err|=0.032 &rarr; 0.000000</b>), proving our idealized oracle floor "
    "zeroLatLogCost(256, 11)=<b>128.009</b> IS fragile (drops to <b>119.01 / 110.01 &lt; 128</b> if c<sub>prec</sub>=18 halves or vanishes!). "
    "However, deterministic tail bias (R=0: 3.82e-2) cannot be averaged away (<font name='Courier'>biased_estimator_mse_decomp</font>), AND "
    "with real rank-s FWHT doubling (+3d+log<sub>2</sub>(3d)), EVEN c<sub>prec</sub>=0 stays at <b>141.94 &gt; 128</b> "
    "(<font name='Courier'>fwht_rank_s_256_beats_zero_cprec_barrier</font>, 159.94 with c<sub>prec</sub>=18)!", shade=True, sz=8.4, lead=11.2, gap=5)

par("<b>Bridge 34 (Steelman #2 — Pfaffian-ODE Diffusion Annealing vs. Poisson Uncertainty, <font name='Courier'>PfaffianDiffusionBarrier.lean</font>).</b> "
    "Sweeping temperature &sigma; in [0.20, 2.00] on our exact 2D Plackett/Schlafli Pfaffian ODE vs. the discrete orthant theta sum proves "
    "<b>NO grokking temperature &sigma;* exists</b>: the exact Poisson Uncertainty Product (&pi;&sigma;&sup2;)(&pi;/&sigma;&sup2;)=&pi;&sup2; "
    "(<font name='Courier'>poisson_no_simultaneous_continuous_and_discrete</font>) forces a sharp dichotomy. At &sigma;=0.20, Euler-Maclaurin ODE error "
    "is <b>1.14%</b> yet dual zero-locus visibility is <b>7.77e-35</b> (blind!); by the unique self-dual point &sigma;=1.00 (dual signal 4.32%), "
    "raw ODE error already hits <b>78.3%</b> (97.6% at &sigma;=2.00)!", sz=8.4, lead=11.2, gap=5)

par("<b>Bridge 35 (Steelman #3 — SVD / Tensor-Train WHT Volume-Law Entanglement, <font name='Courier'>WHTEntanglementBarrier.lean</font>).</b> "
    "Exact Hermitian Jacobi SVD across balanced bipartitions of real secp256k1 (E(F<sub>967</sub>)) EC-coupled WHT doubling states (r=4, 6, 8): "
    "positive controls fire cleanly (Separable Gaussian: <b>&chi;=1, S=0.000</b>; Rank-2 TT: <b>&chi;&le;2, S&le;0.13</b>), while real EC-WHT doubling "
    "climbs <b>S/S<sub>max</sub> = 0.408 &rarr; 0.698 &rarr; 0.794</b> (<b>96.9% of Haar-random Page entropy 0.820</b> at r=8!), with effective bond "
    "dimension doubling every +2 bits (1.76 &rarr; 4.27 &rarr; <b>9.04</b>, &chi;<sub>99</sub>=<b>13/16</b>). Thus MPS/Tensor-Train/LoRA cannot beat 2<sup>r</sup> RAM "
    "(<font name='Courier'>mps_storage_vs_dense_crossover</font>)!", shade=True, sz=8.4, lead=11.2, gap=5)

par("<b>Bridge 36 (Steelman #4 — Pretrain-Once Batched Multi-Target L[1/2, 2] vs. Multi-Target Rho, <font name='Courier'>LHalf2BatchedMultitarget.lean</font>).</b> "
    "Factoring our secp256k1 CM E&sup2; single sum into curve-only pretraining P<sub>tbl</sub> + batched matrix multiply P<sub>tbl</sub><sup>T</sup>Q<sub>tbl</sub> "
    "recovers <b>12/12</b> keys on y&sup2;=x&sup3;+7 mod 331 (<b>&minus;45.8%</b> net builds, <font name='Courier'>single_sum_bilinear_pretrain_factorization</font>). "
    "At K=2<sup>20</sup> keys, multi-target Pollard's rho ALSO drops by &radic;K (128&rarr;118 bits), widening its lead on secp256k1 (<b>118.0 vs. 158.94</b>) "
    "and P-384 (182.0 vs. 192.77), while batched L[1/2, 2] <b>CRUSHES</b> multi-target rho on <b>P-521 (223.28 vs. 250.5)</b>, 768-bit (&minus;103.8 bits), "
    "and <b>1024-bit (311.65 vs. 502.0, &minus;190.4 bits)</b>!", sz=8.4, lead=11.2, gap=5)

table([
    ["L[1/2,2] Steelman (33-36)", "Neural / Compression Attack Tested", "Empirical &amp; Kernel-Verified Verdict", "Lean 4 Module"],
    ["33. FP8 Precision Floor", "Shifted FP4/FP8 avg on CM theta_1", "Breaks oracle 128.01->110.01; real FWHT 141.94>128!", "LHalf2PrecisionFloor"],
    ["34. Pfaffian ODE Diffusion", "Anneal sigma on complex-orthant-ode", "Poisson (pi*s^2)(pi/s^2)=pi^2: 1.14%/1e-35 vs 78.3%", "PfaffianDiffusionBarrier"],
    ["35. Tensor-Train WHT SVD", "MPS/LoRA compression of 2^r doubling", "Volume-law chaos: S/Smax=0.794 (96.9% Page!), 13/16", "WHTEntanglementBarrier"],
    ["36. Pretrain-Once Batch", "Curve-only P_tbl + K=2^20 multi-target", "12/12 (-45.8%); Rho wins 256/384; L[1/2,2] crushes 521+", "LHalf2BatchedMultitarget"],
], [98, 128, 174, 106], font_sz=6.7, pad=2.3)
end()

# ================= PAGE 16: CRACKS 1-4 — 3-ISLAND QUANTUM TRINITY & 38-QUBIT HYBRID (BRIDGES 37-40) =================
start("16 / Closing the 3-Island Trinity & Tiny-Qubit Hybrid L[1/2, 2]",
      "CM Rank k>=2, 99.3% Quantum Magic, 38-Qubit QAE & 19,615x Pade (Bridges 37-40)")

par("<b>Bridge 37 (Crack #1 — Exact 2D CM Rank-Multiplier Floor k &ge; 2, <font name='Courier'>CMRankMultiplierBarrier.lean</font>).</b> "
    "Mapping 256-bit secp256k1 across k in {0, 1, 2, 3, 6} exposes the exact knife-edge: hypothetical k=1 drops below Pollard's rho at c<sub>prec</sub>=0 "
    "(<b>123.24 &lt; 128</b>, <font name='Courier'>rank_1d_would_cross_below_128_witness</font>), yet Eisenstein Z[&omega;] has integral rank 2 per coordinate "
    "(det(B&middot;G<sub>d</sub>)=3<sup>d</sup>B<sup>2d</sup> &ge; B<sup>2d</sup>, <font name='Courier'>eisenstein_a2_block_det_eq_three</font>), unconditionally "
    "locking k &ge; 2 &rarr; <b>133.24 &gt; 128</b> even at c<sub>prec</sub>=0 (and 151.24 at c<sub>prec</sub>=18, saving <b>&minus;8.71 bits</b> vs. 4D k=3)!",
    shade=True, sz=8.4, lead=11.2, gap=5)

par("<b>Bridge 38 (Crack #2 — Stabilizer Renyi-2 &ldquo;Quantum Magic&rdquo; M<sub>2</sub>: All 3 Islands Closed, <font name='Courier'>StabilizerMagicBarrier.lean</font>).</b> "
    "Computing exact M<sub>2</sub>(&psi;) across ALL 4<sup>8</sup>=<b>65,536 Pauli operators</b> via fast WHT: calibrated positive controls hit "
    "<b>0.000000 bits</b> (maximally-entangled Clifford graph!) and <b>0.415037 bits</b> (single T-gate = log<sub>2</sub>(4/3)), while real secp256k1 "
    "EC-WHT doubling hits <b>M<sub>2</sub> = 1.88 &rarr; 3.97 &rarr; 5.97 bits (99.3% of Haar-random 6.0168</b>, slope <b>+1.02 bits/qubit</b>)! "
    "All THREE classical quantum-simulation islands (Pfaffian + MPS 96.9% Page + Clifford/Stabilizer 99.3% Magic) are now simultaneously closed!",
    sz=8.4, lead=11.2, gap=5)

par("<b>Bridge 39 (Crack #3 — ~38-42 Logical-Qubit Hybrid QAE L[1/2, 2] Pareto Frontier, <font name='Courier'>HybridQuantumLHalf2.lean</font>).</b> "
    "Because secp256k1's entire classical margin lives inside a 2d (~18-22) bit WHT register, a tiny <b>38-42 logical-qubit</b> co-processor "
    "(<b>55&ndash;61&times; smaller than Shor's 2,330 qubits</b>!) running Quantum Amplitude Estimation HALVES the rank multiplier k=2 &rarr; k<sub>eff</sub>=1 "
    "(<font name='Courier'>qae_halves_wht_rank_multiplier</font>) even under worst-case diffusive cancellation, pulling 256-bit cost to <b>123.24 &lt; 128</b> "
    "(c<sub>prec</sub>=0)! With measured constructive CM visibility (&eta;=0.7289), 42 logical qubits hit <b>119.01 (c<sub>p</sub>=9) / 110.01 (c<sub>p</sub>=0)</b>!",
    shade=True, sz=8.4, lead=11.2, gap=5)

par("<b>Bridge 40 (Crack #4 — Rational Pade Continuation &amp; Exact CM c=2 Conservation, <font name='Courier'>PadeContinuationAndCMC2.lean</font>).</b> "
    "Connecting directly to <font name='Courier'>mathslop</font>'s <i>Analytic Geometry of Proofs</i> (width-budget collapse 288 &lt;&lt; 3,200 &lt;&lt; 32,768), "
    "Rational Pade [5/5] (11 nodes) beats Chebyshev polynomials by <b>19,615&times;</b> (err 1.97e-4 vs. 3.86) near &theta;<sub>1</sub>'/&theta;<sub>1</sub>'s pole "
    "(<font name='Courier'>pade_rational_reproduces_simple_pole_exact</font>). Yet CM norm splitting (n&rarr;n/2, d<sub>C</sub>&rarr;2d<sub>C</sub>) leaves "
    "(n/(2d<sub>C</sub>))&middot;(2d<sub>C</sub>L)=nL identically invariant (<font name='Courier'>cm_norm_splitting_conserves_am_gm_constant</font>, ratio <b>1.0000000000</b>) &rarr; c=2 conserved!",
    sz=8.4, lead=11.2, gap=5)

table([
    ["Crack / Bridge (37-40)", "Key Discovery / Live Benchmark", "Exact Verified Boundary / Pareto Gain", "Lean 4 Module"],
    ["37. 2D CM Rank k>=2", "k=1 breaks (123.24<128); A_2 forces k>=2", "Classical 133.24>128 (c_p=0); -8.71 vs 4D", "CMRankMultiplierBarrier"],
    ["38. Quantum Magic M_2", "65,536 Paulis: Clifford 0.00, 1-T 0.415", "EC-WHT 5.97/6.02 (99.3% Haar! All 3 closed)", "StabilizerMagicBarrier"],
    ["39. 38-Qubit Hybrid QAE", "55-61x smaller than Shor (2,330 qubits)!", "QAE halves k=2->1: 123.24/119.01/110.01<128", "HybridQuantumLHalf2"],
    ["40. Pade &amp; CM c=2", "Pade [5/5] beats Chebyshev by 19,615x!", "CM splitting ratio = 1.0000000000 -> c=2!", "PadeContinuationAndCMC2"],
], [96, 146, 158, 106], font_sz=6.7, pad=2.3)
end()

# ================= PAGE 17: FINAL 7-SHOT CLASSICAL STEELMAN CLOSURE (BRIDGES 41-45) =================
start("17 / Final Classical ECC Steelman Closure",
      "Quadratic Norm, l2-Ball Cancellation, Sign Problem, Bitcoin Twists & Coppersmith (Bridges 41-45)")

par("<b>Bridge 41 (Tries #1 &amp; #7 — 2*(n/d) Quadratic-Norm Wall &amp; 1D Projective Slice, <font name='Courier'>QuadraticNormAndSlice.lean</font>).</b> "
    "Evaluating ONLY the 1D projective slice P<sup>1</sup>(F<sub>7</sub>) recovers <b>12/12</b> keys in <b>8 vs. 49 evals (6.12&times;)</b>! "
    "While hypothetical &alpha;=1 (`1*(n/d)`) WOULD break secp256k1 classically (<b>110.23 &lt; 128</b> even at k=2, c<sub>prec</sub>=18!), "
    "Eisenstein A<sub>2</sub>'s norm a&sup2;&minus;ab+b&sup2; hits <b>Q<sub>max</sub>=3B&sup2;</b> (<font name='Courier'>eisenstein_norm_quad_max_bound</font>, "
    "196,608 at B=256), irreducibly locking &alpha;=2 (151.24 &gt; 128)!", shade=True, sz=8.2, lead=11.0, gap=5)

par("<b>Bridge 42 (Try #4 — l<sub>2</sub>-Ball vs. l<sub>&infin;</sub>-Cube &amp; Exact Stirling/&chi;&sup2;<sub>d</sub> Cancellation, <font name='Courier'>L2BallVsCubeBarrier.lean</font>).</b> "
    "For fixed radius R, the l<sub>2</sub>-ball saves &minus;7.28 bits at d=9 (5,913 vs. 59,049 lattice pts in 5D; pushing naive fixed-R k=2 to 125.75). "
    "HOWEVER, in a d-dim Gaussian exp(&minus;&pi;||v||&sup2;), &chi;&sup2;<sub>d</sub> concentration inflates radius by &radic;d (+14.26 bits at d=9), "
    "<b>identically canceling Stirling's &minus;(d/2)log<sub>2</sub>(d) discount</b> (<font name='Courier'>scaled_ball_exponent_cancels_stirling_d</font>) "
    "&rarr; NET = <b>+6.99 bits</b> (zero free lunch)!", sz=8.2, lead=11.0, gap=5)

par("<b>Bridge 43 (Try #2 — 4th Classical Simulation Barrier: Exponential Sign Problem, <font name='Courier'>SignProblemMCBarrier.lean</font>).</b> "
    "Positive Gaussian sums have sign ratio &Xi;=1.000 (O(1) Monte Carlo), while real secp256k1 EC-WHT sums across r=4..12 hit "
    "<b>&Xi; = 6.03 &rarr; 10.63 &rarr; 18.70 &rarr; 38.76 &rarr; 77.23</b> (<b>&Xi;&sup2;=5,965 = 1.46&times;2<sup>12</sup></b>; live M=256 MC at r=8 still "
    "has <b>279.0%</b> error!). All FOUR classical simulation islands (Pfaffian + MPS + Stabilizer + Sign Problem) are now simultaneously closed!",
    shade=True, sz=8.2, lead=11.0, gap=5)

par("<b>Bridge 44 (Try #5 — REAL 256-Bit Bitcoin secp256k1 6-Twist CRT Audit, <font name='Courier'>Secp256k1SexticTwists.lean</font>).</b> "
    "Factoring ALL SIX actual 256-bit Bitcoin secp256k1 sextic twists (4p=t&sup2;+3s&sup2;, &Sigma;N<sub>i</sub>=6(p+1)): "
    "F<sub>p&sup2;</sub> quadratic twist yields <b>29.86 free CRT bits</b> ([13, 3319, 22639]), and all 6 twists (deg &le; 6) harvest "
    "<b>84.68 / 256 free CRT bits</b> ([7, 13, 199, 3319, 10903, 18979, 22639, 109903] &equiv; 1 mod 3) &mdash; one third free, yet still 171 bits short!",
    sz=8.2, lead=11.0, gap=5)

par("<b>Bridge 45 (Tries #3 &amp; #6 — Coppersmith 1/2<sup>m&minus;2</sup> &lt; 1/(m&minus;1) Wall &amp; C<sub>3</sub> GLV Semaev, <font name='Courier'>CoppersmithSemaevGLV.lean</font>).</b> "
    "Proves unconditionally m&minus;1 &lt; 2<sup>m&minus;2</sup> &rArr; <b>1/2<sup>m&minus;2</sup> &lt; 1/(m&minus;1) for ALL m &ge; 4</b> "
    "(1/4&lt;1/3, 1/8&lt;1/4, 1/16&lt;1/5; 50/50 exact Vieta 4-point parabolas verified on E(F<sub>4159</sub>)), blocking Coppersmith small-roots index calculus! "
    "Also proves exact diagonal C<sub>3</sub> covariance f<sub>3</sub>(&omega;x<sub>1</sub>,&omega;x<sub>2</sub>,&omega;x<sub>3</sub>)=&omega;&middot;f<sub>3</sub> (200/200), "
    "while individual u<sub>i</sub>=x<sub>i</sub>&sup3; breaks (200/200, deg 4&rarr;12)!", shade=True, sz=8.2, lead=11.0, gap=5)

table([
    ["Classical Try / Bridge (41-45)", "Best-Case Attack Tested", "Exact Kernel-Verified Verdict", "Lean 4 Module"],
    ["41. 2*(n/d) &amp; 1D Slice", "1D slice (6.12x) + alpha=1 (110.2<128)", "Q_max=3B^2 irreducibly locks alpha=2 (151.2>128)", "QuadraticNormAndSlice"],
    ["42. l_2-Ball vs Cube", "Fixed-R 9D ball (-7.28 bits -> 125.8)", "chi^2_d sqrt(d) (+14.26) cancels -> NET +6.99!", "L2BallVsCubeBarrier"],
    ["43. MC Sign Problem", "Importance sampling to beat 2^(2d)", "Xi=77.2 -> Xi^2=5965>2^12 (All 4 sim walls shut!)", "SignProblemMCBarrier"],
    ["44. Real BTC 6-Twists", "F_p^2..F_p^6 CRT on real Bitcoin curve", "84.68/256 free bits (8 primes), 171 bits short", "Secp256k1SexticTwists"],
    ["45. Coppersmith &amp; GLV", "m>=4 Semaev LLL + C_3 u_i=x_i^3", "1/2^(m-2)<1/(m-1) all m>=4; diag C_3 ok, indiv fails", "CoppersmithSemaevGLV"],
], [102, 134, 166, 104], font_sz=6.6, pad=2.2)
end()

# ================= PAGE 18: PATH 1 & PATH 2 CLASSICAL ECC WAVE (BRIDGES 46-49) =================
start("18 / Concrete secp256k1 Budget, F_p^14 Bitcoin CRT, Cubic & Serre-Tate",
      "Path 1 & Path 2 Classical ECC Wave: Single-Bit Audits & Exact Walls (Bridges 46-49)")

par("<b>Bridge 46 (Path 1A — Exact Concrete secp256k1 Bit-Budget Stack, <font name='Courier'>ConcreteSecp256k1Budget.lean</font>).</b> "
    "Replaces the rough oracle proxy with an exact single-bit classical budget apples-to-apples against GLV+negation Pollard's rho "
    "(128 &minus; 0.5&middot;log<sub>2</sub>6 = <b>126.71 bits</b>). Stacking EVERY real classical win &mdash; 2D CM unimodular lift (k=2), "
    "Eisenstein A<sub>2</sub> hexagonal packing (area&sup2;=3/4 &lt; 1, live density 1.1570 ~ 2/&radic;3 saving &minus;0.2075d = &minus;1.87 bits at d=9), "
    "global 6-fold CM (&minus;2.58 bits), and Pad&eacute; [5/5] + FP4/FP8 (c<sub>prec</sub>=8) &mdash; cuts 256-bit secp256k1 from "
    "<b>168.35 (4D) / 159.94 (comp-4D) &rarr; 136.79 bits (&minus;23.15 bits!)</b>. Crucially, even at the unachievable zero-cost floor "
    "(c<sub>prec</sub>=0), it bottoms out at <b>128.79 bits</b> (+0.79 above 128, +2.08 above GLV rho). Classical crossover drops to "
    "<b>n* = 265 (c<sub>p</sub>=0) / 299 (c<sub>p</sub>=8) / 338 (c<sub>p</sub>=18)</b>: 256-bit Bitcoin survives by a razor edge, while "
    "<b>NIST P-384 (168.51 vs 190.71, &minus;22.20b)</b> and <b>P-521 (197.15 vs 259.21, &minus;62.06b)</b> are decisively beaten classically!",
    shade=True, sz=8.1, lead=10.8, gap=5)

par("<b>Bridge 47 (Path 1B — Real 256-Bit Bitcoin secp256k1 Degree-16 Cyclotomic CRT Harvest, <font name='Courier'>BitcoinFp12CRTHarvest.lean</font>).</b> "
    "Extends Bridge 44's exact factorization of real Bitcoin secp256k1 via Frobenius trace recurrence t<sub>k</sub> = t&middot;t<sub>k&minus;1</sub> &minus; p&middot;t<sub>k&minus;2</sub> "
    "and cyclotomic norms C<sub>k</sub> = &Phi;<sub>k</sub>(&alpha;)&Phi;<sub>k</sub>(&alpha;&macr;) up to k=16 (&Sigma;&phi;(k)=80; proved universal "
    "#E(F<sub>p^4</sub>) = #E(F<sub>p^2</sub>)&middot;C<sub>4</sub>). Cumulative smooth r &equiv; 1 (mod 3) CRT harvest (&le; 500,000) climbs "
    "<b>84.68 (deg 6) &rarr; 150.54 (deg 8) &rarr; 201.21 (deg 9) &rarr; 223.21 (deg 12) &rarr; 265.27 (deg 14!) &rarr; 293.75 (deg 16, 27 primes)</b>. "
    "Exact coprimality gcd(n, C<sub>k</sub>)=1 (k=2..16) confirms ZERO direct Pohlig-Hellman leak on Bitcoin's prime-order G, YET the entire 256-bit "
    "auxiliary r-torsion CRT basis lives in tiny extensions F<sub>p^k</sub> (k &le; 14, Karatsuba ~65.6x) instead of F<sub>p^(r&minus;1)</sub>!",
    sz=8.1, lead=10.8, gap=5)

par("<b>Bridge 48 (Path 2A — Cubic k=3 &amp; Higher-Degree Metaplectic Kernel Barrier, <font name='Courier'>CubicMetaplecticBarrier.lean</font>).</b> "
    "Proves universally that degree-k theta kernels satisfy (k(n/d)+&beta;d)&sup2; &ge; 4k&beta;n: raising k = 2 &rarr; 3 &rarr; 4 NEVER escapes "
    "&alpha; = 1/2 and STRICTLY WORSENS the constant by &radic;(k/2) (+22.5% cubic, +41.4% quartic; Weyl cancellation halves 1/2 &rarr; 1/4 &rarr; 1/8). "
    "Live: exact cubic Gauss sums on 12 Eisenstein primes obey |g<sub>3</sub>(p)| = &radic;p to 4.34e&minus;16 (NO p<sup>1/3</sup> collapse!), "
    "cubic Airy dual tails stay O(|&xi;|<sup>&minus;1/4</sup>) while Gaussian dies &lt; 1e&minus;16, and secp256k1 worsens "
    "<b>133.24 (k=2) &rarr; 165.18 (k=3, +31.94 bits WORSE!) &rarr; 192.45 (k=4) &rarr; 238.83 (k=6)</b> &mdash; proving k=2 is uniquely optimal!",
    shade=True, warm=True, sz=8.1, lead=10.8, gap=5)

par("<b>Bridge 49 (Path 2B — Canonical Serre-Tate p-Adic Lift Obstruction &amp; AGP Exact Width Discovery, <font name='Courier'>SerreTatePadicAndAGPWidth.lean</font>).</b> "
    "Constructs the exact canonical Deuring/Serre-Tate lift y&sup2;=x&sup3;+7 over Z/67&sup3;Z (l=79 &ne; 67, Hensel-lifted &omega;<sub>p</sub>) vs. "
    "anomalous F<sub>43</sub> (#E=43). Anomalous Smart breaks <b>42/42 (100%)</b>, whereas on non-anomalous secp256k1 ultrametric height blowup is ZERO "
    "yet our universal theorem l&middot;P<sub>can</sub>=0 &rArr; L(l&middot;(k&middot;P<sub>can</sub>+&epsilon;)) = L(l&middot;&epsilon;) seals an exact "
    "<b>0.0000-bit Mazur-Tate obstruction (50/50 keys)</b>! AGP Note 2/3 width audit: Eisenstein A<sub>2</sub> shell matrix collapses to exact rank "
    "<b>1/6 (6.0x compression)</b>, while real ECDLP x(kP) mod 67 hits <b>full Hankel rank 20/20</b>!",
    sz=8.1, lead=10.8, gap=5)

table([
    ["Path / Bridge (46-49)", "Exact Numerical / Empirical Outcome", "Formal Kernel-Verified Law", "Lean 4 Module"],
    ["46. Concrete secp256k1", "159.94->136.79 (-23.2b); c_p=0: 128.79>128; n*=265/299", "A_2 area^2=3/4<1; c_p=0 beats GLV rho +2.08b", "ConcreteSecp256k1Budget"],
    ["47. BTC F_p^16 CRT", "Deg 14 crosses 256b (265.27b; 293.75b deg 16); gcd=1", "#E(F_p^4)=#E(F_p^2)*C_4; 19 BTC r=1(3) primes", "BitcoinFp12CRTHarvest"],
    ["48. Cubic Metaplectic", "|g_3(p)|=sqrt(p); Airy |xi|^(-1/4); k=3 +31.94b worse", "(k(n/d)+beta*d)^2 >= 4k*beta*n; k=2 uniquely opt", "CubicMetaplecticBarrier"],
    ["49. Serre-Tate &amp; AGP", "Anom 42/42 vs non-anom 0.0000b (50/50); A_2 1/6 vs 20/20", "l*P_can=0 => L(l*(k*P_can+eps))=L(l*eps) 0-leak", "SerreTatePadicAndAGPWidth"],
], [98, 166, 146, 96], font_sz=6.4, pad=2.1)
end()

# ================= PAGE 19: NEEDLES #1 & #2 + REAL C99 HARDWARE VERDICT (BRIDGES 50-54) =================
start("19 / Needles #1 & #2 + Real C99 Hardware Benchmark",
      "The Two Classical Needles & Compiled C99 secp256k1 Verdict (Bridges 50-54)")

par("<b>Bridge 50 (Needle #1A — Eisenstein A<sub>2</sub> Landau-Ramanujan Sparsity, <font name='Courier'>EisensteinShellSparsity.lean</font>).</b> "
    "Proves norm multiplicativity, (a&sup2;&minus;ab+b&sup2;) mod 3 &ne; 2, and 2|Q &rArr; 4|Q. Live Bernays C<sub>&minus;3</sub> = 0.638909 predicts "
    "<b>89.96% empty 1D shells</b> (<b>&minus;3.32b saved ONCE</b>, pushing c<sub>p</sub>=0 to <b>125.47 &lt; 126.71</b>), while 2-plane sums cover <b>5,000/5,000 (100%)</b>!",
    shade=True, sz=7.8, lead=10.2, gap=4)

par("<b>Bridge 51 (Needle #1B — Exact Self-Dual A<sub>2</sub> Disk &amp; Break-Even, <font name='Courier'>PadeTightContinuation.lean</font>).</b> "
    "Replaces loose 8+P (=65) with the exact verified self-dual A<sub>2</sub> disk (&tau;<sub>*</sub>=2/&radic;3, 3&tau;<sub>*</sub>&sup2;=4, duality rel_err=1.91e&minus;16): "
    "<b>37 points vs 65</b> already hits &lt;2<sup>&minus;57</sup> error (Q=10,11 empty!). Zero-double-count secp256k1 drops to <b>120.04 (c<sub>p</sub>=0)</b>, "
    "<b>126.04 &lt; 126.71 (c<sub>p</sub>=6)</b>, <b>128.04 (c<sub>p</sub>=8)</b> &mdash; exact break-even <b>c<sub>prec</sub>*=6.67b</b>, crossover <b>n*=229/247/261/300</b>!",
    sz=7.8, lead=10.2, gap=4)

par("<b>Bridge 52 (Needle #2A — CM Isogeny-Volcano deg=2 Lock, <font name='Courier'>IsogenyGraphSmoothness.lean</font>).</b> "
    "For secp256k1 (h(&minus;3)=1), every Z[&omega;] endomorphism obeys &alpha;&sup2;&minus;(2a&minus;b)&alpha;+N=0 (5/5 deg 7..37 verified across 3 curves), "
    "volcano descent shrinks O<sub>q</sub> (|disc|=3q&sup2;&ge;12&gt;3) without raising degree, and 3&middot;max N(&alpha;)&lt;n locks norms at 254.4b vs NFS 54.6b!",
    shade=True, warm=True, sz=7.8, lead=10.2, gap=4)

par("<b>Bridge 53 (Needle #2B — Genus-2 Cover &amp; Prime-Field Weil-Descent Wall, <font name='Courier'>HigherGenusWeilDescent.lean</font>).</b> "
    "Explicit cover (x,y)&rarr;(x&sup2;,y) from y&sup2;=x<sup>6</sup>+7 onto secp256k1 (100% across p=67,331,967). Extension-field GHS (m=4,g=4) hits <b>0.375&lt;0.5</b>, "
    "yet over ANY prime field (m=1) EVERY g&ge;2 obeys Gaudry <b>2&minus;2/g&ge;1&gt;1/2</b> and smoothness <b>g/(g+1)&ge;2/3&gt;1/2 (&ge;171b)</b>; Enge-Gaudry hits 1,167b!",
    sz=7.8, lead=10.2, gap=4)

par("<b>Bridge 54 (Real Compiled C99 Hardware Benchmark &amp; Full CRT Verdict, <font name='Courier'>ConcreteSecp256k1Benchmark.lean</font>).</b> "
    "Compiled C99 (<font name='Courier'>cc -O3</font>) compares Montgomery batch-64 256-bit secp256k1 Pollard's rho (<b>184.8-224.1 ns/step</b>) vs. real 2<sup>18</sup> (2 MB L2) FP64 FWHT "
    "(2.51 ns/entry) + 37-pt A<sub>2</sub> disk + Pad&eacute; [5/5] (8.24 ns): even full 9-coord eval (76.7 ns) is faster than 1 EC step (<b>&minus;1.27b / &minus;1.52b</b>)! "
    "End-to-end: Direct single-run = <b>118.5-118.8 &lt; 126.71</b> (&minus;8b win!); 37-prime / BTC F<sub>p^14</sub> O(log r) CRT = <b>126.66-126.90 ~ 126.71 (dead heat!)</b>; "
    "brute 1D-slice CRT = <b>131.3-131.5</b> (rho holds Bitcoin by +4.8b); while <b>P-384 (164.1 &lt; 190.7, &minus;26.6b)</b> &amp; <b>P-521 (193.2 &lt; 259.2, &minus;66.0b)</b> are crushed EVEN with brute 1D-slice CRT!",
    shade=True, sz=7.8, lead=10.2, gap=4)

table([
    ["Bridge (50-54)", "Exact Numerical / Hardware Outcome", "Formal Kernel-Verified Law", "Lean 4 Module"],
    ["50. A_2 LR Sparsity", "89.96% empty 1D shells (-3.32b); 2-plane sum 100%", "N mod 3 != 2; 2|N => 4|N; 125.47 < 126.71 (c_p=0)", "EisensteinShellSparsity"],
    ["51. Self-Dual A_2 Disk", "37 pts vs 65; c_p*=6.67b; n*=229/247/261/300", "3*tau_*^2=4; 1+6+6+6+12+6=37<65; 126.04<126.71", "PadeTightContinuation"],
    ["52. CM Isogeny Volcano", "h(-3)=1; 5/5 deg-2 charpoly; max N/n <= 0.323<1/3", "a^2-(2a-b)a+N=0; descent 3q^2>=12; 254.4b vs 54.6b", "IsogenyGraphSmoothness"],
    ["53. Prime Weil Descent", "y^2=x^6+7 100% cover; m=1 >=171b; Enge-Gaudry 1167b", "2-2/g>=1>1/2; g/(g+1)>=2/3>1/2; m=4 GHS 3/8<1/2", "HigherGenusWeilDescent"],
    ["54. C99 Hardware Bench", "76.7ns vs 184.8ns (-1.27b); O(log r) 126.9~126.7; P-384 -26.6b", "Solinas 2^256; Mont-64 37x; 2MB L2; 37=1+2*18", "ConcreteSecp256k1Benchmark"],
], [94, 174, 142, 96], font_sz=6.2, pad=1.9)
end()

# ================= PAGE 20: MINING anthropics/crypto-notes (BRIDGES 55-58) =================
start("20 / Cross-Pollination with anthropics/crypto-notes (Dec 2026)",
      "4-Worker Swarm Synthesis: Shamir CF-TVLA, Weak Froberg, FAEST' & Bitcoin P-521 (Bridges 55-58)")

par("<b>Bridge 55 (000096 Prime-Field Shamir Quadratic Leakage, 5D CF-TVLA &amp; tools/ct Audit, <font name='Courier'>ShamirPrimeLeakageCFTVLA.lean</font>).</b> "
    "Translates <font name='Courier'>000096</font> (galactic n &gt; 2<sup>2^450</sup>) to small hardware t &isin; {2,3}, n &isin; {5,7} over F<sub>101</sub>/F<sub>257</sub>. "
    "Proves exact 5-point square relation 5f(1)&sup2;&minus;10f(2)&sup2;+10f(3)&sup2;&minus;5f(4)&sup2;+f(5)&sup2;=s&sup2; (R&sup2;=0.9959 cosine vs 0.0096 linear noise) "
    "and (2/&pi;)<sup>t</sup> &lt; 0.64<sup>t</sup> decay. On noisy 5-share traces, 1st/2nd-order TVLA are blind (&le;2.55) while Bridge 28 5D CF-TVLA catches it at <b>|z|=11.88</b> "
    "(safe control 0.09). A <font name='Courier'>tools/ct</font>-style timing audit confirms <font name='Courier'>sqisign_sp4_bench.c</font> <font name='Courier'>theta_dbl_core</font> passes cleanly (<b>t=&minus;0.06</b> vs &minus;30.99 planted control)!",
    shade=True, sz=7.9, lead=10.5, gap=4)

par("<b>Bridge 56 (000212 Weak Froberg, 000093 n&sup2;/(8M) Degree-Fall &amp; 000067 UOV-to-PKE, <font name='Courier'>FrobergDegreeFallUOV.lean</font>).</b> "
    "Applies <font name='Courier'>000212</font>'s Weak Froberg lower bound and <font name='Courier'>000093</font>'s no-early-degree-fall theorem to UOV/MAYO/MinRank. "
    "Live over F<sub>127</sub> &amp; F<sub>2</sub>: generic systems hit Froberg exact, while planted UOV oil subspaces create <b>+2..+15 strict Froberg excess</b> "
    "(and <font name='Courier'>000212</font> Boolean Froberg matches <font name='Courier'>DividedPowerWedge</font> Theorem 1!). All 6 active NIST UOV/MAYO parameter sets sit outside "
    "<font name='Courier'>000093</font>/<font name='Courier'>000058</font> (x+2y=2.59..2.95 &gt;&gt; 2), confirming char-2 UOV/MAYO pressure comes purely from oil-subspace Alt2+DP2 syzygies; "
    "<font name='Courier'>000067</font> bilinear map AXB zeroes 12,960/12,960 minors &amp; decrypts 20/20 tile-mosaic PKE trials!",
    sz=7.9, lead=10.5, gap=4)

par("<b>Bridge 57 (000006/000008 FAEST' Potluck SRAM DP, Husky Fault Audit &amp; 000135 GGM Depth, <font name='Courier'>FaestPotluckSRAMFault.lean</font>).</b> "
    "Combines <font name='Courier'>000006</font>'s message-last Potluck reordering (<b>52x WAN speedup</b>, 5200ms&rarr;100ms, 7,065x online bandwidth cut) with Bridge 31's O(m&sup2;) DP: "
    "cuts 10-stage FAEST' presignature SRAM by <b>58.33%</b> (60&rarr;25 elems, turning a 150 KB Cortex-M4 overflow into <b>62.5 KB &lt; 128 KB</b>, 50/50 lossless!). "
    "Quantifies <font name='Courier'>000006</font>'s fault warning: presignature reuse breaks 100/100 128-bit AES keys in 1 inversion, and a Husky RNG-repeat glitch breaks "
    "<b>50/50 (100%) on FAEST' vs 0/50 on FAEST v3</b>! Also verifies <font name='Courier'>000135</font> GGM depth-capacity barrier 2<sup>d</sup> &lt; 2<sup>k</sup>.",
    shade=True, warm=True, sz=7.9, lead=10.5, gap=4)

par("<b>Bridge 58 (000011 Bitcoin P-521 Non-CM 4D D<sub>4</sub> L[1/2,2] &amp; 000211/000159 Tensor Rank, <font name='Courier'>BitcoinP521AndTensorRank.lean</font>).</b> "
    "Audits <font name='Courier'>000011</font>'s Bitcoin P-521 + SHRINCS upgrade under generic <b>non-CM 4D Hurwitz D<sub>4</sub> (k=3)</b> (no 2D CM collapse; Poisson duality rel_err=1.73e&minus;16). "
    "Even WITH full 76-prime brute 1D-slice CRT, non-CM P-521 decisively beats Pollard's rho (260.0b): <b>238.01b (PFB c<sub>p</sub>=18, &minus;22.0b)</b>, "
    "<b>228.01b (c<sub>p</sub>=8, &minus;32.0b)</b>, <b>214.55b (1D-factored D<sub>4</sub>, &minus;45.5b)</b>, and 185-236b with 41-62q QAE &mdash; proving Luke Childs's permanent "
    "SHRINCS+P-521 Tripwire opt-out falls back to an already-degraded curve! Over F<sub>3</sub><sup>4</sup>, <font name='Courier'>000211</font> analytic rank (2.14 vs 3.04, 2.69x bias) "
    "separates flattening-full tensors where <font name='Courier'>000159</font>'s rank method is blind.",
    sz=7.9, lead=10.5, gap=4)

table([
    ["Bridge (55-58)", "crypto-notes Source &amp; Live Finding", "Formal Kernel-Verified Law", "Lean 4 Module"],
    ["55. Shamir &amp; CT", "000096 + tools/ct: R^2=0.996 s^2; 5D CF |z|=11.9; CT t=-0.06", "5-pt s^2 rel; (64/100)^t; 2t-1&lt;=n iff t&lt;=(n+1)/2", "ShamirPrimeLeakageCFTVLA"],
    ["56. Weak Froberg", "000212/000093/000067: +2..+15 UOV excess; NIST x+2y&gt;2.59", "Deg 2-4 Froberg; oil excess; AXB rank-1; n^2/(8M)", "FrobergDegreeFallUOV"],
    ["57. FAEST' Potluck", "000006/000135: 58.3% SRAM (62.5KB); Husky glitch 50/50 vs 0/50", "(z1-z2)u=k reuse; 1-fault diff; GGM 2^d&lt;2^k", "FaestPotluckSRAMFault"],
    ["58. BTC P-521 4D", "000011/000211: non-CM P-521 214.6-238.0&lt;260b; arank 2.69x", "D_4 det=4; 4D P-521&lt;rho+CRT; Tripwire collapse", "BitcoinP521AndTensorRank"],
], [88, 180, 144, 94], font_sz=6.2, pad=1.9)
end()

# ================= PAGE 21: COMPLETE VERIFICATION MANIFEST (PART I) =================
start("21 / Verification Manifest (Part I)",
      "Complete Lean 4 Kernel Audit — Modules 1-34 (335 Theorems, 71 Experiments)")

par("Every theorem in this paper is machine-verified under <font name='Courier'>papers/pqc-atg/lean/</font> via "
    "<font name='Courier'>scripts/verify.sh</font> (full transcript in <font name='Courier'>verification.log</font>): "
    "<b>0 errors, 0 warnings</b> under <font name='Courier'>-DautoImplicit=false -DwarningAsError=true</font>, "
    "<b>0 cheat tokens</b>, <font name='Courier'>#print axioms</font> strictly within "
    "<font name='Courier'>[propext, Classical.choice, Quot.sound]</font>, and <font name='Courier'>lake env leanchecker --verbose --fresh PQCATG</font> exit 0.",
    sz=7.7, lead=9.8, gap=4)

table([
    ["Lean 4 Submodule (PQCATG.* — Modules 1-34)", "Lines", "Thms", "Core Verified Content"],
    ["BlindKummerIsogeny.lean", "193", "4", "V4/sign/scale invariance, Hadamard duality, dual null recovery"],
    ["QuaternionCoveringBarriers.lean", "169", "5", "Hurwitz D4 vs. Lipschitz Z4 exact 50% / 29.3% covering advantage"],
    ["UOVCrossCutAttack.lean", "298", "3", "Cross-cut GL-equivariance, singular UOV kernel &ge; o^2 - v^2"],
    ["SemaevSymmetrization.lean", "67", "3", "Char-2 Semaev f3 symmetric &amp; Frobenius factorization"],
    ["ExteriorOperators.lean", "299", "3", "Interior anticommutation, nilpotency, Cartan magic identity"],
    ["ExteriorCartanSyzygies.lean", "300", "6", "Cartan bifurcation, char-2 Polar-Incidence collapse on W0"],
    ["OilPluckerSoundness.lean", "298", "5", "Koszul wedge^2=0, four-family Oil Plucker vanishing"],
    ["DividedPowerWedge.lean", "280", "4", "Char-2 Alt2^2=0, O(rho) Darboux e2 recursion, Pfaffian vanishing"],
    ["KummerSymplecticDefense.lean", "178", "4", "H4 frame covariance, C0*C0'=256 involution, deg-4 defense"],
    ["QRUOVCompanionSplit.lean", "116", "4", "QR-UOV 4-tensor companion intertwiner, SNOVA odd-prime closure"],
    ["MEDSAlteqFiltration.lean", "144", "6", "MEDS slope equivariance, ker M &lt;= U, ALTEQ centroid conjugacy"],
    ["EndBitLeakageDuality.lean", "234", "6", "Disjoint &amp; overlapping-kappa^2 Lemma 1, adaptive d-parity probing"],
    ["DualCutWidthDuality.lean", "143", "6", "Cut-width symmetry, Grassmann, submodularity, Prop 6 certificates"],
    ["LinearScheduleCompression.lean", "133", "5", "Disjoint-interval LB, O(m^2) DP optimality, subgroup-index tower"],
    ["MomentLeakageAmbiguity.lean", "157", "5", "Prop 1-2 storage laws, 3rd-order top-2 &amp; PTE-3 H_inf blindness"],
    ["EllipticCurveStorageBarrier.lean", "276", "6", "Exact |E cap (E+Delta)| &lt;= 4 overlap, threshold custody rigidity"],
    ["UnionKummerAttack.lean", "195", "5", "Deg-8/16 union break of 2-frame {I4,H4} masking, K &gt;= 6 threshold"],
    ["EllipticCurvePhaseDiagram.lean", "141", "5", "Exact 3-job bidirectional phase diagram, alpha*=3/2, U-L &lt;= 2/3"],
    ["OptimalRepMetatheory.lean", "170", "6", "Universal K*(N,m) thresholds, 3-gen ECC pools, general alpha* schema"],
    ["SQIsignSp4Masking.lean", "274", "6", "Universal P^3 syzygy S4=0, 495-&gt;85-&gt;69 collapse, mult-free K=6"],
    ["Secp256k1GLVMask.lean", "125", "5", "Jacobian/GLV C3 covariance, m=2 pool, 1-pt C_d collapse"],
    ["ECCKummerAndGroupLaw.lean", "172", "4", "Vieta collinearity, y-free biquadratics, 2-to-1 x-only fiber"],
    ["SemaevCompatibilityBarrier.lean", "152", "4", "Semaev f3 S3-form, quadratic fiber &lt;= 2, W7 = 1,329,890,705"],
    ["HigherDimThetaMasking.lean", "133", "5", "Arbitrary dim-g 2^C(g,2) diagonal erasure, universal H_k^2=2I"],
    ["NoisyDLSCACollapse.lean", "129", "5", "3-share TVLA-0, single-rail d! leak, (1+v)^d-1 SNR decay"],
    ["MomentAttackBypass.lean", "121", "5", "5th-order TVLA bypass (TV=1), 8-ReLU comb, noise invariance"],
    ["ECDSALatticeNeuralSCA.lean", "132", "5", "ECDSA-HNP lattice containment, norm bound, Bernoulli filter"],
    ["NoSyntheticSideChannel.lean", "225", "6", "1/l-bit &amp; K[E] deg walls (&gt;= 2^251), MOV ord_n(p), Parseval LB"],
    ["GeometricSQBarrier.lean", "111", "4", "Negation-involution 0-corr, SQ wall B &gt;= (sigma/eps)^2, p-adic spike"],
    ["RelationalBranchLearning.lean", "107", "5", "Pigeonhole M=257 fails, S-poly cancel, cos(theta)&gt;1/2 sieve iff"],
    ["LocalIslandObstruction.lean", "120", "5", "Real Kazhdan |Phi|&lt;=eps, NFS core, L(L+1)/2 island, deg-4 wrap"],
    ["CollinearityWagnerBarrier.lean", "120", "5", "Rank-3 Veronese f3, 3-way recovery, Wagner closure, M^2 &gt; sqrt(n)"],
    ["SoftIslandBSGBarrier.lean", "164", "5", "1/4&lt;1/3 proj wall, div-free add, 0%-closure BSG, E(F) &gt;= |F|^4/n"],
    ["RelationalIslandAndLift.lean", "96", "5", "100% wrap-free 2-pt slope island, dual hash T &gt;= sqrt(p), GLV C3"],
], [156, 36, 32, 282], font_sz=5.75, pad=1.15)
end()

# ================= PAGE 22: COMPLETE VERIFICATION MANIFEST (PART II) =================
start("22 / Verification Manifest (Part II)",
      "Complete Lean 4 Kernel Audit — Modules 35-68 & Reproducibility")

table([
    ["Lean 4 Submodule (PQCATG.* — Modules 35-68 + Root)", "Lines", "Thms", "Core Verified Content"],
    ["ZKHashRelationalAudit.lean", "84", "5", "Poseidon partial linear island, 2-rd deg collapse, cubic diff, 3^r"],
    ["PostTVLAAndHNPSieve.lean", "105", "5", "Whitened scale invariance, 2D XOR TVLA-0, isotropic HNP norm &lt;= d"],
    ["SymbolicSearchAndProofPairing.lean", "82", "5", "Resolution soundness, overlap width drop, elitist FunSearch mono"],
    ["CFTVLACertification.lean", "179", "5", "Bayes/all-NN TV cap, 1D comb &amp; 2D XOR CF sep, Gaussian damp, L1-L2"],
    ["SQIsignHD4DMasking.lean", "156", "5", "4D 64x diag collapse, H_k^2=2I, commute/H_16^2=16I, 20,349 bound"],
    ["LyapunovBranchMetatheory.lean", "111", "5", "Universal &lt;= Phi_0 termination, decoy immunity, Anemoi/Poseidon2/Griffin"],
    ["MPCitHTranscriptSchedules.lean", "100", "5", "Store-All UB, VOLE sum, GGM 2^d-1 tree, 52.5% witness, phase gap"],
    ["P25WindowAndTwists.lean", "148", "5", "y-window wrap-free, p^(2/3)&gt;sqrt(p) wall, E/mu_6, twist D=2, parabola"],
    ["LHalf2PrecisionFloor.lean", "90", "5", "Bias-variance floor, 1/M zero collapse, oracle gap, FWHT &gt; 140"],
    ["PfaffianDiffusionBarrier.lean", "110", "5", "Poisson (pi*s^2)(pi/s^2)=pi^2, no-grokking, vol, 2^(d-1), s=1"],
    ["WHTEntanglementBarrier.lean", "99", "5", "Rank-1 separable, WHT Parseval, MPS &gt; 2^(2k), flat rank, Page 96.9%"],
    ["LHalf2BatchedMultitarget.lean", "105", "5", "Bilinear 1+K&lt;2K, online floor, multi-rho dominance, K*, bit audit"],
    ["CMRankMultiplierBarrier.lean", "80", "5", "Eisenstein A_2 det=3, k=2&gt;132&gt;128, k=1&lt;124, -d gain, mono"],
    ["StabilizerMagicBarrier.lean", "97", "5", "Clifford M_2=0, 1-T 3/4, Haar decay, inv purity, 3-island 99.3%"],
    ["HybridQuantumLHalf2.lean", "111", "5", "QAE halves 2d-&gt;d, beats classical, &lt;=42&lt;&lt;2330 qubits, C-S eta&lt;=1"],
    ["PadeContinuationAndCMC2.lean", "103", "5", "CM (n/2d)(2dL)=nL, AM-GM 4ab, exact pole Pade, decay, AGP width"],
    ["QuadraticNormAndSlice.lean", "85", "5", "1D slice r+1&lt;r^2, A_2 norm &lt;=3B^2, alpha=1&lt;115 vs alpha=2&gt;150"],
    ["L2BallVsCubeBarrier.lean", "84", "5", "B_d subset cube, Stirling/chi^2_d cancel, pi*e/2&gt;1, 4D ball, counts"],
    ["SignProblemMCBarrier.lean", "95", "5", "Pos Xi=1, triangle Xi&gt;=1, MC var, Omega(2^r), 4-island witness"],
    ["Secp256k1SexticTwists.lean", "90", "5", "6-twist sum 6(p+1), F_p^2 prod, parity, 8 BTC primes, 84.7/256"],
    ["CoppersmithSemaevGLV.lean", "119", "5", "m-1&lt;2^(m-2), 1/2^(m-2)&lt;1/(m-1), diag C_3, indiv break, Vieta 4pt"],
    ["ConcreteSecp256k1Budget.lean", "90", "5", "A_2 area^2=3/4, GLV rho 126.71, stack -23.15b, c_p=0&gt;128, n*=265"],
    ["BitcoinFp12CRTHarvest.lean", "77", "5", "Frob t_3, deg-4 C_4 factor, sum phi=80, 19 BTC primes, D*=14&gt;256"],
    ["CubicMetaplecticBarrier.lean", "83", "5", "Deg-k AM-GM 4k*beta*n, sqrt(k/2) worse, k=2 opt, Weyl, +31.9b cubic"],
    ["SerreTatePadicAndAGPWidth.lean", "83", "5", "Smart recovery, l*P_can=0 0-leak, gcd, A_2 rank 1, 20/20 Hankel"],
    ["EisensteinShellSparsity.lean", "113", "5", "N(zw), N mod 3!=2, 2|N=&gt;4|N, 2-plane full, -3.32b (&lt;126.71)"],
    ["PadeTightContinuation.lean", "89", "5", "3*tau_*^2=4, A_2 disk 37&lt;65, c_p*=6.67b, n*=229/247/261/300"],
    ["IsogenyGraphSmoothness.lean", "84", "5", "Deg-2 charpoly, 5 norms, 3q^2&gt;3 descent, 3N&lt;n, vs NFS 54.6b"],
    ["HigherGenusWeilDescent.lean", "86", "5", "y^2=x^6+7 cover, 2-2/g&gt;=1, g/(g+1)&gt;=2/3, m=4 GHS, 1167b EG"],
    ["ConcreteSecp256k1Benchmark.lean", "84", "5", "Solinas 2^256, Mont-64 37x, 2MB L2, 37=1+2*18, C99 verdict"],
    ["ShamirPrimeLeakageCFTVLA.lean", "108", "5", "3-pt Lagrange, 5-pt s^2 rel, 0.64^t decay, 2t-1&lt;=n, 5D CF-TVLA"],
    ["FrobergDegreeFallUOV.lean", "143", "5", "Froberg deg 2-4, oil excess, AXB rank-1, n^2/(8M), MAYO/UOV"],
    ["FaestPotluckSRAMFault.lean", "122", "5", "Reuse key break, 1-fault diff, Potluck 52x, GGM 2^d&lt;2^k, 62.5KB"],
    ["BitcoinP521AndTensorRank.lean", "123", "5", "D_4 det=4, 4D P-521&lt;260b, Tripwire collapse, rank-1 bias, vs 2D"],
    ["PQCATG.lean (root, 80 lines) — TOTAL", "9,570", "335", "69 files (all &lt;= 300 lines), leanchecker --verbose --fresh exit 0"],
], [156, 36, 32, 282], font_sz=5.55, pad=1.05)

par("<b>Reproducibility.</b> Run <font name='Courier'>python3 papers/pqc-atg/experiments/run_all.py</font> (~100s, Python 3.9+ stdlib + cc -O3, "
    "<b>71 scripts</b> with assertions) and <font name='Courier'>bash papers/pqc-atg/lean/scripts/verify.sh</font> (Lean v4.37.1 + Mathlib, "
    "<b>69 Lean files, 9,570 lines, 335 audited theorems</b>). Maintained strictly inside <font name='Courier'>papers/pqc-atg/</font>.",
    shade=True, sz=7.5, lead=9.6)
end()

c.save()
print(f"Built {OUT} ({page} pages)")
