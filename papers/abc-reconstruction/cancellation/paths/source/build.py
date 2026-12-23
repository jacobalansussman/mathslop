"""Rebuild the note with ReportLab, Tectonic, PyMuPDF and DejaVu fonts."""
import html,os,re,subprocess,tempfile
from pathlib import Path
import fitz
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph,Table,TableStyle
from reportlab.lib.styles import ParagraphStyle

here=Path(__file__).resolve().parent
fonts=Path(os.environ.get('DEJAVU','/usr/share/fonts/truetype/dejavu'))
for name,f in [('R','Serif'),('RB','Serif-Bold'),('S','Sans'),('SB','Sans-Bold')]:
    fm.registerFont(TTFont(name,str(fonts/('DejaVu'+f+'.ttf'))))
fm.registerFontFamily('R',normal='R',bold='RB')
fm.registerFontFamily('S',normal='S',bold='SB')
navy,teal,sand,slate,ink,opale,border=[HexColor('#'+x) for x in
 ['122F43','006F6C','AE5926','486474','162E3A','E9F5F2','C9D9DF']]
width,height=612,824
pad=53
w=width-2*pad
raw=(here/'Paper.md').read_text().strip()
pages=raw.split('\n---\n')
def mark(s):
    s=html.escape(s,quote=False)
    s=re.sub(r'\*\*(.+?)\*\*',r'<b>\1</b>',s)
    s=re.sub(r"\b([A-Za-z])_([a-z])\b",r"\1<sub>\2</sub>",s)
    s=re.sub(r'G_\{([ab]\+1)\}',r'G<sub>\1</sub>',s)
    return re.sub(r'\[([^]]+)\]\((https://[^)]+)\)',r'<link color="#006F6C" href="\2"><u>\1</u></link>',s)

def makeeq(tmp):
    tex=r"""\documentclass[10pt]{article}
\usepackage{amsmath,amssymb,color}
\definecolor{deep}{rgb}{0.04,0.22,0.29}
\setlength{\textwidth}{480pt}
\setlength{\oddsidemargin}{-8pt}
\pagestyle{empty}
\begin{document}
\color{deep}
"""
    for line in raw.splitlines():
        if line.startswith('$$'): tex+='\\['+line[2:-2].strip()+'\\]\\newpage\n'
    (tmp/'math.tex').write_text(tex+'\\end{document}\n')
    local=Path("/usr/share/texlive/texmf-dist/fonts/type1/public/amsfonts/cm")
    for f in local.glob("*.pfb"):
        (tmp/f.name).symlink_to(f)
    r=subprocess.run(['tectonic','--only-cached','math.tex'],cwd=tmp,stdout=subprocess.PIPE)
    if r.returncode: raise RuntimeError(r.stdout.decode()[-1200:])
    doc=fitz.open(tmp/'math.pdf')
    for page in doc:
        b=fitz.Rect()
        for t,rect in page.get_bboxlog():
            if t in ('fill-text','stroke-text','fill-path'):
                b|=fitz.Rect(rect)
        page.set_cropbox(b+(-4,-4,4,4))
    return doc

def blocklist(section):
    lines=section.strip().splitlines()
    blocks=[]
    for l in lines[2:]:
        if not l: continue
        if l.startswith('|'):
            if l.startswith('| ---'): continue
            if not blocks or blocks[-1][0]!='table': blocks.append(('table',[]))
            blocks[-1][1].append([v.strip() for v in l[1:-1].split('|')])
        elif l.startswith('$$'): blocks.append(('math',l))
        elif l.startswith('### '): blocks.append(('head',l[4:]))
        elif l.startswith('> '): blocks.append(('box',l[2:]))
        else: blocks.append(('body',l))
    return lines[0][2:],lines[1][3:],blocks

def formatblocks(blocks,fs,lead,gap,idx,refs):
    allb=[]
    for typ,txt in blocks:
        if typ=='math':
            r=eq[idx].rect
            z=min(1.19,w/r.width)
            data=(idx,r.width*z); h=r.height*z; idx+=1
        elif typ=='table':
            cols={2:[208,w-208],3:[209,102,w-311],5:[75,115,130,108,w-428]}[len(txt[0])]
            data=Table(txt,colWidths=cols)
            data.setStyle(TableStyle([('FONTNAME',(0,0),(-1,0),'SB'),('FONTNAME',(0,1),(-1,-1),'S'),
              ('BACKGROUND',(0,0),(-1,0),navy),('TEXTCOLOR',(0,0),(-1,0),HexColor('#ffffff')),
              ('TEXTCOLOR',(0,1),(-1,-1),ink),('ROWBACKGROUNDS',(0,1),(-1,-1),[opale,HexColor('#F5F8FA')]),
              ('FONTSIZE',(0,0),(-1,-1),8.75),('LEADING',(0,0),(-1,-1),11),
              ('TOPPADDING',(0,0),(-1,-1),5),('BOTTOMPADDING',(0,0),(-1,-1),5),
              ('LEFTPADDING',(0,0),(-1,-1),8)]))
            _,h=data.wrap(w,1000)
        else:
            heading=typ=='head';box=typ=='box'
            extra=16 if box else 4 if heading else 0
            data=Paragraph(mark(txt),ParagraphStyle('p',fontName='SB' if heading else 'S' if box or refs else 'R',
              fontSize=12.2 if heading else fs,leading=16 if heading else fs*lead,
              textColor=teal if heading else navy if box else ink,spaceBefore=0,spaceAfter=0))
            _,h=data.wrap(w-(28 if box else 0),1000);h+=extra
        allb.append((typ,h,data))
    return allb, sum(z[1] for z in allb)+gap*(len(allb)-1),idx

def line(x,y,txt,size=10,font='S',color=ink,right=False):
    c.setFillColor(color);c.setFont(font,size)
    (c.drawRightString if right else c.drawString)(x,height-y,txt)
def rule(y):
    c.setStrokeColor(border);c.setLineWidth(.7);c.line(pad,height-y,width-pad,height-y)
with tempfile.TemporaryDirectory() as td:
    tmp=Path(td)
    eq=makeeq(tmp)
    c=Canvas(str(tmp/'text.pdf'),pagesize=(width,height),invariant=True)
    c.setTitle('How much must split?');c.setAuthor('MathSlop')
    c.setSubject('Prime-power paths and a lower bound for regular split components')
    spots=[];idx=0;toc=[]
    for i,s in enumerate(pages,1):
        title,kicker,blocks=blocklist(s)
        toc.append([1,title,i])
        line(pad,34,'MATHSLOP',10,'SB',navy)
        line(pad+79,34,'/    ODD PERFECT NUMBERS',8.4,'S',slate)
        line(width-pad,34,'RESEARCH NOTE     •     23 DEC 2026',8.15,'SB',teal,True)
        rule(45)
        if i==1:
            line(pad,94,title,28.4,'RB',navy)
            line(pad,122,kicker,14.0,'S',teal)
            top=148
        else:
            line(pad,69,kicker.upper(),9.1,'SB',sand)
            sz=min(23.5,w*23.5/fm.stringWidth(title,'RB',23.5))
            line(pad,103,title,sz,'RB',navy)
            top=122
        refs=i==len(pages)
        for j in range(38):
            fs=(10.35 if refs else 11.35)-.05*j
            gap=max(5.3,(9.4 if refs else 11)-.22*j)
            bl,used,end=formatblocks(blocks,fs,max(1.31,1.435-j*.005),gap,idx,refs)
            if used<=765-top: break
        print(i,'body',round(fs,2),'end',round(top+used,1))
        if top+used>770: raise ValueError('overflow')
        idx=end
        gap+=min(2.8,(765-top-used)/max(1,len(bl)-1))
        y=top
        for typ,h,data in bl:
            if typ=='math':
                k,ww=data
                spots.append((i-1,k,fitz.Rect((width-ww)/2,y,(width+ww)/2,y+h)))
            elif typ=='box':
                c.setFillColor(opale);c.rect(pad,height-y-h,w,h,fill=1,stroke=0)
                c.setFillColor(teal);c.rect(pad,height-y-h,3,h,fill=1,stroke=0)
                data.drawOn(c,pad+14,height-y-h+8)
            else:data.drawOn(c,pad,height-y-h)
            y+=h+gap
        rule(779)
        line(pad,799,'How much must split?',8.7,'S',slate)
        line(width-pad,799,f'{i:02d}    /    {len(pages)}',8.4,'SB',teal,True)
        c.showPage()
    c.save()
    doc=fitz.open(tmp/'text.pdf')
    assert idx==len(eq)
    for p,k,rect in spots: doc[p].show_pdf_page(rect,eq,k)
    doc.set_toc(toc)
    doc.save(here.parent/'Split-mass.pdf',garbage=4,deflate=True)
