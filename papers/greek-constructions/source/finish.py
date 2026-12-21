"""Add page furniture and navigation to the twice-compiled PDF.
Usage: python finish.py notes.pdf Greek-constructions.pdf
"""
import io,sys
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter
inp=PdfReader(sys.argv[1])
assert len(inp.pages)==16
out=PdfWriter(clone_from=inp)
buf=io.BytesIO()
c=canvas.Canvas(buf,pagesize=(612,792))
navy,teal,gray,line=map(HexColor,('#172D41','#006E6A','#496176','#C3D7D7'))
sections=['Overview','Model','Euclidean geometry','Disk quadrature','Regular cubes','Monotonicity','Intersection theorem','Grothendieck topoi','Realizability','Infinitesimals','Obstructions','Normed geometry','Certificates','Degree bounds','Operation counts','References']
for i,label in enumerate(sections,1):
    c.setStrokeColor(line)
    c.setLineWidth(.55)
    c.line(62,53,550,53)
    c.setFillColor(teal)
    c.rect(62,748,27,2.5,fill=1,stroke=0)
    c.setFont("Helvetica-Bold",8)
    c.setFillColor(gray)
    c.drawRightString(550,747,"GEOMETRY     /     LOGIC" if i==1 else "THREE GREEK CONSTRUCTIONS")
    c.drawString(62,36,label.upper())
    c.setFillColor(teal)
    c.setFont("Helvetica-Bold",9)
    c.drawRightString(550,36,f'{i:02d}    /    16')
    c.showPage()
c.save()
buf.seek(0)
decor=PdfReader(buf)
for k,p in enumerate(out.pages):
    p.merge_page(decor.pages[k])
with open(sys.argv[2],'wb') as f:out.write(f)
