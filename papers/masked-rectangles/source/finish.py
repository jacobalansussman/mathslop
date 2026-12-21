"""Add running heads and page numbers to the TeX output, preserving embedded links."""
from pathlib import Path
import io,sys
import fitz
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
pdf=fitz.open("note.pdf")
assert len(pdf)==16
w,h=pdf[0].rect.width,pdf[0].rect.height
buf=io.BytesIO()
c=Canvas(buf,pagesize=(w,h))
for i in range(len(pdf)):
    x=51.84
    c.setFillColor(HexColor('#006B62'))
    c.setFont("Helvetica-Bold",8)
    c.drawString(x,h-33,'INTEGER MULTIPLICATION     /     RESEARCH DRAFT')
    c.setFillColor(HexColor('#395263'))
    c.drawRightString(w-x,h-33,'21 DEC 2026')
    c.setLineWidth(0.75)
    c.setStrokeColor(HexColor('#89B9B4'))
    c.line(x,h-42,w-x,h-42)
    c.line(x,45,w-x,45)
    c.setFont("Helvetica",8.25)
    c.drawString(x,30,"Masked rectangles for recursive integer multiplication")
    c.setFont("Helvetica-Bold",8)
    c.drawRightString(w-x,30,f'{i+1:02}    /    {len(pdf)}')
    c.showPage()
c.save()
heads=fitz.open(stream=buf.getvalue(),filetype="pdf")
for i,page in enumerate(pdf):
    page.show_pdf_page(page.rect, heads, i)
outfile=Path(sys.argv[1]) if len(sys.argv)>1 else Path("Masked-rectangles.pdf")
pdf.save(outfile,garbage=4,deflate=True)
final=fitz.open(outfile)
assert len(final)==16
assert sum(len(p.get_links()) for p in final)>=7
print("Pages",len(final),"links",sum(len(p.get_links()) for p in final))
