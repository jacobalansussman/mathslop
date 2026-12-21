"""Make the degree comparison figure with ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as col
ink='#142F47';green='#046962';grey='#4D6476';light='#EFF5F7'
c=Canvas('degree.pdf',pagesize=(488,106))
c.setTitle('A comparison of degree bounds in dimension nine')
def label(x,y,t,s=10,color=ink,f='Helvetica'):
    c.setFillColor(col(color));c.setFont(f,s);c.drawString(x,y,t)
c.setFillColor(col(light));c.roundRect(0,0,488,106,7,fill=1,stroke=0)
label(12,87,'Minimum total degree in nine variables',11,ink,'Helvetica-Bold')
for i,(title,value,tag) in enumerate([('One candidate family',40,'at most 40'),('Prime powers, Euler form',54,'exactly 54'),('Integer squares',114,'at least 114')]):
    y=61-i*23
    color=green if i==0 else ink
    label(12,y+2,title,10.5)
    c.setFillColor(col(color));c.rect(149,y,value*2.075,11,fill=1,stroke=0)
    label(397,y+2,tag,10.5,color,'Helvetica-Bold')
c.save()
