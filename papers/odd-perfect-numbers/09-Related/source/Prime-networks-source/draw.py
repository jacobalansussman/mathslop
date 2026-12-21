"""Build the two vector illustrations with ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as col
from math import sqrt
ink='#142F47'; green='#046962'; orange='#B4492B'; grey='#4D6476'; light='#ECF5F4'
def txt(x,y,t,s=10,color=ink,f='Helvetica',align=0):
 c.setFillColor(col(color));c.setFont(f,s)
 [c.drawCentredString,c.drawString][align](x,y,t)
def rect(x,y,w,h,f):
 c.setFillColor(col(f));c.roundRect(x,y,w,h,5,fill=1,stroke=0)
def line(x,y,X,Y,hue=green,w=1.6):
 c.setLineWidth(w);c.setStrokeColor(col(hue));c.line(x,y,X,Y)
def dot(x,y,r=4):c.setFillColor(col(green));c.circle(x,y,r,fill=1,stroke=0)
def bold(x,y,t,s=10,color=ink):
 txt(x,y,t,s,color,'Helvetica-Bold')
c=Canvas('digits.pdf',pagesize=(500,134))
for x in [0,255]:rect(x,0,245,134,'#F1F6F8')
for x,t,a,b,d in [(0,'Repeated residue','x mod 3','x mod 3','3 distinct pairs'),(255,'Separate digits','x mod 3','floor(x / 3) mod 3','9 distinct pairs')]:
 bold(x+122.5,113,t,12,ink)
 for j,Y in enumerate((75,42)):
  line(x+53,67,x+101,Y+9)
  rect(x+96,Y-2,132,23,'#DDEDEB')
  txt(x+162,Y+6,[a,b][j],10.4,green)
 rect(x+14,53,50,28,ink);bold(x+39,64,'0 to 8',10,'#FFFFFF')
 bold(x+122.5,15,d,11,orange if x==0 else green)
c.save()
c=Canvas('triangle.pdf',pagesize=(500,112))
for x,share in [(0,True),(253,False)]:
 rect(x,0,247,112,'#F1F6F8')
 A=(x+34,21);B=(x+114,21);Q=(x+74,90.282)
 if share:
  pp=c.beginPath();pp.moveTo(*A);pp.lineTo(*Q);pp.lineTo(*B);pp.close()
  c.setFillColor(col('#D9EBE9'));c.drawPath(pp,fill=1,stroke=0);line(*A,*B)
 line(*A,*Q);line(*B,*Q)
 for (u,v),label in [(A,'A'),(B,'B'),(Q,'q')]:
  dot(u,v);bold(u,v+(8 if label=='q' else -14),label,10)
 bold(x+74,41,'j' if share else 'j      k',13,green)
 bold(x+181,68,'Shared digit' if share else 'Independent',11.6)
 bold(x+181,49,'1.5 log2 q' if share else '2 log2 q',11.4,green)
 txt(x+181,33,'one index' if share else 'two indices',9.5,grey)
c.save()
