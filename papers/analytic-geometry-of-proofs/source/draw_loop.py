"""Write the plot on page 11 from the actual certificate, without a plot package."""
from pathlib import Path
import json
from continuation import EMPTY,plan,require

def diagram():
    qs=plan(8)
    flips=json.loads(Path(__file__).with_name("cycle.json").read_text())
    x=EMPTY
    pts=[]
    extra=[]
    for i,p in enumerate(flips):
        point=f'({i},{len(x)})'
        pts.append(point)
        if x not in qs:extra.append(point)
        x=x^{p}
    require(not x and len(extra)==34 and len(pts)==498)
    pts.append('(498,0)')
    a=[r'\begin{center}\begin{tikzpicture}[x=.883pt,y=9pt]',
       r'\node[anchor=west,text=ink,font=\sffamily\footnotesize] at (-2,6.65) {Distance from the starting tree};',
       r'\node[anchor=east,text=rust,font=\sffamily\footnotesize] at (498,6.65) {Dots mark the 34 connecting vertices};',
       r'\foreach \y in {0,1,2,3,4,5}{\draw[shade!28,line width=.3pt](0,\y)--(498,\y);',
       r'\node[left,text=shade,font=\sffamily\scriptsize] at (0,\y) {\y};}',
       r'\foreach \x in {0,100,200,300,400,498}{\node[below,text=shade,font=\sffamily\scriptsize] at (\x,0) {\x};}',
       r'\draw[teal,line width=.53pt,line join=round] plot coordinates {']
    a+=[' '.join(pts[i:i+15]) for i in range(0,len(pts),15)]
    a+=['};']+[r'\fill[rust] '+s+r' circle[radius=1.35pt];' for s in extra]
    a+=[r'\node[below,text=shade,font=\sffamily\scriptsize] at (249,-.5) {Move};',
        r'\end{tikzpicture}\end{center}']
    return '\n'.join(a)+'\n'
if __name__=='__main__':
    print(diagram(),end='')
