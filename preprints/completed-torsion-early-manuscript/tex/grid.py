"""Build the figure used in IntegralTorsion.tex. Run from the paper directory."""
from math import atan2, sin, cos
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import sys

def draw(target):
    c = Canvas(str(target), pagesize=(442, 142), invariant=True)
    c.setTitle("Successive multiplication in a torsion submodule")
    c.setAuthor("Research notes on MO 300445")
    ink, teal, muted, grey = [HexColor(i) for i in ("#1A2F45","#00605e","#506779","#d6e2e3")]
    def word(x,y,t,face="Helvetica",size=10,color=ink,center=False):
        c.setFont(face,size)
        c.setFillColor(color)
        (c.drawCentredString if center else c.drawString)(x,y,t)
    def arrow(x,y,u,v):
        a=atan2(v-y,u-x)
        c.setStrokeColor(teal)
        c.setFillColor(teal)
        c.setLineWidth(0.85)
        c.line(x,y,u,v)
        p=c.beginPath()
        p.moveTo(u,v)
        for t in (a+.40,a-.40):
            p.lineTo(u-4.9*cos(t),v-4.9*sin(t))
        p.close()
        c.drawPath(p,stroke=0,fill=1)
    c.setFillColor(HexColor("#F3F7F7"))
    c.roundRect(.5,.5,441,141,7,stroke=0,fill=1)
    c.setStrokeColor(grey)
    c.line(220,15,220,127)
    for j in range(1,4):
        for k in range(1,4):
            x=42+68*(j-1)
            y=28+43*(k-1)
            if j==k==1:
                c.setFillColor(teal)
                c.roundRect(x-17,y-11,34,22,6,stroke=0,fill=1)
            col=HexColor("#FFFFFF") if j==k==1 else ink
            word(x-9,y-3,"T","Times-Italic",13,col)
            word(x-2,y-6,str(j)+str(k),"Times-Roman",8.5,col)
            if j>1:
                arrow(x-17,y,x-49,y)
                word(x-34,y+4,"x","Times-Italic",11,teal,True)
            if k>1:
                arrow(x,y-12,x,y-30)
                word(x+5,y-23,"y","Times-Italic",11,teal)
    word(240,112,"A TORSION SUBMODULE","Helvetica-Bold",10,teal)
    word(240,88,"Each entry has order m.","Times-Roman",12)
    word(240,70,"Multiplication shifts one step.","Times-Roman",12)
    word(240,52,"Past the left or lower edge the","Times-Roman",12)
    word(240,38,"entry becomes zero.","Times-Roman",12)
    word(240,16,"The array extends up and to the right.","Helvetica",9,muted)
    c.showPage()
    c.save()

if __name__ == "__main__":
    draw(Path(sys.argv[1] if len(sys.argv) > 1 else "TorsionGrid.pdf"))
