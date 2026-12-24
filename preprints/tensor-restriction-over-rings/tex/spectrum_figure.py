"""Generate the vector figure for the article, using exact integer counts."""
from math import comb
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
import sys

def copies(n):
    z=sum(comb(n,k)*4**k for k in range(n//2+1))
    return (4**n+z-1)//z

def draw(path):
    c=canvas.Canvas(str(path),pagesize=(430,151),invariant=True)
    c.setTitle('An exact example with square root overhead')
    c.setAuthor('Research notes on tensor restriction')
    navy='#172F48'
    blue='#095C71'
    orange='#AC4919'
    grey='#4B6071'
    rule='#CFDCDE'
    color=HexColor
    def label(x,y,s,size=9,col=navy,bold=False,anchor='left'):
        c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
        c.setFillColor(color(col))
        {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[anchor](x,y,s)
    def l(x,y,u,v,w=.6,col=rule):
        c.setStrokeColor(color(col))
        c.setLineWidth(w)
        c.line(x,y,u,v)
    def dot(x,y,r,col):
        c.setFillColor(color(col))
        c.circle(x,y,r,stroke=0,fill=1)
    c.setFillColor(color('#F4F8F9'))
    c.roundRect(.4,.4,429.2,150.2,6,stroke=0,fill=1)
    l(215,10,215,141)
    for x,title,desc in [(12,'1    Spectral values','The curves touch at t = 1/2.'),
                         (228,'2    Least number of copies','Even and odd powers differ.')]:
        label(x,133,title,10,navy,True)
        label(x,119,desc,9,grey)
    for x,lo,hi,inc,xticks in [(28,0,5,1,[0,.5,1]),(244,0,20,5,[0,50,100])]:
        for i in range(lo,hi+1,inc):
            y=22+79*i/hi
            l(x,y,x+168,y)
            label(x-5,y-2.5,str(i),8,grey,False,'right')
        for i in xticks:
            u=x+168*i/xticks[-1]
            label(u,9,str(i),8,grey,False,'center')
        l(x,22,x,101,.7,grey)
    for f,col in [(lambda x:1+4*x*x,blue),(lambda x:4*x,orange)]:
        for i in range(100):
            a,b=i/100,(i+1)/100
            l(28+168*a,22+79*f(a)/5,28+168*b,22+79*f(b)/5,1.4,col)
    dot(112,22+79*2/5,2.5,navy)
    label(43,84,'P(t) = 1 + 4t',9,blue,True)
    label(43+c.stringWidth('P(t) = 1 + 4t','Helvetica-Bold',9)+.6,87,'2',6.5,blue,True)
    label(43,71,'Q(t) = 4t',9,orange,True)
    for n in range(1,101):
        dot(244+168*n/100,22+79*copies(n)/20,1.35,blue if n%2==0 else orange)
    label(251,92,'odd n',8.5,orange,True)
    label(374,45,'even n',8.5,blue,True)
    c.showPage()
    c.save()

if __name__=='__main__':
    draw(Path(sys.argv[1] if len(sys.argv)>1 else 'CriticalExample.pdf'))
