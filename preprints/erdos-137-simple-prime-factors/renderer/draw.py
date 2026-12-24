from pathlib import Path
import os
fonts = Path(os.getenv('MATH_FONT_DIR', Path(os.getenv('WINDIR', 'C:/Windows')) / 'Fonts'))
from functools import lru_cache
import re
import sys, math
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.pagesizes import A4
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor as col
import matplotlib as mpl
from matplotlib.mathtext import MathTextParser
from matplotlib.font_manager import FontProperties

root=Path(__file__).resolve().parent
out=Path(sys.argv[1]) if len(sys.argv)>1 else Path('Erdos137.pdf')
W,H=A4
L=54
R=W-L
lineW=R-L
ink='#172535'
black='#122337'
slate='#485A6E'
gray='#647382'
rule='#CAD7D8'
teal='#00665F'
light='#EDF6F3'
red='#924F31'
for name,path in [('CN',root/'Noto445.ttf'),('CB',root/'Noto650.ttf'),
                  ('LN',fonts / 'cambria.ttc'),('LB',fonts / 'cambriab.ttf'),
                  ('UI',fonts / 'segoeui.ttf'),('UB',fonts / 'segoeuib.ttf'),
                  ('Mono',fonts / 'consola.ttf')]:
    fm.registerFont(TTFont(name,str(path)))
mpl.rcParams.update({'mathtext.fontset':'stix','mathtext.fallback':'stix','text.usetex':False})
mathparser=MathTextParser('path')
doc=Canvas(str(out), pagesize=A4,invariant=1,pageCompression=1)
doc.setTitle('连续整数乘积中恰出现一次的素因子 | Erdős 137')
doc.setAuthor('Erdős 137 · Lean verification notes')
doc.setSubject('多素因子变体、定量下界和拉马努金素数')
doc.setCreator('ReportLab + STIX')

y=0
pg=0
gap=1.0
tot=10
unknown=set()
def fix(s):
    s=re.sub(r'\\(le|ge)(?![a-zA-Z])',r'\\\1q',s)
    s=re.sub(r'\\mathbb\s+([NPRQZ])',r'\\mathbb{\1}',s)
    s=re.sub(r'\\binom\s+Yb',r'\\binom{Y}{b}',s)
    s=re.sub(r'\\binom\{2b\}b',r'\\binom{2b}{b}',s)
    s=s.replace(r'\nmid','∤').replace(r'\tfrac',r'\frac')
    return s

def checkglyph(font,t):
    table=fm.getFont(font).face.charToGlyph
    for ch in t:
        if not table.get(ord(ch),0):
            unknown.add((font,ch,hex(ord(ch))))
def text(x,b,t,font='CN',size=11,color=ink,align='left',link=None,letter=0):
    checkglyph(font,t)
    ww=fm.stringWidth(t,font,size)+max(0,len(t)-1)*letter
    if align=='right': x-=ww
    if align=='center': x-=ww/2
    q=doc.beginText(x,b)
    q.setFillColor(col(color))
    q.setFont(font,size)
    if letter: q.setCharSpace(letter)
    q.textOut(t)
    if letter: q.setCharSpace(0)
    doc.drawText(q)
    if link: doc.linkURL(link,(x,b-size*0.24,x+ww,b+size*0.9),relative=0,thickness=0)
    return ww
def bar(x1,x2,b,color=rule,w=.5):
    doc.setStrokeColor(col(color));doc.setLineWidth(w);doc.line(x1,b,x2,b)
def box(x,b,w,h,c):
    doc.setFillColor(col(c));doc.rect(x,b,w,h,fill=1,stroke=0)
@lru_cache(maxsize=2048)
def calc(s,size):
    try: return mathparser.parse('$'+fix(s)+'$',dpi=72,prop=FontProperties(size=size))
    except Exception:
        print('math error in',s)
        raise

def mathtext(s,x,b,size=13,color=ink):
    r=calc(s,size)
    doc.setFillColor(col(color))
    for f,z,u,dx,dy in r.glyphs:
        name=f.postscript_name
        if name not in fm.getRegisteredFontNames():
            fm.registerFont(TTFont(name,str(f.fname)))
        checkglyph(name,chr(u))
        doc.setFont(name,float(z))
        doc.drawString(x+float(dx),b+float(dy),chr(u))
    for xx,yy,ww,hh in r.rects:
        doc.rect(x+float(xx),b+float(yy),float(ww),float(hh),fill=1,stroke=0)

def start(label,title,topic='',opening=False):
    global y,pg
    pg+=1
    doc.bookmarkPage(str(pg))
    doc.addOutlineEntry(title,str(pg))
    text(L,H-39,'ERDŐS 137', 'UB',9.6,teal,letter=.8)
    text(L+78,H-39,'·', 'UB',10,teal)
    text(L+92,H-39,'数论研究笔记','CB',9.1,slate)
    text(R,H-39,label,'CB',9.1,slate,'right')
    bar(L,R,H-51,rule,.65)
    bar(L,R,48,rule,.55)
    text(L,30,'连续整数乘积的多素因子问题','CN',8.9,gray)
    text(R-24,30,str(pg).zfill(2),'UB',9.5,teal,'right')
    text(R,30,'/  '+str(tot),'UI',9,slate,'right')
    y=H-83
    if topic:
        text(L,y,topic,'CB',10.25,teal)
        y-=36 if opening else 32
    text(L,y,title,'CB',24.4 if opening else 20,black)
    y-=31 if opening else 29

def finish():
    print('page',pg,'last baseline',round(y,2),'margin',round(y-48,1))
    if y<46: print('OVERFLOW',pg)
    doc.showPage()

def save():
    print('missing glyphs',sorted(unknown))
    doc.save()

def sub(t,top=6,end=23):
    global y
    y-=top
    text(L,y,t,'CB',13.05,teal)
    y-=end

def formula(s,no='',fs=15,top=2,bottom=8,color=black,em=False):
    global y
    r=calc(s,fs)
    limit=lineW-(54 if no else 15)
    if r.width>limit:
        fs=fs*limit/r.width-.12
        r=calc(s,fs)
        print('resized formula',pg,round(fs,1),s[:28])
    h=float(r.height)
    d=float(r.depth)
    rowtop=y+8-top
    pad=10 if em else 3
    if em:
        box(L,rowtop-h-2*pad,lineW,h+2*pad,light)
        box(L,rowtop-h-2*pad,2,h+2*pad,teal)
    b=rowtop-pad-h+d
    mathtext(s,(W-float(r.width))/2,b,fs,teal if em else color)
    if no: text(R-6,rowtop-pad-h/2-3.3,'('+str(no)+')','LN',10.6,slate,'right')
    y=rowtop-h-2*pad-bottom-9

endmark='，。、：；！）】〕》”’？%〉'
startmark='（【〔《“‘〈'
def tokens(s,size,sans):
    ts=[]
    for sec in re.split(r'(\$[^$]+\$)',s.strip()):
        if not sec: continue
        if sec.startswith('$'):
            val=sec[1:-1]
            w=calc(val,size*1.155).width+1.65
            ts.append((val,None,float(w),size*1.155))
        else:
            for u in re.findall(r"[a-zA-ZÀ-ſ0-9]+(?:[./'·-][a-zA-Z0-9]+)*|.",sec.replace('\n','')):
                font='CB' if sans else 'CN'
                z=size
                if u[0].isascii() or (ord(u[0])<384 and u!='·'):
                    font='UB' if sans else 'LN'
                    z*=1.01 if sans else 1.095
                ts.append((u,font,fm.stringWidth(u,font,z),z))
    return ts

def para(s,sz=11.25,leading=19.5,after=7,color=ink,inset=0,right=0,sans=False):
    global y
    ts=tokens(s,sz,sans)
    width=lineW-inset-right
    while ts:
        while ts and ts[0][0]==' ': ts=ts[1:]
        if not ts: break
        n=0
        l=0
        for i,(t,f,w,z) in enumerate(ts):
            if l+w>width+.01: break
            l+=w;n+=1
        if not n: raise ValueError(ts[0])
        if n<len(ts):
            while n>1 and ((ts[n][1] and ts[n][0] in endmark) or
                (ts[n-1][1] and ts[n-1][0] in startmark)):
                n-=1
        row,ts=ts[:n],ts[n:]
        while row and row[-1][0]==' ': row.pop()
        free=width-sum(t[2] for t in row)
        ex=min(1.3,free/max(1,len(row)-1)) if ts else 0
        x=L+inset
        for v,f,w,z in row:
            if f:
                text(x,y,v,f,z,color)
            else:
                mathtext(v,x+.6,y-.10,z,color)
            x+=w+ex
        y-=leading*gap
    y-=after

def aside(t):
    global y
    y-=3
    text(L,y,'LEAN','UB',8.6,teal,letter=.4)
    text(L+38,y,t,'Mono',9.4,slate)
    y-=19
def move(n):
    global y
    y-=n
def linkrow(n,title,desc,url):
    global y
    text(L,y,'['+str(n)+']','LB',10.8,teal)
    text(L+28,y,title,'CB',10.55,teal,link=url)
    y-=17.0
    para(desc,sz=9.8,leading=15.65,after=8.4,inset=28,color=slate)

