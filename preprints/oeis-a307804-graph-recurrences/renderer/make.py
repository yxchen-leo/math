from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.pagesizes import A4
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from pathlib import Path
import os
fonts = Path(os.getenv('MATH_FONT_DIR', Path(os.getenv('WINDIR', 'C:/Windows')) / 'Fonts'))
import re
W,H=A4
out='A307804.pdf'
for name, filename in [('zh','msyh.ttc'),('boldzh','msyhbd.ttc'),('math','cambria.ttc'),('mb','cambriab.ttf'),('code','consola.ttf')]:
    fm.registerFont(TTFont(name,str(fonts / filename)))
c=canvas.Canvas(out,pagesize=A4,pageCompression=1)
c.setTitle('A307804 的两条递推与实际图计数')
c.setAuthor('A307804 · 数学研究笔记')
ink='#102C40'; teal='#006E68'; body='#1F3947'; muted='#455F6A'; rule='#BED5D2'; pale='#EFF7F6'
X=48; wid=W-2*X
def T(x,y,s,font='zh',size=11,color=ink,align='left'):
    c.setFillColor(HexColor(color)); c.setFont(font,size)
    getattr(c,{'left':'drawString','right':'drawRightString','center':'drawCentredString'}[align])(x,H-y,s)
def line(y):
    c.setStrokeColor(HexColor(rule)); c.setLineWidth(.65); c.line(X,H-y,W-X,H-y)
def page(i,tag,title):
    if i>1: c.showPage()
    T(X,40,'A307804    /    COMBINATORICS','mb',10,teal)
    T(W-X,40,tag,'zh',9,muted,'right')
    line(52); T(X,92,title,'boldzh',22,ink)
    line(790); T(X,808,'OEIS  A307804     /     形式幂级数与组合计数','zh',8.5,muted)
    T(W-X,809,'0%d    /    04'%i,'mb',10,teal,'right')
def sub(y,s):
    T(X,y,s,'boldzh',13.6,teal)
def P(y,s,size=11.2,leading=19,limit=None):
    s=re.sub(r'\$([^$]+)\$',r'<font name="math">\1</font>',s)
    p=Paragraph(s,ParagraphStyle('p',fontName='zh',fontSize=size,leading=leading,wordWrap='CJK',textColor=HexColor(body)))
    _,h=p.wrap(wid,800); p.drawOn(c,X,H-y-h)
    if limit is not None and y+h>limit: print('overrun',s[:30],y+h,limit)
    return y+h
def eq(y,s,num='',size=14.4,bg=False):
    if bg:
        c.setFillColor(HexColor(pale)); c.roundRect(X,H-y-18,wid,48,5,fill=1,stroke=0)
    bits=re.split(r'(Σ\{[^}]*\}\{[^}]*\}|\^\{[^}]*\}|_\{[^}]*\})',s)
    ops=[]
    for v in bits:
        if v.startswith('Σ{'):
            l,u=re.findall(r'\{(.*?)\}',v)
            w=max(20,*[fm.stringWidth(t,'math',8.6)+6 for t in (l,u)])
            ops.append((w,[(w/2,1,'∑',19,'center'),(w/2,13.5,l,9.1,'center'),(w/2,-15.5,u,9.1,'center')]))
        else:
            script=v.startswith(('^{','_{'))
            dy=4 if v.startswith('_{') else (-6 if script else 0)
            f=size*.71 if script else size
            txt=v[2:-1] if script else v
            ops.append((fm.stringWidth(txt,'math',f),[(0,dy,txt,f,'left')]))
    width=sum(q[0] for q in ops)
    if width>wid-55: print('wide',s,width)
    x=(W-width)/2
    for dx,items in ops:
        for u,v,t,sz,al in items:T(x+u,y+v,t,'math',sz,teal if bg else ink,al)
        x+=dx
    if num:T(W-X-11,y,'('+num+')','math',11,muted,'right')
def link(x,y,s,url):
    T(x,y,s,'zh',9,teal)
    c.linkURL(url,(x,H-y-3,x+fm.stringWidth(s,'zh',9),H-y+10),relative=0,thickness=0)
page(1,'01    加权划分','A307804 的两条递推与实际图计数')
P(116,'在 $n$ 个带标号的顶点上，允许自环和平行弧，每个顶点的入度和出度都等于 2。求恰有 $k$ 个弱连通分量的图数 $T(n,k)$。同一对端点间的平行弧不另行标号。',limit=174)
sub(196,'从连通分量到任意权重')
P(211,'给每个大小为 $m$ 的块赋有理权重 $b$<sub>m</sub>，要求 $b$<sub>1</sub> = 1。对标号集的划分 $π$，将各块权重相乘，再对所有恰有 $k$ 个块的划分求和。',limit=259)
eq(282,'w(π) = ∏_{B ∈ π} b_{|B|} ,                 T(n,k) = Σ{|π| = k}{} w(π).')
P(307,'取连通图数为块权重即可得到原问题。一般权重也允许为负或为零。空划分权重为 1，故 $T(0,0)=1$。非空集无法分成零块。若 $k &gt; n$，则 $T(n,k)=0$。恰有 $n$ 块的划分只含单点块，所以 $T(n,n)=1$。',limit=373)
sub(402,'标记一个顶点')
P(417,'在 $n+1$ 个点中指定一点。含它的块若还有 $i$ 个点，就从其余 $n$ 个点中选择这 $i$ 个点，剩下的点再分成 $k$ 块。记 $C(n,i)$ 为二项式系数，得到基本递推',limit=471)
eq(506,'T(n+1,k+1) = Σ{i = 0}{n} C(n,i) b_{i+1} T(n−i,k).','1',bg=True)
P(544,'定义形式幂级数 $F$ 和第 $k$ 列的指数生成函数 $U$<sub>k</sub>，',limit=575)
eq(608,'F(x) = Σ{m ≥ 1}{} b_{m} x^{m}/m! ,             U_{k}(x) = Σ{n ≥ 0}{} T(n,k) x^{n}/n! .')
P(640,'式 (1) 给出 $U$<sub>0</sub> = 1 和 $U$<sub>k+1</sub>′ = $F$′ $U$<sub>k</sub>。由于正指标列的常数项均为零，在有理系数形式幂级数环中按列归纳可得',limit=695)
eq(724,'U_{k}(x) = F(x)^{k} / k! .','2',bg=True)
P(756,'下文只对固定次数取系数，所有计算都不需要解析收敛性。',10,16,780)
page(2,'02    形式幂级数','两个级数给出两条递推')
sub(130,'独立列递推')
P(146,'设 $c$<sub>0</sub> = 0。对 $m ≥ 1$，按下式递归定义辅助系数。',limit=174)
eq(209,'c_{m} = m b_{m+1} − Σ{r = 1}{m−1} C(m+1,r+1) b_{m−r+1} c_{r}.')
P(240,'把 $c$<sub>m</sub> 放到次数 $m+1$ 上。令 $H(x)$ 的 $m+1$ 次项为 $c$<sub>m</sub> $x$<super>m+1</super> / $(m+1)!$，常数项为零。把上式的求和项移到左边，再补上 $r=m$ 的一项，该项恰为 $b$<sub>1</sub> $c$<sub>m</sub>。乘积 $HF$′ 的相应系数为 $m b$<sub>m+1</sub>，故',limit=302)
eq(323,'H F′ = x F′ − F.','3')
P(341,'当 $k ≥ 1$ 时，将 (3) 乘以 $U$<sub>k−1</sub>。由 (2) 得 $H U$<sub>k</sub>′ = $x U$<sub>k</sub>′ − $k U$<sub>k</sub>。取 $x$<super>n</super> / $n!$ 的系数。$H$ 从二次项开始，且 $n−j+1 &lt; k$ 时相应项为零。故 $1 ≤ k &lt; n$ 时',limit=406)
eq(439,'(n−k) T(n,k) = Σ{j = 2}{n−k+1} C(n,j) c_{j−1} T(n−j+1,k).','4',bg=True)
sub(498,'生产矩阵')
P(513,'由 $F(0)=0$ 及 $F$′$(0)=1$，存在唯一的复合逆 $G$。对 $F(G(t))=t$ 求导得到',limit=551)
eq(577,'D(t) = F′(G(t)) = 1/G′(t) = Σ{r ≥ 0}{} d_{r} t^{r}/r! .')
P(604,'这正是 A356145 所规定的系数。代入 $t=F(x)$，得 $D(F(x))=F$′$(x)$。将 $D(F)$ 乘以 $U$<sub>k</sub>，令 $j=r+k$，由于 $j!/(r!k!)=C(j,k)$，得到',limit=657)
eq(681,'U_{k+1}′ = D(F) U_{k} = Σ{j ≥ k}{} C(j,k) d_{j−k} U_{j}.')
eq(738,'T(n+1,k+1) = Σ{j = k}{n} C(j,k) d_{j−k} T(n,j).','5',bg=True)
P(764,'当 $j &gt; n$ 时，第 $j$ 列没有 $n$ 次项。若 $k &gt; n$，两边都为零。',9.7,15,783)

page(3,'03    组合证明','收缩子集与拆开特殊块')
sub(131,'固定列数时，为什么会出现 n − k？')
P(147,'把每个非空块 $B$ 的大小记为 $m$。式 (3) 的系数关系也可以直接从 $c$ 的定义得到。按子集大小分组，最后一个子集就是 $B$ 本身，恰好贡献 $c$<sub>m−1</sub>。因此',limit=210)
eq(246,'(m−1)b_{m} = Σ{S ⊆ B,  |S| ≥ 2}{} c_{|S|−1} b_{m−|S|+1}.','6',bg=True)
P(281,'若 $m=1$，两边均为零。对任一有 $k$ 个块的划分 $π$，各块的 $|B|−1$ 之和恰好是 $n−k$。在 $(n−k)w(π)$ 中，对每个块应用 (6)，其他块的权重保持不变。',limit=341)
P(351,'每一项指定一个块 $B$ 及其中的 $j$ 元子集 $S$。将 $S$ 收缩为一个新点。点数变成 $n−j+1$，块数仍为 $k$，整项权重等于 $c$<sub>j−1</sub> 乘以新划分的权重。',limit=410)
P(415,'反过来，给定 $S$ 和收缩后的划分，找到含新点的唯一块，再把新点展开成 $S$，即可恢复原数据。选择 $S$ 有 $C(n,j)$ 种方法。因至少保留 $k$ 个点，$j ≤ n−k+1$。按 $j$ 求和即得 (4)。',limit=487)
sub(512,'生产矩阵中的二项式从哪里来？')
P(528,'令 $d$<sub>0</sub> = 1。由于 $T(m,m)=1$，可以按以下三角关系唯一确定 $d$<sub>m</sub>。',limit=563)
eq(596,'b_{m+1} = Σ{r = 0}{m} T(m,r) d_{r} = Σ{σ}{} d_{|σ|} w(σ).','7',bg=True)
P(632,'这里 $σ$ 遍历 $m$ 元集的所有划分。求指数生成函数给出 $D(F)=F$′，故这些系数就是上一页的 $d$。在将 $n+1$ 个点分成 $k+1$ 块的划分中，拿出特殊点所在的块，去掉特殊点，用 (7) 将其余部分拆成 $r$ 个块。',limit=701)
P(704,'此时 $n$ 个点共有 $j=k+r$ 个块，其中 $k$ 个原样保留，选择方法有 $C(j,k)$ 种。反向把未保留的块合并并放回特殊点。若没有这类块，就添一个单点块。乘以额外权重 $d$<sub>j−k</sub> 后求和即得 (5)。',limit=782)
page(4,'04    图计数与核验','从邻接矩阵到递推公式')
sub(130,'按含顶点 0 的分量分拆')
P(146,'用矩阵 $M$ 记录各对顶点间的弧数，每项取 0、1 或 2，每行、每列的元素之和均为 2。把 $M$<sub>ij</sub> ≠ 0 生成的关系取等价闭包。所得等价类就是弱连通分量，任意两个不同类之间的矩阵条目均为零。单点情形只有矩阵 [2]，所以 $b$<sub>1</sub> = 1。',limit=230)
P(236,'记 $A(n,k)$ 为恰有 $k$ 个等价类的矩阵总数。取出含顶点 0 的类，设它还含其余 $n$ 个顶点中的子集 $S$。分别固定两侧的标号次序，限制矩阵就得到一个连通矩阵和一个含 $k$ 个分量的矩阵。',limit=305)
P(311,'反向拼接两个对角块，并把跨块条目置零。第一块连通，故从结果可唯一恢复 $S$ 及两个矩阵。由这个双射按 $|S|$ 求和，得',limit=365)
eq(395,'A(n+1,k+1) = Σ{i = 0}{n} C(n,i) b_{i+1} A(n−i,k).',bg=True)
P(430,'空矩阵有零个分量，非空矩阵至少有一个分量。初值和递推均与 (1) 相同，故 $A(n,k)=T(n,k)$。这一步把题面按生成函数定义的表与实际图数联系起来。',limit=490)
sub(516,'例子与整性')
P(531,'以 $T(4,2)$ 为例，块大小只能是 3 与 1，或 2 与 2。由 $b$<sub>2</sub> = 2、$b$<sub>3</sub> = 14，得到',limit=566)
eq(584,'4 × 14 + 3 × 2² = 68.')
P(603,'由 (7) 移项即可逐项计算 $d$，无需反演级数。式 (1)、$c$ 的定义和 (7) 均只用加减乘，故整数权重产生整数系数。以上图计数与整性结论都已由 Lean 4.33.1 核验。',limit=666)
line(675)
P(686,'原猜想已有公开证明。Lean 题面由 @NOELOO6 提供，原证明署名 @weizj99。本次补充了实际邻接矩阵的计数双射与整性证明。第 3 页的组合推导为纸面证明。',9.5,16,737)
link(X,751,'OEIS A307804','https://oeis.org/A307804')
link(X+94,751,'M. Mantovanelli · 列递推','https://mathoverflow.net/a/510377')
link(X+244,751,'T. Copeland · 生产矩阵','https://mathoverflow.net/a/490571')
link(X+384,751,'Lean PR #173093','https://github.com/lefttosolve2/open-math-agents/pull/173093')
c.save()

