import sys,json
from pathlib import Path
import draw as d
from draw import start,finish,para as p,formula as eq,sub,aside,linkrow,move

start('精确门槛  /  起点的影响','哪一步开始偏离简单的平移公式','15  在一次素因子中分出第二段素数')
p(r'第 8 页给出 $3a<R_k$ 时的门槛。提高许可偏移量 $a$，会有一批素数改为只以两倍的形式出现在乘积中。为计入它们，记 $[z]_+=\max(z,0)$，并定义')
eq(r'E_a(y)=[\pi(a)-\pi(\lfloor y/3\rfloor)]_+,\qquad Y=m+n.',fs=15.3)
eq(r'm\le n,\quad Y\ge6\quad\Longrightarrow\quad S(m,n)=D(Y)+E_m(Y).',11,fs=15.15,em=True)
p(r'若 $p>m$，它只能以自身出现一次，条件是 $Y/2<p\le Y$。若 $p\le m$，只有 $2p>n$ 才可能仅有一个倍数。这时 $m<2p\le Y$，还须 $3p>Y$。反过来，第二段 $Y/3<p\le m$ 中有 $p>2$，所以 $2p$ 中的指数恰为 $1$。')
sub('用有限个拉马努金素数寻找门槛')
p(r'先把偏移固定为 $a$。对任意非负整数 $a,k$，定义一个右端点')
eq(r'T_k(a)=\max\left(\{0\}\cup\{R_j:1\le j\le k,\ j+E_a(R_j-1)\le k\}\right).',fs=14.6)
p(r'它恰好是保证此后每个端点都合格的最小整数。对任意非负整数 $u$，有')
eq(r'T_k(a)\le u\quad\Longleftrightarrow\quad \forall y\ge u,\quad D(y)+E_a(y)\ge k.',fs=15.25)
p(r'若右侧失败，取 $j=D(y)+1$。有 $R_j>y$，又因 $E_a$ 随端点增大而不增，故 $j+E_a(R_j-1)\le j+E_a(y)\le k$，得到 $T_k(a)>u$。反之，若有合格的 $R_j>u$，就在 $y=R_j-1$ 用 $D(y)=j-1$ 得到一次失败。')
sub('最后一次失败恰好少一个')
p(r'若 $T=T_k(a)>0$，写 $T=R_j$，则 $D(T)=j$，因而')
eq(r'k\le j+E_a(T)\le j+E_a(T-1)\le k,\qquad D(T-1)+E_a(T-1)=k-1.',fs=14.6)
p(r'当 $k\ge1$ 时，$R_j$ 严格递增，故 $T=R_k$ 等价于 $E_a(R_k-1)=0$。这又等价于 $a<P_k$，其中 $P_k$ 是第一个满足 $3p\ge R_k$ 的素数。下一页说明何时可以把这一端点结论用于所有许可起点。')
aside('Range137.lean   /   Transition137.lean')
finish()


start('精确门槛  /  一致比较','从固定偏移推广到所有许可起点','16  一致处理接近长度的偏移量')
p(r'给定 $\varepsilon>0$。对充分大的 $k$ 和所有 $0\le a\le(3/8-\varepsilon)R_k$ 同时有')
eq(r'N_a(k)=T_k(a)-a,\qquad S(a,N_a(k)-1)=k-1.',12,fs=16.2,em=True)
p(r'要求 $k$ 个素数来自 $k$ 个不同位置时，最小长度仍相同。由上一页，$N_a(k)=R_k-a$ 当且仅当 $a<P_k$。素数定理给出 $P_k\sim R_k/3$，所以取上限 $7R_k/20$ 就能见到第一次变化。')
sub('把偏移在长度两侧的情形分开')
p(r'在 $n/3\le u\le v\le65536n$ 上，由第 6 页有 $(\pi(v)-\pi(u))\log n=v-u+o(n)$。从对数权重换为 $\log n$ 的误差为 $O(\pi(65536n))=o(n)$。由 (11)，当 $m\le n$ 时一致地有')
eq(r'6S(m,n)\log n=\max\{3(n+m),n+7m\}+o(n).',fs=15.45)
p(r'当 $m\ge n$ 且 $Y=m+n\le65536n$，除了 $(m,Y]$，区间 $(\max(m/2,Y/3),Y/2]$ 中的素数也各只以两倍出现。两段不交，第二段长度至少为 $n/3$。当 $65536n\le Y\le n^2$，第 6 页的二项式估计给出 $S(m,n)\log n\ge(2\log2-o(1))n$，其中 $2\log2>4/3$。再用 $Y>n^2$ 时的 $n/5$ 下界，并取 $m=n$ 作上界，得到')
eq(r'\inf_{m\ge n}S(m,n)\sim\frac{4n}{3\log n}.',fs=15.1)
sub('确定公式的有效范围')
p(r'固定 $0<\delta<1$。若 $a\le(1-\delta)n$，则对充分大的 $n$ 和一切 $t\ge n$，有 $6S(a,t)\log t\le (8-3\delta)t+o(t)$。故 $m\ge t$ 时 $S(m,t)>S(a,t)$。当 $a\le m\le t$ 时则用 (11) 和 $E_m\ge E_a$。只取 $m=a$ 即得反向蕴含，所以')
eq(r'\left(\forall t\ge n,\ \forall m\ge a,\ S(m,t)\ge k\right)\quad\Longleftrightarrow\quad a+n\ge T_k(a).',fs=14.6)
p(r'取 $R=R_k$，$n_0=\lfloor3R/8\rfloor$。题设范围保证某个固定的 $\delta>0$ 使 $a\le(1-\delta)n_0$。由 $6k\log n_0=6D(R)\log n_0=3R+o(R)$，有 $S(a,n_0)<k$。因此 $T_k(a)-a>n_0$，上式和前页的端点计数给出 (12)。合格时 $k\le\pi(2t)=o(t)$，第 9 页的不同位置论证仍适用。',sz=10.9,leading=18.7)
aside('Linear137.lean   /   Outer137.lean   /   Moving137.lean')
finish()


start('精确门槛  /  变化幅度','起点限制只提高一，长度能减少多少','17  从整体趋势推出局部大幅下降')
p(r'保留前页中的 $R=R_k$，固定 $\varepsilon>0$。若 $R/3\le a\le(3/8-\varepsilon)R$，则有以下一致渐近式。')
eq(r'T_k(a)=3R-6a+o(R),\qquad N_a(k)=3R-7a+o(R).',13,fs=15.7,em=True)
p(r'记 $T=T_k(a)$。由上一页 $2a<T\le R$。第 16 页的等式给出 $D(R)=D(T)+E_a(T-1)$，而 $T\le R\le3a$。将等式两边乘以 $\log R$ 并使用同一素数定理估计，有')
eq(r'\frac{R}{2}=\frac{T}{2}+a-\frac{T}{3}+o(R).',fs=16)
p(r'这就给出 (13)。注意此式的误差允许比单步变化大得多。要考察将偏移从 $b-1$ 提高到 $b$ 的影响，还需利用精确公式。')
sub('额外的下降只可能出现在素数处')
p(r'由于 $\pi(b)$ 不减，$T_k(b)$ 不增。若 $b\ge1$ 不是素数，$\pi(b)=\pi(b-1)$，从而 $T_k(b)=T_k(b-1)$。若 $b=p$ 为素数，记')
eq(r'J_p=T_k(p-1)-T_k(p)\ge0,\qquad N_{p-1}(k)-N_p(k)=1+J_p.',fs=14.9)
p(r'令 $A=\lfloor(R-1)/3\rfloor$，$B=\lfloor7R/20\rfloor$。这个区间包含第一次发生额外下降的位置。因为 $T_k(A)=R$，$T_k(B)=3R-6B+o(R)$，把差分相加后可得')
eq(r'\sum_{A<p\le B,\ p\in\mathbb{P}}J_p=T_k(A)-T_k(B)=R/10+o(R).',fs=15.4)
p(r'由素数定理，$\pi(B)-\pi(A)\sim R/(60\log R)$，故平均额外降幅为')
eq(r'\frac{T_k(A)-T_k(B)}{\pi(B)-\pi(A)}\sim6\log R.',fs=15.4)
p(r'给定任意 $\eta>0$，对每个充分大的 $k$，都至少有一个素数 $A<p\le B$，使得只将许可偏移量从 $p-1$ 提高到 $p$，最优长度就减少至少 $1+(6-\eta)\log R_k$。',sans=True,sz=11.0,color=d.teal,leading=19.2,after=8)
aside('Jumps137.lean   /   Average137.lean   /   Break137.lean')
finish()


start('边界检验  /  机器证明','为何公式需要“充分大”条件','18  一个经过 Lean 验证的有限反例')
p(r'取 $k=100$、$a=503$。有 $R_{100}=1439$，$20a\le7R_{100}$，而 $T_{100}(503)=941$。若直接使用 (12)，会得到候选长度 $438$。实际却有')
eq(r'S(503,438)=93,\qquad S(503,493)=99,\qquad N_{503}(100)\ge494.',14,fs=14.9,em=True)
p(r'此时 $438<503$，超出了 (11) 的范围。设 $6\le n\le m\le3n/2$ 及 $Y=m+n$。一次素因子必有 $2p>n$，所以 $3p>m$，唯一的倍数只能是 $p,2p,3p$ 之一。它们与下列三个互不相交的素数区间一一对应。')
eq(r'(m,Y],\qquad (Y/3,Y/2],\qquad (Y/4,m/2].',fs=15.25)
p(r'两例的分段计数依次为 $64+26+3=93$ 和 $71+27+1=99$。因此只去掉 (12) 中的“大 $k$”条件，命题就不成立。')
sub('怎样排除所有尚未枚举的端点')
p(r'当 $y=2b\ge16384$ 时，用勒让德公式将中心二项式系数的素因子分组。$p\le\sqrt{y}$ 的每个素数幂至多为 $y$，其余素数指数至多为一，且 $(y/3,y/2]$ 中的素数指数为零。因此')
eq(r'4^b<b\binom{2b}{b}\le b\,y^{\lfloor\sqrt{y}\rfloor+D(y)}4^{\lfloor y/3\rfloor}.',fs=15.4)
p(r'存在整数 $j\ge2$ 使 $y<2^j$ 且 $3j(\lfloor\sqrt{y}\rfloor+100)\le y$。在 $[16384,32768)$ 和 $[32768,65536)$ 上分别取 $15$ 和 $16$。更大时令 $z=\lfloor y/4\rfloor$，由归纳假设将 $z$ 对应的指数加 $2$，利用 $\lfloor\sqrt{y}\rfloor\le2\lfloor\sqrt{z}\rfloor+1$ 即可。若 $D(y)<100$，则用 $b<y$ 可知上界至多为 $4^b$，矛盾。奇数用 $D(2b+1)\ge D(2b)$。')
sub('剩余区间的整数证书')
p(r'当 $128<x\le16384$，$x$ 为素数当且仅当 $\gcd(x,128!)=1$。在每个小段 $[l,r]$ 上，用 $\pi(l)-\pi(\lfloor r/2\rfloor)$ 和 $E_a(r)$ 作下界。可验得 $D(1438)=99$，自 $1439$ 起恒有 $D(y)\ge100$。同样 $D(940)+E_{503}(940)=99$，自 $941$ 起此和恒不小于 $100$。')
aside('Tail137.lean   /   PrimeTable137.lean   /   ThreeBands137.lean   /   Hundred137.lean')
finish()


start('数值核对  /  受限区间','从一次下降到整段阶梯','19  对一万个一次素因子的独立整数计算')
p(r'取 $k=10\,000$，有 $R_k=242\,057$。图中按第 18 页的 $A$ 和 $B$ 取值。每个点给出限制在 $a\le m\le n$ 时的最小安全长度，同时是全范围门槛 $N_a(k)$ 的下界。',after=9)
data=json.loads((Path(__file__).parent / 'threshold_examples.json').read_bytes())['examples'][-1]
r=data['R']
A,B=(r-1)//3,data['last_offset']
changes=dict(data['prime_steps'])
t=r
points={}
for a in range(A,B+1):
    t-=changes.get(a,0)
    points[a]=t-a
assert (r,A,B,len(changes),sum(changes.values()))==(242057,80685,84719,359,42246)
assert min(points.values())>B+1
assert all(points[ex['a']]==ex['T']-ex['a'] for ex in data['witnesses'] if ex['a']>=A)
xl=d.L+53
xr=d.R-17
yt=d.y-26
yb=yt-193
def x(a):return xl+(xr-xl)*(a-A)/(B-A)
def y(h):return yb+(yt-yb)*(h-110000)/55000
d.text(d.L,d.y,'受限范围的最小安全长度','CB',10.8,d.teal)
d.text(d.R,d.y,'共 4,035 个整数偏移量','CN',9.6,d.slate,'right')
for h in range(110000,160001,10000):
    d.bar(xl,xr,y(h),d.rule,.47)
    d.text(xl-8,y(h)-3.2,f'{h:,}','UI',9.4,d.slate,'right')
for a in [A,81700,82700,83700,B]:
    d.text(x(a),yb-16,f'{a:,}','UI',9.2,d.slate,'center')
    d.box(x(a)-.32,yb-4,.64,4,d.slate)
d.text((xl+xr)*.5,yb-34,'最小许可偏移量  a','CB',9.6,d.slate,'center')
def stroke(values,color,t):
    q=d.doc.beginPath()
    q.moveTo(*values[0])
    for i,j in values[1:]:
        q.lineTo(i,j)
    d.doc.saveState()
    d.doc.setStrokeColor(d.col(color))
    d.doc.setLineJoin(1)
    d.doc.setLineWidth(t)
    d.doc.drawPath(q,stroke=1)
    d.doc.restoreState()
stroke([(x(a),y(h)) for a,h in points.items()],d.teal,1.45)
a0=data['first_maximizer']
for a in [A,B,a0-1,a0]:
    d.doc.setFillColor(d.col(d.red if a in [a0-1,a0] else d.teal))
    d.doc.circle(x(a),y(points[a]),2.18,stroke=0,fill=1)
stroke([(x(a0),y(points[a0-1])+4),(x(a0),yb+147),(xr-96,yb+147)],d.red,.7)
d.text(xr-101,yb+145,'最大单步下降','CB',9.65,d.red,'right')
d.text(xr-101,yb+127,'119,767  →  117,234','UB',10.3,d.red,'right')
d.text(xr-101,yb+111,'a = 84,533','UI',9.5,d.slate,'right')
d.y=yb-62
sub('两个可以逐项核对的位置',top=0)
p(r'从 $80\,686$ 增至第一个素数 $80\,687$ 时，长度由 $161\,371$ 降为 $160\,872$，减少 $499$。在 $84\,533$ 处减少 $2\,533$，为此区间内最大值。全部 $359$ 个素数处的额外下降合计 $42\,246$，加上 $4\,034$ 次单位移动，正好是两端的长度差。')
sub('如何保证覆盖所有更大端点')
p(r'用整数筛计算到 $2^{20}$。对偶数 $y\ge2^{20}$，由前页的二项式上界有 $2^{y/3}\le(y+1)y^{\sqrt{y}+D(y)}$。若 $2^j\le y<2^{j+1}$ 且 $D(y)<10\,000$，则')
eq(r'2^j\le 3(j+1)(2^{\lfloor j/2\rfloor+1}+10\,002).',fs=14.75)
p(r'在 $j=20,21$ 验算得到反向严格不等式。$j$ 增加 $2$ 时，左侧变成四倍，右侧不足四倍，故矛盾。奇数仍用单调比较。程序另用阶乘的逐素数估值复查选出的临界乘积。全范围内公式 (12) 的生效起点仍未知。',sz=10.6,leading=18.25,after=7)
d.text(d.L,d.y,'PYTHON','UB',8.3,d.teal,letter=.28)
d.text(d.L+48,d.y,'threshold_examples.py   /   threshold_examples.json','Mono',9.4,d.slate)
move(19)
finish()

start('应用  /  归约核对','另外三个命题也可以从原估计推出','20  二项式的增长、连续三项与连续十二项')
p(r'在核对原题期间，协作平台上出现了另外三条归约 [14]。以下分别证明其中第二个假设。三条证明都能加强归约所需的估计。')
sub('二项式系数中的一次素因子')
p(r'对充分大的 $k$ 和一切 $n>k^2$，第 4 页的估计应用于 $(n-k,n]$，给出至少 $k/5$ 个不同的一次素因子 $p>k$。由于它们均不整除 $k!$，故在 $\binom{n}{k}$ 中也各自恰好出现一次。记其乘积为 $P$，则')
eq(r'F(n-k,k)=k!\binom{n}{k},\qquad P^5\ge(k+1)^k.',fs=15.4)
p(r'因此对每个预先指定的正整数 $C$，充分大后均有 $P>C^k$。比较时只需 $k\ge C^5$。')
sub('把三项估计的底数换成中间项')
p(r'令 $z=t+2$，$R=\mathrm{rad}((z-1)z(z+1))$。第 5 页给出 $t^7<R^4$。现在对同一个等式 $(z-1)(z+1)+1=z^2$ 改取 $\eta=1/8$，就有')
eq(r'z^{16}\le R^9,\qquad z^{63}<z^{64}\le R^{36},\qquad z^7<R^4.',fs=15.4)
p(r'所以上式对每个充分大的 $t$ 成立。归约只要求在某个固定长度的窗口内找一个合格的三项组，可以把这个长度取为 $1$。')
sub('固定长度的逐项乘积')
p(r'记 $d(x)$ 为 $x$ 的一次素因子乘积，$L(x)=x/\mathrm{rad}(x)$。由 $x\le L(x)^2d(x)$ 及 (7)，对固定正整数 $h,r$ 和充分大的 $m$，有')
eq(r'm^{hr}\le m^{2(r+1)}U^r,\qquad U=\prod_{m<x\le m+h}d(x).',fs=15.6,em=True)
p(r'取 $h=12$ 及 $r=4$，则 $m^{38}\le U^4$。又当 $m\ge 2^{18}$ 时，$(m+12)^{36}\le2^{36}m^{36}\le m^{38}$，故 $U\ge(m+12)^9$。这里 $2^{18}$ 仅用于最后一次比较，(7) 所需的起点仍未定量。')
move(2)
linkrow(14,'Left to Solve · PR 277120 · 三条新归约','由 @bennybuoy 提出。配套程序分别代入原有的第一假设证明和本页给出的第二假设证明。','https://github.com/lefttosolve2/open-math-agents/pull/277120')
aside('Center137.lean   /   Consequences137.lean   /   check_children.py')
finish()


start('显式证明  /  一个充分长度','把“充分大”换成只含整数的界','21  用有效 ABC 控制高度，再消去长度中的对数')
p(r'设 $k\ge1$。以下八页给出显式起点，不需给素数定理的余项指定常数。先定出一个与 $k$ 无关的常数。只对它做大小比较，不展开它的十进制表示。')
eq(r'U=2^{576000},\qquad V=2^{U^{50}},\qquad H=2^{V^3},\qquad B=3^H.',fs=16.1,em=True)
p(r'在有效 ABC [15,16] 中取 $\eta=1/9$，则 $\lceil64000/\eta\rceil=576000$。对互素正整数 $a+b=c$，若 $c\ge B$，则 $\log c\ge H$。由 $(8/9)\log c<\log\mathrm{rad}(abc)$ 得')
eq(r'c^{64}\le\mathrm{rad}(abc)^{72}.',15,fs=15.6)
sub('七项法所需的两个范围')
p(r'先把第 2 页的误差估计用于 $b\ge2^{34}$。记 $s=\lfloor\sqrt{1024b}\rfloor$。存在整数 $j\ge6$ 使 $b<2^j$ 且 $32j(s+1)\le b$。当 $b<2^{36}$ 时，取 $j=36$ 并用 $s+1\le2^{23}$。其余情况对 $\lfloor b/4\rfloor$ 用归纳假设。把旧的 $j$ 加二，$s+1$ 至多变为原来的三倍，且 $3(j+2)\le4j$。所以 $b^{32(s+1)}<2^b$。')
p(r'因此当 $m>0$、$m+n\le n^2$ 时，第 3 页的证明只需 $n\ge2^{35}$ 和 $n^{64k}\le2^n$。在 $4(m+n)\le n^2$ 中，素数自然分属不同项。')
p(r'若 $m+n\ge B$、$n\ge61280$ 且 $n^2<4(m+n)$，则 $m\ge n$、$2m\ge B$、$n^2\le8m$。第 4 页的恒等式中，$2x\ge B$ 给出 $x\ge2^{2048}$ 和 $34560c\ge x^6\ge69120x$。故 $c\ge B$。代入 (15) 得')
eq(r'x^{384}\le34560^{64}432^{72}Z(x)^{72}\le xZ(x)^{72}.',fs=14.8)
p(r'沿用第 9 页的 $P,w$。因 $32768^{126}\le m$，对 $n-10$ 个起点连乘，有')
eq(r'm^{383(n-10)}\le P^{504}\le(32768^n m^{3n+2w})^{126}\le m^{379n+252w}.',fs=15)
p(r'所以 $4n-3830\le252w$，给出 $w\ge n/64$。令 $d=64k$，$j=\lceil\log_2 d\rceil$。由 $2j+1\le2^j$ 归纳得 $q\ge2j$ 时 $d(q+1)\le2^q$。取 $q=\lfloor n/d\rfloor$ 得到')
eq(r'n\ge N_1(k)=\max(B,128k\lceil\log_2(64k)\rceil)\quad\Longrightarrow\quad n^{64k}\le2^n.',fs=14.75,em=True)
aside('ExplicitLow137.lean   /   ExplicitHigh137.lean   /   Effective137.lean')
finish()

d.gap=0.96
start('显式证明  /  例外范围','如果短区间有反例，它能有多大','22  限制右端点，再同时限制任意个数下的起点和长度')
p(r'若正整数的每个素因子都至少出现两次，就称它为 powerful 数。对 $m\ge0$，有')
eq(r'n\ge3,\qquad S(m,n)=0\qquad\Longrightarrow\qquad m+n<B.',16,fs=16.1,em=True)
p(r'先取 $2t\ge B$、$2^{12n}\le t$。令 $z=t+2$，$R=\mathrm{rad}((z-1)z(z+1))$。由 (15) 和 $(z-1)(z+1)+1=z^2$ 得 $z^{128}\le R^{72}$。若三项中都没有大于 $n$ 的一次素因子，则每项的一次素因子乘积至多为 $4^n$。于是')
eq(r'R^2\le z^3 4^{3n},\quad R^4\le z^6 2^{12n}\le z^7,\quad z^{128}\le z^{126}.',fs=15.2)
p(r'矛盾。若 $m+n\ge B$ 且 $3\le n\le2^{35}$，则可取 $t=m$，因为 $2^{2^{40}}\le B$。更长的区间用第 22 页的两个范围，取 $k=1$。若 $m=0$ 则用 $F(0,n)=F(1,n-1)$。')
sub('任意固定的正整数 k')
p(r'用 $\mathcal{T}(s)$ 表示把 $B$ 中的 $576000$ 换成 $s$。对 $r\ge2$，令 $L_r=\mathcal{T}(64000(r+1))$。同理 $c>L_r$ 给出 $c^r\le\mathrm{rad}(abc)^{r+1}$。给定 $D,j\ge1$，令 $r=4j$，取')
eq(r'P(D,j)=\max\{D L_r+1,\ D^rD^{r+1}4^{r+1},\ D,\ 2^j\}.',fs=15.1)
p(r'若 $m\ge P(D,j)$、$m\le x<y\le m+D$，将 $x+(y-x)=y$ 约去公因子后有 $m\le Dc$。令 $L(x)=x/\mathrm{rad}(x)$，$T=L(x)L(y)$，则')
eq(r'm^rT^r\le D^rD^{r+1}(xy)^{r+1}\le m^2 m^{2(r+1)}=m^r(m^{j+1})^4.',fs=14.65)
p(r'所以 $T^j\le m^{j+1}$，对至多两点都成立。对三点 $x,y,z$ 用第 11 页的变换，新的下端至少为 $m-D^D$，直径至多为 $2D^D$。取 $j=6D$ 和')
eq(r'Q(D)=\max\{P(2D^D,6D)+D^D+1,\ D,\ 2^{D(6D+1)}\}.',fs=14.65)
p(r'则 $m\ge Q(D)$ 给出 $(L(x)L(y)L(z))^3\le m^4$。令 $d_k=\max(2^{35},128k\lceil\log_2(64k)\rceil)$。若 $n\ge k+2$，分属不同项的要求一旦失败，必有')
eq(r'm<M_k=\max\{B,Q(k+2),4^{9d_k}+1\},\qquad n\le N_1(k).',fs=14.85,em=True)
p(r'事实上 $m\ge M_k$ 时，$n\ge d_k$ 用前页估计。否则前 $k+2$ 项若有三项缺少大于 $n$ 的一次素因子，(8) 给出 $m^9\le m^8 4^{9n}<m^9$。',sz=10.8,leading=18.6)
aside('ExplicitPair137.lean   /   ExplicitFrontier137.lean')
finish()


d.gap=1
start('显式证明  /  素数估计','周期 420 的四张取整系数表','23  把素数计数与四个阶乘对数的线性组合联系起来')
p(r'如何在一个给定的长度上证明第 1 页的精确最小值？关键是比较两个不同大小的半区间。只要能把它们的权重分别夹在 $0.398x$ 与 $0.590x$ 之间，便可利用 $1.5\times0.398>0.590$。')
sub('先在 420 个余数上检验')
p(r'每行给出一组整数 $c_d$，表头为 $420$ 的正因数 $d$。空白处为零。表名 $U,V$ 与第 22 页的常数无关。',after=11)
import prime_weights
wt=vars(prime_weights)
def coeff_table():
    ds=[h for h in range(1,421) if 420%h==0]
    left=d.L+25
    dx=(d.lineW-25)/len(ds)
    d.box(d.L,d.y-6,d.lineW,20,d.light)
    d.text(d.L+9,d.y,'d','LB',10.3,d.teal,'center')
    for j,h in enumerate(ds):
        d.text(left+(j+.5)*dx,d.y,str(h),'UB',8.3,d.teal,'center')
    move(20.5)
    for tag in 'LUGV':
        row=dict(wt[tag])
        d.text(d.L+9,d.y,tag,'LB',10.8,d.black,'center')
        for j,h in enumerate(ds):
            if h in row:
                c=row[h]
                d.text(left+(j+.5)*dx,d.y,str(c),'UB',9.7,d.red if c<0 else d.teal,'center')
        d.bar(d.L,d.R,d.y-6,d.rule,.48)
        move(20.1)
    move(4)
coeff_table()
p(r'对每行 $A$，有 $\sum c_d/d=0$ 及 $\sum|c_d|\le32$。定义')
eq(r'w_A(q)=\sum_d c_d\lfloor q/d\rfloor,\qquad V_A(x)=\sum_d c_d\log(\lfloor x/d\rfloor!).',fs=15)
p(r'于是 $w_A(q+420)=w_A(q)$。把 $0\le q<420$ 逐个代入得到下式，方括号表示命题的真假值 $1$ 或 $0$。系数的选择借助了线性优化，检验仅需整数运算。')
eq(r'w_L(q)\le2[q=1],\quad w_U(q)\ge[q=1],\quad [1\le q\le5]\le w_G(q)\le1,\quad w_V(q)\ge[q>0].',fs=13.5)
sub('不能漏掉下一周期的首项')
p(r'推广到任意非负 $q$，下界表 $L$ 的右侧要加 $2[q>420]$，因为商为 $421$ 时首项再次出现。上界表 $V$ 的右侧要减 $[q\ge420]$。其余不等式保持成立。')
p(r'记 $\Lambda$ 为冯·曼戈尔特函数，$\psi$ 为其求和函数。交换有限求和，可得')
eq(r'\log b=\sum_{j\mid b}\Lambda(j),\qquad V_A(x)=\sum_{1\le j\le x}\Lambda(j)w_A(\lfloor x/j\rfloor).',fs=14.4,bottom=5)
eq(r'\frac{V_L(x)}{2}-\psi(\lfloor x/421\rfloor)\le\psi(x)-\psi(\lfloor x/2\rfloor)\le V_U(x).',17,fs=14.9,em=True)
eq(r'\psi(x)-\psi(\lfloor x/6\rfloor)\le V_G(x)\le\psi(x)\le V_V(x)+\psi(\lfloor x/420\rfloor).',fs=14.5)
aside('Quotient137.lean   /   Weights137.lean   /   Table420.lean   /   Bands420.lean')
finish()

d.gap=0.975
start('显式证明  /  误差控制','把阶乘对数变成素数权重','24  主项常数、向下取整的误差与高次素数幂')
p(r'设整数 $x\ge10^{40}$。将 $420C_A$ 按 $\log2,\log3,\log5,\log7$ 展开，系数如下表所示。这里 $C_A=-\sum_d c_d(\log d)/d$，最后一列给出 $10^6 C_A$ 的严格界。',after=11)
def constants():
    xx=[20,86,157,230,302,407]
    data=[('表','log 2','log 3','log 5','log 7','常数区间'),
          ('L','278','168','35','-49','(805339, 805340)'),
          ('U','192','96','-20','21','(588634, 588635)'),
          ('G','196','126','70','0','(921292, 921293)'),
          ('V','192','123','70','35','(1069002, 1069003)')]
    for ix,row in enumerate(data):
        if ix==0:d.box(d.L,d.y-6,d.lineW,20,d.light)
        for j,t in enumerate(row):
            d.text(d.L+xx[j],d.y,t,('CB' if j in [0,5] else 'UB') if ix==0 else ('LB' if j==0 else 'LN'),
                   9.7 if ix==0 else 11.15,d.teal if ix==0 or j==0 else d.ink,'center')
        d.bar(d.L,d.R,d.y-6,d.rule,.5)
        move(20)
    move(3)
constants()
p(r'独立程序取 $z=(p-1)/(p+1)$，用双曲反正切级数和几何级数余项核对上表。')
eq(r'0<\log p-2\sum_{j=0}^{71}\frac{z^{2j+1}}{2j+1}\le\frac{2z^{145}}{145(1-z^2)}.',fs=14.6,bottom=6)
p(r'Lean 只需较松的界。前三个对数用有理数夹住，另用 $7^{16}\le2^{45}$ 得 $\log7\le1.95$。')
eq(r'C_L\ge0.804,\quad C_U\le0.589,\quad 0.9211\le C_G\le0.922,\quad C_V\le1.070.',fs=14.55)
sub('控制每一处误差')
p(r'令 $f(t)=t\log t-t$。对相邻整数利用 $f(s)+(t-s)\log s\le f(t)$ 并求和，得 $f(b)+1\le\log b!\le f(b)+1+\log b$。又 $0\le f(x/d)-f(\lfloor x/d\rfloor)\le\log x$。代入可得')
eq(r'|V_A(x)-C_A x|\le32(1+\log x)\le10^{-6}x.',fs=15.3)
p(r'事实上 $t=x^{1/4}\ge10^{10}$，用 $\log x\le4(t-1)$ 可知 $1+\log x$ 与 $\sqrt{x}\log x$ 都不超过 $10^{-8}x$。对于 $1\le b\le x$，高次素数幂的底数至多为 $\sqrt{b}$，每个底数贡献至多 $\log b$，所以 $0\le\psi(b)-\theta(b)\le10^{-7}x$。')
p(r'现在用 $\theta(b)\le b\log4\le1.387b$ 估计第 24 页三个小尾项。例如 (17) 的下界系数至少为 $(0.804-10^{-6})/2-1.387/421-2\cdot10^{-7}>0.398$。由此得到')
eq(r'0.398x\le\theta(x)-\theta(\lfloor x/2\rfloor)\le0.590x.',18,fs=15.7,em=True)
eq(r'0.921x\le\theta(x)\le1.075x.',19,fs=15.7)
aside('Burn420.lean   /   Theta420.lean   /   prime_weights.py')
finish()


d.gap=1
start('显式证明  /  大小比较','为什么离原点较远的区间不能更差','25  同一尺度上分开三个常数 0.596、0.597 和 0.600')
p(r'先只假定 $n\ge10^{48}$ 且 $\log n\ge10000$。目标是比较长为 $n$ 的各段。对于靠近原点的起点，计数正好等于某个半区间里的素数个数。')
sub('靠近原点与远处的半区间')
p(r'令 $n\le y\le1.01n$ 且 $u\ge1.5n$。式 (18) 给出 $0.9999D(y)\log n\le0.590y$ 和 $0.398u\le D(u)\log u$。第一式用到了 $\log(y/2)\ge0.9999\log n$。于是')
eq(r'D(y)\log n\le0.596n,\qquad D(u)>D(y).',20,fs=15.75,em=True)
p(r'证明第二个结论时不能直接把 $\log u$ 换成 $\log n$。用 $\log u-\log n\le u/n-1$ 得')
eq(r'0.398u\log n-0.596n\log u\ge(0.398u-0.596n)\log n-0.596(u-n)>0.',fs=14.1)
p(r'末式关于 $u$ 递增。代入 $u=1.5n$ 后，$0.398\times1.5=0.597$，正好留下所需的余量。')
sub('右端点介于二倍长度与长度平方之间')
p(r'设 $2n\le Y=m+n\le n^2$。记 $t$ 为 $\binom{Y}{n}$ 中大于 $n$ 的不同素因子个数，$s=\lfloor\sqrt{1024n}\rfloor$、$T=\min(n,\lfloor Y/3\rfloor)$、$r=Y/(2n)$。照第 2 页的分解，保留素数连乘积。当 $Y\le1024n$ 时取 $e=1$，否则取 $e=4$。于是')
eq(r'n(\log4+\log r)\le\log n+(t+s)\log Y+e\theta(T).',fs=15.25)
p(r'在第一种范围，先只用 $\theta(T)\le1.16T$。若 $1\le r\le1.5$，由对数凹性和 $\log(3/2)>0.4$ 得 $\log r\ge0.8(r-1)$。又 $T\le2nr/3$，所以')
eq(r'\log4+\log r-1.16T/n\ge0.61.',fs=15.3)
p(r'若 $r>1.5$，由 $T\le n$ 得到同一结论。第二种范围有 $\log4+\log r\ge11\log2>7$，而 $4\theta(T)\le4.64n$，因此可以留下 $2n$。')
p(r'两种范围都有 $\log n+s\log Y\le\log n+64\sqrt{n}\log n\le0.001n$。再分别代入 $\log Y\le1.001\log n$ 和 $\log Y\le2\log n$，即得')
eq(r'S(m,n)\log n\ge t\log n\ge0.600n.',21,fs=15.8,em=True)
aside('PrimeRange137.lean   /   Refined137.lean   /   ExplicitTail137.lean')
finish()

start('显式证明  /  最优性','精确最小值从何时开始成立','26  固定长度的充要条件与二进制对数界')
p(r'现在取 $n\ge B$。第 26 页的数值条件均满足。对于 $100a\le n$，以下三件事等价。')
p(r'一、对一切 $m\ge a$ 都有 $S(m,n)\ge k$。',after=2)
p(r'二、拉马努金素数满足 $R_k\le a+n$，约定 $R_0=1$。',after=2)
p(r'三、对一切 $m\ge a$ 都有 $k$ 个分属不同项的一次素因子。',after=8)
p(r'由一推二，任取 $u\ge a+n$，设 $m=u-n$。若 $2m\le n$，则 $D(u)=S(m,n)\ge k$。否则 $u>1.5n$，由 (20) 得 $D(u)>D(a+n)=S(a,n)\ge k$。')
p(r'由二推三，先有 $k\le D(a+n)$。在 $4(m+n)\le n^2$ 时，若 $m\le n$，则 $S(m,n)\ge D(m+n)\ge k$。若 $m\ge n$，由 (20)、(21) 得 $S(m,n)>D(a+n)$。这两种情形都自动分属不同项。其余情形由第 22 页有至少 $n/64$ 个位置，而 $k\log n\le0.596n$。')
p(r'三显然推出一。按 $k$ 计数便得到精确最小值。')
eq(r'n\ge B,\quad 100a\le n\qquad\Longrightarrow\qquad W_a^*(n)=\pi_R(a+n).',22,fs=15.7,em=True)
p(r'特别地 $a=1$ 和 $a=0$ 给出第 1 页的两种公式。若 $R_k>B$，原题最优长度为 $R_k-1$，允许零偏移时最优长度为 $R_k$。在前一长度取 $m=a$，恰有 $k-1$ 个合格素数。')
sub('只用 k 表达的较短充分长度')
p(r'若 $n\ge10^{40}$ 且 $k\log n\le0.398n$，用 (18) 和 $u/\log u$ 的单调性，对每个 $u\ge n$ 均有 $D(u)\ge0.398u/\log u\ge k$，所以 $R_k\le n$。')
p(r'对 $k\ge1$ 取 $j=\lceil\log_2 k\rceil$。若 $n\ge\max(10^{40},2kj)$，则 $128k\le n$。这在 $j\ge64$ 时直接成立，其余用 $128\cdot2^{64}<10^{40}$。于是 $\log(n/(128k))\le n/(128k)-1$ 给出')
eq(r'k\log n\le k(j+7)\log2+n/128-k\le n((1/2+7/128)\log2+1/128)<0.398n.',fs=14.1)
p(r'结合 (22) 取 $a=0$，下述长度对所有起点都够，还可以要求分属不同项。')
eq(r'R_k\le\max(10^{40},2kj),\qquad N(k)=\max(B,2k\lceil\log_2 k\rceil).',23,fs=15.25,em=True)
aside('ExplicitMinimum137.lean   /   ExplicitRam137.lean   /   ExplicitThreshold433.lean')
finish()


d.gap=0.97
start('显式证明  /  远处区间','三段素数可以提高多少下界','27  只要求从某个长度起始终合格时，起点可以移得更远')
p(r'设 $n\ge B$。把 (21) 中的 $0.600$ 提高到超过 $1.5\times0.590$，就能放宽偏移限制。以下设 $m\ge n$ 且 $Y=m+n\le n^2$。我们证明')
eq(r'S(m,n)\log n\ge0.89n.',24,fs=16.15,em=True)
p(r'在 $Y\le18n/5$ 时，以下各段内的素数对数至多为 $\log(4n)\le1.001\log n$。它们的权重之和记为 $A$。直接使用 (19)，并为向下取整留下误差。')
sub('先取两段素数')
eq(r'n\le m\le2n,\qquad p\in(m,Y]\ \cup\ (Y/3,Y/2].',fs=15.3)
p(r'第一类素数只通过 $p$ 自身出现，第二类只通过 $2p$ 出现。后一类有 $p\le Y/2\le m$，$2p>2Y/3\ge m$，且 $3p>Y$。加权后有')
eq(r'A\ge0.921(3Y/2)-1.075(m+Y/3)-1\ge0.9195n-1.',fs=15)
sub('再加入仅以三倍出现的素数')
p(r'若 $2n\le m\le13n/5$，取下列三段中的素数。')
eq(r'(m,Y],\qquad (m/2,Y/2],\qquad (Y/4,Y/3].',fs=16.35,em=True)
p(r'中间一段有 $3p>3m/2\ge Y$。最后一段有 $2p\le m<3p\le Y<4p$，又 $p>3$。各自只出现一次的倍数依次为 $p,2p,3p$。所以')
eq(r'A\ge0.921(11Y/6)-1.075(3m/2+Y/4)-2\ge0.9186n-2.',fs=14.7)
sub('再往后用二项式系数')
p(r'若 $18n/5\le Y\le1024n$，则第 26 页的 $T=n$、$r\ge9/5$，所以 $\log4+\log r\ge1.973$。使用 $\theta(n)\le1.075n$，再扣去 $0.001n$ 的误差后，有')
eq(r't\log n\ge(0.897/1.001)n>0.89n.',fs=15.85)
p(r'更大的 $Y\le n^2$ 仍有 $2n$ 余量。故 $m\ge n$、$k\log n\le0.89n$ 时，有 $k$ 个分属不同项的一次素因子。若 $4Y\le n^2$ 用 (24) 和分离性，否则用第 22 页的 $n/64$ 个位置。')
aside('Theta420.lean   /   Outer420.lean')
finish()

d.gap=1
start('显式证明  /  第一次变化','起点移动时怎样判断门槛','28  不同长度和不同起点的量词如何交换')
p(r'记 $\mathcal{A}(a,n,k)$ 表示对一切 $t\ge n$ 及 $m\ge a$，都有 $S(m,t)\ge k$。令 $N_a(k)$ 为使它成立的最小长度。这里的结论对要求分属不同项的版本也成立。')
sub('用一个偏移量作全称检验')
p(r'沿用第 16 页的 $E_a$ 和 $T_k(a)$。设 $n\ge B$、$a\le n$ 且 $k\log n\le0.89n$。此时')
eq(r'\mathcal{A}(a,n,k)\qquad\Longleftrightarrow\qquad T_k(a)\le a+n.',25,fs=16,em=True)
p(r'必要性取 $m=a$，由 (11) 遍历全部 $a+t\ge a+n$。反过来，若 $a\le m\le t$，由 $E_m(m+t)\ge E_a(m+t)$ 和 (11) 得到结论，分离性自动成立。若 $m\ge t$，注意 $k\log t\le0.89t$，用第 28 页即可。')
p(r'若 $n\ge B$ 且 $2a\le n$，则对任意 $k$，左边等价于 $R_k\le a+n$。必要性取 $m=a$，用 $S(a,t)=D(a+t)$。反过来 $k\le D(a+n)$，由 (18) 有')
eq(r'0.9999k\log n\le0.590(a+n)\le0.885n.',fs=15.4)
p(r'所以可用 (25) 和 $T_k(a)\le R_k$。再在前一个长度取 $m=a$，由 $D(R_k-1)=k-1$，即得')
eq(r'k>0,\quad3a<R_k,\quad B+a\le R_k\qquad\Longrightarrow\qquad N_a(k)=R_k-a.',26,fs=14.8,em=True)
sub('把检验推进到三分之一以外')
p(r'若 $R_k\ge2B$ 且 $200a\le67R_k$，取 $n=R_k-a-1$。此时 $B\le n$，$a\le n$ 且 $200R_k\le301n$。在 $R_k$ 处使用 (18) 和 $D(R_k)=k$ 得')
eq(r'0.9999\,k\log n\le0.590R_k\le0.590(301/200)n<0.9999\times0.89n.',fs=14.75)
p(r'所以在 $n,n+1$ 处均可用 (25)。后者必够，前者不够的充要条件是  $T_k(a)=R_k$。由第 16 页的判据，记 $P_k$ 为满足 $3p\ge R_k$ 的最小素数，则')
eq(r'N_a(k)=R_k-a\qquad\Longleftrightarrow\qquad a<P_k.',fs=16.1)
p(r'这一显式判据只覆盖上述范围。第 17 页较宽的渐近范围仍需充分大的下标。',sz=10.65,leading=18,color=d.slate)
aside('Edge420.lean   /   ExplicitRoutes.lean')
finish()


d.gap=0.98
start('证明四  /  二项式系数','用两个二项式系数代替细分估计','29  先证明一个对上端点没有限制的大素因子下界')
p(r'令 $Y=m+n$，$S$ 为从 $m+1$ 到 $Y$ 的连乘积中指数恰为 $1$ 的素数个数。对所有充分大的 $n$，给定任意 $m\ge1$ 和 $k\ge0$，我们证明')
eq(r'n^{64k}\le2^n\qquad\Longrightarrow\qquad S\ge k.',fs=16.2,em=True)
sub('第一步  /  初等素数估计')
p(r'只对素数 $p$ 求和，记 $\theta(x)=\sum_{p\le x}\log p$。任取正整数 $h$，有')
eq(r'\prod_{h<p\le6h}p\quad\mid\quad\binom{6h}{3h}\binom{3h}{h}=\frac{(6h)!}{(3h)!(2h)!h!}\le2^{9h}.',fs=15.65,top=6)
p(r'事实上，每个素数幂的阶乘估值差都非负。对 $h<p\le6h$ 的一次幂，令 $q=\lfloor6h/p\rfloor$，则 $1\le q\le5$，贡献为 $q-\lfloor q/2\rfloor-\lfloor q/3\rfloor\ge1$。两个二项式系数分别至多为 $2^{6h}$ 和 $2^{3h}$。')
p(r'用归纳法可证 $\theta(h)\le h\log4$。当 $h=2v+1$ 时，$(v+1,2v+1]$ 中素数之积整除 $\binom{2v+1}{v}\le2^{2v}$。偶数 $h>2$ 不是素数。故 $\theta(6h)\le11h\log2$。')
p(r'取 $h=\lceil x/6\rceil$。将不超过 $x/(\log x)^2$ 的素数直接按整数计数。其余素数每个权重至少为 $\log x-2\log\log x$。于是')
eq(r'\pi(x)\log x\le\left(\frac{11}{6}\log2+o(1)\right)x.',27,fs=15.8)
sub('第二步  /  先数大素因子，再看它能否重复')
p(r'任取 $Y\ge2b$。记 $t$ 为 $\binom{Y}{b}$ 中大于 $b$ 的不同素因子个数。每个 $p^j\le Y$ 对二项式系数中 $p$ 的估值至多贡献一，故整个 $p$ 部分至多为 $Y$。逐项比较得')
eq(r'Y^{\pi(b)+t}\ge\binom{Y}{b}\ge\left(\frac{Y}{2b}\right)^b\binom{2b}{b}\ge\left(\frac{Y}{2b}\right)^b\frac{4^b}{2b+1}.',fs=15.9)
p(r'若 $\pi(b)+t\le b$，用 $Y\ge2b$ 移项即得 $(2b)^{\pi(b)+t}\ge4^b/(2b+1)$。否则此式直接成立。由 (27)，$t\log b\ge((\log2)/6-o(1))b$，误差与 $Y$ 无关。')
p(r'若 $Y\le n^2$，取 $b=\min(n,\lfloor Y/2\rfloor)$。此时 $b\ge n/2$，对充分大的 $n$ 有 $Y\le b^2$。所数的素数都整除最后 $b$ 项之一，且 $p^2>Y$。又 $p>n$ 或 $p>Y/2$，故没有第二个倍数。所以 $S\ge t\ge n\log2/(64\log n)$。')
aside('SixRatio137.lean   /   ChooseBound.lean   /   ChooseMany.lean')
finish()

start('证明四  /  五个平移项','一个四次恒等式处理其余起点','30  利用 ABC 中的有限例外，同时排除一切过高的反例')
p(r'余下 $Y=m+n>n^2$。此时 $m\ge n$ 且 $n^2\le2m$。记 $R(x)$ 为 $x$ 的不同素因子之积，$w$ 为含有大于 $n$ 的一次素因子的项数。这样的素数只出现在一项中，故 $S\ge w$。')
sub('第三步  /  小素数的总贡献')
p(r'写 $P$ 为所有项的根基之积，$p\parallel x$ 表示 $p$ 在 $x$ 中恰出现一次。逐个素数比较指数，就有')
eq(r'P=\prod_{m<x\le Y}R(x),\qquad R(x)^2\le x\prod_{p\parallel x}p.',fs=15.35)
p(r'$p\le n$ 时，至多有 $\lfloor n/p\rfloor+1$ 项被 $p$ 整除。由前页的素数连乘积界和阶乘估值，这些素数的总贡献至多为 $4^n n!$。大于 $n$ 的一次素因子在每个合格位置的乘积至多为 $2m$。故用 $n^2\le2m$ 及 $w\le n$ 得')
eq(r'P^2\le(2m)^n4^n n!(2m)^w,\qquad P^4\le8192^n m^{3n+2w}.',fs=15.4)
sub('第四步  /  只用五个位置')
p(r'写出如下恒等式。令 $A,B,C$ 依次为左侧第一项、第二项和右侧。')
eq(r'x(x+4)^3+16(x+3)=(x+2)^3(x+6).',28,fs=17.05,em=True)
p(r'由 $A+3=(x+3)(x^3+9x^2+21x+1)$ 得到 $g=\gcd(A,B)$ 整除 $48$。所以本原三元组 $(a,b,c)=(A,B,C)/g$ 满足 $c\ge x^4/48$。令 $Z(x)$ 为 $x,x+2,x+3,x+4,x+6$ 的根基之积，则 $R(abc)\le16 Z(x)$。')
p(r'在整数 ABC [2] 中取 $\varepsilon=1/39$。只有有限多个本原等式 $a+b=c$ 违反 $c^{39}\le R(abc)^{40}$。因 $c\ge x^4/48$，对所有充分大的 $x$ 都有')
eq(r'x^{156}\le48^{39}16^{40}Z(x)^{40}\le xZ(x)^{40}.',fs=15.3)
p(r'对 $m<x\le m+n-6$ 连乘。每一组固定的平移所得的根基之积都至多为 $P$。又 $m\ge n$，当 $n$ 充分大时可令 $8192^{50}\le m$。于是')
eq(r'm^{155(n-6)}\le P^{200}\le m^{151n+100w},\qquad4n-930\le100w.',29,fs=15.1,em=True)
p(r'故 $w\ge n/32$。另一方面 $n^{64k}\le2^n$ 给出 $k\le n/64$。这就证明了 $S\ge k$。固定 $k$ 后，因 $\log n=o(n)$，该条件最终成立。从合格素数中任选 $k$ 个即可。')
aside('Five137.lean   /   Five433.lean   /   Rows.lean')
finish()

d.gap=1
