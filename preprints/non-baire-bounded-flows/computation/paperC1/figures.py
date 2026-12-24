"""Vector diagrams for the article. Requires reportlab. No external assets."""
from math import atan2, pi, sin, cos
from pathlib import Path
import reportlab
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

dst = Path(__file__).resolve().parent
for name in ["Vera", "VeraIt", "VeraBd"]:
    pdfmetrics.registerFont(TTFont(name, str(Path(reportlab.__file__).parent / "fonts" / (name + ".ttf"))))
ink, teal, red, grey, faint = (HexColor(s) for s in
    ["#182C44", "#006C72", "#A53B25", "#415D73", "#CFDBE1"])


def start(name, h):
    global c
    c = Canvas(str(dst / (name + '.pdf')), pagesize=(500, h),
               invariant=1, pageCompression=1, initialFontName='Vera')
    c.setAuthor("Mathematical illustrations")
    c.setTitle(name)
    c.setLineCap(1)


def label(x, y, s, size=11.5, color=ink, font="Vera", align="center"):
    c.setFont(font, size)
    c.setFillColor(color)
    getattr(c, dict(right="drawRightString", left="drawString",
                    center="drawCentredString")[align])(x, y, s)


def line(x, y, u, v, color=ink, width=1):
    c.setLineWidth(width)
    c.setStrokeColor(color)
    c.line(x, y, u, v)


def head(x, y, angle, color=ink):
    for a in [angle-.42, angle+.42]:
        line(x, y, x-5.7*cos(a), y-5.7*sin(a), color, 1.4)


def arrow(x, y, u, v, color=ink):
    line(x, y, u, v, color, 1.2)
    head(u, v, atan2(v-y, u-x), color)


def sub(x, y, s, text, color):
    label(x-4, y, s, 14.5, color, "VeraIt")
    label(x+2, y-4, text, 9, color, "VeraIt", "left")


def section(x, s, text, color):
    c.setFillColor(HexColor("#F3F7F9"))
    c.setStrokeColor(color)
    c.setLineWidth(1.15)
    c.roundRect(x-23, 26, 46, 28, 5, fill=1)
    sub(x, 35, s, text, color)


def loop(x, color, reverse=False):
    c.setLineWidth(1.1)
    c.setStrokeColor(color)
    c.bezier(x-9, 54, x-33, 91, x+33, 91, x+9, 54)
    head(x+9, 54, atan2(-37, -24), color)
    label(x, 67, 'D', 11, color, 'VeraIt')
    if reverse:
        label(x+8, 72, '-1', 7.4, color, 'Vera')


def chain():
    start('links', 97)
    for x, s, t, color, note in [
            (34, 'P', 'i', ink, 'return'),
            (143, 'A', 'i', teal, 'two inputs'),
            (250, 'T', 'i', grey, 'section'),
            (357, 'B', 'i', red, 'two outputs'),
            (463, 'P', 'i+1', ink, 'return')]:
        section(x, s, t, color)
        if s == 'P':
            loop(x, color)
        label(x, 6, note, 11.5, color)
    for s in [-1, 1]:
        y = 40 + 8*s
        arrow(59, y, 118, y, teal)
        arrow(382, y, 438, y, red)
        if s > 0:
            label(90, 56, '+', 14, teal)
            label(410, 56, '+', 14, red)
        else:
            label(90, 15, '−', 14, teal)
            label(410, 15, '−', 14, red)
    arrow(168, 40, 225, 40, teal)
    arrow(275, 40, 332, 40, red)
    label(250, 75, 'exchange transverse coordinates', 11.7, grey)
    line(250, 68, 250, 56, faint, 1.35)
    c.save()


def dot(x, y, col, r=4, fill='#FFFFFF'):
    c.setStrokeColor(col)
    c.setFillColor(HexColor(fill) if isinstance(fill, str) else fill)
    c.setLineWidth(1.65)
    c.circle(x, y, r, fill=1)


def gaps():
    start('gaps', 194)
    for x, text in [(114, 'Reference flight'), (381, 'After translation')]:
        label(x, 177, text, 13.5, ink, 'VeraBd')
        for s in [-1,1]:
            for k in [0,1]:
                if not k and x == 381:
                    continue
                if x == 381:
                    continue
                c.setFillColor(HexColor('#DCF1EE' if k == 0 else '#FFE7DB'))
                p=c.beginPath()
                p.moveTo(x,94)
                for z in [-1,1]:
                    a,b=(83*s,14*z) if k==0 else (13*z,62*s)
                    p.lineTo(x+a,94+b)
                p.close()
                c.drawPath(p, fill=1,stroke=0)
    line(247, 18, 247, 168, faint)
    line(31,94,197,94,teal,2.2)
    line(114,32,114,156,red,2.2)
    dot(114,94,ink,5)
    label(146,108,'p = q',11,ink,'VeraIt')
    label(207,90,'H',14,teal,'VeraIt')
    label(128,150,'V',14,red,'VeraIt')
    label(114,5,'Both flights miss the origin',11.2,grey)
    x,y=381,94
    c.setDash(3,3)
    line(301,94,461,94,faint,1.6)
    c.setDash()
    arrow(376,91,352,74,grey)
    label(354,91,'h',11.3,grey,'VeraIt')
    line(291,70,458,70,teal,2.2)
    line(x,32,x,156,red,2.2)
    dot(x,94,red)
    dot(347,70,teal)
    dot(x,70,ink,3.7,ink)
    label(344,51,'p + h',11.5,teal,'VeraIt')
    label(x+14,101,'q',12.5,red,'VeraIt')
    label(446,79,'H + h',11.8,teal,'VeraIt')
    label(x+14,150,'V',14,red,'VeraIt')
    label(381,5,'A crossing away from both gaps',11.2,grey)
    c.save()


def access():
    start('attainable',169)
    x,y=180,77
    dot(x,y,faint,42,'#F5F9FC')
    label(x,133,'disk avoiding V',12,grey)
    label(x,56,'p',12,teal,'VeraIt')
    dot(x,77,teal,3)
    line(26,77,470,77,teal,1)
    c.setLineWidth(2.7)
    c.setStrokeColor(teal)
    c.bezier(26,81,69,69,112,72,154,85)
    c.bezier(203,69,268,66,399,98,470,73)
    c.setDash(4,3)
    line(154,85,203,69,ink,1.7)
    c.setDash()
    dot(154,85,teal,2.7,teal)
    dot(203,69,teal,2.7,teal)
    c.setStrokeColor(red)
    c.setLineWidth(2.5)
    c.bezier(363,151,336,110,390,62,365,20)
    dot(355.5,119,red,5)
    label(373,118,'q',13,red,'VeraIt')
    label(383,146,'V',14,red,'VeraIt')
    label(68,94,'attainable',12.5,teal)
    label(281,54,'attainable',12.5,teal)
    label(180,11,'artificial join',12,ink)
    arrow(216,24,193,69,grey)
    label(397,39,'genuine',11,ink,'Vera','left')
    label(397,26,'crossing',11,ink,'Vera','left')
    arrow(432,54,371,80,grey)
    c.save()


if __name__ == '__main__':
    chain()
    gaps()
    access()
