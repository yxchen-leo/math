from pathlib import Path
import io
from pypdf import PdfReader, PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
here=Path(__file__).resolve().parent
d=here
dest=here/'build'/'SharpTrace.pdf'
dest.parent.mkdir(parents=True,exist_ok=True)
orig=PdfReader(d/'SharpTrace.pdf')
assert len(orig.pages)==4
writer=PdfWriter()
ink=HexColor('#133F5D')
teal=HexColor('#04746F')
pale=HexColor('#AACAC8')
for k,page in enumerate(orig.pages,1):
    w,h=float(page.mediabox.width),float(page.mediabox.height)
    margin=65.2
    b=io.BytesIO()
    c=canvas.Canvas(b,pagesize=(w,h),pageCompression=1)
    c.setFillColor(teal)
    c.rect(margin,h-40,3,8,stroke=0,fill=1)
    c.setFont('Helvetica-Bold',8.3)
    c.drawString(margin+9,h-39.1,'MATRIX ANALYSIS')
    c.setFillColor(ink)
    c.setFont('Helvetica',8.3)
    c.drawRightString(w-margin,h-39.1,'MATHOVERFLOW  431996     /     14 DECEMBER 2026')
    c.setStrokeColor(pale)
    c.setLineWidth(0.6)
    c.line(margin,h-48,w-margin,h-48)
    c.line(margin,44,w-margin,44)
    c.setFont('Helvetica',8.3)
    c.drawString(margin,30,'A sharp trace inequality for positive semidefinite matrices')
    c.setFont('Helvetica-Bold',8.5)
    c.setFillColor(teal)
    c.drawRightString(w-margin,30,f'{k}   /   4')
    c.save()
    b.seek(0)
    page.merge_page(PdfReader(b).pages[0])
    writer.add_page(page)
writer.add_metadata({'/Title':'A sharp trace inequality for positive semidefinite matrices',
    '/Subject':'MathOverflow 431996. Optimal constant and equality in the noncommutative case.',
    '/Author':'yxchen-leo, with OpenAI Codex (GPT-6)','/Keywords':'resolvents, trace inequalities, matrix powers'})
with dest.open('wb') as f:writer.write(f)
r=PdfReader(dest)
print(dest, dest.stat().st_size)
print('lengths',[len(p.extract_text()) for p in r.pages])
print('links',[o.get_object().get('/A',{}).get('/URI','') for o in r.pages[-1].get('/Annots',[])])
