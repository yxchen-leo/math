"""Add navigable chapter markers and typeset the running heads."""
import io,re
from pathlib import Path
from pypdf import PdfReader,PdfWriter
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
here=Path(__file__).resolve().parent
papers={
'Spirals':('MO506172','螺线与绕线器能作出哪些数？','FIELD THEORY','MO 116925    /    506172','Constructible numbers, Galois groups and exponential towers','g')}
for key in papers:
    folder,title,area,code,subtitle,pre=papers[key]
    dest=here/'build'/(key+'.pdf')
    dest.parent.mkdir(parents=True,exist_ok=True)
    info=(here/(key+'.tex')).read_text(encoding='utf8')
    sections=[title]+[x+'  '+y for x,y in re.findall(r'\\chapterpage\{([0-9]+)\}\{([^{}]+)\}',info)]
    orig=PdfReader(here/(key+'.pdf'))
    assert len(orig.pages)==len(sections),(len(orig.pages),sections)
    writer=PdfWriter()
    ink=HexColor('#17364C')
    teal=HexColor('#006C65')
    pale=HexColor('#96BDBA')
    for k,page in enumerate(orig.pages,1):
        w,h=float(page.mediabox.width),float(page.mediabox.height)
        margin=64.63
        b=io.BytesIO()
        c=canvas.Canvas(b,pagesize=(w,h),pageCompression=1)
        c.setFillColor(teal)
        c.rect(margin,h-40,3,8,stroke=0,fill=1)
        c.setFont('Helvetica-Bold',8.3)
        c.drawString(margin+9,h-39.1,area)
        c.setFillColor(ink)
        c.setFont('Helvetica',8.3)
        c.drawRightString(w-margin,h-39.1,code+'    /    DECEMBER 2026')
        c.setStrokeColor(pale)
        c.setLineWidth(0.6)
        c.line(margin,h-48,w-margin,h-48)
        c.line(margin,44,w-margin,44)
        c.setFont('Helvetica',8.3)
        c.drawString(margin,30,subtitle)
        c.setFont('Helvetica-Bold',8.5)
        c.setFillColor(teal)
        c.drawRightString(w-margin,30,f'{k:02}   /   {len(sections):02}')
        c.save()
        b.seek(0)
        page.merge_page(PdfReader(b).pages[0])
        writer.add_page(page)
        writer.add_outline_item(sections[k-1],k-1)
    writer.add_metadata({'/Title':title,'/Subject':subtitle,'/Author':'OpenAI Codex · 研究工作稿','/Keywords':code+', '+area.lower()})
    with dest.open('wb') as f:writer.write(f)
    r=PdfReader(dest)
    print(dest,dest.stat().st_size,len(r.outline))
    assert len(r.outline)==len(sections)
    texts=[p.extract_text() for p in r.pages]
    print('lengths',[len(s) for s in texts])
    print([s[:26] for s in texts])
    links=[o.get_object().get('/A',{}).get('/URI','') for p in r.pages for o in p.get('/Annots',[])]
    print(len(links),len(set(links)),links[:4])
    assert all(z.startswith('https://') for z in links) and len(links)>=4
    assert all(len(s)>230 for s in texts)
