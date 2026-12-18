"""Compose the paper with Typst and add running furniture in ReportLab."""
import os
os.environ['RAYON_NUM_THREADS']='1'
from io import BytesIO
from pathlib import Path
import re,hashlib,typst
from reportlab.pdfgen.canvas import Canvas
from pypdf import PdfReader,PdfWriter
src=Path('paper.typ')
try:
    body=PdfReader(BytesIO(typst.compile(str(src))))
except typst.TypstError as e:
    print(e.diagnostic)
    raise
result=PdfWriter()
for i,page in enumerate(body.pages,1):
    w,h=map(float,(page.mediabox.width,page.mediabox.height))
    buf=BytesIO()
    c=Canvas(buf,pagesize=(w,h),invariant=1)
    c.setStrokeColorRGB(.64,.76,.80)
    c.setLineWidth(.5)
    c.line(66,h-48,w-66,h-48)
    c.line(66,44,w-66,44)
    c.setFillColorRGB(.08,.34,.42)
    c.setFont('Helvetica-Bold',8.5)
    c.drawString(66,h-39,'ASSOCIATIVE MEMORY')
    c.setFillColorRGB(.24,.31,.36)
    c.setFont('Helvetica',8.5)
    c.drawRightString(w-66,h-39,'Single-score retrieval    /    Noisy queries')
    c.drawString(66,30,'Uniform capacity and address drift')
    c.drawRightString(w-66,30,f'{i:02d}   /   {len(body.pages):02d}')
    c.showPage()
    c.save()
    page.merge_page(PdfReader(buf).pages[0])
    result.add_page(page)
result.add_metadata({'/Title':body.metadata.title,'/Producer':'Typst, ReportLab and pypdf'})
out=Path('paper.pdf')
result.write(out)
doc=PdfReader(out)
assert not doc.metadata.author
texts=[p.extract_text() for p in doc.pages]
assert all(not re.search(r'[\u3400-\u9fff]|anonymous|\ufffd',v,re.I) for v in [*texts,src.read_text(encoding='utf8')])
print('author',doc.metadata.author,'pages',len(texts),'links',sum(len(p.get('/Annots',[])) for p in doc.pages))
print('page lengths',list(map(len,texts)))
print(hashlib.sha256(out.read_bytes()).hexdigest())
