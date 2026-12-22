"""Regenerate the vector plates used by the full paper. Requires ReportLab."""
from pathlib import Path
import reportlab
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
for key, font in (('Body','Vera.ttf'),('Label','VeraBd.ttf')):
    pdfmetrics.registerFont(TTFont(key,str(Path(reportlab.__file__).parent/'fonts'/font)))
W=450
c=canvas.Canvas(str(HERE/'plates.pdf'),invariant=1,initialFontName='Body')
c.setAuthor('')
c.setTitle('Geometric and combinatorial diagrams for broadcast domination')
ink,teal,rust,gray='#17324A','#0A6767','#A64919','#48657A'
aqua,sand,ice,line,white='#CFE8E5','#FADEB6','#F0F5F8','#B4C9D2','#FFFFFF'
def box(x,y,w,h,fill=ice,stroke=None,lw=.6):
    if stroke:
        c.setStrokeColor(HexColor(stroke))
        c.setLineWidth(lw)
    if fill:
        c.setFillColor(HexColor(fill))
    c.rect(x,y,w,h,stroke=bool(stroke),fill=bool(fill))
def ln(x,y,X,Y,color=line,w=.55):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
    c.line(x,y,X,Y)
def dot(x,y,r=2.7,color=teal):
    c.setFillColor(HexColor(color))
    c.circle(x,y,r,fill=1,stroke=0)
def text(x,y,s,size=8,color=ink,bold=False,align='l'):
    face='Label' if bold else 'Body'
    c.setFillColor(HexColor(color))
    c.setFont(face,size)
    sizeX=pdfmetrics.stringWidth(str(s),face,size)
    a=x-sizeX*{'c':.5,'l':0,'r':1}[align]
    if a<0 or a+sizeX>W:
        raise ValueError((s,a,sizeX))
    c.drawString(a,y,str(s))
def start(h):
    c.setPageSize((W,h))
    box(0,0,W,h,white)
def label(x,y,s):
    text(x,y,s,8,teal,True)
def key(x,y,color,s):
    box(x,y-1,8,8,color)
    text(x+13,y,s,7.8)
def lattice():
    start(175)
    label(5,162,'A   Four adjacent towers')
    label(223,162,'B   Distances above the core radius')
    def loc(x,y):return 85+8*x,39+8*y
    for x,y,name in ((0,0,'0'),(8,2,'A'),(-4,8,'B'),(4,10,'A + B')):
        u,v=loc(x,y)
        box(u-32,v-32,64,64,ice,teal)
        dot(u,v)
        text(u,v+7,name,8,ink,True,'c')
    u,v=loc(0,4)
    box(u,v,32,16,sand,rust,1)
    dot(u+12,v+7,1.8,rust)
    x,y=248,50
    box(x,y,172,86,sand,rust,.9)
    p,q=x+64.5,y+37.625
    ln(p,y,p,y+86,rust)
    ln(x,q,x+172,q,rust)
    dot(p,q,3,rust)
    text(p+6,q+7,'(x, y)',9,rust,True)
    text(x+32,q+4,'x',9,ink,False,'c')
    text(x+118,q+4,'4 - x',9,ink,False,'c')
    text(p-5,y+17,'y',9,ink,False,'r')
    text(p-5,y+60,'2 - y',9,ink,False,'r')
    text(x-5,y+39,'B',8,gray,True,'r')
    text(x+177,y+39,'A',8,gray,True)
    text(x+86,y+92,'A + B',8,gray,True,'c')
    text(x+86,y-13,'0',8,gray,True,'c')
    text(223,10,'The four offsets sum to 6 across the gap.',8.4,ink)
    c.showPage()
def panel(x,y,n,f,g=10):
    for i in range(n):
        for j in range(n):
            col,pt=f(i,j)
            u=x+g*i
            v=y+g*j
            box(u,v,g,g,col,white,.48)
            if pt:
                dot(u+g/2,v+g/2,2.65,pt)
def seventeen():
    start(204)
    label(6,191,'A   A full period in both directions')
    label(219,191,'B   Reception by residue modulo 17')
    def shade(x,y):
        h=(x-4*y)%17
        return (aqua if h<5 or h==16 else ice,rust if h in {0,3,10} else None)
    panel(6,11,17,shade)
    for k in range(17):
        x,y=219+24*(k%9),141-53*(k//9)
        col,pt=shade(k,0)
        text(x+11,y+25,k,7.9,gray,False,'c')
        if pt:dot(x+11,y+37,2.2,pt)
        box(x,y,22,21,col)
        text(x+11,y+6,4 if col==aqua else 3,10,ink,True,'c')
    dot(224,66,2.7,rust)
    text(234,63,'Tower classes 0, 3 and 10',8)
    key(220,45,aqua,'Four units received')
    key(220,27,ice,'Three units received')
    text(220,10,'One full set of classes receives 57 units.',8,teal,True)
    c.showPage()
def nine():
    start(180)
    label(6,166,'A   Diagonal pairs')
    label(239,166,'B   Axial pairs with vacant levels')
    base={(0,0),(0,3),(1,4),(2,1),(3,2),(3,5),(4,4),(5,1)}
    def a(x,y):
        return (ice if x//6==y//6 else aqua,teal if (x%6,y%6) in base else None)
    def b(x,y):
        k=x+y
        h=(k+1)//3
        return (sand if k==3*h else ice,rust if k!=3*h and (x+h)%3==0 else None)
    for origin,fn in ((24,a),(256,b)):
        panel(origin,12,12,fn,12)
        for x in range(12):
            for y in range(12):
                val=sum((3-abs(i)-abs(j))*bool(fn(x+i,y+j)[1])
                        for i in range(-2,3) for j in range(-2,3) if abs(i)+abs(j)<=2)
                if val<4:raise ArithmeticError('axial example')
    c.showPage()
def board():
    rows=(HERE.parent/'16.txt').read_text().splitlines()
    T={(x,y) for y,row in enumerate(rows) for x,s in enumerate(row) if s=='#'}
    val={(x,y):sum(max(0,3-abs(x-i)-abs(y-j)) for i,j in T)
         for x in range(16) for y in range(16)}
    colors=[ice,aqua,'#599995',teal]
    start(205)
    label(6,192,'A   The 53 towers')
    label(232,192,'B   Signal at each site')
    panel(7,23,16,lambda i,j:(ice,rust if (i,15-j) in T else None))
    panel(232,23,16,lambda i,j:(colors[val[i,15-j]-3],None))
    text(6,7,'First file row at the top',8,gray)
    for k,color in enumerate(colors):
        n=list(val.values()).count(k+3)
        key(232+54*k,7,color,'%d (%d)'%(k+3,n))
    c.showPage()
def cuts():
    start(202)
    label(6,189,'A   The two disjoint cut tests')
    label(231,189,'B   Where completion can help')
    def strip(i,j):
        if (i>=6 and j<6) or (j>=6 and i<6):
            return (teal if max(i,j)==7 else aqua,None)
        return (ice,None)
    def finish(i,j):
        return (rust if min(i,j)>=8 else
                sand if max(0,8-i)+max(0,8-j)<=2 else ice,None)
    panel(12,21,8,strip,20)
    panel(239,21,16,finish)
    for x in (12,239):
        ln(x,21,x+160,21,ink,1.2)
        ln(x,21,x,181,ink,1.2)
    ln(239,101,399,101,ink,1)
    ln(319,21,319,181,ink,1)
    box(330,135,58,17,rust)
    text(359,139,'64 sites',8.5,white,True,'c')
    text(71,78,'8 by 8',9,ink,True,'c')
    text(12,6,'Each cut tests 6 sites at each depth.',7.7,gray)
    text(239,6,'64 undecided sites and 33 more in range.',7.7,gray)
    c.showPage()
def support():
    start(147)
    x0,y0=92,19
    def pos(a):return x0+43*a
    for y,t in [(y0,10),(y0+104,11)]:
        ln(pos(-1),y,pos(7),y,line,.7)
        text(2,y-3,'T = '+str(t),9,gray,True)
    c.setFillColor(HexColor(aqua))
    p=c.beginPath()
    p.moveTo(pos(2),y0)
    p.lineTo(pos(4),y0)
    p.lineTo(pos(3),y0+104)
    p.close()
    c.drawPath(p,fill=1,stroke=0)
    for j in range(4):
        for d,col in [(1,teal),(-1,rust)]:
            ln(pos(2*j),y0,pos(2*j+d),y0+104,col,1.3)
        dot(pos(2*j),y0,2.3,ink)
        text(pos(2*j),y0-14,2*j,8,gray,False,'c')
    for j in range(-1,8,2):
        dot(pos(j),y0+104,2.3,ink)
        text(pos(j),y0+11+104,j,8,gray,False,'c')
    text(pos(3),y0+22,'one cell',8,teal,True,'c')
    c.showPage()
def classes():
    start(144)
    label(5,132,'Diagonal strength modulo 64')
    count=[0,0,0]
    for i in range(64):
        C=3*i
        k=0 if C%2 or 10<=3*C%32<=22 else 2 if i in (4,14,18,24,40,46,50,60) else 1
        count[k]+=1
        u,v=5+27.5*(i%16),99-23*(i//16)
        box(u,v,26,21,(aqua,sand,ink)[k])
        text(u+13,v+7,str(i),8.25,ink if k!=2 else white,True,'c')
    if count!=[46,10,8]:raise ArithmeticError(count)
    key(5,10,aqua,'Two cosets win (46)')
    key(144,10,sand,'Projection obstructed (10)')
    key(310,10,ink,'Standard attains G (8)')
    c.showPage()

for plate in (lattice,seventeen,nine,board,cuts,support,classes):
    plate()
c.save()

