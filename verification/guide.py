"""Typeset the referee's quick reference. Build-time dependency only: ReportLab."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor

def build_guide(output):
    c = canvas.Canvas(str(output), pagesize=(612,792), invariant=True, pageCompression=1)
    c.setTitle("Verification guide for signed bond polytopes")
    c.setAuthor("kter1")
    c.setSubject("Guide to the computer-assisted proof and optional cross-checks")
    dark = "#172F40"
    teal = "#135F67"
    grey = "#435865"
    line = "#BFCED3"


    def label(y, text, size=10.8, font="Helvetica", color=dark, x=45, right=False):
        w = c.stringWidth(text, font, size)
        if not right and x+w > 568:
            raise ValueError((text,w,x))
        c.setFont(font, size)
        c.setFillColor(HexColor(color))
        (c.drawRightString if right else c.drawString)(x, y, text)


    def rule(y):
        c.setLineWidth(.55)
        c.setStrokeColor(HexColor(line))
        c.line(45, y, 567, y)


    def heading(y, title):
        label(y, title, 17, "Times-Bold", dark)


    label(746, "SIGNED BOND POLYTOPES", 9, "Helvetica-Bold", teal)
    label(746, "kter1    /    1.0.0    /    19 December 2026", 9, "Helvetica", grey, 567, True)
    rule(735)
    label(692, "Verification guide", 31, "Times-Bold")
    label(666, "Theorem 1 covers connected simple graphs whose complements are star forests.", 11)
    label(650, "The proof combines the estimates in Sections 3 and 4 with the finite tests in Section 5.", 11)
    heading(613, "1.  Run the proof calculation")
    label(593, "Extract the archive and run from its root with Python 3.10 or later. No external packages are needed.", 10.4)
    c.setFillColor(HexColor("#EFF5F5"))
    c.roundRect(45, 521, 522, 58, 3, stroke=0, fill=1)
    for y, cmd, action in [(557,"python3 -B verify.py","Required calculation only"),
                           (534,"python3 -B verify.py --all","Also run all three supplementary checks")]:
        label(y,cmd,11.3,"Courier-Bold",teal,57)
        label(y,action,10,"Helvetica",dark,289)
    label(503, "Allow about 10 seconds for the proof or a few minutes with --all. Times vary by computer.",10.2)
    heading(467,"2.  Compare the finite ranges")
    for x,t in [(45,"MANUSCRIPT"),(181,"TEST"),(368,"ORDERS")]:
        label(444,t,8.7,"Helvetica-Bold",teal,x)
    label(444,"COMPARISONS",8.7,"Helvetica-Bold",teal,567,True)
    rule(435)
    for y, sec, desc, orders, count in [
        (415,"Section 5.1   (6)","Both neighbor inequalities","4-127","1,302,000"),
        (391,"Section 5.1   (14)","Two-star loss bound","10-127","323,497"),
        (367,"Section 5.2   (12)","Nine inner polytopes","5-9","50")]:
        for x,t in [(45,sec),(181,desc),(368,orders)]:
            label(y,t,10.5,"Helvetica",dark,x)
        label(y,count,10.7,"Helvetica",dark,567,True)
        rule(y-8)
    label(339,"Required strict comparisons",11,"Helvetica-Bold")
    label(339,"1,625,547",11,"Helvetica-Bold",teal,567,True)
    label(315,"The total excludes the positivity, divisibility, identity and rational threshold tests. The proof also",10.3)
    label(300,"uses those checks. All decisions use integers or exact rational numbers.",10.3)
    heading(265,"3.  Inspect the supplementary evidence")
    for y, name, desc, more in [
        (242,"audit/recount.py","Rebuilds the coefficients by finite differences from (4).",
            "It also checks 161,173 comparisons at orders 128-131."),
        (197,"audit/inner_polar.py","Constructs the inner polytopes from binary corners.",
            "Checks 656 facets, 68 counts and the lift in Section 5.2."),
        (152,"check_hulls.py","Starts from graph connectivity and enumerates signed bonds.",
            "Checks 62 graphs and certifies real roots in 36 full rows.")]:
        label(y,name,9.9,"Courier-Bold",teal)
        label(y,desc,10.1,"Helvetica",dark,210)
        label(y-15,more,10.1,"Helvetica",grey,210)
    rule(111)
    label(90,"Only verification/coefficients.py is required for the proof. With --all the driver also compares",10.2,"Helvetica",grey)
    label(75,"all three tables with the LaTeX source. It checks the PDF by file digest alone.",10.2,"Helvetica",grey)
    label(47,"Scope",9,"Helvetica-Bold",teal)
    label(47,"The programs check finite claims. The analytic arguments still require mathematical review.",9.6,"Helvetica",grey,84)
    c.showPage()
    c.save()


if __name__ == "__main__":
    destination = Path("build") / "guide.pdf"
    destination.parent.mkdir(parents=True, exist_ok=True)
    build_guide(destination)
    print(destination)
