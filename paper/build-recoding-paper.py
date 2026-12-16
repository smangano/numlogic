"""Build the mathematical text with Tectonic and the merger diagram with ReportLab."""
from pathlib import Path
import shutil
import subprocess
import tempfile

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
STEM = "finite-state-conjugacy"


def draw_mergers(output):
    """Show two simultaneous mergers for normalized multiplier three."""
    font = Path(reportlab.__file__).parent / "fonts" / "VeraBd.ttf"
    pdfmetrics.registerFont(TTFont("VeraBold", str(font)))
    c = Canvas(str(output), pagesize=(468, 103), invariant=1, initialFontName="VeraBold")
    ink, teal, rust, grey = map(HexColor, ("#19323D", "#006665", "#A7431C", "#AFC1C4"))

    def label(x, y, s, size, color=ink):
        c.setFont("VeraBold", size)
        c.setFillColor(color)
        c.drawCentredString(x, y, s)

    def branch(x, y, source, target_x, target_y, color):
        c.setFillColor(color)
        c.setStrokeColor(color)
        label(x+37, y-4, source, 12, color)
        c.setLineWidth(1.25)
        c.line(x+75, y, target_x-14, target_y)
        c.line(target_x-14, target_y, target_x, target_y)
        path = c.beginPath()
        path.moveTo(target_x, target_y+3)
        path.lineTo(target_x+6, target_y)
        path.lineTo(target_x, target_y-3)
        path.close()
        c.drawPath(path, fill=1, stroke=0)

    c.setFillColor(HexColor("#F3F7F7"))
    c.rect(0, 0, 468, 103, fill=1, stroke=0)
    c.setStrokeColor(grey)
    c.setLineWidth(.5)
    c.line(225, 14, 225, 89)
    for x, title, odd, even, end in [
        (5, "ORIGINAL INPUTS", "1", "4", "2"),
        (237, "DISPLACED INPUTS", "1 + 2D", "4 + 6D", "2 + 3D"),
    ]:
        label(x+106, 82, title, 9)
        branch(x+6, 59, odd, x+142, 43, rust)
        branch(x+6, 23, even, x+142, 39, teal)
        label(x+185, 37, end, 12)
    c.showPage()
    c.save()


def main():
    dest = ROOT / "output" / "pdf"
    dest.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="numlogic-paper-") as folder:
        tmp = Path(folder)
        draw_mergers(tmp / "mergers.pdf")
        src = STEM + ".tex"
        shutil.copyfile(ROOT / "paper" / src, tmp / src)
        subprocess.run(["tectonic", "--keep-logs", src], cwd=tmp, check=True)
        log = (tmp / (STEM + ".log")).read_text(errors="replace")
        issues = [line for line in log.splitlines()
                  if "Overfull" in line or "Missing character:" in line]
        if issues:
            raise SystemExit("\n".join(issues))
        shutil.copyfile(tmp / (STEM + ".pdf"), dest / (STEM + ".pdf"))


if __name__ == "__main__":
    main()
