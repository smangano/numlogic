"""Build the paper and its vector figure. Requires ReportLab and Tectonic or pdflatex.

The figure is also saved as paper/comparison.pdf for an arXiv source upload.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parent.parent
NAME = "synchronous-rankings"


def comparison(path):
    """Draw the two comparisons in place-value alignment, with genuine padding."""
    c = Canvas(str(path), pagesize=(460, 117), invariant=1)
    c.setTitle("Five shortcut ticks and a forced comparison")
    ink, teal, rust = "#193541", "#00565A", "#A13C17"

    def label(x, y, s, size=9, color=ink, face="Helvetica"):
        c.setFillColor(HexColor(color))
        c.setFont(face, size)
        c.drawString(x, y, s)

    label(2, 105, "WORD", 8, teal, "Helvetica-Bold")
    label(137, 105, "HIGH END", 8, teal, "Helvetica-Bold")
    label(400, 105, "LOW END", 8, teal, "Helvetica-Bold")
    c.setStrokeColor(HexColor("#798C92"))
    c.line(195, 108, 385, 108)
    c.line(195, 108, 200, 111)
    c.line(195, 108, 200, 105)
    label(260, 110, "scan", 7, ink)
    for r, (name, n) in enumerate([("Seed", 4095), ("Fifth iterate", 31103),
                                    ("Also accepted", 129407)]):
        y = 75 - 24*r
        label(2, y+6, name, 9.5)
        c.setFont("Helvetica-Bold", 10)
        c.drawRightString(123, y+6, f"{n:,}")
        for i, ch in enumerate(f"{n:b}".rjust(17, "-")):
            x = 137 + 19*i
            if ch == "-":
                fg, bg = "#819097", "#F2F4F5"
            elif i < 2:
                fg, bg = "#FFFFFF", rust
            elif i < 5:
                fg, bg = "#FFFFFF", teal
            else:
                fg, bg = ink, "#E2EDEE"
            c.setFillColor(HexColor(bg))
            c.rect(x, y, 17.4, 19.8, stroke=0, fill=1)
            c.setFillColor(HexColor(fg))
            c.setFont("Courier-Bold", 11)
            c.drawCentredString(x+8.7, y+6, ch)
    for x, color, s in [(2, "#E2EDEE", "Shared positions"), (137, teal, "Ones past the end of the seed"),
                         (325, rust, "Two inserted ones")]:
        c.setFillColor(HexColor(color))
        c.rect(x, 5, 8, 8, stroke=0, fill=1)
        label(x+13, 5.5, s, 8.5)
    c.showPage()
    c.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--outdir", type=Path, default=ROOT / "output/pdf")
    args = parser.parse_args()
    base = ROOT / "tmp/pdfs"
    base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=base) as tmp:
        work = Path(tmp)
        comparison(work / "comparison.pdf")
        shutil.copyfile(work / "comparison.pdf", ROOT / "paper" / "comparison.pdf")
        shutil.copyfile(ROOT / "paper" / (NAME + ".tex"), work / (NAME + ".tex"))
        if shutil.which("tectonic"):
            subprocess.run(["tectonic", "--keep-logs", NAME + ".tex"], cwd=work, check=True)
        else:
            for _ in range(2):
                subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                                NAME + ".tex"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        log = (work / (NAME + ".log")).read_text(errors="replace")
        for line in log.splitlines():
            if "Overfull" in line or "Missing character:" in line:
                raise SystemExit(line)
        args.outdir.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / (NAME + ".pdf"), args.outdir / (NAME + ".pdf"))


if __name__ == "__main__":
    main()
