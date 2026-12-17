"""Build ranking-coverage.pdf with ReportLab and Tectonic or pdfLaTeX.

Run from the repository root. The diagram is also kept with the TeX source.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

from reportlab import rl_config
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

ROOT = Path(__file__).resolve().parents[1]
NAME = "ranking-coverage"
FIG = "coverage-words.pdf"


def draw_words(path):
    """Show a worked one-run witness, the reader counterexample and the two-run pair."""
    # Store the compressed stream directly so Git recognizes the figure as binary.
    rl_config.useA85 = False
    pdf = Canvas(str(path), pagesize=(468, 284), invariant=1)
    pdf.setAuthor("Salvatore R. Mangano")
    pdf.setTitle("Three ways of extending a binary word")
    navy, teal, rust = "#17384A", "#086461", "#A13A14"
    grey, blue, green, peach = "#526875", "#E5EEF2", "#D9EFEA", "#FFE5D6"

    def text(x, y, s, size=9, face="Helvetica", fg=navy):
        pdf.setFillColor(HexColor(fg))
        pdf.setFont(face, size)
        pdf.drawString(x, y, s)

    def row(y, label, blocks):
        text(1, y+5, label, 9.5, "Helvetica-Bold")
        x = 87
        for word, fill, ink in blocks:
            if word is None:
                x += 3
                continue
            if word.startswith("["):
                pdf.setFillColor(HexColor(fill))
                pdf.roundRect(x, y, 113, 18, 2, fill=1, stroke=0)
                text(x+6, y+5, word[1:], 9, "Helvetica", ink)
                x += 115
                continue
            for bit in word:
                pdf.setFillColor(HexColor(fill))
                pdf.roundRect(x, y, 16, 18, 1.3, fill=1, stroke=0)
                text(x+4.8, y+5, bit, 10, "Courier-Bold", ink)
                x += 17.5
            x += 2

    def title(y, label, detail):
        text(1, y, label, 10.5, "Helvetica-Bold", teal)
        text(226, y, detail, 9, "Helvetica", grey)

    def low(bits):
        return bits, blue, navy

    def old(bits):
        return bits, green, teal

    def new(bits):
        return bits, peach, rust

    title(270, "A   Same low word, longer high run", "Nine ticks from 937. Read low bits first.")
    row(241, "937", [low("1001010"), old("111")])
    row(219, "4,009", [low("1001010"), old("111"), new("11")])
    title(193, "B   A reader counts two blocks", "The last 00 marks the start of 110 110.")
    for y, label in [(164, "Seed"), (142, "Later")]:
        row(y, label, [low("Z"), low("00"), old("110"), old("110"), low("111111")]
            + ([new("1...")] if y == 142 else []))
    title(116, "C   Two runs grow on one orbit", "Twenty ticks. The low word has 9,150 bits.")
    row(87, "Seed", [low("[P   (9,150 low bits)"), old("1111"), old("00"), low("1")])
    row(65, "Later", [low("[P   (9,150 low bits)"), old("1111"), new("11"), old("00"), new("00"), low("1")])
    pdf.setLineWidth(.55)
    pdf.setStrokeColor(HexColor("#BCCDD2"))
    pdf.line(0, 47, 468, 47)
    text(1, 27, "READING ORDER", 8, "Helvetica-Bold", grey)
    text(88, 27, "Low to high", 9)
    pdf.setStrokeColor(HexColor(teal))
    pdf.line(142, 30, 180, 30)
    pdf.line(176, 33, 180, 30)
    pdf.line(176, 27, 180, 30)
    for x, color, label in [(212, blue, "Retained"), (291, green, "Selected runs"), (393, peach, "Inserted")]:
        pdf.setFillColor(HexColor(color))
        pdf.rect(x, 24, 12, 12, fill=1, stroke=0)
        text(x+16, 27, label)
    text(1, 5, "In B, Z is the remaining low word. The orange group denotes an aligned run of new ones.", 9, fg=grey)
    pdf.showPage()
    pdf.save()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--outdir", type=Path, default=ROOT / "output/pdf")
    args = parser.parse_args()
    scratch = ROOT / "tmp/pdfs"
    scratch.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=scratch) as tmp:
        work = Path(tmp)
        draw_words(work / FIG)
        shutil.copyfile(ROOT / "paper" / (NAME + ".tex"), work / (NAME + ".tex"))
        if shutil.which("tectonic"):
            subprocess.run(["tectonic", "--keep-logs", NAME + ".tex"], cwd=work, check=True)
        else:
            for _ in range(2):
                subprocess.run(["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
                                NAME + ".tex"], cwd=work, check=True, stdout=subprocess.DEVNULL)
        log = (work / (NAME + ".log")).read_text(errors="replace")
        for line in log.splitlines():
            if any(issue in line for issue in ("Overfull", "Missing character:", "undefined references")):
                raise SystemExit(line)
        args.outdir.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / FIG, ROOT / "paper" / FIG)
        shutil.copyfile(work / (NAME + ".pdf"), args.outdir / (NAME + ".pdf"))


if __name__ == "__main__":
    main()
