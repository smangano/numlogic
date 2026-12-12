"""Crude text extraction from a (LaTeX-produced) PDF: inflate streams, pull out Tj/TJ strings."""
import re, sys, zlib
data = open(sys.argv[1], 'rb').read()
out = []
for m in re.finditer(rb'stream\r?\n(.*?)endstream', data, re.S):
    raw = m.group(1)
    try:
        txt = zlib.decompressobj().decompress(raw)
    except Exception:
        continue
    if b'TJ' not in txt and b'Tj' not in txt:
        continue
    page = []
    for arr in re.finditer(rb'\[(.*?)\]\s*TJ|\((.*?)\)\s*Tj', txt, re.S):
        if arr.group(1) is not None:
            parts = re.findall(rb'\(((?:\\.|[^\\)])*)\)|(-?\d+\.?\d*)', arr.group(1))
            s = b''
            for strpart, num in parts:
                if num:
                    if float(num) < -250:
                        s += b' '
                else:
                    s += strpart
        else:
            s = arr.group(2)
        page.append(s)
    out.append(b' '.join(page))
text = b'\n\n=====PAGE=====\n\n'.join(out).decode('latin-1')
text = re.sub(r'\\(\d{3})', lambda m: chr(int(m.group(1), 8)), text)
open(sys.argv[2], 'w').write(text)
print(len(out), 'text streams,', len(text), 'chars')
