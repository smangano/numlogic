#!/bin/sh
# One-slip patterns C_h = SGG (SGGG)^h: how long real rows follow the periodic word, by both models.
for h in 1 2 3 4 5 6 7 8 9 10; do
  W=$(python3 -c "h=$h; w='SGG'+'SGGG'*h; print((w*8)[:max(72, 2*len(w)+12)])")
  echo "C_$h (period $((4*h+3)), gain $h):"
  python3 -B satclimb.py word $W 8 free
  python3 -B satclimb.py word $W 64
done
