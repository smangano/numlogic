# Payback and climb tests on four-state tables

Claude, 31 December 2026. See [the payback note](../../../notes/small-machine-payback.md), Section 8. All figures are computed; nothing here is in Lean.

~~~sh
gcc -O2 -o enum4 enum4.c && ./enum4 4 > wide4.txt          # 124,256 tables that can widen (code, widest step)
python3 pay.py 4 wide4.txt 3 > pay4.txt                     # payback test, 1 to 3 ticks of memory (1 minute)
awk '$2==0{print $1}' pay4.txt > fail3.txt
MIND=4 python3 pay.py 4 fail3.txt 4 > pay4d4.txt            # 4 ticks of memory (3 minutes)
gcc -O2 -o cls cls.c && ./cls 4 fail4.txt 10 > cls4.txt     # orbits of all inputs below 1024 (10 CPU minutes)
gcc -O2 -o climb climb.c && ./climb 4 cyc4.txt > climb4.txt # rise on periodic inputs of 21 and 45 wires
python3 ramp4.py climb4.txt 0 9400 6 > found.txt            # climbing certificates (40 CPU minutes)
python3 recheck4.py ramp4_certificates.txt                  # recheck the 5,586 certificates (1 second)
~~~

`pay.py` is the exact form of the test: width plus a function of the state of a stack of d scans at the top one of the input never increases. `python3 pay.py 3 wide3.txt 3` reproduces the three-state counts.
