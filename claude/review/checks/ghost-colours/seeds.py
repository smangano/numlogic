# Seed lists: 'ex N' all seeds of width exactly N; 'fam' structured and random seeds up to 90 cells.
import sys, random
mode = sys.argv[1]
if mode == 'ex':
    n = int(sys.argv[2])
    for x in range(1 << (n-1), 1 << n):
        print(bin(x)[2:][::-1].replace('0', '.'))
else:
    random.seed(7)
    tests = []
    for blk in ['11.', '1.11.', '111.', '1..', '11..', '1.', '1...', '.1', '1.1..', '11.1.', '111..', '1111.', '11.11..', '1.1.11.', '1.....', '11111.', '1111..']:
        for j in range(1, 30):
            for top in ['1', '11', '111', '1.1', '1..1', '.1', '11.1', '1.111']:
                for bot in ['', '1', '.', '11', '.1', '1.']:
                    s = bot + blk * j + top
                    if len(s) <= 90: tests.append(s)
    for n in range(20, 91, 5):
        for dens in (0.1, 0.2, 0.5, 0.8, 0.95):
            for r in range(40):
                tests.append(''.join('1' if random.random() < dens else '.' for _ in range(n - 1)) + '1')
    for n in range(20, 91, 5):
        for r in range(80):
            s = ''
            while len(s) < n - 1:
                s += random.choice(['1', '1', '1.', '11.', '111.', '1111.', '1..', '11...'])
            tests.append(s[:n-1] + '1')
    for s in tests: print(s)
