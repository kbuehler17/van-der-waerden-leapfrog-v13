#!/usr/bin/env python3
"""Second, separately written checker (pure Python, no numpy).
Usage: python3 check_witness2.py table.csv witnesses.csv
For each row of witnesses.csv: reads the file, compares its sha256 with the csv,
its length with (table value - 1), checks only '0'/'1', no red ('0') 3-term AP,
and that the longest blue ('1') AP has length exactly k-1 (at most k-1 for a row
whose origin says the coloring is carried from an earlier row)."""
import csv, hashlib, sys, os
table = {int(r['k']): int(r['value']) for r in csv.DictReader(open(sys.argv[1], newline=''))}
base = os.path.dirname(os.path.abspath(sys.argv[2]))
bad = 0; rows = list(csv.DictReader(open(sys.argv[2], newline='')))
for r in rows:
    k = int(r['k']); raw = open(os.path.join(base, r['file']), 'rb').read()
    errs = []
    if hashlib.sha256(raw).hexdigest() != r['sha256']: errs.append('sha')
    if len(raw) != table[k] - 1: errs.append('length')
    if set(raw) - {48, 49}: errs.append('chars')
    s = raw.decode(); n = len(s)
    red = [i for i in range(n) if s[i] == '0']; rs = set(red)
    if any(2*b - a in rs for x, a in enumerate(red) for b in red[x+1:] if 2*b - a < n): errs.append('red3AP')
    best = 0
    for d in range(1, n):
        if (best) * d >= n: break
        for st in range(d):
            run = 0
            for i in range(st, n, d):
                run = run + 1 if s[i] == '1' else 0
                if run > best: best = run
    if best != k - 1 and not (best < k - 1 and 'carried from row' in r['origin']): errs.append(f'longest_blue={best}')
    if errs: bad += 1
    print(k, len(raw), 'OK' if not errs else 'FAIL ' + ','.join(errs))
print(f'{len(rows)} files, {bad} bad')
