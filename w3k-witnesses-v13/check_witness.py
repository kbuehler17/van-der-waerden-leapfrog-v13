#!/usr/bin/env python3
"""Check van der Waerden witness files for w(3,k).
A file w3-kKKK-nN.txt must hold exactly N characters '0'/'1' (no newline).
'0' = red: no 3-term arithmetic progression in red.
'1' = blue: no k-term arithmetic progression in blue.
A valid file proves w(3,k) >= N+1.  Usage: check_witness.py FILE [FILE ...]"""
import sys, re, hashlib
import numpy as np

def longest_ap(mask):
    """Length of the longest arithmetic progression inside the set {i : mask[i]}."""
    n = len(mask); m = mask.astype(np.int32)
    best = int(m.max()) if n else 0
    for d in range(1, n):
        if best >= 2 and (best - 1) * d >= n:
            break
        L = m[:d].copy()
        for s in range(d, n, d):
            blk = m[s:s + d]
            L = blk * (L[:len(blk)] + 1)
            mx = int(L.max())
            if mx > best: best = mx
    return best

def has_3ap(mask):
    n = len(mask)
    for d in range(1, (n - 1) // 2 + 1):
        if np.any(mask[:n - 2 * d] & mask[d:n - d] & mask[2 * d:]):
            return True
    return False

def check(path):
    m = re.search(r'w3-k(\d+)-n(\d+)\.txt$', path)
    k, n = int(m.group(1)), int(m.group(2))
    raw = open(path, 'rb').read()
    ok = len(raw) == n and set(raw) <= {48, 49}
    a = np.frombuffer(raw, dtype=np.uint8) - 48
    red = a == 0; blue = a == 1
    r3 = has_3ap(red) if ok else True
    lb = longest_ap(blue) if ok else -1
    ok = ok and not r3 and lb < k
    print(f"{path}\tk={k}\tn={n}\tlen={len(raw)}\tred={int(red.sum())}\tred3AP={r3}\tlongest_blue_AP={lb}\t"
          f"sha256={hashlib.sha256(raw).hexdigest()}\t{'VALID' if ok else 'INVALID'}")
    return ok, lb, int(red.sum())

if __name__ == '__main__':
    bad = sum(0 if check(p)[0] else 1 for p in sys.argv[1:])
    print(f"{len(sys.argv)-1} files, {bad} invalid")
    sys.exit(1 if bad else 0)
