# writes VdWLeap/K<k>.lean from colorings/w3_<k>_n<N>.txt ('0' = red = colour 0)
import sys,os,hashlib
B=os.path.dirname(os.path.abspath(__file__))+'/..'
C=os.path.join(B,'colorings')
FILES={int(f.split('_')[1]):f[:-4] for f in os.listdir(C) if f.startswith('w3_') and f.endswith('.txt')}
ks=[int(a) for a in sys.argv[1:]] or sorted(FILES)
for k in ks:
    raw=open(os.path.join(C,FILES[k]+'.txt')).read()
    s=''.join(ch for ch in raw if ch in '01'); N=len(s); assert N==int(FILES[k].split('n')[1])
    red=sum(1<<i for i,ch in enumerate(s) if ch=='0')
    T=f'''module

public import VdWLeap.Base

@[expose] public section

/-! `W(3, {k}) > {N}`: colouring file `{FILES[k]}.txt` (sha256 {hashlib.sha256(raw.encode()).hexdigest()}). -/

namespace Green14.Cert_{k}_{N}
/-- Bit `i` is set exactly when `i + 1` has colour 0 (the colour with no 3-term progression). -/
def red : ℕ := {hex(red)}
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_{k}_{N}

open Green14 Green14.Cert_{k}_{N} in
/-- A 2-colouring of `{{1, ..., {N}}}` with no 3-term progression of colour 0 and no {k}-term
progression of colour 1, hence `W 3 {k} > {N}`. -/
theorem Green14.W_3_{k}_gt_{N}_aux : W 3 {k} > {N} := by
  have : {N+1} ≤ W 3 {k} :=
    le_csInf (nonempty 3 {k}) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := {N}) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := {N}) (m := (2^{N}-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, -Nat.reducePow, -Nat.reduceSub] using h) h
  omega
'''
    open(os.path.join(B,'VdWLeap',f'K{k}.lean'),'w').write(T); print(k,N,bin(red).count('1'))
