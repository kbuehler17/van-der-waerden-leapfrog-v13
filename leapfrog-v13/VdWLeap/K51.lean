module

public import VdWLeap.Base

@[expose] public section

/-! `W(3, 51) > 2356`: colouring file `w3_51_n2356.txt` (sha256 9ec6e5f264e5adc8365deb8c3928c6d59fc3185f760dd16d2ebdcaf77159faaa). -/

namespace Green14.Cert_51_2356
/-- Bit `i` is set exactly when `i + 1` has colour 0 (the colour with no 3-term progression). -/
def red : ℕ := 0x4000080000000809000000410008000000c00080000000000420000005000210000008101000000000200044000030800000000050802400000000400220000004009000000101002080000008008000000800102000000068020000000010408000001100050000000200002000000082204000000804000000010000810000001001000000040020000000288004000000408080100000000008000001020010400000000048000000000800000002040100000000000100000030100080000040a00400000021000a2000010400040000010c0000000000020a1000000028008000000040080400000040140000000000810000006000100000008002040000000001200000024000010000020005820000004009000000000404080000008000000000002
def f (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
end Green14.Cert_51_2356

open Green14 Green14.Cert_51_2356 in
/-- A 2-colouring of `{1, ..., 2356}` with no 3-term progression of colour 0 and no 51-term
progression of colour 1, hence `W 3 51 > 2356`. -/
theorem Green14.W_3_51_gt_2356_aux : W 3 51 > 2356 := by
  have : 2357 ≤ W 3 51 :=
    le_csInf (nonempty 3 51) fun M hM => not_lt.1 fun hM' => by
      rcases hM fun x => f (x - 1) with h | h
      · exact noAP (N := 2356) (m := red) (by omega) (by decide) (by decide +kernel)
          (fun i _ h => by simpa [f] using h) h
      · exact noAP (N := 2356) (m := (2^2356-1) ^^^ red) (by omega) (by decide) (by decide +kernel)
          (fun i hi h => by simpa [f, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hi, -Nat.reducePow, -Nat.reduceSub] using h) h
  omega
