module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Tactic.Common
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Base for the lower bounds on van der Waerden numbers `W(3, k)` in this repository.
The finite-existence and certificate bridge below are adapted from Dominic
Dabish's Apache-2.0 Green14 proofs, revision 013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf of
https://github.com/DomTheDeveloper/formal-conjectures. Credit: @Deldor14. -/

open Set
open scoped Classical

/- The definitions below match those of the `formal-conjectures` repository
(`FormalConjectures/GreensOpenProblems/14.lean`, namespace `Green14`, and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`); `Challenge.lean` carries the same
definitions for the Comparator check. -/

variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

namespace Green14

/-- `N` is in this set if every 2-colouring of `{1, ..., N}` has a colour-`0` AP of length `k` or a
colour-`1` AP of length `r`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The least `N` in `mixedMonoAPGuaranteeSet k r`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

end Green14


namespace Green14

/-- For positive progression lengths, some finite interval forces either a
color-0 progression of length `k` or a color-1 progression of length `r`.

This is deliberately only an existence theorem; its bound is the enormous
Hales--Jewett bound and is not intended for computation. -/
theorem nonempty (k r : ℕ) :
    (mixedMonoAPGuaranteeSet k r).Nonempty := by
  let m := max k r
  obtain ⟨ι,instι,hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin 2)
  let _ : Fintype ι := instι
  let N := Fintype.card ι*(m-1)+1
  let wordPoint (v : ι → Fin m) : Icc 1 N :=
    ⟨1+∑ i, (v i : ℕ), by
      have bound : ∑ i, (v i : ℕ) ≤ ∑ _i : ι, (m-1) :=
        Finset.sum_le_sum fun i _ => Nat.le_pred_of_lt (v i).isLt
      rw [show (∑ _i : ι, (m-1)) = Fintype.card ι*(m-1) by simp] at bound
      dsimp [N]
      constructor <;> omega⟩
  refine ⟨N, fun coloring => ?_⟩
  obtain ⟨line,color,mono⟩ := hι (fun v => coloring (wordPoint v))
  let d : ℕ := ∑ i, if line.idxFun i=none then 1 else 0
  let b : ℕ := ∑ i, ((line.idxFun i).map Fin.val).getD 0
  have pos : 0<d := by
    obtain ⟨i,hi⟩ := line.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,by simp [hi]⟩
  have linear (x : Fin m) : ∑ i, (line x i : ℕ) = b+(x:ℕ)*d := by
    dsimp only [b,d]
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply,h]
  have build (q : ℕ) (hq : q ≤ m) : ∃ s : Finset (Icc 1 N),
      ({(z : ℕ) | z ∈ s}).IsAPOfLength q ∧ ∀ z ∈ s, coloring z=color := by
    let point (i : Fin q) := wordPoint (line (Fin.castLE hq i))
    let value (i : Fin q) := 1+b+i.val*d
    have val (i : Fin q) : (point i : ℕ)=value i := by
      change 1+(∑ j, (line (Fin.castLE hq i) j : ℕ))=1+b+i.val*d
      rw [linear]
      simp [Nat.add_assoc]
    have inj : Function.Injective value := by
      intro i j hij
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right pos (by simpa [value] using hij))
    let s := Finset.univ.image point
    have es : ({(z : ℕ) | z ∈ s} : Set ℕ)=Set.range value := by
      ext z
      simp [s, ← val, Set.mem_range]
    refine ⟨s,?_,?_⟩
    · rw [es]
      refine ⟨1+b,d,?_,?_⟩
      · rw [ENat.card_coe_set_eq,←Set.image_univ,inj.encard_image]
        simp
      · ext z
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨i.val,by exact_mod_cast i.isLt,by simp [value]⟩
        · rintro ⟨i,hi,rfl⟩
          exact ⟨⟨i,by exact_mod_cast hi⟩,by simp [value]⟩
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact mono (Fin.castLE hq i)
  fin_cases color
  · exact Or.inl (build k (le_max_left k r))
  · exact Or.inr (build r (le_max_right k r))



/-- Bit i of starts m d j records that i through i+j*d all belong to m. -/
def starts (m d : ℕ) : ℕ → ℕ
  | 0 => m
  | j+1 => starts m d j &&& (m >>> ((j+1)*d))

theorem start_bit {m d a j : ℕ} (h : ∀ i ≤ j, m.testBit (a + i*d)) :
    (starts m d j).testBit a := by
  induction j with
  | zero => simpa [starts] using h 0 le_rfl
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    exact ⟨ih fun i hi => h i (by omega), by simpa [Nat.add_comm] using h (j+1) le_rfl⟩

def clear (N k m : ℕ) : Bool :=
  (List.range ((N-1)/(k-1))).all fun d => starts m (d+1) (k-1) == 0

/-- If every progression of length `k` in `{0, ..., N-1}` misses the bits of `m`, then no
progression of length `k` in `{1, ..., M}`, `M ≤ N`, has color `c` when color `c` lies inside `m`. -/
theorem noAP {M N k m : ℕ} {f : ℕ → Fin 2} {c : Fin 2} (hMN : M ≤ N) (hk : 2 ≤ k)
    (hc : clear N k m) (hm : ∀ i < N, f i = c → m.testBit i) :
    ¬ ∃ s : Finset (Icc 1 M), {(x : ℕ) | x ∈ s}.IsAPOfLength k ∧ ∀ x ∈ s, f (x - 1) = c := by
  rintro ⟨s, ⟨a, d, h1, h2⟩, hs⟩
  have mem (i) (hi : i < k) : ∃ x ∈ s, (x : ℕ) = a + i * d := by
    simpa using h2.ge ⟨i, by exact_mod_cast hi, rfl⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1
    (by rw [← ENat.card_coe_set_eq, h1]; exact_mod_cast hk)
  rw [h2] at hx hy
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨j, -, rfl⟩ := hy
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => hxy (by simp [h])
  obtain ⟨x, -, e0⟩ := mem 0 (by omega)
  obtain ⟨y, -, el⟩ := mem (k-1) (by omega)
  have := x.2.1
  have := y.2.2
  have := start_bit (m := m) (a := a-1) (j := k-1) (d := d) fun i hi => by
    obtain ⟨x, hx, e⟩ := mem i (by omega)
    have := x.2.2
    have := Nat.mul_le_mul_right d hi
    exact hm _ (by omega) (by convert hs x hx using 2; omega)
  have hle := (Nat.le_div_iff_mul_le (show 0 < k-1 by omega)).2
    (show d*(k-1) ≤ N-1 by rw [Nat.mul_comm]; omega)
  have hz := List.all_eq_true.1 hc (d-1) (List.mem_range.2 (by omega))
  simp [Nat.sub_add_cancel hd] at hz
  simp [hz] at this

end Green14
