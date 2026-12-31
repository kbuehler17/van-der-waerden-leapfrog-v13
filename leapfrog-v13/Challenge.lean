module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Data.Nat.Lattice

@[expose] public section

/-!
# Lower bounds for van der Waerden numbers `W(3, k)`

Colour each of `1, ..., N` red (`0`) or blue (`1`). `W(3, r)` is the least `N` such that every
such two-colouring contains a red 3-term arithmetic progression or a blue `r`-term arithmetic
progression. Each claim `W(3, k) > n` below says an explicit two-colouring of `1, ..., n` has no
red 3-term progression and no blue `k`-term progression. The definitions below match those of the
`formal-conjectures` repository (`FormalConjectures/GreensOpenProblems/14.lean`, namespace
`Green14`, and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).
-/

variable {α : Type*} [AddCommMonoid α]

/-- `s` is the arithmetic progression of length `l` with first term `a` and difference `d`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s` is an arithmetic progression of length `l`, for some first term and difference. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

open Set

namespace Green14

/-- `N` is in this set if every 2-colouring of `{1, ..., N}` has a colour-`0` AP of length `k` or a
colour-`1` AP of length `r`. -/
def mixedMonoAPGuaranteeSet (k r : ℕ) : Set ℕ :=
  { N | ∀ coloring : Icc 1 N → Fin 2,
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, coloring x = 0) ∨
    (∃ s : Finset (Icc 1 N), ({(s' : ℕ) | s' ∈ s}).IsAPOfLength r ∧ ∀ x ∈ s, coloring x = 1) }

/-- The least `N` in `mixedMonoAPGuaranteeSet k r`. -/
noncomputable def W (k r : ℕ) : ℕ := sInf (mixedMonoAPGuaranteeSet k r)

/-- `W(3, 51) > 2356`. -/
theorem W_3_51_gt_2356 : W 3 51 > 2356 := by
  sorry

/-- `W(3, 57) > 2976`. -/
theorem W_3_57_gt_2976 : W 3 57 > 2976 := by
  sorry

/-- `W(3, 58) > 3030`. -/
theorem W_3_58_gt_3030 : W 3 58 > 3030 := by
  sorry

/-- `W(3, 65) > 4180`. -/
theorem W_3_65_gt_4180 : W 3 65 > 4180 := by
  sorry

/-- `W(3, 67) > 4534`. -/
theorem W_3_67_gt_4534 : W 3 67 > 4534 := by
  sorry

/-- `W(3, 71) > 5120`. -/
theorem W_3_71_gt_5120 : W 3 71 > 5120 := by
  sorry

/-- `W(3, 72) > 5204`. -/
theorem W_3_72_gt_5204 : W 3 72 > 5204 := by
  sorry

/-- `W(3, 73) > 5387`. -/
theorem W_3_73_gt_5387 : W 3 73 > 5387 := by
  sorry

/-- `W(3, 76) > 5707`. -/
theorem W_3_76_gt_5707 : W 3 76 > 5707 := by
  sorry

/-- `W(3, 77) > 5825`. -/
theorem W_3_77_gt_5825 : W 3 77 > 5825 := by
  sorry

/-- `W(3, 78) > 5847`. -/
theorem W_3_78_gt_5847 : W 3 78 > 5847 := by
  sorry

/-- `W(3, 79) > 5946`. -/
theorem W_3_79_gt_5946 : W 3 79 > 5946 := by
  sorry

/-- `W(3, 80) > 6060`. -/
theorem W_3_80_gt_6060 : W 3 80 > 6060 := by
  sorry

/-- `W(3, 81) > 6144`. -/
theorem W_3_81_gt_6144 : W 3 81 > 6144 := by
  sorry

/-- `W(3, 83) > 6611`. -/
theorem W_3_83_gt_6611 : W 3 83 > 6611 := by
  sorry

/-- `W(3, 84) > 6657`. -/
theorem W_3_84_gt_6657 : W 3 84 > 6657 := by
  sorry

/-- `W(3, 86) > 6859`. -/
theorem W_3_86_gt_6859 : W 3 86 > 6859 := by
  sorry

/-- `W(3, 87) > 6976`. -/
theorem W_3_87_gt_6976 : W 3 87 > 6976 := by
  sorry

/-- `W(3, 88) > 7184`. -/
theorem W_3_88_gt_7184 : W 3 88 > 7184 := by
  sorry

/-- `W(3, 89) > 7286`. -/
theorem W_3_89_gt_7286 : W 3 89 > 7286 := by
  sorry

/-- `W(3, 90) > 7387`. -/
theorem W_3_90_gt_7387 : W 3 90 > 7387 := by
  sorry

/-- `W(3, 91) > 7441`. -/
theorem W_3_91_gt_7441 : W 3 91 > 7441 := by
  sorry

/-- `W(3, 92) > 7548`. -/
theorem W_3_92_gt_7548 : W 3 92 > 7548 := by
  sorry

/-- `W(3, 93) > 7638`. -/
theorem W_3_93_gt_7638 : W 3 93 > 7638 := by
  sorry

/-- `W(3, 94) > 7697`. -/
theorem W_3_94_gt_7697 : W 3 94 > 7697 := by
  sorry

/-- `W(3, 95) > 7755`. -/
theorem W_3_95_gt_7755 : W 3 95 > 7755 := by
  sorry

/-- `W(3, 96) > 8004`. -/
theorem W_3_96_gt_8004 : W 3 96 > 8004 := by
  sorry

/-- `W(3, 97) > 8056`. -/
theorem W_3_97_gt_8056 : W 3 97 > 8056 := by
  sorry

/-- `W(3, 98) > 8319`. -/
theorem W_3_98_gt_8319 : W 3 98 > 8319 := by
  sorry

/-- `W(3, 99) > 8563`. -/
theorem W_3_99_gt_8563 : W 3 99 > 8563 := by
  sorry

/-- `W(3, 100) > 8699`. -/
theorem W_3_100_gt_8699 : W 3 100 > 8699 := by
  sorry

/-- `W(3, 101) > 8872`. -/
theorem W_3_101_gt_8872 : W 3 101 > 8872 := by
  sorry

/-- `W(3, 102) > 9000`. -/
theorem W_3_102_gt_9000 : W 3 102 > 9000 := by
  sorry

/-- `W(3, 103) > 9131`. -/
theorem W_3_103_gt_9131 : W 3 103 > 9131 := by
  sorry

/-- `W(3, 104) > 9299`. -/
theorem W_3_104_gt_9299 : W 3 104 > 9299 := by
  sorry

/-- `W(3, 105) > 9448`. -/
theorem W_3_105_gt_9448 : W 3 105 > 9448 := by
  sorry

/-- `W(3, 106) > 9663`. -/
theorem W_3_106_gt_9663 : W 3 106 > 9663 := by
  sorry

/-- `W(3, 107) > 9827`. -/
theorem W_3_107_gt_9827 : W 3 107 > 9827 := by
  sorry

/-- `W(3, 108) > 9920`. -/
theorem W_3_108_gt_9920 : W 3 108 > 9920 := by
  sorry

/-- `W(3, 109) > 10085`. -/
theorem W_3_109_gt_10085 : W 3 109 > 10085 := by
  sorry

/-- `W(3, 110) > 10355`. -/
theorem W_3_110_gt_10355 : W 3 110 > 10355 := by
  sorry

/-- `W(3, 111) > 10526`. -/
theorem W_3_111_gt_10526 : W 3 111 > 10526 := by
  sorry

/-- `W(3, 112) > 10813`. -/
theorem W_3_112_gt_10813 : W 3 112 > 10813 := by
  sorry

/-- `W(3, 113) > 10895`. -/
theorem W_3_113_gt_10895 : W 3 113 > 10895 := by
  sorry

/-- `W(3, 114) > 10980`. -/
theorem W_3_114_gt_10980 : W 3 114 > 10980 := by
  sorry

/-- `W(3, 115) > 11353`. -/
theorem W_3_115_gt_11353 : W 3 115 > 11353 := by
  sorry

/-- `W(3, 116) > 11458`. -/
theorem W_3_116_gt_11458 : W 3 116 > 11458 := by
  sorry

/-- `W(3, 117) > 11670`. -/
theorem W_3_117_gt_11670 : W 3 117 > 11670 := by
  sorry

/-- `W(3, 118) > 11849`. -/
theorem W_3_118_gt_11849 : W 3 118 > 11849 := by
  sorry

/-- `W(3, 119) > 12527`. -/
theorem W_3_119_gt_12527 : W 3 119 > 12527 := by
  sorry

/-- `W(3, 120) > 12616`. -/
theorem W_3_120_gt_12616 : W 3 120 > 12616 := by
  sorry

/-- `W(3, 121) > 12637`. -/
theorem W_3_121_gt_12637 : W 3 121 > 12637 := by
  sorry

/-- `W(3, 122) > 12740`. -/
theorem W_3_122_gt_12740 : W 3 122 > 12740 := by
  sorry

/-- `W(3, 123) > 13203`. -/
theorem W_3_123_gt_13203 : W 3 123 > 13203 := by
  sorry

/-- `W(3, 124) > 13210`. -/
theorem W_3_124_gt_13210 : W 3 124 > 13210 := by
  sorry

/-- `W(3, 125) > 13261`. -/
theorem W_3_125_gt_13261 : W 3 125 > 13261 := by
  sorry

/-- `W(3, 126) > 13406`. -/
theorem W_3_126_gt_13406 : W 3 126 > 13406 := by
  sorry

/-- `W(3, 127) > 13735`. -/
theorem W_3_127_gt_13735 : W 3 127 > 13735 := by
  sorry

/-- `W(3, 128) > 14037`. -/
theorem W_3_128_gt_14037 : W 3 128 > 14037 := by
  sorry

/-- `W(3, 129) > 14135`. -/
theorem W_3_129_gt_14135 : W 3 129 > 14135 := by
  sorry

/-- `W(3, 130) > 15006`. -/
theorem W_3_130_gt_15006 : W 3 130 > 15006 := by
  sorry

/-- `W(3, 131) > 15395`. -/
theorem W_3_131_gt_15395 : W 3 131 > 15395 := by
  sorry

/-- `W(3, 132) > 15520`. -/
theorem W_3_132_gt_15520 : W 3 132 > 15520 := by
  sorry

/-- `W(3, 133) > 15955`. -/
theorem W_3_133_gt_15955 : W 3 133 > 15955 := by
  sorry

/-- `W(3, 134) > 16026`. -/
theorem W_3_134_gt_16026 : W 3 134 > 16026 := by
  sorry

/-- `W(3, 135) > 16073`. -/
theorem W_3_135_gt_16073 : W 3 135 > 16073 := by
  sorry

/-- `W(3, 136) > 16073`. -/
theorem W_3_136_gt_16073 : W 3 136 > 16073 := by
  sorry

/-- `W(3, 137) > 16084`. -/
theorem W_3_137_gt_16084 : W 3 137 > 16084 := by
  sorry

/-- `W(3, 138) > 16541`. -/
theorem W_3_138_gt_16541 : W 3 138 > 16541 := by
  sorry

/-- `W(3, 139) > 16620`. -/
theorem W_3_139_gt_16620 : W 3 139 > 16620 := by
  sorry

/-- `W(3, 140) > 17635`. -/
theorem W_3_140_gt_17635 : W 3 140 > 17635 := by
  sorry

/-- `W(3, 141) > 17635`. -/
theorem W_3_141_gt_17635 : W 3 141 > 17635 := by
  sorry

/-- `W(3, 142) > 17793`. -/
theorem W_3_142_gt_17793 : W 3 142 > 17793 := by
  sorry

/-- `W(3, 143) > 17793`. -/
theorem W_3_143_gt_17793 : W 3 143 > 17793 := by
  sorry

/-- `W(3, 144) > 17793`. -/
theorem W_3_144_gt_17793 : W 3 144 > 17793 := by
  sorry

/-- `W(3, 145) > 17839`. -/
theorem W_3_145_gt_17839 : W 3 145 > 17839 := by
  sorry

/-- `W(3, 146) > 18312`. -/
theorem W_3_146_gt_18312 : W 3 146 > 18312 := by
  sorry

/-- `W(3, 147) > 18320`. -/
theorem W_3_147_gt_18320 : W 3 147 > 18320 := by
  sorry

/-- `W(3, 148) > 18655`. -/
theorem W_3_148_gt_18655 : W 3 148 > 18655 := by
  sorry

/-- `W(3, 149) > 18688`. -/
theorem W_3_149_gt_18688 : W 3 149 > 18688 := by
  sorry

/-- `W(3, 150) > 18764`. -/
theorem W_3_150_gt_18764 : W 3 150 > 18764 := by
  sorry

/-- `W(3, 151) > 19687`. -/
theorem W_3_151_gt_19687 : W 3 151 > 19687 := by
  sorry

/-- `W(3, 152) > 19803`. -/
theorem W_3_152_gt_19803 : W 3 152 > 19803 := by
  sorry

/-- `W(3, 153) > 19929`. -/
theorem W_3_153_gt_19929 : W 3 153 > 19929 := by
  sorry

/-- `W(3, 154) > 20181`. -/
theorem W_3_154_gt_20181 : W 3 154 > 20181 := by
  sorry

/-- `W(3, 155) > 20694`. -/
theorem W_3_155_gt_20694 : W 3 155 > 20694 := by
  sorry

/-- `W(3, 156) > 21049`. -/
theorem W_3_156_gt_21049 : W 3 156 > 21049 := by
  sorry

/-- `W(3, 157) > 21483`. -/
theorem W_3_157_gt_21483 : W 3 157 > 21483 := by
  sorry

/-- `W(3, 158) > 21848`. -/
theorem W_3_158_gt_21848 : W 3 158 > 21848 := by
  sorry

/-- `W(3, 159) > 22100`. -/
theorem W_3_159_gt_22100 : W 3 159 > 22100 := by
  sorry

/-- `W(3, 160) > 22185`. -/
theorem W_3_160_gt_22185 : W 3 160 > 22185 := by
  sorry

/-- `W(3, 161) > 22425`. -/
theorem W_3_161_gt_22425 : W 3 161 > 22425 := by
  sorry

/-- `W(3, 162) > 22650`. -/
theorem W_3_162_gt_22650 : W 3 162 > 22650 := by
  sorry

/-- `W(3, 163) > 22889`. -/
theorem W_3_163_gt_22889 : W 3 163 > 22889 := by
  sorry

/-- `W(3, 164) > 23330`. -/
theorem W_3_164_gt_23330 : W 3 164 > 23330 := by
  sorry

/-- `W(3, 165) > 23536`. -/
theorem W_3_165_gt_23536 : W 3 165 > 23536 := by
  sorry

/-- `W(3, 166) > 23674`. -/
theorem W_3_166_gt_23674 : W 3 166 > 23674 := by
  sorry

/-- `W(3, 167) > 23938`. -/
theorem W_3_167_gt_23938 : W 3 167 > 23938 := by
  sorry

/-- `W(3, 168) > 24315`. -/
theorem W_3_168_gt_24315 : W 3 168 > 24315 := by
  sorry

/-- `W(3, 169) > 24363`. -/
theorem W_3_169_gt_24363 : W 3 169 > 24363 := by
  sorry

/-- `W(3, 170) > 24709`. -/
theorem W_3_170_gt_24709 : W 3 170 > 24709 := by
  sorry

/-- `W(3, 171) > 25249`. -/
theorem W_3_171_gt_25249 : W 3 171 > 25249 := by
  sorry

/-- `W(3, 172) > 25365`. -/
theorem W_3_172_gt_25365 : W 3 172 > 25365 := by
  sorry

/-- `W(3, 173) > 25475`. -/
theorem W_3_173_gt_25475 : W 3 173 > 25475 := by
  sorry

/-- `W(3, 174) > 25522`. -/
theorem W_3_174_gt_25522 : W 3 174 > 25522 := by
  sorry

/-- `W(3, 175) > 26292`. -/
theorem W_3_175_gt_26292 : W 3 175 > 26292 := by
  sorry

/-- `W(3, 176) > 26430`. -/
theorem W_3_176_gt_26430 : W 3 176 > 26430 := by
  sorry

/-- `W(3, 177) > 26893`. -/
theorem W_3_177_gt_26893 : W 3 177 > 26893 := by
  sorry

/-- `W(3, 178) > 27188`. -/
theorem W_3_178_gt_27188 : W 3 178 > 27188 := by
  sorry

/-- `W(3, 179) > 27470`. -/
theorem W_3_179_gt_27470 : W 3 179 > 27470 := by
  sorry

/-- `W(3, 180) > 28231`. -/
theorem W_3_180_gt_28231 : W 3 180 > 28231 := by
  sorry

/-- `W(3, 181) > 28518`. -/
theorem W_3_181_gt_28518 : W 3 181 > 28518 := by
  sorry

/-- `W(3, 182) > 28660`. -/
theorem W_3_182_gt_28660 : W 3 182 > 28660 := by
  sorry

/-- `W(3, 183) > 29098`. -/
theorem W_3_183_gt_29098 : W 3 183 > 29098 := by
  sorry

/-- `W(3, 184) > 29656`. -/
theorem W_3_184_gt_29656 : W 3 184 > 29656 := by
  sorry

/-- `W(3, 185) > 29889`. -/
theorem W_3_185_gt_29889 : W 3 185 > 29889 := by
  sorry

/-- `W(3, 186) > 29907`. -/
theorem W_3_186_gt_29907 : W 3 186 > 29907 := by
  sorry

/-- `W(3, 187) > 29983`. -/
theorem W_3_187_gt_29983 : W 3 187 > 29983 := by
  sorry

/-- `W(3, 188) > 30935`. -/
theorem W_3_188_gt_30935 : W 3 188 > 30935 := by
  sorry

/-- `W(3, 189) > 30956`. -/
theorem W_3_189_gt_30956 : W 3 189 > 30956 := by
  sorry

/-- `W(3, 190) > 31458`. -/
theorem W_3_190_gt_31458 : W 3 190 > 31458 := by
  sorry

/-- `W(3, 191) > 31614`. -/
theorem W_3_191_gt_31614 : W 3 191 > 31614 := by
  sorry

/-- `W(3, 192) > 31623`. -/
theorem W_3_192_gt_31623 : W 3 192 > 31623 := by
  sorry

/-- `W(3, 193) > 31898`. -/
theorem W_3_193_gt_31898 : W 3 193 > 31898 := by
  sorry

/-- `W(3, 194) > 32055`. -/
theorem W_3_194_gt_32055 : W 3 194 > 32055 := by
  sorry

/-- `W(3, 195) > 32055`. -/
theorem W_3_195_gt_32055 : W 3 195 > 32055 := by
  sorry

/-- `W(3, 196) > 32943`. -/
theorem W_3_196_gt_32943 : W 3 196 > 32943 := by
  sorry

/-- `W(3, 197) > 33046`. -/
theorem W_3_197_gt_33046 : W 3 197 > 33046 := by
  sorry

/-- `W(3, 198) > 33543`. -/
theorem W_3_198_gt_33543 : W 3 198 > 33543 := by
  sorry

/-- `W(3, 199) > 33574`. -/
theorem W_3_199_gt_33574 : W 3 199 > 33574 := by
  sorry

/-- `W(3, 200) > 33832`. -/
theorem W_3_200_gt_33832 : W 3 200 > 33832 := by
  sorry

end Green14
