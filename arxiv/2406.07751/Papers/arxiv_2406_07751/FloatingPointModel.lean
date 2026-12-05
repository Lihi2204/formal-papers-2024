module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Romano, "A square root algorithm
   faster than Newton's method for multiprecision numbers, using floating-point arithmetic",
   arXiv:2406.07751 (v1), https://arxiv.org/abs/2406.07751v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding
public import PaperLib.NumericalAnalysis.FloatingPoint.ExactInteger
public import Papers.arxiv_2406_07751.DigitGuess

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Floating-Point Value Set and Arithmetic Relative-Error Bounds

This module formalizes Sections 5.1 and 5.2 of Fabio Romano, *"A square root algorithm faster than
Newton's method for multiprecision numbers, using floating-point arithmetic"*
(`arXiv:2406.07751v1`), built on canonical IEEE-754 binade arithmetic, exact integer
representability, directed rounding, and neighbor operators from
`PaperLib.NumericalAnalysis.FloatingPoint.{Binade,ExactInteger,DirectedRounding}`:

1. **Bounded non-negative floating-point set $\mathcal{F} \subseteq \mathbb{Q}$ and operations**
   (`nonnegFloatSet`, `exists_ratCast_of_mem_nonnegFloatSet`,
   `mem_nonnegFloatSet_iff_isBinaryFloat`, `largestNonnegFloat`,
   `nonnegFloatSet_natCast_of_le_two_pow`, `isGreatest_nonnegFloatSet_rdBinade`,
   `rnBinade_mem_nonnegFloatSet_of_le_largest`, `rnBinade_nearest_nonnegFloatSet`,
   `isLeast_nonnegFloatSet_nextUpBinade`, `isGreatest_nonnegFloatSet_nextDownBinade`,
   `rnAdd_mem_nonnegFloatSet`, `rnMul_mem_nonnegFloatSet`, `rnDiv_mem_nonnegFloatSet`,
   `rnSqrt_mem_nonnegFloatSet`): formalization of Definition 5.1 and closure/extremality of
   Definitions 5.2–5.6 (`RD`, `RN`, `nextUp`, `nextDown`, `\oplus`, `\odot`, `\oslash`) on
   `nonnegFloatSet p eMin eMax`.
2. **Arithmetic relative error bounds** (`sum_relError_exact`, `sum_rnAdd_relError_exact`,
   `sum_linearRelError_le`, `prod_relError_exact`, `prod_rnMul_relError_exact`,
   `prod_linearRelError_le`, `quot_relError_exact`, `quot_rnDiv_relError_exact`,
   `quot_linearRelError_le`, `sqrt_relError_exact`, `sqrt_rnSqrt_relError_exact`,
   `sqrt_linearRelError_le`): exact and first-order (linearized) relative error decompositions
   from Section 5.2.2 in terms of `FloatingPoint.unitRoundoff p = 2 ^ (-p)`.

## Main declarations

- `Papers.arxiv_2406_07751.nonnegFloatSet`,
  `Papers.arxiv_2406_07751.exists_ratCast_of_mem_nonnegFloatSet`,
  `Papers.arxiv_2406_07751.mem_nonnegFloatSet_iff_isBinaryFloat`,
  `Papers.arxiv_2406_07751.largestNonnegFloat`,
  `Papers.arxiv_2406_07751.nonnegFloatSet_natCast_of_le_two_pow`
- `Papers.arxiv_2406_07751.isGreatest_nonnegFloatSet_rdBinade`,
  `Papers.arxiv_2406_07751.rnBinade_mem_nonnegFloatSet_of_le_largest`,
  `Papers.arxiv_2406_07751.rnBinade_nearest_nonnegFloatSet`,
  `Papers.arxiv_2406_07751.isLeast_nonnegFloatSet_nextUpBinade`,
  `Papers.arxiv_2406_07751.isGreatest_nonnegFloatSet_nextDownBinade`,
  `Papers.arxiv_2406_07751.rnAdd_mem_nonnegFloatSet`,
  `Papers.arxiv_2406_07751.rnMul_mem_nonnegFloatSet`,
  `Papers.arxiv_2406_07751.rnDiv_mem_nonnegFloatSet`,
  `Papers.arxiv_2406_07751.rnSqrt_mem_nonnegFloatSet`
- `Papers.arxiv_2406_07751.sum_relError_exact`,
  `Papers.arxiv_2406_07751.sum_rnAdd_relError_exact`,
  `Papers.arxiv_2406_07751.sum_linearRelError_le`,
  `Papers.arxiv_2406_07751.prod_relError_exact`,
  `Papers.arxiv_2406_07751.prod_rnMul_relError_exact`,
  `Papers.arxiv_2406_07751.prod_linearRelError_le`,
  `Papers.arxiv_2406_07751.quot_relError_exact`,
  `Papers.arxiv_2406_07751.quot_rnDiv_relError_exact`,
  `Papers.arxiv_2406_07751.quot_linearRelError_le`,
  `Papers.arxiv_2406_07751.sqrt_relError_exact`,
  `Papers.arxiv_2406_07751.sqrt_rnSqrt_relError_exact`,
  `Papers.arxiv_2406_07751.sqrt_linearRelError_le`

## Source correspondence

- `square_root_algorithm.tex`:
  - Section 5.1, Definitions 5.1–5.6 (lines 351–415) & line 505: `nonnegFloatSet`,
    `exists_ratCast_of_mem_nonnegFloatSet`, `mem_nonnegFloatSet_iff_isBinaryFloat`,
    `nonnegFloatSet_natCast_of_le_two_pow`, `isGreatest_nonnegFloatSet_rdBinade`,
    `rnBinade_nearest_nonnegFloatSet`, `isLeast_nonnegFloatSet_nextUpBinade`,
    `isGreatest_nonnegFloatSet_nextDownBinade`, `rnAdd_mem_nonnegFloatSet`,
    `rnMul_mem_nonnegFloatSet`, `rnDiv_mem_nonnegFloatSet`.
  - Section 5.2.1 (Unit roundoff, lines 418–441): imported directly from
    `PaperLib.NumericalAnalysis.FloatingPoint.DirectedRounding`
    (`unsignedRelError_rnBinade_le`, `unsignedRelError_rdBinade_le`,
    `unsignedRelError_nextUp_rdBinade_le`, `unsignedRelError_nextUpBinade_le`,
    `unsignedRelError_nextDownBinade_le`).
  - Section 5.2.2 (Arithmetic relative errors, lines 443–501): `sum_relError_exact`,
    `sum_rnAdd_relError_exact`, `sum_linearRelError_le`, `prod_relError_exact`,
    `prod_rnMul_relError_exact`, `prod_linearRelError_le`, `quot_relError_exact`,
    `quot_rnDiv_relError_exact`, `quot_linearRelError_le`, `sqrt_relError_exact`,
    `sqrt_rnSqrt_relError_exact`, `sqrt_linearRelError_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07751

open FloatingPoint

/-! ### Section 5.1: Bounded floating-point value set `ℱ` and bounded-range operations -/

section NonnegFloatSet

/-- The set `ℱ` of non-negative radix-2 precision-`p` floating-point numbers with exponent range
`[eMin, eMax]` (Definition 5.1):
`{0} ∪ {m * 2 ^ e | eMin ≤ e ≤ eMax, 1 ≤ m < 2, m * 2 ^ (p - 1) ∈ ℤ}`. -/
def nonnegFloatSet (p : ℕ) (eMin eMax : ℤ) : Set ℝ :=
  {0} ∪ {x : ℝ | ∃ (e : ℤ) (m : ℝ),
    eMin ≤ e ∧ e ≤ eMax ∧ 1 ≤ m ∧ m < 2 ∧
      (∃ k : ℤ, m = (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))) ∧
      x = m * (2 : ℝ) ^ e}

theorem nonnegFloatSet_def (p : ℕ) (eMin eMax : ℤ) :
    nonnegFloatSet p eMin eMax =
      {0} ∪ {x : ℝ | ∃ (e : ℤ) (m : ℝ),
        eMin ≤ e ∧ e ≤ eMax ∧ 1 ≤ m ∧ m < 2 ∧
          (∃ k : ℤ, m = (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))) ∧
          x = m * (2 : ℝ) ^ e} := by rfl

@[simp] theorem zero_mem_nonnegFloatSet (p : ℕ) (eMin eMax : ℤ) :
    (0 : ℝ) ∈ nonnegFloatSet p eMin eMax :=
  Set.mem_union_left _ rfl

/-- Every element of `nonnegFloatSet p eMin eMax` is non-negative. -/
theorem nonneg_of_mem_nonnegFloatSet {p : ℕ} {eMin eMax : ℤ} {x : ℝ}
    (hx : x ∈ nonnegFloatSet p eMin eMax) : 0 ≤ x := by
  rcases hx with rfl | ⟨e, m, _, _, hm1, _, _, rfl⟩
  · exact le_rfl
  · positivity

/-- Every element of `nonnegFloatSet p eMin eMax` is rational (`ℱ ⊆ ℚ`, Definition 5.1). -/
theorem exists_ratCast_of_mem_nonnegFloatSet {p : ℕ} {eMin eMax : ℤ} {x : ℝ}
    (hx : x ∈ nonnegFloatSet p eMin eMax) : ∃ q : ℚ, x = (q : ℝ) := by
  rcases hx with rfl | ⟨e, m, _, _, _, _, ⟨k, rfl⟩, rfl⟩
  · exact ⟨0, by norm_num⟩
  · refine ⟨(k : ℚ) * (2 : ℚ) ^ (1 - (p : ℤ)) * (2 : ℚ) ^ e, ?_⟩
    push_cast
    rfl

/-- Bridge between `nonnegFloatSet p eMin eMax` and `FloatingPoint.IsBinaryFloat`:
for `1 ≤ p`, `x ∈ nonnegFloatSet p eMin eMax` if and only if `x = 0` or `x > 0` is a precision-`p`
binary float with `eMin ≤ binadeExponent x ≤ eMax`. -/
theorem mem_nonnegFloatSet_iff_isBinaryFloat {p : ℕ} (hp : 1 ≤ p) (eMin eMax : ℤ) (x : ℝ) :
    x ∈ nonnegFloatSet p eMin eMax ↔
      x = 0 ∨ (0 < x ∧ IsBinaryFloat p x ∧ eMin ≤ binadeExponent x ∧ binadeExponent x ≤ eMax) := by
  have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have hpow_pred : (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (1 - (p : ℤ)) = 1 := by
    rw [← zpow_natCast, hp1, ← zpow_add₀ h2ne]; norm_num
  have hpow_p : (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - (p : ℤ)) = 2 := by
    rw [← zpow_natCast, ← zpow_add₀ h2ne, show (p : ℤ) + (1 - (p : ℤ)) = 1 by ring, zpow_one]
  constructor
  · rintro (rfl | ⟨e, m, heMin, heMax, hm1, hm2, ⟨k, rfl⟩, rfl⟩)
    · exact Or.inl rfl
    · right
      have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (p : ℤ)) := by positivity
      have he_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
      have hk_lo_r : ((2 ^ (p - 1) : ℤ) : ℝ) ≤ (k : ℝ) := by
        refine le_of_mul_le_mul_right ?_ hu_pos
        push_cast
        linarith
      have hk_hi_r : (k : ℝ) < ((2 ^ p : ℤ) : ℝ) := by
        refine lt_of_mul_lt_mul_right ?_ hu_pos.le
        push_cast
        linarith
      have hk_lo : (2 ^ (p - 1) : ℤ) ≤ k := by exact_mod_cast hk_lo_r
      have hk_hi : k < (2 ^ p : ℤ) := by exact_mod_cast hk_hi_r
      have hk_nn : 0 ≤ k := le_trans (by positivity) hk_lo
      have hlo_nat : 2 ^ (p - 1) ≤ k.natAbs := by
        exact_mod_cast (by rwa [Int.natAbs_of_nonneg hk_nn] : (2 ^ (p - 1) : ℤ) ≤ k.natAbs)
      have hhi_nat : k.natAbs < 2 ^ p := by
        exact_mod_cast (by rwa [Int.natAbs_of_nonneg hk_nn] : (k.natAbs : ℤ) < 2 ^ p)
      have hx_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e :=
        mul_pos (lt_of_lt_of_le zero_lt_one hm1) he_pos
      have hx_eq : (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e =
          (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
        rw [mul_assoc, ← zpow_add₀ h2ne]
        congr 2; ring
      have hexp : binadeExponent ((k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e) = e := by
        rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
        refine ⟨?_, ?_⟩
        · simpa using mul_le_mul_of_nonneg_right hm1 he_pos.le
        · rw [zpow_add₀ h2ne, zpow_one, mul_comm ((2 : ℝ) ^ e) 2]
          exact mul_lt_mul_of_pos_right hm2 he_pos
      have hflt : IsBinaryFloat p ((k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e) := by
        rw [isBinaryFloat_iff]
        exact Or.inr ⟨e, k, hlo_nat, hhi_nat, hx_eq⟩
      rw [hexp]
      exact ⟨hx_pos, hflt, heMin, heMax⟩
  · rintro (rfl | ⟨hx_pos, hx_flt, heMin, heMax⟩)
    · exact Set.mem_union_left _ rfl
    · right
      rw [isBinaryFloat_iff] at hx_flt
      rcases hx_flt with rfl | ⟨e, k, hlo_nat, hhi_nat, rfl⟩
      · exact False.elim (lt_irrefl 0 hx_pos)
      · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
        have hk_pos : 0 < (k : ℝ) := pos_of_mul_pos_left hx_pos hu_pos.le
        have hk_nn : 0 ≤ k := by exact_mod_cast hk_pos.le
        have hk_lo : (2 ^ (p - 1) : ℤ) ≤ k := by
          have : (2 ^ (p - 1) : ℤ) ≤ (k.natAbs : ℤ) := by exact_mod_cast hlo_nat
          rwa [Int.natAbs_of_nonneg hk_nn] at this
        have hk_hi : k < (2 ^ p : ℤ) := by
          have : (k.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hhi_nat
          rwa [Int.natAbs_of_nonneg hk_nn] at this
        have hu1_pos : (0 : ℝ) < (2 : ℝ) ^ (1 - (p : ℤ)) := by positivity
        have hm1 : 1 ≤ (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) := by
          rw [← hpow_pred]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_lo) hu1_pos.le
        have hm2 : (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) < 2 := by
          have hk_hi_r : (k : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast hk_hi
          calc (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ))
              < (2 : ℝ) ^ p * (2 : ℝ) ^ (1 - (p : ℤ)) :=
                mul_lt_mul_of_pos_right hk_hi_r hu1_pos
            _ = 2 := hpow_p
        have hx_split : (k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) =
            (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) * (2 : ℝ) ^ e := by
          rw [mul_assoc, ← zpow_add₀ h2ne]
          congr 2; ring
        have hexp : binadeExponent ((k : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
          rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos, hx_split]
          have he_pos : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
          refine ⟨?_, ?_⟩
          · simpa using mul_le_mul_of_nonneg_right hm1 he_pos.le
          · rw [zpow_add₀ h2ne, zpow_one, mul_comm ((2 : ℝ) ^ e) 2]
            exact mul_lt_mul_of_pos_right hm2 he_pos
        rw [hexp] at heMin heMax
        exact ⟨e, (k : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)), heMin, heMax, hm1, hm2, ⟨k, rfl⟩, hx_split⟩

/-- Every element of `nonnegFloatSet p eMin eMax` belongs to `IsBinaryFloat p` for `1 ≤ p`. -/
theorem isBinaryFloat_of_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {x : ℝ}
    (hx : x ∈ nonnegFloatSet p eMin eMax) : IsBinaryFloat p x := by
  rw [mem_nonnegFloatSet_iff_isBinaryFloat hp] at hx
  rcases hx with rfl | ⟨_, hflt, _⟩
  · exact isBinaryFloat_zero p
  · exact hflt

/-- Any positive precision-`p` binary float `x` with `(2 : ℝ) ^ eMin ≤ x < (2 : ℝ) ^ (eMax + 1)`
belongs to `nonnegFloatSet p eMin eMax`. -/
theorem mem_nonnegFloatSet_of_isBinaryFloat_bounds {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ}
    {x : ℝ} (hflt : IsBinaryFloat p x) (hlo : (2 : ℝ) ^ eMin ≤ x)
    (hhi : x < (2 : ℝ) ^ (eMax + 1)) :
    x ∈ nonnegFloatSet p eMin eMax := by
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hlo
  have h2lt : (1 : ℝ) < 2 := by norm_num
  have hexp_lo : eMin ≤ binadeExponent x := by
    have habs : x < (2 : ℝ) ^ (binadeExponent x + 1) := by
      simpa [abs_of_pos hx_pos] using abs_lt_zpow_binadeExponent_add_one hx_pos.ne'
    have hlt_pow : (2 : ℝ) ^ eMin < (2 : ℝ) ^ (binadeExponent x + 1) := lt_of_le_of_lt hlo habs
    have hlt_e : eMin < binadeExponent x + 1 := (zpow_lt_zpow_iff_right₀ h2lt).mp hlt_pow
    omega
  have hexp_hi : binadeExponent x ≤ eMax := by
    have hpow_le : (2 : ℝ) ^ binadeExponent x ≤ x := by
      simpa [abs_of_pos hx_pos] using zpow_binadeExponent_le_abs hx_pos.ne'
    have hlt_pow : (2 : ℝ) ^ binadeExponent x < (2 : ℝ) ^ (eMax + 1) := lt_of_le_of_lt hpow_le hhi
    have hlt_e : binadeExponent x < eMax + 1 := (zpow_lt_zpow_iff_right₀ h2lt).mp hlt_pow
    omega
  exact (mem_nonnegFloatSet_iff_isBinaryFloat hp eMin eMax x).mpr
    (Or.inr ⟨hx_pos, hflt, hexp_lo, hexp_hi⟩)

/-- Every power of two `2 ^ e` with `eMin ≤ e ≤ eMax` belongs to `nonnegFloatSet p eMin eMax`
when `1 ≤ p`. -/
theorem zpow_two_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax e : ℤ}
    (hlo : eMin ≤ e) (hhi : e ≤ eMax) :
    (2 : ℝ) ^ e ∈ nonnegFloatSet p eMin eMax := by
  rw [mem_nonnegFloatSet_iff_isBinaryFloat hp]
  exact Or.inr ⟨by positivity, isBinaryFloat_zpow_two hp e,
    by rwa [binadeExponent_zpow_two], by rwa [binadeExponent_zpow_two]⟩

/-- Non-vacuity witness for Definition 5.1: for `1 ≤ p` and `eMin ≤ 0 ≤ eMax`, `1` and `2 ^ eMax`
belong to `nonnegFloatSet p eMin eMax`. -/
theorem exists_pos_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ}
    (hmin : eMin ≤ 0) (hmax : 0 ≤ eMax) :
    (1 : ℝ) ∈ nonnegFloatSet p eMin eMax ∧
      (2 : ℝ) ^ eMax ∈ nonnegFloatSet p eMin eMax :=
  ⟨by simpa using zpow_two_mem_nonnegFloatSet hp hmin hmax,
    zpow_two_mem_nonnegFloatSet hp (le_trans hmin hmax) le_rfl⟩

/-- Largest finite element `(2 ^ p - 1) * 2 ^ (eMax + 1 - p) = (2 - 2 ^ (1 - p)) * 2 ^ eMax`
in `nonnegFloatSet p eMin eMax`. -/
noncomputable def largestNonnegFloat (p : ℕ) (eMax : ℤ) : ℝ :=
  ((2 ^ p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (eMax + 1 - (p : ℤ))

theorem largestNonnegFloat_def (p : ℕ) (eMax : ℤ) :
    largestNonnegFloat p eMax =
      ((2 ^ p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (eMax + 1 - (p : ℤ)) := by rfl

/-- Exact algebraic form `largestNonnegFloat p eMax = 2 ^ (eMax + 1) - 2 ^ (eMax + 1 - p)`. -/
theorem largestNonnegFloat_eq (p : ℕ) (eMax : ℤ) :
    largestNonnegFloat p eMax = (2 : ℝ) ^ (eMax + 1) - (2 : ℝ) ^ (eMax + 1 - (p : ℤ)) := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [largestNonnegFloat_def, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_mul, one_mul, ← zpow_natCast, ← zpow_add₀ h2ne]
  congr 2; ring

/-- `largestNonnegFloat p eMax` is strictly positive, strictly less than `2 ^ (eMax + 1)`, and
belongs to `nonnegFloatSet p eMin eMax` whenever `1 ≤ p` and `eMin ≤ eMax`. -/
theorem largestNonnegFloat_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ}
    (hle : eMin ≤ eMax) :
    0 < largestNonnegFloat p eMax ∧
      largestNonnegFloat p eMax < (2 : ℝ) ^ (eMax + 1) ∧
      largestNonnegFloat p eMax ∈ nonnegFloatSet p eMin eMax := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
  have hpow_pred : 2 ^ (p - 1) ≤ 2 ^ p - 1 := by
    have hpow2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
    have hpos_pred : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by norm_num)
    omega
  have hflt : IsBinaryFloat p (largestNonnegFloat p eMax) := by
    rw [isBinaryFloat_iff]
    refine Or.inr ⟨eMax, ((2 ^ p - 1 : ℕ) : ℤ), ?_, ?_, rfl⟩
    · rw [Int.natAbs_natCast]
      exact hpow_pred
    · rw [Int.natAbs_natCast]
      exact Nat.sub_lt (by positivity) zero_lt_one
  have hge : (2 : ℝ) ^ eMax ≤ largestNonnegFloat p eMax := by
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (eMax + 1 - (p : ℤ)) := by positivity
    calc (2 : ℝ) ^ eMax
        = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (eMax + 1 - (p : ℤ)) := by
          rw [← zpow_natCast, hp1, ← zpow_add₀ h2ne]; congr 1; ring
      _ ≤ ((2 ^ p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (eMax + 1 - (p : ℤ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hpow_pred) hu_pos.le
  have hlt : largestNonnegFloat p eMax < (2 : ℝ) ^ (eMax + 1) := by
    rw [largestNonnegFloat_eq]
    linarith [zpow_pos (by norm_num : (0 : ℝ) < 2) (eMax + 1 - (p : ℤ))]
  have hmin : (2 : ℝ) ^ eMin ≤ largestNonnegFloat p eMax :=
    le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hle) hge
  exact ⟨lt_of_lt_of_le (by positivity) hge, hlt,
    mem_nonnegFloatSet_of_isBinaryFloat_bounds hp hflt hmin hlt⟩

/-- Every element `x ∈ nonnegFloatSet p eMin eMax` satisfies `x ≤ largestNonnegFloat p eMax`. -/
theorem le_largestNonnegFloat_of_mem {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {x : ℝ}
    (hx : x ∈ nonnegFloatSet p eMin eMax) : x ≤ largestNonnegFloat p eMax := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by norm_num)
  rw [mem_nonnegFloatSet_iff_isBinaryFloat hp] at hx
  rcases hx with rfl | ⟨hx_pos, hx_flt, _, heMax⟩
  · have := zpow_pos (by norm_num : (0 : ℝ) < 2) (eMax + 1 - (p : ℤ))
    rw [largestNonnegFloat_def]
    have hpos : (0 : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    positivity
  · rw [isBinaryFloat_iff] at hx_flt
    rcases hx_flt with rfl | ⟨e, m, hm_lo, hm_hi, rfl⟩
    · exact False.elim (lt_irrefl 0 hx_pos)
    · have hu_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := pos_of_mul_pos_left hx_pos hu_pos.le
        exact_mod_cast this
      have hexp : binadeExponent ((m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))) = e := by
        have hm_abs : |(m : ℝ)| = (m.natAbs : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have hlo : (2 : ℝ) ^ (p - 1) ≤ (m.natAbs : ℝ) := by exact_mod_cast hm_lo
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
        rw [binadeExponent_eq_iff hx_pos.ne', abs_of_pos hx_pos]
        refine ⟨?_, ?_⟩
        · calc (2 : ℝ) ^ e
              = (2 : ℝ) ^ (p - 1) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
                rw [← zpow_natCast, hp1, ← zpow_add₀ h2ne]; congr 1; ring
            _ ≤ (m.natAbs : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
                mul_le_mul_of_nonneg_right hlo hu_pos.le
            _ = (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by
                rw [← hm_abs, abs_of_pos (by exact_mod_cast hm_pos)]
        · have hm_lt : (m : ℝ) < (2 : ℝ) ^ p := by
            have hm_nat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
            have hm_z : m < ((2 ^ p : ℕ) : ℤ) := by omega
            exact_mod_cast hm_z
          calc (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
              < (2 : ℝ) ^ p * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
                mul_lt_mul_of_pos_right hm_lt hu_pos
            _ = (2 : ℝ) ^ (e + 1) := by
                rw [← zpow_natCast, ← zpow_add₀ h2ne]; congr 1; ring
      have he_le : e ≤ eMax := by rwa [hexp] at heMax
      have hm_le : (m : ℝ) ≤ ((2 ^ p - 1 : ℕ) : ℝ) := by
        have hm_nat : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
        have hm_z : m ≤ ((2 ^ p - 1 : ℕ) : ℤ) := by omega
        exact_mod_cast hm_z
      calc (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ))
          ≤ ((2 ^ p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) :=
            mul_le_mul_of_nonneg_right hm_le hu_pos.le
        _ ≤ ((2 ^ p - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (eMax + 1 - (p : ℤ)) :=
            mul_le_mul_of_nonneg_left
              (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (Nat.cast_nonneg _)
        _ = largestNonnegFloat p eMax := rfl

/-- Integer representability inside `nonnegFloatSet`: for `1 ≤ p`, `eMin ≤ 0`, `(p : ℤ) ≤ eMax`,
and `n ≤ 2 ^ p`, `(n : ℝ) ∈ nonnegFloatSet p eMin eMax`. -/
theorem nonnegFloatSet_natCast_of_le_two_pow {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ}
    (hmin : eMin ≤ 0) (hmax : (p : ℤ) ≤ eMax) {n : ℕ} (hn : n ≤ 2 ^ p) :
    (n : ℝ) ∈ nonnegFloatSet p eMin eMax := by
  rcases eq_zero_or_pos n with rfl | hnpos
  · simp
  · have hlo : (2 : ℝ) ^ eMin ≤ (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) hmin) h1
    have hhi : (n : ℝ) < (2 : ℝ) ^ (eMax + 1) := by
      have hlt1 : (n : ℝ) < (2 : ℝ) ^ ((p : ℤ) + 1) := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
        have hn' : (n : ℝ) ≤ (2 : ℝ) ^ p := by exact_mod_cast hn
        have hp' : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
        linarith
      exact lt_of_lt_of_le hlt1 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
    exact mem_nonnegFloatSet_of_isBinaryFloat_bounds hp
      (isBinaryFloat_natCast_of_le_two_pow hp hn) hlo hhi

/-- Closure and extremal characterization of `rdBinade p` on `nonnegFloatSet p eMin eMax`
(Definition 5.2): on `{0} ∪ [2 ^ eMin, 2 ^ (eMax + 1))`, `rdBinade p x` is the greatest element of
`{y ∈ nonnegFloatSet p eMin eMax | y ≤ x}`. -/
theorem isGreatest_nonnegFloatSet_rdBinade {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {x : ℝ}
    (hx : x = 0 ∨ ((2 : ℝ) ^ eMin ≤ x ∧ x < (2 : ℝ) ^ (eMax + 1))) :
    IsGreatest {y : ℝ | y ∈ nonnegFloatSet p eMin eMax ∧ y ≤ x} (rdBinade p x) := by
  have hmem : rdBinade p x ∈ nonnegFloatSet p eMin eMax := by
    rcases hx with rfl | ⟨hlo, hhi⟩
    · simp
    · have h2p : IsBinaryFloat p ((2 : ℝ) ^ eMin) := isBinaryFloat_zpow_two hp eMin
      have hrd_lo : (2 : ℝ) ^ eMin ≤ rdBinade p x := by
        rw [← rdBinade_eq_self_of_isBinaryFloat hp h2p]
        exact rdBinade_mono hp hlo
      have hrd_hi : rdBinade p x < (2 : ℝ) ^ (eMax + 1) :=
        lt_of_le_of_lt (rdBinade_le_self p x) hhi
      exact mem_nonnegFloatSet_of_isBinaryFloat_bounds hp (isBinaryFloat_rdBinade hp x)
        hrd_lo hrd_hi
  refine ⟨⟨hmem, rdBinade_le_self p x⟩, ?_⟩
  rintro y ⟨hy_mem, hyx⟩
  exact (isGreatest_rdBinade hp x).2 ⟨isBinaryFloat_of_mem_nonnegFloatSet hp hy_mem, hyx⟩

/-- Closure of `rnBinade p` on `nonnegFloatSet p eMin eMax` under no-overflow/no-underflow
bounds `x = 0 ∨ (2 ^ eMin ≤ x ∧ x ≤ largestNonnegFloat p eMax)`. -/
theorem rnBinade_mem_nonnegFloatSet_of_le_largest {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ}
    (hle : eMin ≤ eMax) {x : ℝ}
    (hx : x = 0 ∨ ((2 : ℝ) ^ eMin ≤ x ∧ x ≤ largestNonnegFloat p eMax)) :
    rnBinade p x ∈ nonnegFloatSet p eMin eMax := by
  rcases hx with rfl | ⟨hlo, hhi⟩
  · simp
  · have hrn_lo : (2 : ℝ) ^ eMin ≤ rnBinade p x := by
      rw [← rnBinade_zpow_two hp eMin]
      exact rnBinade_mono hp hlo
    obtain ⟨_, hlt_max, hmax_mem⟩ := largestNonnegFloat_mem_nonnegFloatSet hp hle
    have hmax_flt : IsBinaryFloat p (largestNonnegFloat p eMax) :=
      isBinaryFloat_of_mem_nonnegFloatSet hp hmax_mem
    have hrn_hi : rnBinade p x < (2 : ℝ) ^ (eMax + 1) := by
      calc rnBinade p x ≤ rnBinade p (largestNonnegFloat p eMax) := rnBinade_mono hp hhi
        _ = largestNonnegFloat p eMax := rnBinade_eq_self_of_isBinaryFloat hp hmax_flt
        _ < (2 : ℝ) ^ (eMax + 1) := hlt_max
    exact mem_nonnegFloatSet_of_isBinaryFloat_bounds hp (isBinaryFloat_rnBinade hp x)
      hrn_lo hrn_hi

/-- Nearest-point property on `nonnegFloatSet p eMin eMax` (Definition 5.3): for `1 ≤ p`,
`rnBinade p x` is at least as close to `x` as every `y ∈ nonnegFloatSet p eMin eMax`. -/
theorem rnBinade_nearest_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) (eMin eMax : ℤ) (x : ℝ)
    {y : ℝ} (hy : y ∈ nonnegFloatSet p eMin eMax) :
    |x - rnBinade p x| ≤ |x - y| :=
  rnBinade_nearest hp x (isBinaryFloat_of_mem_nonnegFloatSet hp hy)

/-- Extremal characterization of `nextUpBinade` on `nonnegFloatSet p eMin eMax` (Definition 5.4):
if `0 < x`, `x ∈ nonnegFloatSet p eMin eMax`, and `nextUpBinade p x < 2 ^ (eMax + 1)`, then
`nextUpBinade p x` is the least element of `nonnegFloatSet p eMin eMax` strictly greater
than `x`. -/
theorem isLeast_nonnegFloatSet_nextUpBinade {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {x : ℝ}
    (hx_pos : 0 < x) (hx_mem : x ∈ nonnegFloatSet p eMin eMax)
    (hhi : nextUpBinade p x < (2 : ℝ) ^ (eMax + 1)) :
    IsLeast {y : ℝ | y ∈ nonnegFloatSet p eMin eMax ∧ x < y} (nextUpBinade p x) := by
  have hx_flt := isBinaryFloat_of_mem_nonnegFloatSet hp hx_mem
  have hx_info := (mem_nonnegFloatSet_iff_isBinaryFloat hp eMin eMax x).mp hx_mem
  have hx_min : (2 : ℝ) ^ eMin ≤ x := by
    rcases hx_info with rfl | ⟨_, _, heMin, _⟩
    · exact False.elim (lt_irrefl 0 hx_pos)
    · exact le_trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) heMin)
        (by simpa [abs_of_pos hx_pos] using zpow_binadeExponent_le_abs hx_pos.ne')
  have hnu_mem : nextUpBinade p x ∈ nonnegFloatSet p eMin eMax :=
    mem_nonnegFloatSet_of_isBinaryFloat_bounds hp (isBinaryFloat_nextUpBinade_pos hp hx_pos hx_flt)
      (le_trans hx_min (self_lt_nextUpBinade p hx_pos).le) hhi
  refine ⟨⟨hnu_mem, self_lt_nextUpBinade p hx_pos⟩, ?_⟩
  rintro y ⟨hy_mem, hxy⟩
  exact (isLeast_nextUpBinade_pos hp hx_pos hx_flt).2
    ⟨isBinaryFloat_of_mem_nonnegFloatSet hp hy_mem, hxy⟩

/-- Extremal characterization of `nextDownBinade` on `nonnegFloatSet p eMin eMax`
(Definition 5.4): if `x ∈ nonnegFloatSet p eMin eMax` and `2 ^ eMin < x`, then
`nextDownBinade p x` is the greatest element of `nonnegFloatSet p eMin eMax` strictly less
than `x`. -/
theorem isGreatest_nonnegFloatSet_nextDownBinade {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} {x : ℝ}
    (hx_mem : x ∈ nonnegFloatSet p eMin eMax) (hlo : (2 : ℝ) ^ eMin < x) :
    IsGreatest {y : ℝ | y ∈ nonnegFloatSet p eMin eMax ∧ y < x} (nextDownBinade p x) := by
  have hx_pos : 0 < x := lt_trans (by positivity) hlo
  have hx_flt := isBinaryFloat_of_mem_nonnegFloatSet hp hx_mem
  have h2min_flt : IsBinaryFloat p ((2 : ℝ) ^ eMin) := isBinaryFloat_zpow_two hp eMin
  have hnd_ge : (2 : ℝ) ^ eMin ≤ nextDownBinade p x :=
    (isGreatest_nextDownBinade_pos hp hx_pos hx_flt).2 ⟨h2min_flt, hlo⟩
  have hx_info := (mem_nonnegFloatSet_iff_isBinaryFloat hp eMin eMax x).mp hx_mem
  have hx_lt_top : x < (2 : ℝ) ^ (eMax + 1) := by
    rcases hx_info with rfl | ⟨_, _, _, heMax⟩
    · exact False.elim (lt_irrefl 0 hx_pos)
    · have h1 : x < (2 : ℝ) ^ (binadeExponent x + 1) := by
        simpa [abs_of_pos hx_pos] using abs_lt_zpow_binadeExponent_add_one hx_pos.ne'
      exact lt_of_lt_of_le h1 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega))
  have hnd_lt_top : nextDownBinade p x < (2 : ℝ) ^ (eMax + 1) :=
    lt_trans (nextDownBinade_lt_self p hx_pos) hx_lt_top
  have hnd_mem : nextDownBinade p x ∈ nonnegFloatSet p eMin eMax :=
    mem_nonnegFloatSet_of_isBinaryFloat_bounds hp
      (isBinaryFloat_nextDownBinade_pos hp hx_pos hx_flt) hnd_ge hnd_lt_top
  refine ⟨⟨hnd_mem, nextDownBinade_lt_self p hx_pos⟩, ?_⟩
  rintro y ⟨hy_mem, hyx⟩
  exact (isGreatest_nextDownBinade_pos hp hx_pos hx_flt).2
    ⟨isBinaryFloat_of_mem_nonnegFloatSet hp hy_mem, hyx⟩

/-- Closure of rounded addition `rnAdd` on `nonnegFloatSet` when no overflow or underflow
occurs (Definition 5.6). -/
theorem rnAdd_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} (hle : eMin ≤ eMax)
    {x y : ℝ}
    (hxy : x + y = 0 ∨ ((2 : ℝ) ^ eMin ≤ x + y ∧ x + y ≤ largestNonnegFloat p eMax)) :
    rnAdd p x y ∈ nonnegFloatSet p eMin eMax := by
  rw [rnAdd_def]
  exact rnBinade_mem_nonnegFloatSet_of_le_largest hp hle hxy

/-- Closure of rounded multiplication `rnMul` on `nonnegFloatSet` when no overflow or underflow
occurs (Definition 5.6). -/
theorem rnMul_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} (hle : eMin ≤ eMax)
    {x y : ℝ}
    (hxy : x * y = 0 ∨ ((2 : ℝ) ^ eMin ≤ x * y ∧ x * y ≤ largestNonnegFloat p eMax)) :
    rnMul p x y ∈ nonnegFloatSet p eMin eMax := by
  rw [rnMul_def]
  exact rnBinade_mem_nonnegFloatSet_of_le_largest hp hle hxy

/-- Closure of rounded division `rnDiv` on `nonnegFloatSet` when no overflow or underflow
occurs (Definition 5.6). -/
theorem rnDiv_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} (hle : eMin ≤ eMax)
    {x y : ℝ}
    (hxy : x / y = 0 ∨ ((2 : ℝ) ^ eMin ≤ x / y ∧ x / y ≤ largestNonnegFloat p eMax)) :
    rnDiv p x y ∈ nonnegFloatSet p eMin eMax := by
  rw [rnDiv_def]
  exact rnBinade_mem_nonnegFloatSet_of_le_largest hp hle hxy

/-- Closure of rounded square root `rnSqrt` on `nonnegFloatSet` when no overflow or underflow
occurs. -/
theorem rnSqrt_mem_nonnegFloatSet {p : ℕ} (hp : 1 ≤ p) {eMin eMax : ℤ} (hle : eMin ≤ eMax)
    {x : ℝ}
    (hx : Real.sqrt x = 0 ∨
      ((2 : ℝ) ^ eMin ≤ Real.sqrt x ∧ Real.sqrt x ≤ largestNonnegFloat p eMax)) :
    rnSqrt p x ∈ nonnegFloatSet p eMin eMax := by
  rw [rnSqrt_def]
  exact rnBinade_mem_nonnegFloatSet_of_le_largest hp hle hx

end NonnegFloatSet

/-! ### Section 5.2: Relative error decompositions for rounded arithmetic -/

section RelativeErrorBounds

/-- Exact expansion of the relative error of floating-point addition:
`((x + y) - [x(1 + εx) + y(1 + εy)](1 + εs)) / (x + y) =
-(x / (x + y) * εx + y / (x + y) * εy + εs + (x / (x + y) * εx + y / (x + y) * εy) * εs)`. -/
theorem sum_relError_exact {x y : ℝ} (hxy : x + y ≠ 0) (εx εy εs : ℝ) :
    ((x + y) - (x * (1 + εx) + y * (1 + εy)) * (1 + εs)) / (x + y) =
      -((x / (x + y) * εx + y / (x + y) * εy + εs) +
        (x / (x + y) * εx + y / (x + y) * εy) * εs) := by
  field_simp [hxy]
  ring

/-- Signed relative error identity directly for `FloatingPoint.rnAdd p xTilde yTilde`. -/
theorem sum_rnAdd_relError_exact (p : ℕ) {x y xTilde yTilde : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) :
    let εx := signedRelError x xTilde
    let εy := signedRelError y yTilde
    let εs := signedRelError (xTilde + yTilde) (rnAdd p xTilde yTilde)
    ((x + y) - rnAdd p xTilde yTilde) / (x + y) =
      if xTilde + yTilde = 0 then
        ((x + y) - 0) / (x + y)
      else
        -((x / (x + y) * εx + y / (x + y) * εy + εs) +
          (x / (x + y) * εx + y / (x + y) * εy) * εs) := by
  dsimp only
  have hx_eq := approx_eq_mul_one_add_signedRelError hx xTilde
  have hy_eq := approx_eq_mul_one_add_signedRelError hy yTilde
  split_ifs with h0
  · rw [rnAdd_def, h0, rnBinade_zero]
  · have hadd : rnAdd p xTilde yTilde =
        (xTilde + yTilde) * (1 + signedRelError (xTilde + yTilde) (rnAdd p xTilde yTilde)) :=
      approx_eq_mul_one_add_signedRelError h0 (rnAdd p xTilde yTilde)
    nth_rw 1 [hadd]
    conv_lhs =>
      arg 1; arg 2; arg 1; rw [hx_eq, hy_eq]
    exact sum_relError_exact hxy _ _ _

/-- First-order relative error bound for the sum of positive quantities `x, y > 0`:
`|x / (x + y) * εx + y / (x + y) * εy + εs| ≤ |εx| + |εy| + unitRoundoff p`
whenever `|εs| ≤ unitRoundoff p`. -/
theorem sum_linearRelError_le (p : ℕ) {x y εx εy εs : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hεs : |εs| ≤ unitRoundoff p) :
    |x / (x + y) * εx + y / (x + y) * εy + εs| ≤ |εx| + |εy| + unitRoundoff p := by
  have hxy : 0 < x + y := by linarith
  have hx1 : x / (x + y) ≤ 1 := (div_le_one hxy).mpr (by linarith)
  have hy1 : y / (x + y) ≤ 1 := (div_le_one hxy).mpr (by linarith)
  calc |x / (x + y) * εx + y / (x + y) * εy + εs|
      ≤ |x / (x + y) * εx + y / (x + y) * εy| + |εs| := abs_add_le _ _
    _ ≤ |x / (x + y) * εx| + |y / (x + y) * εy| + |εs| := by
        linarith [abs_add_le (x / (x + y) * εx) (y / (x + y) * εy)]
    _ = (x / (x + y)) * |εx| + (y / (x + y)) * |εy| + |εs| := by
        rw [abs_mul, abs_mul, abs_of_pos (div_pos hx hxy), abs_of_pos (div_pos hy hxy)]
    _ ≤ 1 * |εx| + 1 * |εy| + unitRoundoff p := by
        have h1 := mul_le_mul_of_nonneg_right hx1 (abs_nonneg εx)
        have h2 := mul_le_mul_of_nonneg_right hy1 (abs_nonneg εy)
        linarith
    _ = |εx| + |εy| + unitRoundoff p := by ring

/-- Exact expansion of the relative error of floating-point multiplication:
`((x * y) - [x(1 + εx) * y(1 + εy)](1 + εp)) / (x * y) =
-(εx + εy + εp + εx * εy + εx * εp + εy * εp + εx * εy * εp)`. -/
theorem prod_relError_exact {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (εx εy εp : ℝ) :
    ((x * y) - (x * (1 + εx) * (y * (1 + εy))) * (1 + εp)) / (x * y) =
      -((εx + εy + εp) + (εx * εy + εx * εp + εy * εp + εx * εy * εp)) := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  field_simp [hxy]
  ring

/-- Signed relative error identity directly for `FloatingPoint.rnMul p xTilde yTilde`. -/
theorem prod_rnMul_relError_exact (p : ℕ) {x y xTilde yTilde : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxT : xTilde ≠ 0) (hyT : yTilde ≠ 0) :
    let εx := signedRelError x xTilde
    let εy := signedRelError y yTilde
    let εp := signedRelError (xTilde * yTilde) (rnMul p xTilde yTilde)
    ((x * y) - rnMul p xTilde yTilde) / (x * y) =
      -((εx + εy + εp) + (εx * εy + εx * εp + εy * εp + εx * εy * εp)) := by
  dsimp only
  have hmul : rnMul p xTilde yTilde =
      (xTilde * yTilde) * (1 + signedRelError (xTilde * yTilde) (rnMul p xTilde yTilde)) :=
    approx_eq_mul_one_add_signedRelError (mul_ne_zero hxT hyT) (rnMul p xTilde yTilde)
  nth_rw 1 [hmul]
  conv_lhs =>
    arg 1; arg 2; arg 1
    rw [approx_eq_mul_one_add_signedRelError hx xTilde,
      approx_eq_mul_one_add_signedRelError hy yTilde]
  exact prod_relError_exact hx hy _ _ _

/-- First-order relative error bound for the product:
`|εx + εy + εp| ≤ |εx| + |εy| + unitRoundoff p` whenever `|εp| ≤ unitRoundoff p`. -/
theorem prod_linearRelError_le (p : ℕ) {εx εy εp : ℝ} (hεp : |εp| ≤ unitRoundoff p) :
    |εx + εy + εp| ≤ |εx| + |εy| + unitRoundoff p := by
  calc |εx + εy + εp| ≤ |εx + εy| + |εp| := abs_add_le _ _
    _ ≤ |εx| + |εy| + |εp| := by linarith [abs_add_le εx εy]
    _ ≤ |εx| + |εy| + unitRoundoff p := by linarith

/-- Exact expansion of the relative error of floating-point division:
`(x / y - (x(1 + εx) / (y(1 + εy)))(1 + εq)) / (x / y) =
1 - (1 + εx) * (1 - εy) / (1 - εy ^ 2) * (1 + εq)`. -/
theorem quot_relError_exact {x y εx εy εq : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hεy1 : 1 + εy ≠ 0) (hεy2 : 1 - εy ≠ 0) :
    (x / y - (x * (1 + εx)) / (y * (1 + εy)) * (1 + εq)) / (x / y) =
      1 - ((1 + εx) * (1 - εy)) / (1 - εy ^ 2) * (1 + εq) := by
  have hsq : 1 - εy ^ 2 = (1 + εy) * (1 - εy) := by ring
  rw [hsq]
  field_simp [hx, hy, hεy1, hεy2]

/-- Signed relative error identity directly for `FloatingPoint.rnDiv p xTilde yTilde`. -/
theorem quot_rnDiv_relError_exact (p : ℕ) {x y xTilde yTilde : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxT : xTilde ≠ 0) (hyT : yTilde ≠ 0) (h2y : 1 - signedRelError y yTilde ≠ 0) :
    let εx := signedRelError x xTilde
    let εy := signedRelError y yTilde
    let εq := signedRelError (xTilde / yTilde) (rnDiv p xTilde yTilde)
    (x / y - rnDiv p xTilde yTilde) / (x / y) =
      1 - ((1 + εx) * (1 - εy)) / (1 - εy ^ 2) * (1 + εq) := by
  dsimp only
  have hx_eq := approx_eq_mul_one_add_signedRelError hx xTilde
  have hy_eq := approx_eq_mul_one_add_signedRelError hy yTilde
  have h1y : 1 + signedRelError y yTilde ≠ 0 := by
    intro h
    rw [h, mul_zero] at hy_eq
    exact hyT hy_eq
  have hdiv : rnDiv p xTilde yTilde =
      (xTilde / yTilde) * (1 + signedRelError (xTilde / yTilde) (rnDiv p xTilde yTilde)) :=
    approx_eq_mul_one_add_signedRelError (div_ne_zero hxT hyT) (rnDiv p xTilde yTilde)
  nth_rw 1 [hdiv]
  conv_lhs =>
    arg 1; arg 2; arg 1; rw [hx_eq, hy_eq]
  exact quot_relError_exact hx hy h1y h2y

/-- First-order relative error bound for the quotient:
`|εx - εy + εq| ≤ |εx| + |εy| + unitRoundoff p` whenever `|εq| ≤ unitRoundoff p`. -/
theorem quot_linearRelError_le (p : ℕ) {εx εy εq : ℝ} (hεq : |εq| ≤ unitRoundoff p) :
    |εx - εy + εq| ≤ |εx| + |εy| + unitRoundoff p := by
  calc |εx - εy + εq| ≤ |εx - εy| + |εq| := abs_add_le _ _
    _ ≤ |εx| + |εy| + |εq| := by linarith [abs_sub εx εy]
    _ ≤ |εx| + |εy| + unitRoundoff p := by linarith

/-- Exact expansion of the relative error of floating-point square root:
for `x > 0` and `1 + εx / 2 ≥ 0`,
`((√x - √(x(1 + εx))(1 + εr))) / √x = 1 - √(1 + εx)(1 + εr)`, and under the quadratic
completion `1 + εx + (εx / 2)^2 = (1 + εx / 2)^2`,
`1 - √(1 + εx + (εx / 2)^2)(1 + εr) = -(εx / 2 + εr + εx * εr / 2)`. -/
theorem sqrt_relError_exact {x εx εr : ℝ} (hx : 0 < x) (hεx : 0 ≤ 1 + εx / 2) :
    (Real.sqrt x - Real.sqrt (x * (1 + εx)) * (1 + εr)) / Real.sqrt x =
      1 - Real.sqrt (1 + εx) * (1 + εr) ∧
    1 - Real.sqrt (1 + εx + (εx / 2) ^ 2) * (1 + εr) =
      -(εx / 2 + εr + εx * εr / 2) := by
  have hsqx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  refine ⟨?_, ?_⟩
  · rw [Real.sqrt_mul hx.le]
    field_simp [hsqx]
  · have hcomplete : 1 + εx + (εx / 2) ^ 2 = (1 + εx / 2) ^ 2 := by ring
    rw [hcomplete, Real.sqrt_sq hεx]
    ring

/-- Signed relative error identity directly for `FloatingPoint.rnSqrt p xTilde`. -/
theorem sqrt_rnSqrt_relError_exact (p : ℕ) {x xTilde : ℝ} (hx : 0 < x) (hxT : 0 < xTilde) :
    let εx := signedRelError x xTilde
    let εr := signedRelError (Real.sqrt xTilde) (rnSqrt p xTilde)
    (Real.sqrt x - rnSqrt p xTilde) / Real.sqrt x =
      1 - Real.sqrt (1 + εx) * (1 + εr) := by
  dsimp only
  have hsq : Real.sqrt xTilde ≠ 0 := (Real.sqrt_pos.mpr hxT).ne'
  have hrn : rnSqrt p xTilde =
      Real.sqrt xTilde * (1 + signedRelError (Real.sqrt xTilde) (rnSqrt p xTilde)) :=
    approx_eq_mul_one_add_signedRelError hsq (rnSqrt p xTilde)
  have hx_eq := approx_eq_mul_one_add_signedRelError hx.ne' xTilde
  nth_rw 1 [hrn]
  conv_lhs => arg 1; arg 2; arg 1; arg 1; rw [hx_eq]
  have hlin : 0 ≤ 1 + signedRelError x xTilde / 2 := by
    have h1 : 0 < 1 + signedRelError x xTilde := by
      by_contra h
      push Not at h
      have : xTilde ≤ 0 := by rw [hx_eq]; exact mul_nonpos_of_nonneg_of_nonpos hx.le h
      linarith
    linarith
  exact (sqrt_relError_exact hx hlin).1

/-- First-order relative error bound for the square root:
`|εx / 2 + εr| ≤ |εx| / 2 + unitRoundoff p` whenever `|εr| ≤ unitRoundoff p`. -/
theorem sqrt_linearRelError_le (p : ℕ) {εx εr : ℝ} (hεr : |εr| ≤ unitRoundoff p) :
    |εx / 2 + εr| ≤ |εx| / 2 + unitRoundoff p := by
  calc |εx / 2 + εr| ≤ |εx / 2| + |εr| := abs_add_le _ _
    _ = |εx| / 2 + |εr| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |εx| / 2 + unitRoundoff p := by linarith

end RelativeErrorBounds

end Papers.arxiv_2406_07751
