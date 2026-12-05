module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah K. Wyse, Eric Foxall, "Opinion
   response functions are key to understanding tipping of social conventions", arXiv:2407.20451
   (v1), https://arxiv.org/abs/2407.20451v1, DOI: https://doi.org/10.1088/1742-5468/ad86b6.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2407_20451.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical Properties of Opinion Response Functions

Binomial representation, reflection symmetry, odd-even doubling invariance, sigmoid shape, and
large-memory asymptotic limits of the uncommitted opinion response function `Φ` and the
committed-minority opinion response function `Ψ_{C_M}` from Wyse and Foxall
(`arXiv:2407.20451v1`).

## Main declarations

- `orfPhi_eq_binomial_sum`, `orfPhi_odd_eq_sum`, `orfPhi_even_eq_sum`: Binomial expansion of `Φ`.
- `orfPhi_symm`, `orfPhi_zero`, `orfPhi_one_half`, `orfPhi_one`, `orfPhi_nonneg`, `orfPhi_le_one`:
  Reflection symmetry `Φ(1 - r) = 1 - Φ(r)`, boundary values, and `[0, 1]` bounds.
- `orfPhi_even_eq_pred`, `orfPsi_even_eq_pred`: Equivalence `Φ_{2k} = Φ_{2k-1}` for even `M ≥ 2`.
- `orfPhi_odd_hasDerivAt`, `orfPhi_hasDerivAt_of_three_le`, `orfPhi_strictMonoOn_Icc`,
  `orfPhi_strictConvexOn_Icc`, `orfPhi_strictConcaveOn_Icc`, `orfPhi_lt_self_Ioo`,
  `self_lt_orfPhi_Ioo`, `self_lt_orfPsi_Ioo`: Exact derivative and sigmoid geometry for `M ≥ 3`.
- `sum_binomial_sq_sub_mean`, `tendsto_orfPhi_zero_of_lt_one_half`,
  `tendsto_orfPhi_one_of_gt_one_half`, `tendsto_orfPsi_of_lt_one_half`,
  `tendsto_orfPsi_of_gt_one_half`: Binomial variance identity and large-`M` step-function limits.

## Source correspondence

- `main.tex` Section 2.4 (`Sect:OpResp_Methods`, equation `(11)`),
  Section 3.3 (`Sect:OpResp_Results`, Lemma `lem:Phisym`, Theorem `thm:Phisig`, Theorem `thm:dbl`,
  and equations `(12)`–`(13)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_20451

open Filter Topology

/-! ### Binomial Expansion of the Opinion Response Function -/

/-- Binomial expansion of the uncommitted opinion response function `Φ(r)` obtained by grouping
memory-bank states by their count `k = N(x)` of `A`-entries. -/
theorem orfPhi_eq_binomial_sum (M : ℕ) (r : ℝ) :
    orfPhi M r =
      (∑ k ∈ Finset.range (M + 1) with M < 2 * k,
        (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k)) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (M + 1) with 2 * k = M,
        (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) := by
  rw [orfPhi_def]
  have hfiber :
      (∑ x : MemoryState M, stationaryProduct r x * speakProbA x) =
        ∑ k ∈ Finset.range (M + 1),
          ∑ x ∈ Finset.univ.filter (fun x : MemoryState M ↦ countA x = k),
            stationaryProduct r x * speakProbA x := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (g := countA) ?_ _
    exact fun x _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (countA_le x))
  rw [hfiber]
  have hterm :
      ∀ k ∈ Finset.range (M + 1),
        (∑ x ∈ Finset.univ.filter (fun x : MemoryState M ↦ countA x = k),
          stationaryProduct r x * speakProbA x) =
        ((M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k)) *
          (if 2 * k < M then 0 else if 2 * k = M then 1 / 2 else 1) := by
    intro k _
    have hcongr :
        (∑ x ∈ Finset.univ.filter (fun x : MemoryState M ↦ countA x = k),
          stationaryProduct r x * speakProbA x) =
        ∑ _x ∈ Finset.univ.filter (fun x : MemoryState M ↦ countA x = k),
          r ^ k * (1 - r) ^ (M - k) *
            (if 2 * k < M then 0 else if 2 * k = M then 1 / 2 else 1) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      rw [stationaryProduct_def, speakProbA_def, hx.2]
    rw [hcongr, Finset.sum_const, card_filter_countA, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hlt : 2 * k < M
  · have hne : ¬ 2 * k = M := by omega
    have hgt : ¬ M < 2 * k := by omega
    simp [hlt, hne, hgt]
  · by_cases heq : 2 * k = M
    · simp [heq, mul_comm]
    · have hgt : M < 2 * k := by omega
      simp [hlt, heq, hgt]

/-- For odd memory bank length `M = 2 * k + 1`, the undecided sum vanishes and
`Φ_{2k+1}(r) = ∑_{j = k + 1}^{2k + 1} \binom{2k+1}{j} r^j (1 - r)^{2k + 1 - j}`. -/
theorem orfPhi_odd_eq_sum (k : ℕ) (r : ℝ) :
    orfPhi (2 * k + 1) r =
      ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
        ((2 * k + 1).choose j : ℝ) * r ^ j * (1 - r) ^ (2 * k + 1 - j) := by
  rw [orfPhi_eq_binomial_sum]
  have hempty :
      (Finset.range (2 * k + 1 + 1)).filter (fun j ↦ 2 * j = 2 * k + 1) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro _
    omega
  have hfilter :
      (Finset.range (2 * k + 1 + 1)).filter (fun j ↦ 2 * k + 1 < 2 * j) =
        Finset.Icc (k + 1) (2 * k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hempty, hfilter]
  simp

/-- For even memory bank length `M = 2 * k`,
`Φ_{2k}(r) = ∑_{j = k + 1}^{2k} \binom{2k}{j} r^j (1 - r)^{2k - j}
  + \frac{1}{2} \binom{2k}{k} r^k (1 - r)^k`. -/
theorem orfPhi_even_eq_sum (k : ℕ) (r : ℝ) :
    orfPhi (2 * k) r =
      (∑ j ∈ Finset.Icc (k + 1) (2 * k),
        ((2 * k).choose j : ℝ) * r ^ j * (1 - r) ^ (2 * k - j)) +
      (1 / 2 : ℝ) * (((2 * k).choose k : ℝ) * r ^ k * (1 - r) ^ k) := by
  rw [orfPhi_eq_binomial_sum]
  have hfilter1 :
      (Finset.range (2 * k + 1)).filter (fun j ↦ 2 * k < 2 * j) =
        Finset.Icc (k + 1) (2 * k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have hfilter2 :
      (Finset.range (2 * k + 1)).filter (fun j ↦ 2 * j = 2 * k) = {k} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  rw [hfilter1, hfilter2]
  simp [Nat.two_mul]

/-! ### Reflection Symmetry, Boundary Values, and `[0, 1]` Bounds -/

/-- Reflection symmetry of the uncommitted opinion response function: `Φ_M(1 - r) = 1 - Φ_M(r)`. -/
theorem orfPhi_symm (M : ℕ) (r : ℝ) : orfPhi M (1 - r) = 1 - orfPhi M r := by
  rw [orfPhi_def, orfPhi_def]
  have hbij :
      (∑ x : MemoryState M, stationaryProduct (1 - r) x * speakProbA x) =
        ∑ x : MemoryState M,
          stationaryProduct (1 - r) (flipState x) * speakProbA (flipState x) := by
    refine (Finset.sum_bij (fun x _ ↦ flipState x) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ flipState_injective h)
      (fun x _ ↦ ⟨flipState x, Finset.mem_univ _, flipState_flipState x⟩)
      (fun _ _ ↦ rfl)).symm
  rw [hbij]
  simp_rw [stationaryProduct_flipState, speakProbA_flipState, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_stationaryProduct_eq_one]

/-- At `r = 0`, `Φ_M(0) = 0` for every memory bank length `M ≥ 1`. -/
theorem orfPhi_zero {M : ℕ} (hm : 1 ≤ M) : orfPhi M 0 = 0 := by
  rw [orfPhi_def]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hc : countA x = 0
  · have hlt : 2 * countA x < M := by omega
    rw [speakProbA_def]
    simp [hlt]
  · rw [stationaryProduct_def, zero_pow hc, zero_mul, zero_mul]

/-- At the midpoint `r = 1 / 2`, `Φ_M(1 / 2) = 1 / 2` for every `M`. -/
theorem orfPhi_one_half (M : ℕ) : orfPhi M (1 / 2) = 1 / 2 := by
  have h := orfPhi_symm M (1 / 2)
  norm_num at h
  linarith

/-- At `r = 1`, `Φ_M(1) = 1` for every memory bank length `M ≥ 1`. -/
theorem orfPhi_one {M : ℕ} (hm : 1 ≤ M) : orfPhi M 1 = 1 := by
  have h := orfPhi_symm M 0
  rw [sub_zero, orfPhi_zero hm] at h
  linarith

/-- Nonnegativity `0 ≤ Φ_M(r)` for `r ∈ [0, 1]`. -/
theorem orfPhi_nonneg (M : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ orfPhi M r := by
  rw [orfPhi_def]
  exact Finset.sum_nonneg fun x _ ↦
    mul_nonneg (stationaryProduct_nonneg hr.1 hr.2 x) (speakProbA_nonneg x)

/-- Upper bound `Φ_M(r) ≤ 1` for `r ∈ [0, 1]`. -/
theorem orfPhi_le_one (M : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) : orfPhi M r ≤ 1 := by
  rw [orfPhi_def]
  calc
    (∑ x : MemoryState M, stationaryProduct r x * speakProbA x)
      ≤ ∑ x : MemoryState M, stationaryProduct r x * 1 :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (speakProbA_le_one x) (stationaryProduct_nonneg hr.1 hr.2 x)
    _ = 1 := by
        simp_rw [mul_one]
        exact sum_stationaryProduct_eq_one M r

/-- Membership `Φ_M(r) ∈ [0, 1]` for `r ∈ [0, 1]`. -/
theorem orfPhi_mem_Icc (M : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    orfPhi M r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨orfPhi_nonneg M hr, orfPhi_le_one M hr⟩

/-! ### Odd–Even Doubling Invariance (`Φ_{2k} = Φ_{2k-1}`) -/

private lemma sum_Icc_shift (a b : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc (a + 1) (b + 1), f j = ∑ i ∈ Finset.Icc a b, f (i + 1) := by
  refine (Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro _ _ _ _ h
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- For every even memory bank length `M ≥ 2`, the uncommitted opinion response function `Φ_M`
coincides identically with `Φ_{M - 1}`. -/
theorem orfPhi_even_eq_pred {M : ℕ} (hm : 2 ≤ M) (heven : Even M) :
    orfPhi M = orfPhi (M - 1) := by
  ext r
  rcases heven with ⟨k, hk⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hM : m + 1 + (m + 1) = 2 * (m + 1) := by omega
  have hMpred : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [hk, hM, hMpred, orfPhi_even_eq_sum (m + 1) r, orfPhi_odd_eq_sum m r]
  have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h2m, sum_Icc_shift]
  have hsplit_sum :
      (∑ i ∈ Finset.Icc (m + 1) (2 * m + 1),
        (((2 * m + 1) + 1).choose (i + 1) : ℝ) * r ^ (i + 1) *
          (1 - r) ^ ((2 * m + 1) + 1 - (i + 1))) =
      (∑ i ∈ Finset.Icc (m + 1) (2 * m + 1),
        ((2 * m + 1).choose i : ℝ) * r ^ (i + 1) * (1 - r) ^ (2 * m + 1 - i)) +
      (∑ i ∈ Finset.Icc (m + 1) (2 * m + 1),
        ((2 * m + 1).choose (i + 1) : ℝ) * r ^ (i + 1) * (1 - r) ^ (2 * m + 1 - i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ (2 * m + 1) i, Nat.cast_add, Nat.add_sub_add_right]
    ring
  rw [hsplit_sum]
  have hmid :
      (1 / 2 : ℝ) *
        ((((2 * m + 1) + 1).choose (m + 1) : ℝ) * r ^ (m + 1) * (1 - r) ^ (m + 1)) =
      ((2 * m + 1).choose (m + 1) : ℝ) * r ^ (m + 1) * (1 - r) ^ (m + 1) := by
    rw [Nat.choose_succ_succ (2 * m + 1) m, ← Nat.choose_symm_half m, Nat.cast_add]
    ring
  rw [hmid]
  have htail :
      (∑ i ∈ Finset.Icc (m + 1) (2 * m + 1),
        ((2 * m + 1).choose (i + 1) : ℝ) * r ^ (i + 1) * (1 - r) ^ (2 * m + 1 - i)) +
      ((2 * m + 1).choose (m + 1) : ℝ) * r ^ (m + 1) * (1 - r) ^ (m + 1) =
      ∑ j ∈ Finset.Icc (m + 1) (2 * m + 1),
        ((2 * m + 1).choose j : ℝ) * r ^ j * (1 - r) ^ (2 * m + 2 - j) := by
    have htop :
        Finset.Icc (m + 1) (2 * m + 1) =
          insert (2 * m + 1) (Finset.Icc (m + 1) (2 * m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hbot :
        Finset.Icc (m + 1) (2 * m + 1) =
          insert (m + 1) (Finset.Icc (m + 2) (2 * m + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    conv_lhs => rw [htop, Finset.sum_insert (by simp)]
    have hzero : (2 * m + 1).choose (2 * m + 1 + 1) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp only [hzero, Nat.cast_zero, zero_mul, zero_add]
    have hshift2 :
        (∑ i ∈ Finset.Icc (m + 1) (2 * m),
          ((2 * m + 1).choose (i + 1) : ℝ) * r ^ (i + 1) * (1 - r) ^ (2 * m + 1 - i)) =
        ∑ j ∈ Finset.Icc (m + 2) (2 * m + 1),
          ((2 * m + 1).choose j : ℝ) * r ^ j * (1 - r) ^ (2 * m + 2 - j) := by
      rw [show Finset.Icc (m + 2) (2 * m + 1) = Finset.Icc ((m + 1) + 1) (2 * m + 1) by rfl,
        sum_Icc_shift]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      have hsub : 2 * m + 1 - i = 2 * m + 2 - (i + 1) := by omega
      rw [hsub]
    rw [hshift2]
    conv_rhs => rw [hbot, Finset.sum_insert (by simp)]
    have hsubm : 2 * m + 2 - (m + 1) = m + 1 := by omega
    rw [hsubm, add_comm]
  rw [add_assoc, htail, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  have hexp : 2 * m + 2 - j = (2 * m + 1 - j) + 1 := by omega
  rw [pow_succ r j, hexp, pow_succ (1 - r) (2 * m + 1 - j)]
  ring

/-- Consequence of odd–even invariance for `Ψ_{C_M}`: for every even `M ≥ 2`,
`Ψ_{C_M}` at memory length `M` equals `Ψ_{C_M}` at memory length `M - 1`. -/
theorem orfPsi_even_eq_pred {M : ℕ} (hm : 2 ≤ M) (heven : Even M) (cM : ℝ) :
    orfPsi M cM = orfPsi (M - 1) cM := by
  ext r
  rw [orfPsi_def, orfPsi_def, orfPhi_even_eq_pred hm heven]

/-! ### Exact Derivative and Sigmoid Shape for `M ≥ 3` -/

/-- Exact derivative formula for odd memory bank length `M = 2 * k + 1`:
`Φ'_{2k+1}(r) = \binom{2k+1}{k} (k + 1) (r(1 - r))^k`. -/
theorem orfPhi_odd_hasDerivAt (k : ℕ) (r : ℝ) :
    HasDerivAt (orfPhi (2 * k + 1))
      (((2 * k + 1).choose k : ℝ) * (k + 1 : ℝ) * (r * (1 - r)) ^ k) r := by
  have heq :
      orfPhi (2 * k + 1) =
        fun x : ℝ ↦ ∑ j ∈ Finset.Icc (k + 1) (2 * k + 1),
          ((2 * k + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (2 * k + 1 - j) := by
    ext x
    exact orfPhi_odd_eq_sum k x
  rw [heq]
  let b : ℕ → ℝ := fun i ↦
    (2 * k + 1 : ℝ) * ((2 * k).choose i : ℝ) * r ^ i * (1 - r) ^ (2 * k - i)
  have hterm :
      ∀ j ∈ Finset.Icc (k + 1) (2 * k + 1),
        HasDerivAt
          (fun x : ℝ ↦ ((2 * k + 1).choose j : ℝ) * x ^ j * (1 - x) ^ (2 * k + 1 - j))
          (b (j - 1) - b j) r := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hxj : HasDerivAt (fun x : ℝ ↦ x ^ j) ((j : ℝ) * r ^ (j - 1)) r := by
      simpa using (hasDerivAt_id r).fun_pow j
    have h1xj :
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (2 * k + 1 - j))
          (-((2 * k + 1 - j : ℕ) : ℝ) * (1 - r) ^ (2 * k - j)) r := by
      by_cases hjtop : j = 2 * k + 1
      · subst hjtop
        simp only [Nat.sub_self, pow_zero, Nat.cast_zero, neg_zero, zero_mul]
        exact hasDerivAt_const r (1 : ℝ)
      · have hsub1 : 2 * k + 1 - j - 1 = 2 * k - j := by omega
        have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
          simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
        convert hlin.fun_pow (2 * k + 1 - j) using 1
        rw [hsub1]
        ring
    convert (hxj.fun_mul h1xj).const_mul ((2 * k + 1).choose j : ℝ) using 1
    · ext x; ring
    · have h1 :
          ((2 * k + 1).choose j * j : ℝ) = (2 * k + 1 : ℝ) * ((2 * k).choose (j - 1) : ℝ) := by
        have hnat : (2 * k + 1) * (2 * k).choose (j - 1) = (2 * k + 1).choose j * j := by
          have h := Nat.add_one_mul_choose_eq (2 * k) (j - 1)
          have hj1 : j - 1 + 1 = j := by omega
          rwa [hj1] at h
        exact_mod_cast hnat.symm
      have h2 :
          ((2 * k + 1).choose j * (2 * k + 1 - j : ℕ) : ℝ) =
            (2 * k + 1 : ℝ) * ((2 * k).choose j : ℝ) := by
        have hnat := Nat.choose_mul_succ_eq (2 * k) j
        have hnat' : (2 * k + 1).choose j * (2 * k + 1 - j) = (2 * k + 1) * (2 * k).choose j := by
          linarith
        exact_mod_cast hnat'
      have hexp : 2 * k + 1 - j = 2 * k - (j - 1) := by omega
      symm
      exact calc
        ((2 * k + 1).choose j : ℝ) *
            ((j : ℝ) * r ^ (j - 1) * (1 - r) ^ (2 * k + 1 - j) +
              r ^ j * (-((2 * k + 1 - j : ℕ) : ℝ) * (1 - r) ^ (2 * k - j)))
          = (((2 * k + 1).choose j : ℝ) * (j : ℝ)) * r ^ (j - 1) * (1 - r) ^ (2 * k + 1 - j) -
              (((2 * k + 1).choose j : ℝ) * ((2 * k + 1 - j : ℕ) : ℝ)) *
                r ^ j * (1 - r) ^ (2 * k - j) := by ring
        _ = (2 * k + 1 : ℝ) * ((2 * k).choose (j - 1) : ℝ) *
                r ^ (j - 1) * (1 - r) ^ (2 * k - (j - 1)) -
              (2 * k + 1 : ℝ) * ((2 * k).choose j : ℝ) * r ^ j * (1 - r) ^ (2 * k - j) := by
            rw [h1, h2, hexp]
  have hsum :
      (∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (b (j - 1) - b j)) =
        ((2 * k + 1).choose k : ℝ) * (k + 1 : ℝ) * (r * (1 - r)) ^ k := by
    have hreindex :
        (∑ j ∈ Finset.Icc (k + 1) (2 * k + 1), (b (j - 1) - b j)) =
          ∑ i ∈ Finset.range (k + 1), (b (k + i) - b (k + (i + 1))) := by
      refine (Finset.sum_bij (fun i _ ↦ k + 1 + i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
        omega
      · intro _ _ _ _ h
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨j - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        have hpred : k + 1 + i - 1 = k + i := by omega
        have hsucc : k + 1 + i = k + (i + 1) := by omega
        rw [hpred, hsucc]
    rw [hreindex, Finset.sum_range_sub' (fun i ↦ b (k + i)) (k + 1)]
    have htop : b (k + (k + 1)) = 0 := by
      dsimp only [b]
      have hzero : (2 * k).choose (k + (k + 1)) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      simp [hzero]
    rw [add_zero, htop, sub_zero]
    dsimp only [b]
    have hcoeff :
        (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) =
          ((2 * k + 1).choose k : ℝ) * (k + 1 : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (2 * k) k
      rw [Nat.choose_symm_half k] at hnat
      exact_mod_cast hnat
    have hsubk : 2 * k - k = k := by omega
    rw [hsubk, mul_pow]
    calc
      (2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ) * r ^ k * (1 - r) ^ k
        = ((2 * k + 1 : ℝ) * ((2 * k).choose k : ℝ)) * (r ^ k * (1 - r) ^ k) := by ring
      _ = ((2 * k + 1).choose k : ℝ) * (k + 1 : ℝ) * (r ^ k * (1 - r) ^ k) := by rw [hcoeff]
  rw [← hsum]
  exact HasDerivAt.fun_sum hterm

private lemma orfPhi_eq_odd_of_three_le {M : ℕ} (hm : 3 ≤ M) :
    ∃ k : ℕ, 1 ≤ k ∧ orfPhi M = orfPhi (2 * k + 1) := by
  rcases Nat.even_or_odd M with ⟨m, hmEq⟩ | ⟨k, hk⟩
  · refine ⟨m - 1, by omega, ?_⟩
    rw [orfPhi_even_eq_pred (by omega) ⟨m, hmEq⟩]
    congr 1
    omega
  · exact ⟨k, by omega, by rw [hk]⟩

/-- For `M ≥ 3`, `Φ_M` is everywhere differentiable with continuous derivative
`φ' = deriv (Φ_M)` that is strictly positive on `(0, 1)` (hence on `(0, 1/2]`) and strictly
increasing on `[0, 1/2]`. -/
theorem orfPhi_hasDerivAt_of_three_le {M : ℕ} (hm : 3 ≤ M) :
    ∃ φ' : ℝ → ℝ,
      φ' = deriv (orfPhi M) ∧
      Continuous φ' ∧
      (∀ r : ℝ, HasDerivAt (orfPhi M) (φ' r) r) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < φ' r) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) (1 / 2), 0 < φ' r) ∧
      StrictMonoOn φ' (Set.Icc (0 : ℝ) (1 / 2)) := by
  obtain ⟨k, hk1, hphi⟩ := orfPhi_eq_odd_of_three_le hm
  let c : ℝ := ((2 * k + 1).choose k : ℝ) * (k + 1 : ℝ)
  have hc_pos : 0 < c := by
    have hch : 0 < (2 * k + 1).choose k := Nat.choose_pos (by omega)
    positivity
  refine ⟨fun r : ℝ ↦ c * (r * (1 - r)) ^ k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext r
    rw [hphi]
    exact (orfPhi_odd_hasDerivAt k r).deriv.symm
  · exact continuous_const.mul
      ((continuous_id.mul (continuous_const.sub continuous_id)).pow k)
  · intro r
    rw [hphi]
    exact orfPhi_odd_hasDerivAt k r
  · intro r hr
    exact mul_pos hc_pos (pow_pos (mul_pos hr.1 (sub_pos.mpr hr.2)) k)
  · intro r hr
    exact mul_pos hc_pos (pow_pos (mul_pos hr.1 (by linarith [hr.2])) k)
  · intro r₁ hr₁ r₂ hr₂ hlt
    have hnonneg : 0 ≤ r₁ * (1 - r₁) := mul_nonneg hr₁.1 (by linarith [hr₁.2])
    have hdiff : r₁ * (1 - r₁) < r₂ * (1 - r₂) := by
      have hfac : r₂ * (1 - r₂) - r₁ * (1 - r₁) = (r₂ - r₁) * (1 - (r₁ + r₂)) := by ring
      linarith [mul_pos (sub_pos.mpr hlt) (by linarith [hr₂.2] : 0 < 1 - (r₁ + r₂))]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hdiff hnonneg (by omega)) hc_pos

/-- For `M ≥ 3`, `Φ_M` is strictly increasing on `[0, 1]`. -/
theorem orfPhi_strictMonoOn_Icc {M : ℕ} (hm : 3 ≤ M) :
    StrictMonoOn (orfPhi M) (Set.Icc (0 : ℝ) 1) := by
  obtain ⟨φ', hderiv, _, hhas, hpos, _, _⟩ := orfPhi_hasDerivAt_of_three_le hm
  have hcont : ContinuousOn (orfPhi M) (Set.Icc (0 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun r ↦ (hhas r).continuousAt).continuousOn
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1) hcont ?_
  rw [interior_Icc, ← hderiv]
  exact hpos

/-- For `M ≥ 3`, `Φ_M` is strictly convex on `[0, 1 / 2]`. -/
theorem orfPhi_strictConvexOn_Icc {M : ℕ} (hm : 3 ≤ M) :
    StrictConvexOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (orfPhi M) := by
  obtain ⟨φ', hderiv, _, hhas, _, _, hmono⟩ := orfPhi_hasDerivAt_of_three_le hm
  have hcont : ContinuousOn (orfPhi M) (Set.Icc (0 : ℝ) (1 / 2)) :=
    (continuous_iff_continuousAt.mpr fun r ↦ (hhas r).continuousAt).continuousOn
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc (0 : ℝ) (1 / 2)) hcont ?_
  rw [interior_Icc, ← hderiv]
  exact hmono.mono Set.Ioo_subset_Icc_self

/-- For `M ≥ 3`, `Φ_M` is strictly concave on `[1 / 2, 1]`. -/
theorem orfPhi_strictConcaveOn_Icc {M : ℕ} (hm : 3 ≤ M) :
    StrictConcaveOn ℝ (Set.Icc (1 / 2 : ℝ) 1) (orfPhi M) := by
  obtain ⟨φ', hderiv, _, hhas, _, _, hmono⟩ := orfPhi_hasDerivAt_of_three_le hm
  have hcont : ContinuousOn (orfPhi M) (Set.Icc (1 / 2 : ℝ) 1) :=
    (continuous_iff_continuousAt.mpr fun r ↦ (hhas r).continuousAt).continuousOn
  have hanti : StrictAntiOn φ' (Set.Icc (1 / 2 : ℝ) 1) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    have h1 : 1 - r₂ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hr₂.2], by linarith [hr₂.1]⟩
    have h2 : 1 - r₁ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hr₁.2], by linarith [hr₁.1]⟩
    have hsymm : ∀ r : ℝ, φ' (1 - r) = φ' r := by
      intro r
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hasDerivAt_id r)
      have hd1 : HasDerivAt (fun x : ℝ ↦ orfPhi M (1 - x)) (-φ' (1 - r)) r := by
        convert (hhas (1 - r)).comp r hlin using 1
        · rfl
        · ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - orfPhi M x) (-φ' r) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (hhas r)
      have hfn : (fun x : ℝ ↦ orfPhi M (1 - x)) = (fun x : ℝ ↦ 1 - orfPhi M x) := by
        ext x; exact orfPhi_symm M x
      rw [hfn] at hd1
      linarith [hd1.unique hd2]
    rw [← hsymm r₁, ← hsymm r₂]
    exact hmono h1 h2 (by linarith)
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc (1 / 2 : ℝ) 1) hcont ?_
  rw [interior_Icc, ← hderiv]
  exact hanti.mono Set.Ioo_subset_Icc_self

/-- For `M ≥ 3`, `Φ_M(r) < r` on `(0, 1 / 2)`. -/
theorem orfPhi_lt_self_Ioo {M : ℕ} (hm : 3 ≤ M) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    orfPhi M r < r := by
  have hconv := (orfPhi_strictConvexOn_Icc hm).2
  have ha : 0 < 1 - 2 * r := by linarith [hr.2]
  have hb : 0 < 2 * r := by linarith [hr.1]
  have hab : (1 - 2 * r) + 2 * r = 1 := by ring
  have hpt : (1 - 2 * r) • (0 : ℝ) + (2 * r) • (1 / 2 : ℝ) = r := by
    simp only [smul_eq_mul]; ring
  have hlt := hconv ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    (by norm_num : (0 : ℝ) ≠ 1 / 2) ha hb hab
  rw [hpt, orfPhi_zero (by omega), orfPhi_one_half M] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

/-- For `M ≥ 3`, `r < Φ_M(r)` on `(1 / 2, 1)`. -/
theorem self_lt_orfPhi_Ioo {M : ℕ} (hm : 3 ≤ M) {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    r < orfPhi M r := by
  have hsub : 1 - r ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hlt := orfPhi_lt_self_Ioo hm hsub
  rw [orfPhi_symm M r] at hlt
  linarith

/-- For `M ≥ 3` and `C_M ∈ [0, 1]`, `r < Ψ_{C_M}(r)` on `(1 / 2, 1)`, so `Ψ_{C_M}` has no fixed
points in `(1 / 2, 1)`. -/
theorem self_lt_orfPsi_Ioo {M : ℕ} (hm : 3 ≤ M) {cM : ℝ} (hc0 : 0 ≤ cM) (hc1 : cM ≤ 1)
    {r : ℝ} (hr : r ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    r < orfPsi M cM r := by
  rw [orfPsi_def]
  have hphi := self_lt_orfPhi_Ioo hm hr
  rcases eq_or_lt_of_le hc1 with rfl | hc1'
  · linarith [hr.2]
  · have hpos1 : 0 < (1 - cM) * (orfPhi M r - r) :=
      mul_pos (sub_pos.mpr hc1') (sub_pos.mpr hphi)
    have hnonneg2 : 0 ≤ cM * (1 - r) :=
      mul_nonneg hc0 (sub_nonneg.mpr (le_of_lt hr.2))
    linarith

/-! ### Large-`M` Asymptotics (`M → ∞`) -/

private lemma sum_binomial_pow (a b : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * a ^ k * b ^ (M - k) = (a + b) ^ M := by
  rw [add_pow a b M]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_binomial_eq_one (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) = 1 := by
  rw [sum_binomial_pow, add_sub_cancel, one_pow]

private lemma sum_binomial_mean (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (M + 1),
      (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * (k : ℝ) = (M : ℝ) * r := by
  cases M with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm :
        ∀ j ∈ Finset.range (n + 1),
          ((n + 1).choose (j + 1) : ℝ) * r ^ (j + 1) * (1 - r) ^ (n + 1 - (j + 1)) *
            ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * r * ((n.choose j : ℝ) * r ^ j * (1 - r) ^ (n - j)) := by
      intro j _
      have hnat : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
        exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
      rw [Nat.add_sub_add_right, pow_succ r j]
      calc
        ((n + 1).choose (j + 1) : ℝ) * (r ^ j * r) * (1 - r) ^ (n - j) * ((j + 1 : ℕ) : ℝ)
          = (((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
              (r ^ j * r * (1 - r) ^ (n - j)) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * r * ((n.choose j : ℝ) * r ^ j * (1 - r) ^ (n - j)) := by
          rw [hnat]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomial_eq_one, mul_one]

private lemma sum_binomial_falling_two (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (M + 1),
      (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((k : ℝ) * ((k : ℝ) - 1)) =
      (M : ℝ) * ((M : ℝ) - 1) * r ^ 2 := by
  cases M with
  | zero => simp
  | succ M =>
    cases M with
    | zero => simp [Finset.sum_range_succ]
    | succ n =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hterm :
          ∀ j ∈ Finset.range (n + 1),
            ((n + 2).choose (j + 2) : ℝ) * r ^ (j + 2) * (1 - r) ^ (n + 2 - (j + 2)) *
              (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1)) =
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * r ^ 2 *
              ((n.choose j : ℝ) * r ^ j * (1 - r) ^ (n - j)) := by
        intro j _
        have hnat1 : ((n + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) =
            ((n + 2 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq (n + 1) (j + 1)).symm
        have hnat2 : ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by
          exact_mod_cast (Nat.add_one_mul_choose_eq n j).symm
        have hsub : n + 2 - (j + 2) = n - j := by omega
        have hj1 : (((j + 2 : ℕ) : ℝ) - 1) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
        have hn1 : (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsub, hj1, hn1, pow_succ r (j + 1), pow_succ r j]
        calc
          ((n + 2).choose (j + 2) : ℝ) * (r ^ j * r * r) * (1 - r) ^ (n - j) *
              (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
            = (((n + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ)) * ((j + 1 : ℕ) : ℝ) *
                (r ^ j * r * r * (1 - r) ^ (n - j)) := by ring
          _ = ((n + 2 : ℕ) : ℝ) * (((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
                (r ^ j * r * r * (1 - r) ^ (n - j)) := by rw [hnat1]; ring
          _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * r ^ 2 *
                ((n.choose j : ℝ) * r ^ j * (1 - r) ^ (n - j)) := by rw [hnat2]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomial_eq_one, mul_one]
      simp only [Nat.cast_zero, Nat.cast_one, zero_add, sub_self, mul_zero, add_zero]
      push_cast
      ring

/-- Binomial variance identity:
`∑_{k=0}^M \binom{M}{k} r^k (1 - r)^{M - k} (k - M r)^2 = M r (1 - r)`. -/
theorem sum_binomial_sq_sub_mean (M : ℕ) (r : ℝ) :
    ∑ k ∈ Finset.range (M + 1),
      (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((k : ℝ) - (M : ℝ) * r) ^ 2 =
      (M : ℝ) * r * (1 - r) := by
  have hdecomp :
      ∀ k : ℕ,
        (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((k : ℝ) - (M : ℝ) * r) ^ 2 =
        (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((k : ℝ) * ((k : ℝ) - 1)) +
        (1 - 2 * (M : ℝ) * r) *
          ((M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * (k : ℝ)) +
        ((M : ℝ) * r) ^ 2 *
          ((M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k)) := by
    intro k; ring
  simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_binomial_falling_two M r, sum_binomial_mean M r, sum_binomial_eq_one M r]
  ring

private lemma orfPhi_le_chebyshev {M : ℕ} (hm : 1 ≤ M) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    orfPhi M r ≤ r * (1 - r) / ((1 / 2 - r) ^ 2 * (M : ℝ)) := by
  have hdelta : 0 < 1 / 2 - r := sub_pos.mpr hr
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_nonneg :
      ∀ k : ℕ, 0 ≤ (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) :=
    fun k ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 k))
      (pow_nonneg (by linarith) (M - k))
  have hphi_le_tail :
      orfPhi M r ≤
        ∑ k ∈ Finset.range (M + 1) with M ≤ 2 * k,
          (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) := by
    rw [orfPhi_eq_binomial_sum, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    split_ifs <;> linarith [hterm_nonneg k]
  have hcheb :
      ((1 / 2 - r) * (M : ℝ)) ^ 2 * orfPhi M r ≤ (M : ℝ) * r * (1 - r) := by
    calc
      ((1 / 2 - r) * (M : ℝ)) ^ 2 * orfPhi M r
        ≤ ((1 / 2 - r) * (M : ℝ)) ^ 2 *
            ∑ k ∈ Finset.range (M + 1) with M ≤ 2 * k,
              (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) :=
          mul_le_mul_of_nonneg_left hphi_le_tail (sq_nonneg _)
      _ = ∑ k ∈ Finset.range (M + 1) with M ≤ 2 * k,
            (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((1 / 2 - r) * (M : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ Finset.range (M + 1) with M ≤ 2 * k,
            (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((k : ℝ) - (M : ℝ) * r) ^ 2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Finset.mem_filter] at hk
          have hk_ge : (M : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hk.2
          have hsq : ((1 / 2 - r) * (M : ℝ)) ^ 2 ≤ ((k : ℝ) - (M : ℝ) * r) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (le_of_lt hdelta) (le_of_lt hMpos)) (by linarith) 2
          exact mul_le_mul_of_nonneg_left hsq (hterm_nonneg k)
      _ ≤ ∑ k ∈ Finset.range (M + 1),
            (M.choose k : ℝ) * r ^ k * (1 - r) ^ (M - k) * ((k : ℝ) - (M : ℝ) * r) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ ↦ mul_nonneg (hterm_nonneg k) (sq_nonneg _)
      _ = (M : ℝ) * r * (1 - r) := sum_binomial_sq_sub_mean M r
  have hden : 0 < (1 / 2 - r) ^ 2 * (M : ℝ) := mul_pos (sq_pos_of_pos hdelta) hMpos
  rw [le_div_iff₀ hden]
  calc
    orfPhi M r * ((1 / 2 - r) ^ 2 * (M : ℝ))
      = (((1 / 2 - r) * (M : ℝ)) ^ 2 * orfPhi M r) / (M : ℝ) := by field_simp
    _ ≤ ((M : ℝ) * r * (1 - r)) / (M : ℝ) :=
        div_le_div_of_nonneg_right hcheb (le_of_lt hMpos)
    _ = r * (1 - r) := by field_simp

/-- For every listening rate `r ∈ [0, 1 / 2)`, `Φ_M(r) → 0` as `M → ∞`. -/
theorem tendsto_orfPhi_zero_of_lt_one_half {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    Tendsto (fun M : ℕ ↦ orfPhi M r) atTop (𝓝 0) := by
  have hlim :
      Tendsto (fun M : ℕ ↦ (r * (1 - r) / (1 / 2 - r) ^ 2) * (1 / (M : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (r * (1 - r) / (1 / 2 - r) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.eventually_atTop.mpr ⟨1, fun M _ ↦ orfPhi_nonneg M ⟨hr.1, by linarith [hr.2]⟩⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun M hm ↦ ?_⟩)
  convert orfPhi_le_chebyshev hm hr.1 hr.2 using 1
  rw [div_mul_div_comm, mul_one]

/-- For every listening rate `r ∈ (1 / 2, 1]`, `Φ_M(r) → 1` as `M → ∞`. -/
theorem tendsto_orfPhi_one_of_gt_one_half {r : ℝ} (hr : r ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ orfPhi M r) atTop (𝓝 1) := by
  have h0 := tendsto_orfPhi_zero_of_lt_one_half
    (⟨by linarith [hr.2], by linarith [hr.1]⟩ : 1 - r ∈ Set.Ico (0 : ℝ) (1 / 2))
  have h1 : Tendsto (fun M : ℕ ↦ 1 - orfPhi M (1 - r)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  convert h1 using 1
  ext M; rw [orfPhi_symm M r]; ring

/-- For every listening rate `r ∈ [0, 1 / 2)`, `Ψ_{C_M}(r) → C_M` as `M → ∞`. -/
theorem tendsto_orfPsi_of_lt_one_half (cM : ℝ) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    Tendsto (fun M : ℕ ↦ orfPsi M cM r) atTop (𝓝 cM) := by
  simpa [orfPsi_def] using
    (tendsto_const_nhds (x := cM)).add ((tendsto_orfPhi_zero_of_lt_one_half hr).const_mul (1 - cM))

/-- For every listening rate `r ∈ (1 / 2, 1]`, `Ψ_{C_M}(r) → 1` as `M → ∞`. -/
theorem tendsto_orfPsi_of_gt_one_half (cM : ℝ) {r : ℝ} (hr : r ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ orfPsi M cM r) atTop (𝓝 1) := by
  simpa [orfPsi_def] using
    (tendsto_const_nhds (x := cM)).add ((tendsto_orfPhi_one_of_gt_one_half hr).const_mul (1 - cM))

end Papers.arxiv_2407_20451
