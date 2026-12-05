module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel de Bondt, "The Camel-Banana
   Problem", arXiv:2403.19667 (v1), https://arxiv.org/abs/2403.19667v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2403_19667.UWCProperties
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Closed-Form Penetration Distance of the UWC-Strategy

Formalizes Theorem I, monotonicity of `uwcDist`, the closed-form formula `(2)` for `F(n, m)`,
functional identities `(3)`–`(5)`, Theorem II (`c(n) = F(n, h(n))`), and the explicit evaluation
`c(73083734) = 14 + 1003590240076691 / 1125899906842624` from Michiel de Bondt's
*The Camel-Banana Problem* (`arXiv:2403.19667v1`, compiled source `cbt.tex` lines 34–35 and
180–324).

## Main declarations

- `Papers.arxiv_2403_19667.uwcDist_odd_rec`: Theorem I (odd recurrence),
  `c(2n+1) = (1/2) c(2n) + (1/2) c(2n+2)` for `n ≥ 1`.
- `Papers.arxiv_2403_19667.uwcDist_even_rec`: Theorem I (even recurrence),
  `c(2n) = (1/2) c(n) + (1/2) c(n+1) + 1/2` for `n ≥ 1`.
- `Papers.arxiv_2403_19667.uwcDist_mono`: monotonicity of `c(N)`.
- `Papers.arxiv_2403_19667.uwcPolyG`: auxiliary quadratic polynomial `g(x) = -(1/6) x^2 + x + 1`.
- `Papers.arxiv_2403_19667.uwcClosedF`: two-variable closed-form function `F(n, m)` (`(2)`).
- `Papers.arxiv_2403_19667.uwcFloorPow2`: largest power of `2` not exceeding `n`, `h(n)`.
- `Papers.arxiv_2403_19667.uwcClosedF_scale`, `uwcClosedF_odd`, `uwcClosedF_even`:
  functional identities `(3)`–`(5)` (`\label{eq:1}`–`\label{eq:3}`).
- `Papers.arxiv_2403_19667.uwcDist_eq_closedForm`: Theorem II, `c(n) = F(n, h(n))` for `n ≥ 1`.
- `Papers.arxiv_2403_19667.uwcDist_73083734`: explicit evaluation at `N = 73083734`.

## Source correspondence

- `cbt.tex` lines 180–244 (Theorem I and proof)
- `cbt.tex` lines 252–272 (`F(n, m)` formula `(2)` `\label{nw2}`, `g(x)`, equations `(3)`–`(5)`
  `\label{eq:1}`–`\label{eq:3}`, and `h(n)`)
- `cbt.tex` lines 274–317 (Theorem II and proof)
- `cbt.tex` lines 34–35 and 320–321 (evaluation of `c(73083734)`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_19667

public section

private theorem uwcEatPos_even_pivot {m : ℕ} (hm : 2 ≤ m) :
    uwcEatPos (2 * m + 2) (m + 1) = 1 / 2 := by
  have hN : 2 * m + 2 = 2 * (m + 1) := by omega
  rw [hN, uwcEatPos_rec (by omega) le_rfl]
  have h1 : uwcEatPos (2 * (m + 1)) (2 * (m + 1) - 2) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h2 : uwcEatPos (2 * (m + 1)) (2 * (m + 1) - 1) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h3 : uwcEatPos (2 * (m + 1)) (2 * (m + 1)) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) le_rfl
  rw [h1, h2, h3]
  ring

private theorem uwcDist_even_coeff {n : ℕ} (hn : 2 ≤ n) :
    uwcDist (2 * n) = uwcAffineCoeff n 0 := by
  rw [uwcDist_affine_repr hn le_rfl]
  have hsum : (∑ i ∈ Finset.Icc 1 n, uwcAffineCoeff n i * uwcEatPos (2 * n) (n + i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [uwcEatPos_even_init hn (by omega) (by omega), mul_zero]
  rw [hsum, add_zero]

private theorem uwcDist_odd_coeff {n : ℕ} (hn : 2 ≤ n) :
    uwcDist (2 * n + 1) = uwcAffineCoeff n 0 + (1 / 4) * uwcAffineCoeff n 1 := by
  rw [uwcDist_affine_repr hn (by omega)]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnot, uwcEatPos_odd_pivot hn]
  have hrest :
      (∑ i ∈ Finset.Icc 2 n, uwcAffineCoeff n i * uwcEatPos (2 * n + 1) (n + i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [uwcEatPos_odd_mid hn (by omega) (by omega), mul_zero]
  rw [hrest]
  ring

private theorem uwcDist_even_succ_coeff {n : ℕ} (hn : 2 ≤ n) :
    uwcDist (2 * n + 2) = uwcAffineCoeff n 0 + (1 / 2) * uwcAffineCoeff n 1 := by
  rw [uwcDist_affine_repr hn (by omega)]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnot, uwcEatPos_even_pivot hn]
  have hN : 2 * n + 2 = 2 * (n + 1) := by omega
  have hrest :
      (∑ i ∈ Finset.Icc 2 n, uwcAffineCoeff n i * uwcEatPos (2 * n + 2) (n + i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    rw [hN, uwcEatPos_even_init (by omega) (by omega) (by omega), mul_zero]
  rw [hrest]
  ring

/-- Odd step recurrence: for every `n ≥ 1`,
`uwcDist (2 * n + 1) = (1 / 2) * uwcDist (2 * n) + (1 / 2) * uwcDist (2 * n + 2)`. -/
theorem uwcDist_odd_rec {n : ℕ} (hn : 1 ≤ n) :
    uwcDist (2 * n + 1) = (1 / 2) * uwcDist (2 * n) + (1 / 2) * uwcDist (2 * n + 2) := by
  by_cases h1 : n = 1
  · subst h1
    rw [show 2 * 1 + 1 = 3 by rfl, show 2 * 1 = 2 by rfl, show 2 * 1 + 2 = 4 by rfl,
      uwcDist_three, uwcDist_two, uwcDist_four]
    norm_num
  · have hn2 : 2 ≤ n := by omega
    rw [uwcDist_odd_coeff hn2, uwcDist_even_coeff hn2, uwcDist_even_succ_coeff hn2]
    ring

private theorem uwcEatPos_four_mul_mid {m k : ℕ} (hm : 2 ≤ m) (hk1 : m + 2 ≤ k) (hk2 : k ≤ 2 * m) :
    uwcEatPos (4 * m) k = 1 / 2 := by
  have hN : 4 * m = 2 * (2 * m) := by omega
  rw [uwcEatPos_rec (by omega) (by omega), hN]
  have h1 : uwcEatPos (2 * (2 * m)) (2 * k - 2) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h2 : uwcEatPos (2 * (2 * m)) (2 * k - 1) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h3 : uwcEatPos (2 * (2 * m)) (2 * k) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  rw [h1, h2, h3]
  ring

private theorem uwcEatPos_four_mul_pivot {m : ℕ} (hm : 2 ≤ m) :
    uwcEatPos (4 * m) (m + 1) = 5 / 8 := by
  have hN : 4 * m = 2 * (2 * m) := by omega
  rw [uwcEatPos_rec (by omega) (by omega)]
  have h1 : uwcEatPos (4 * m) (2 * (m + 1) - 2) = 1 / 2 := by
    have heq : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [heq]
    exact uwcEatPos_four_mul_mid hm (by omega) le_rfl
  have h2 : uwcEatPos (4 * m) (2 * (m + 1) - 1) = 0 := by
    rw [hN]
    exact uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h3 : uwcEatPos (4 * m) (2 * (m + 1)) = 0 := by
    rw [hN]
    exact uwcEatPos_even_init (by omega) (by omega) (by omega)
  rw [h1, h2, h3]
  ring

private theorem uwcEatPos_four_mul_two_mid {m k : ℕ} (hm : 2 ≤ m) (hk1 : m + 2 ≤ k)
    (hk2 : k ≤ 2 * m) : uwcEatPos (4 * m + 2) k = 1 / 2 := by
  have hN : 4 * m + 2 = 2 * (2 * m + 1) := by omega
  rw [uwcEatPos_rec (by omega) (by omega), hN]
  have h1 : uwcEatPos (2 * (2 * m + 1)) (2 * k - 2) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h2 : uwcEatPos (2 * (2 * m + 1)) (2 * k - 1) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  have h3 : uwcEatPos (2 * (2 * m + 1)) (2 * k) = 0 :=
    uwcEatPos_even_init (by omega) (by omega) (by omega)
  rw [h1, h2, h3]
  ring

private theorem uwcEatPos_four_mul_two_pivot {m : ℕ} (hm : 2 ≤ m) :
    uwcEatPos (4 * m + 2) (m + 1) = 7 / 8 := by
  have hN : 4 * m + 2 = 2 * (2 * m + 1) := by omega
  rw [uwcEatPos_rec (by omega) (by omega)]
  have h1 : uwcEatPos (4 * m + 2) (2 * (m + 1) - 2) = 1 / 2 := by
    have heq : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [heq]
    exact uwcEatPos_four_mul_two_mid hm (by omega) le_rfl
  have h2 : uwcEatPos (4 * m + 2) (2 * (m + 1) - 1) = 1 / 2 := by
    have heq : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hN2 : 4 * m + 2 = 2 * (2 * m) + 2 := by omega
    rw [heq, hN2]
    exact uwcEatPos_even_pivot (by omega)
  have h3 : uwcEatPos (4 * m + 2) (2 * (m + 1)) = 0 := by
    rw [hN]
    exact uwcEatPos_even_init (by omega) (by omega) (by omega)
  rw [h1, h2, h3]
  ring

private theorem uwcDist_four_mul {m : ℕ} (hm : 1 ≤ m) :
    uwcDist (4 * m) = (1 / 2) * uwcDist (2 * m) + (1 / 2) * uwcDist (2 * m + 1) + 1 / 2 := by
  by_cases h1 : m = 1
  · subst h1
    rw [show 4 * 1 = 4 by rfl, show 2 * 1 = 2 by rfl, show 2 * 1 + 1 = 3 by rfl,
      uwcDist_four, uwcDist_two, uwcDist_three]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    rw [uwcDist_affine_repr hm2 (by omega)]
    have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
    rw [hsplit, Finset.sum_insert hnot, uwcEatPos_four_mul_pivot hm2]
    have hrest :
        (∑ i ∈ Finset.Icc 2 m, uwcAffineCoeff m i * uwcEatPos (4 * m) (m + i)) =
          (∑ i ∈ Finset.Icc 2 m, uwcAffineCoeff m i) * (1 / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_Icc] at hi
      rw [uwcEatPos_four_mul_mid hm2 (by omega) (by omega)]
    have hsum1 := uwcAffineCoeff_sum_one hm2
    rw [hsplit, Finset.sum_insert hnot] at hsum1
    rw [hrest, uwcDist_even_coeff hm2, uwcDist_odd_coeff hm2]
    linarith

private theorem uwcDist_four_mul_two {m : ℕ} :
    uwcDist (4 * m + 2) =
      (1 / 2) * uwcDist (2 * m + 1) + (1 / 2) * uwcDist (2 * m + 2) + 1 / 2 := by
  by_cases h0 : m = 0
  · subst h0
    rw [show 4 * 0 + 2 = 2 by rfl, show 2 * 0 + 1 = 1 by rfl, uwcDist_two, uwcDist_one]
    norm_num
  · by_cases h1 : m = 1
    · subst h1
      rw [show 4 * 1 + 2 = 6 by rfl, show 2 * 1 + 1 = 3 by rfl, show 2 * 1 + 2 = 4 by rfl,
        uwcDist_six, uwcDist_three, uwcDist_four]
      norm_num
    · have hm2 : 2 ≤ m := by omega
      rw [uwcDist_affine_repr hm2 (by omega)]
      have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
      rw [hsplit, Finset.sum_insert hnot, uwcEatPos_four_mul_two_pivot hm2]
      have hrest :
          (∑ i ∈ Finset.Icc 2 m, uwcAffineCoeff m i * uwcEatPos (4 * m + 2) (m + i)) =
            (∑ i ∈ Finset.Icc 2 m, uwcAffineCoeff m i) * (1 / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        rw [uwcEatPos_four_mul_two_mid hm2 (by omega) (by omega)]
      have hsum1 := uwcAffineCoeff_sum_one hm2
      rw [hsplit, Finset.sum_insert hnot] at hsum1
      rw [hrest, uwcDist_odd_coeff hm2, uwcDist_even_succ_coeff hm2]
      linarith

/-- Even step recurrence: for every `n ≥ 1`,
`uwcDist (2 * n) = (1 / 2) * uwcDist n + (1 / 2) * uwcDist (n + 1) + 1 / 2`. -/
theorem uwcDist_even_rec {n : ℕ} (hn : 1 ≤ n) :
    uwcDist (2 * n) = (1 / 2) * uwcDist n + (1 / 2) * uwcDist (n + 1) + 1 / 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h4 : 2 * (2 * m) = 4 * m := by omega
    rw [h4]
    exact uwcDist_four_mul (by omega)
  · have h4 : 2 * (2 * m + 1) = 4 * m + 2 := by omega
    have h2 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
    rw [h4, h2]
    exact uwcDist_four_mul_two

private theorem uwcDist_succ_ge (n : ℕ) : uwcDist n ≤ uwcDist (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      rcases eq_or_ne n 1 with rfl | hn1
      · norm_num
      rcases eq_or_ne n 2 with rfl | hn2
      · norm_num
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : 1 ≤ k := by omega
        have heven : uwcDist (2 * k) ≤ uwcDist (2 * k + 2) := by
          have h1 := uwcDist_even_rec hk
          have h2 : uwcDist (2 * k + 2) =
              (1 / 2) * uwcDist (k + 1) + (1 / 2) * uwcDist (k + 2) + 1 / 2 := by
            have heq : 2 * k + 2 = 2 * (k + 1) := by omega
            rw [heq]
            exact uwcDist_even_rec (by omega)
          have ih1 := ih k (by omega)
          have ih2 := ih (k + 1) (by omega)
          linarith
        have hodd := uwcDist_odd_rec hk
        linarith
      · have hk : 1 ≤ k := by omega
        have heven : uwcDist (2 * k) ≤ uwcDist (2 * k + 2) := by
          have h1 := uwcDist_even_rec hk
          have h2 : uwcDist (2 * k + 2) =
              (1 / 2) * uwcDist (k + 1) + (1 / 2) * uwcDist (k + 2) + 1 / 2 := by
            have heq : 2 * k + 2 = 2 * (k + 1) := by omega
            rw [heq]
            exact uwcDist_even_rec (by omega)
          have ih1 := ih k (by omega)
          have ih2 := ih (k + 1) (by omega)
          linarith
        have hodd := uwcDist_odd_rec hk
        linarith

/-- Monotonicity of the UWC penetration distance: `m ≤ n → c(m) ≤ c(n)`. -/
theorem uwcDist_mono : Monotone uwcDist :=
  monotone_nat_of_le_succ uwcDist_succ_ge

/-- Auxiliary quadratic polynomial `g(x) = -(1 / 6) * x ^ 2 + x + 1`. -/
noncomputable def uwcPolyG (x : ℝ) : ℝ := -(1 / 6) * x ^ 2 + x + 1

@[simp]
theorem uwcPolyG_apply (x : ℝ) : uwcPolyG x = -(1 / 6) * x ^ 2 + x + 1 := by rfl

/-- Closed-form two-variable function `F(n, m)`. -/
noncomputable def uwcClosedF (n m : ℕ) : ℝ :=
  Real.logb 2 m / 2 + uwcPolyG (((n : ℝ) - 1) / m) + (((n - 1) % 2 : ℕ) : ℝ) / (6 * (m : ℝ) ^ 2)

/-- Definitional equation for `uwcClosedF`. -/
theorem uwcClosedF_def (n m : ℕ) :
    uwcClosedF n m =
      Real.logb 2 m / 2 + uwcPolyG (((n : ℝ) - 1) / m) +
        (((n - 1) % 2 : ℕ) : ℝ) / (6 * (m : ℝ) ^ 2) := by
  rfl

/-- Largest power of `2` not exceeding `n` (for `n ≥ 1`), `h(n) = 2 ^ Nat.log 2 n`. -/
def uwcFloorPow2 (n : ℕ) : ℕ := 2 ^ Nat.log 2 n

@[simp]
theorem uwcFloorPow2_apply (n : ℕ) : uwcFloorPow2 n = 2 ^ Nat.log 2 n := by rfl

private theorem real_logb_two_mul_nat {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (((2 * m : ℕ) : ℝ)) = 1 + Real.logb 2 (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.logb_mul (by norm_num) hm0,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Scaling identity: `F(2 * m, 2 * m) = F(2 * m, m)` for `m ≥ 1`. -/
theorem uwcClosedF_scale {m : ℕ} (hm : 1 ≤ m) :
    uwcClosedF (2 * m) (2 * m) = uwcClosedF (2 * m) m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmod : (2 * m - 1) % 2 = 1 := by omega
  simp only [uwcClosedF, uwcPolyG, real_logb_two_mul_nat hm, hmod, Nat.cast_one]
  push_cast
  field_simp
  ring

/-- Odd linear identity:
`F(2 * n + 1, m) = (1 / 2) * F(2 * n, m) + (1 / 2) * F(2 * n + 2, m)` for `n, m ≥ 1`. -/
theorem uwcClosedF_odd {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    uwcClosedF (2 * n + 1) m =
      (1 / 2) * uwcClosedF (2 * n) m + (1 / 2) * uwcClosedF (2 * n + 2) m := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmod0 : (2 * n + 1 - 1) % 2 = 0 := by omega
  have hmod1 : (2 * n - 1) % 2 = 1 := by omega
  have hmod2 : (2 * n + 2 - 1) % 2 = 1 := by omega
  simp only [uwcClosedF, uwcPolyG, hmod0, hmod1, hmod2, Nat.cast_zero, Nat.cast_one]
  push_cast
  field_simp
  ring

/-- Even halving identity:
`F(2 * n, 2 * m) = (1 / 2) * F(n, m) + (1 / 2) * F(n + 1, m) + 1 / 2` for `n, m ≥ 1`. -/
theorem uwcClosedF_even {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    uwcClosedF (2 * n) (2 * m) =
      (1 / 2) * uwcClosedF n m + (1 / 2) * uwcClosedF (n + 1) m + 1 / 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hmod2n : (2 * n - 1) % 2 = 1 := by omega
  have hsub1 : n + 1 - 1 = n := by omega
  have hmodsum : (((n - 1) % 2 : ℕ) : ℝ) + ((n % 2 : ℕ) : ℝ) = 1 := by
    exact_mod_cast (show (n - 1) % 2 + n % 2 = 1 by omega)
  simp only [uwcClosedF, uwcPolyG, real_logb_two_mul_nat hm, hmod2n, hsub1, Nat.cast_one]
  push_cast
  field_simp
  linear_combination (-2 : ℝ) * hmodsum

/-- For every `n ≥ 1`, `uwcFloorPow2 n` is a power of `2` satisfying
`uwcFloorPow2 n ≤ n < 2 * uwcFloorPow2 n`. -/
theorem uwcFloorPow2_spec {n : ℕ} (hn : 1 ≤ n) :
    (∃ k, uwcFloorPow2 n = 2 ^ k) ∧ uwcFloorPow2 n ≤ n ∧ n < 2 * uwcFloorPow2 n := by
  refine ⟨⟨Nat.log 2 n, by simp⟩, ?_, ?_⟩
  · rw [uwcFloorPow2_apply]; exact Nat.pow_log_le_self 2 (by omega)
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ', ← uwcFloorPow2_apply] at h
    exact h

private theorem uwcFloorPow2_eq_pow {x k : ℕ} (hlo : 2 ^ k ≤ x) (hhi : x < 2 ^ (k + 1)) :
    uwcFloorPow2 x = 2 ^ k := by
  have hx0 : x ≠ 0 := by
    have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  set l := Nat.log 2 x
  have hl_lo : 2 ^ l ≤ x := Nat.pow_log_le_self 2 hx0
  have hl_hi : x < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hlk : l = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (l + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  simp [uwcFloorPow2, l, hlk]

private theorem uwcClosedF_floor_recurrences {n : ℕ} (hn : 1 ≤ n) :
    uwcClosedF (2 * n + 1) (uwcFloorPow2 (2 * n + 1)) =
      (1 / 2) * uwcClosedF (2 * n) (uwcFloorPow2 (2 * n)) +
        (1 / 2) * uwcClosedF (2 * n + 2) (uwcFloorPow2 (2 * n + 2)) ∧
    uwcClosedF (2 * n) (uwcFloorPow2 (2 * n)) =
      (1 / 2) * uwcClosedF n (uwcFloorPow2 n) +
        (1 / 2) * uwcClosedF (n + 1) (uwcFloorPow2 (n + 1)) + 1 / 2 := by
  set k := Nat.log 2 (n + 1)
  have hk_lo : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have hk_hi : n + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 1)
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have heq0 : k = 0 := by omega
    rw [heq0] at hk_hi
    omega
  rcases eq_or_lt_of_le hk_lo with hpow | hstrict
  · obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    rw [hd] at hpow
    have hpow2 : n + 1 = 2 * 2 ^ d := by
      rw [← hpow, pow_succ']
    have hd1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2d1 : 2 ^ (d + 1) = n + 1 := hpow
    have h2d2 : 2 ^ (d + 2) = 2 * (n + 1) := by
      rw [pow_succ', h2d1]
    have h2d3 : 2 ^ (d + 3) = 4 * (n + 1) := by
      rw [pow_succ', h2d2]
      ring
    have hf_n : uwcFloorPow2 n = 2 ^ d := uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_n1 : uwcFloorPow2 (n + 1) = n + 1 := by
      rw [← h2d1]
      exact uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_2n : uwcFloorPow2 (2 * n) = n + 1 := by
      rw [← h2d1]
      exact uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_2n1 : uwcFloorPow2 (2 * n + 1) = n + 1 := by
      rw [← h2d1]
      exact uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_2n2 : uwcFloorPow2 (2 * n + 2) = 2 * (n + 1) := by
      rw [← h2d2]
      exact uwcFloorPow2_eq_pow (by omega) (by omega)
    rw [hf_n, hf_n1, hf_2n, hf_2n1, hf_2n2]
    refine ⟨?_, ?_⟩
    · have h2n2 : 2 * n + 2 = 2 * (n + 1) := by omega
      rw [uwcClosedF_odd hn (by omega), h2n2, uwcClosedF_scale (by omega)]
    · rw [hpow2, uwcClosedF_even hn hd1, uwcClosedF_scale hd1, hpow2]
  · have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2k1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h2k2 : 2 ^ (k + 2) = 4 * 2 ^ k := by
      rw [pow_succ', h2k1]
      ring
    have hf_n : uwcFloorPow2 n = 2 ^ k := uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_n1 : uwcFloorPow2 (n + 1) = 2 ^ k := uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_2n : uwcFloorPow2 (2 * n) = 2 ^ (k + 1) := uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_2n1 : uwcFloorPow2 (2 * n + 1) = 2 ^ (k + 1) :=
      uwcFloorPow2_eq_pow (by omega) (by omega)
    have hf_2n2 : uwcFloorPow2 (2 * n + 2) = 2 ^ (k + 1) :=
      uwcFloorPow2_eq_pow (by omega) (by omega)
    rw [hf_n, hf_n1, hf_2n, hf_2n1, hf_2n2]
    refine ⟨?_, ?_⟩
    · exact uwcClosedF_odd hn (by omega)
    · rw [h2k1]
      exact uwcClosedF_even hn h2k

/-- Closed-form evaluation: for every `n ≥ 1`, `uwcDist n = uwcClosedF n (uwcFloorPow2 n)`. -/
theorem uwcDist_eq_closedForm {n : ℕ} (hn : 1 ≤ n) :
    uwcDist n = uwcClosedF n (uwcFloorPow2 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases eq_or_ne n 1 with rfl | hn1
      · have hf1 : uwcFloorPow2 1 = 1 := by simp [uwcFloorPow2]
        rw [uwcDist_one, hf1]
        simp [uwcClosedF, uwcPolyG]
      rcases eq_or_ne n 2 with rfl | hn2
      · have hf2 : uwcFloorPow2 2 = 2 :=
          uwcFloorPow2_eq_pow (x := 2) (k := 1) (by norm_num) (by norm_num)
        rw [uwcDist_two, hf2]
        simp only [uwcClosedF, uwcPolyG, Nat.cast_ofNat,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        norm_num
      rcases eq_or_ne n 3 with rfl | hn3
      · have hf3 : uwcFloorPow2 3 = 2 :=
          uwcFloorPow2_eq_pow (x := 3) (k := 1) (by norm_num) (by norm_num)
        rw [uwcDist_three, hf3]
        simp only [uwcClosedF, uwcPolyG, Nat.cast_ofNat,
          Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
        norm_num
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hk : 2 ≤ k := by omega
        rw [uwcDist_even_rec (by omega), (uwcClosedF_floor_recurrences (n := k) (by omega)).2,
          ih k (by omega) (by omega), ih (k + 1) (by omega) (by omega)]
      · have hk : 2 ≤ k := by omega
        have hrecF := uwcClosedF_floor_recurrences (n := k) (by omega)
        have hrecF2 := (uwcClosedF_floor_recurrences (n := k + 1) (by omega)).2
        have h2k2 : 2 * k + 2 = 2 * (k + 1) := by omega
        have hk2 : k + 1 + 1 = k + 2 := by omega
        rw [uwcDist_odd_rec (by omega), hrecF.1, ih (2 * k) (by omega) (by omega), h2k2,
          uwcDist_even_rec (by omega), hrecF2, hk2,
          ih (k + 1) (by omega) (by omega), ih (k + 2) (by omega) (by omega)]

/-- Explicit evaluation at `N = 73083734`:
`uwcDist 73083734 = 14 + 1003590240076691 / 1125899906842624`. -/
theorem uwcDist_73083734 :
    uwcDist 73083734 = 14 + 1003590240076691 / 1125899906842624 := by
  rw [uwcDist_eq_closedForm (by omega)]
  have hf : uwcFloorPow2 73083734 = 2 ^ 26 :=
    uwcFloorPow2_eq_pow (by norm_num) (by norm_num)
  have hlog : Real.logb 2 (((2 ^ 26 : ℕ) : ℝ)) = 26 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  rw [hf]
  simp only [uwcClosedF, uwcPolyG, hlog]
  norm_num

end

end Papers.arxiv_2403_19667
