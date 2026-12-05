module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ningxiang Chen, Meng Li, Xiaoming Sun,
   "Quantum Walk Search on Complete Multipartite Graph with Multiple Marked Vertices",
   arXiv:2410.04924, https://arxiv.org/abs/2410.04924. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2410_04924.Case2Subspace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases

/-!
# Case 2 Exact Spectrum and Non-Robust Quadratic Speedup (Section 3.2)

This module computes the exact closed-form eigenvalues `-1, e^{±iθ₊}, e^{±iθ₋}` and exact
eigenvectors of the Case 2 non-robust search operator `case2Search M N n π π`, proves the exact
2-eigenvector `|cc⟩` projection error bound `≤ 6 / (M - 1)`, and establishes the `O(√(MN/n))`
quadratic speedup of Section 3.2 (`main.tex:373-409`).

## Main definitions

- `case2CosPlus`, `case2CosMinus`: exact roots `c₊ ∈ (w_c², 1)` and `c₋ ∈ (-1, 0)` of
  `x² - w_c² x - w_b² = 0`.
- `case2ThetaPlus`, `case2ThetaMinus`: exact eigenangles `θ₊ = arccos c₊`, `θ₋ = arccos c₋`.
- `case2EigenvectorNeg1`, `case2EigenvectorTheta`: exact closed-form eigenvectors of `U(π, π)`.

## Main results

- `case2_one_sub_cosPlus_bounds`: exact two-sided gap bounds
  `n / (M N) < 1 - cos θ₊ < n / ((M - 1) N)`.
- `case2Search_eigenvectorNeg1`, `case2Search_eigenvectorTheta`: exact eigenvalue equations.
- `norm_sq_case2EigenvectorThetaPlus`: exact norm identity `N₊ = 2 + 2 w_b² / c₊²`.
- `case2_pow_cc_proj_err`: exact 2-eigenvector `|cc⟩` projection error `≤ 6 / (M - 1)`.
- `case2_nonrobust_quadratic_speedup`: at `t = ⌊π / (2 θ₊)⌋`, `t ≤ (π / 2) √(MN / (2n))` and
  `p_succ(t) ≥ 1 - 100 / (M - 1)`.
-/

public section

namespace Papers.arxiv_2410_04924

open Complex SimpleGraph
open scoped BigOperators Matrix

section Case2Spectrum

/-- Exact cosine `c₊ = (w_c² + √(w_c⁴ + 4 w_b²)) / 2` of the small eigenangle `θ₊` of
`case2Search M N n π π`. -/
noncomputable def case2CosPlus (M N n : ℕ) : ℝ :=
  (case2Wc M ^ 2 + Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2)) / 2

/-- Exact cosine `c₋ = (w_c² - √(w_c⁴ + 4 w_b²)) / 2` of the large eigenangle `θ₋` of
`case2Search M N n π π`. -/
noncomputable def case2CosMinus (M N n : ℕ) : ℝ :=
  (case2Wc M ^ 2 - Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2)) / 2

/-- Exact small eigenangle `θ₊ = arccos(c₊) ∈ (0, π / 2)` of `case2Search M N n π π`. -/
noncomputable def case2ThetaPlus (M N n : ℕ) : ℝ :=
  Real.arccos (case2CosPlus M N n)

/-- Exact large eigenangle `θ₋ = arccos(c₋) ∈ (π / 2, π)` of `case2Search M N n π π`. -/
noncomputable def case2ThetaMinus (M N n : ℕ) : ℝ :=
  Real.arccos (case2CosMinus M N n)

theorem case2CosPlus_quad (M N n : ℕ) :
    case2CosPlus M N n ^ 2 - case2Wc M ^ 2 * case2CosPlus M N n - case2Wb M N n ^ 2 = 0 := by
  unfold case2CosPlus
  have hsq : Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) ^ 2 =
      case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

theorem case2CosMinus_quad (M N n : ℕ) :
    case2CosMinus M N n ^ 2 - case2Wc M ^ 2 * case2CosMinus M N n - case2Wb M N n ^ 2 = 0 := by
  unfold case2CosMinus
  have hsq : Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) ^ 2 =
      case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination hsq / 4

theorem case2CosPlus_bounds {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    case2Wc M ^ 2 < case2CosPlus M N n ∧ case2CosPlus M N n < 1 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM2pos : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hwpos : (0 : ℝ) < (N - n : ℕ) := Nat.cast_pos.mpr (by omega)
  have hwa : 0 < case2Wa M N n ^ 2 := by rw [case2Wa_sq]; positivity
  have hwb : 0 < case2Wb M N n ^ 2 := by rw [case2Wb_sq]; positivity
  have hwc : 0 < case2Wc M ^ 2 := by rw [case2Wc_sq]; positivity
  have hsum := case2W_sq_sum hM hnN.le (by omega)
  unfold case2CosPlus
  constructor
  · have hlt : case2Wc M ^ 2 < Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) := by
      have : (case2Wc M ^ 2) ^ 2 < case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2 := by nlinarith
      calc case2Wc M ^ 2 = Real.sqrt ((case2Wc M ^ 2) ^ 2) := (Real.sqrt_sq hwc.le).symm
        _ < Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) this
    linarith
  · have hlt : Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) < 2 - case2Wc M ^ 2 := by
      have h2wc : 0 < 2 - case2Wc M ^ 2 := by linarith
      have : case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2 < (2 - case2Wc M ^ 2) ^ 2 := by nlinarith
      calc Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2)
          < Real.sqrt ((2 - case2Wc M ^ 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) this
        _ = 2 - case2Wc M ^ 2 := Real.sqrt_sq h2wc.le
    linarith

theorem case2CosMinus_bounds {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    -1 < case2CosMinus M N n ∧ case2CosMinus M N n < 0 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hM2pos : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hwpos : (0 : ℝ) < (N - n : ℕ) := Nat.cast_pos.mpr (by omega)
  have hwa : 0 < case2Wa M N n ^ 2 := by rw [case2Wa_sq]; positivity
  have hwb : 0 < case2Wb M N n ^ 2 := by rw [case2Wb_sq]; positivity
  have hwc : 0 < case2Wc M ^ 2 := by rw [case2Wc_sq]; positivity
  have hsum := case2W_sq_sum hM hnN.le (by omega)
  unfold case2CosMinus
  constructor
  · have hlt : Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) < 2 + case2Wc M ^ 2 := by
      have : case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2 < (2 + case2Wc M ^ 2) ^ 2 := by nlinarith
      calc Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2)
          < Real.sqrt ((2 + case2Wc M ^ 2) ^ 2) := Real.sqrt_lt_sqrt (by positivity) this
        _ = 2 + case2Wc M ^ 2 := Real.sqrt_sq (by linarith)
    linarith
  · have hlt : case2Wc M ^ 2 < Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) := by
      have : (case2Wc M ^ 2) ^ 2 < case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2 := by nlinarith
      calc case2Wc M ^ 2 = Real.sqrt ((case2Wc M ^ 2) ^ 2) := (Real.sqrt_sq hwc.le).symm
        _ < Real.sqrt (case2Wc M ^ 4 + 4 * case2Wb M N n ^ 2) :=
          Real.sqrt_lt_sqrt (sq_nonneg _) this
    linarith

theorem cos_case2ThetaPlus {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    Real.cos (case2ThetaPlus M N n) = case2CosPlus M N n := by
  obtain ⟨h1, h2⟩ := case2CosPlus_bounds hM hn hnN
  have hwc0 : 0 ≤ case2Wc M ^ 2 := sq_nonneg _
  exact Real.cos_arccos (by linarith) h2.le

theorem cos_case2ThetaMinus {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    Real.cos (case2ThetaMinus M N n) = case2CosMinus M N n := by
  obtain ⟨h1, h2⟩ := case2CosMinus_bounds hM hn hnN
  exact Real.cos_arccos h1.le (by linarith)

theorem case2ThetaPlus_bounds {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    0 < case2ThetaPlus M N n ∧ case2ThetaPlus M N n < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := case2CosPlus_bounds hM hn hnN
  have hwc : 0 < case2Wc M ^ 2 := by
    rw [case2Wc_sq]
    have ha : (0 : ℝ) < (M - 2 : ℕ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    positivity
  unfold case2ThetaPlus
  constructor
  · rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) h2 le_rfl
  · rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos (by norm_num) (by linarith) h2.le

theorem case2ThetaMinus_bounds {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    Real.pi / 2 < case2ThetaMinus M N n ∧ case2ThetaMinus M N n < Real.pi := by
  obtain ⟨h1, h2⟩ := case2CosMinus_bounds hM hn hnN
  unfold case2ThetaMinus
  constructor
  · rw [← Real.arccos_zero]; exact Real.arccos_lt_arccos h1.le h2 (by norm_num)
  · rw [← Real.arccos_neg_one]; exact Real.arccos_lt_arccos le_rfl h1 (by linarith)

/-- Exact two-sided spectral gap bounds:
`n / (M N) < 1 - cos θ₊ < n / ((M - 1) N)`. -/
theorem case2_one_sub_cosPlus_bounds {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    (n : ℝ) / ((M : ℝ) * (N : ℝ)) < 1 - case2CosPlus M N n ∧
    1 - case2CosPlus M N n < (n : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)) := by
  have hquad := case2CosPlus_quad M N n
  have hsum := case2W_sq_sum hM hnN.le (by omega)
  obtain ⟨hc1, hc2⟩ := case2CosPlus_bounds hM hn hnN
  set δ : ℝ := 1 - case2CosPlus M N n
  have hδ0 : 0 < δ := by linarith
  have ha_eq : case2Wa M N n ^ 2 = (2 - case2Wc M ^ 2 - δ) * δ := by
    dsimp only [δ]; linear_combination hsum + hquad
  have h2wc : 2 - case2Wc M ^ 2 = (M : ℝ) / ((M - 1 : ℕ) : ℝ) := by
    rw [case2Wc_sq]
    have hM1 : ((M - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM2 : ((M - 2 : ℕ) : ℝ) + 2 = (M : ℝ) := by exact_mod_cast (by omega : M - 2 + 2 = M)
    have hM1' : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
    field_simp [hM1]; linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  constructor
  · have hlt : case2Wa M N n ^ 2 < (2 - case2Wc M ^ 2) * δ := by nlinarith
    rw [case2Wa_sq, h2wc] at hlt
    rw [div_lt_iff₀ (mul_pos hMpos hNpos)]
    have hmul := (div_lt_iff₀ (mul_pos hM1pos hNpos)).mp
      (by
        calc (n : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)) < (M : ℝ) / ((M - 1 : ℕ) : ℝ) * δ := hlt)
    have : (M : ℝ) / ((M - 1 : ℕ) : ℝ) * δ * (((M - 1 : ℕ) : ℝ) * (N : ℝ)) =
        δ * ((M : ℝ) * (N : ℝ)) := by field_simp [hM1pos.ne']
    linarith
  · have h1lt : 1 < 2 - case2Wc M ^ 2 - δ := by dsimp only [δ]; linarith
    have hlt : δ < case2Wa M N n ^ 2 := by nlinarith
    rwa [case2Wa_sq] at hlt

/-- Exact `-1`-eigenvector `(w_c, w_c, 0, 0, -w_a)^⊤` of `case2Search M N n π π`. -/
noncomputable def case2EigenvectorNeg1 (M N n : ℕ) : Fin 5 → ℂ :=
  ![(case2Wc M : ℂ), (case2Wc M : ℂ), 0, 0, -(case2Wa M N n : ℂ)]

theorem case2Search_eigenvectorNeg1 (M N n : ℕ) :
    case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorNeg1 M N n =
      (-1 : ℂ) • case2EigenvectorNeg1 M N n := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := case2Search_pi_pi_mulVec_eval M N n (case2EigenvectorNeg1 M N n)
  have hs : (case2Wa M N n : ℂ) * case2EigenvectorNeg1 M N n 0 +
      (case2Wb M N n : ℂ) * case2EigenvectorNeg1 M N n 3 +
      (case2Wc M : ℂ) * case2EigenvectorNeg1 M N n 4 = 0 := by
    simp [case2EigenvectorNeg1]; ring
  ext i
  fin_cases i
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorNeg1 M N n) 0 =
        (-1 : ℂ) * case2EigenvectorNeg1 M N n 0
    rw [h0]; simp [case2EigenvectorNeg1]
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorNeg1 M N n) 1 =
        (-1 : ℂ) * case2EigenvectorNeg1 M N n 1
    rw [h1, hs]; simp [case2EigenvectorNeg1]
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorNeg1 M N n) 2 =
        (-1 : ℂ) * case2EigenvectorNeg1 M N n 2
    rw [h2, hs]; simp [case2EigenvectorNeg1]
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorNeg1 M N n) 3 =
        (-1 : ℂ) * case2EigenvectorNeg1 M N n 3
    rw [h3]; simp [case2EigenvectorNeg1]
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorNeg1 M N n) 4 =
        (-1 : ℂ) * case2EigenvectorNeg1 M N n 4
    rw [h4, hs]; simp [case2EigenvectorNeg1]

/-- Exact eigenvector of `case2Search M N n π π` for eigenvalue `e^{iθ}` where `cos θ` solves
`x² - w_c² x - w_b² = 0`. -/
noncomputable def case2EigenvectorTheta (M N n : ℕ) (θ : ℝ) : Fin 5 → ℂ :=
  let lam : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  ![Complex.I * (case2Wa M N n : ℂ) * lam⁻¹ / (Real.sin θ : ℂ),
    -Complex.I * (case2Wa M N n : ℂ) / (Real.sin θ : ℂ),
    (case2Wb M N n : ℂ) / (Real.cos θ : ℂ),
    (case2Wb M N n : ℂ) * lam⁻¹ / (Real.cos θ : ℂ),
    2 * (case2Wc M : ℂ) / (1 + lam)]

theorem case2EigenvectorTheta_entries (M N n : ℕ) (θ : ℝ) :
    let lam : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    case2EigenvectorTheta M N n θ 0 = Complex.I * (case2Wa M N n : ℂ) * lam⁻¹ / (Real.sin θ : ℂ) ∧
    case2EigenvectorTheta M N n θ 1 = -Complex.I * (case2Wa M N n : ℂ) / (Real.sin θ : ℂ) ∧
    case2EigenvectorTheta M N n θ 2 = (case2Wb M N n : ℂ) / (Real.cos θ : ℂ) ∧
    case2EigenvectorTheta M N n θ 3 = (case2Wb M N n : ℂ) * lam⁻¹ / (Real.cos θ : ℂ) ∧
    case2EigenvectorTheta M N n θ 4 = 2 * (case2Wc M : ℂ) / (1 + lam) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem case2EigenvectorTheta_neg (M N n : ℕ) (θ : ℝ) (k : Fin 5) :
    case2EigenvectorTheta M N n (-θ) k = star (case2EigenvectorTheta M N n θ k) := by
  have hexp_conj : star (Complex.exp (Complex.I * (θ : ℂ))) =
      Complex.exp (-(Complex.I * (θ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I]
  have hinv_conj : star (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      (Complex.exp (-(Complex.I * (θ : ℂ))))⁻¹ := by
    rw [star_inv₀, hexp_conj]
  obtain ⟨hm0, hm1, hm2, hm3, hm4⟩ := case2EigenvectorTheta_entries M N n (-θ)
  obtain ⟨hp0, hp1, hp2, hp3, hp4⟩ := case2EigenvectorTheta_entries M N n θ
  fin_cases k
  · change case2EigenvectorTheta M N n (-θ) 0 = star (case2EigenvectorTheta M N n θ 0)
    rw [hm0, hp0]
    simp only [Real.sin_neg, Complex.ofReal_neg, mul_neg, star_div₀, star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, hinv_conj]
    ring
  · change case2EigenvectorTheta M N n (-θ) 1 = star (case2EigenvectorTheta M N n θ 1)
    rw [hm1, hp1]
    simp only [Real.sin_neg, Complex.ofReal_neg, star_div₀, star_mul', star_neg,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  · change case2EigenvectorTheta M N n (-θ) 2 = star (case2EigenvectorTheta M N n θ 2)
    rw [hm2, hp2]
    simp only [Real.cos_neg, star_div₀, Complex.star_def, Complex.conj_ofReal]
  · change case2EigenvectorTheta M N n (-θ) 3 = star (case2EigenvectorTheta M N n θ 3)
    rw [hm3, hp3]
    simp only [Real.cos_neg, Complex.ofReal_neg, mul_neg, star_div₀, star_mul',
      Complex.star_def, Complex.conj_ofReal, hinv_conj]
  · change case2EigenvectorTheta M N n (-θ) 4 = star (case2EigenvectorTheta M N n θ 4)
    rw [hm4, hp4]
    simp only [Complex.ofReal_neg, mul_neg, star_div₀, star_mul', star_add, star_one,
      star_ofNat, Complex.star_def, Complex.conj_ofReal, hexp_conj]

theorem case2Search_eigenvectorTheta {M N n : ℕ} (hM : 3 ≤ M) (hnN : n ≤ N) (hN : 1 ≤ N)
    {θ : ℝ} (hquad : Real.cos θ ^ 2 - case2Wc M ^ 2 * Real.cos θ - case2Wb M N n ^ 2 = 0)
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (h1cos : 1 + Real.cos θ ≠ 0) :
    case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorTheta M N n θ =
      Complex.exp (Complex.I * (θ : ℂ)) • case2EigenvectorTheta M N n θ := by
  set wa : ℂ := (case2Wa M N n : ℂ)
  set wb : ℂ := (case2Wb M N n : ℂ)
  set wc : ℂ := (case2Wc M : ℂ)
  set lam : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set cθ : ℂ := (Real.cos θ : ℂ)
  set sθ : ℂ := (Real.sin θ : ℂ)
  have hlam : lam = cθ + Complex.I * sθ := by
    dsimp only [lam, cθ, sθ]
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hlam_inv : lam⁻¹ = cθ - Complex.I * sθ := by
    dsimp only [lam, cθ, sθ]
    rw [← Complex.exp_neg, show -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hlam_ne : lam ≠ 0 := Complex.exp_ne_zero _
  have hcs2 : cθ ^ 2 + sθ ^ 2 = 1 := by
    dsimp only [cθ, sθ]; exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hs2 : sθ ^ 2 = 1 - cθ ^ 2 := by linear_combination hcs2
  have hsθ_ne : sθ ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  have hcθ_ne : cθ ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have h1cθ_ne : 1 + cθ ≠ 0 := by
    have : ((1 + Real.cos θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1cos
    simpa [cθ] using this
  have h1lam_ne : 1 + lam ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hlam] at hre
    simp only [cθ, sθ, Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero,
      Complex.zero_re] at hre
    exact h1cos hre
  have hsumW : wa ^ 2 + wb ^ 2 + wc ^ 2 = 1 := by
    dsimp only [wa, wb, wc]; exact_mod_cast case2W_sq_sum hM hnN hN
  have hquadc : cθ ^ 2 - wc ^ 2 * cθ - wb ^ 2 = 0 := by
    dsimp only [cθ, wc, wb]; exact_mod_cast hquad
  have hwa2 : wa ^ 2 = 1 - wb ^ 2 - wc ^ 2 := by linear_combination hsumW
  have hwb2 : wb ^ 2 = cθ ^ 2 - wc ^ 2 * cθ := by linear_combination -hquadc
  have hfrac4 : 2 / (1 + lam) = 1 - Complex.I * sθ / (1 + cθ) := by
    field_simp [h1lam_ne, h1cθ_ne]
    rw [hlam]; ring_nf; rw [Complex.I_sq]; linear_combination -hcs2
  have hs_eq : wa * case2EigenvectorTheta M N n θ 0 + wb * case2EigenvectorTheta M N n θ 3 +
      wc * case2EigenvectorTheta M N n θ 4 = 1 := by
    have hv0 : case2EigenvectorTheta M N n θ 0 = Complex.I * wa * lam⁻¹ / sθ := rfl
    have hv3 : case2EigenvectorTheta M N n θ 3 = wb * lam⁻¹ / cθ := rfl
    have hv4 : case2EigenvectorTheta M N n θ 4 = 2 * wc / (1 + lam) := rfl
    rw [hv0, hv3, hv4, show wc * (2 * wc / (1 + lam)) = wc ^ 2 * (2 / (1 + lam)) by ring, hfrac4,
      hlam_inv]
    field_simp [hsθ_ne, hcθ_ne, h1cθ_ne]
    ring_nf; rw [Complex.I_sq, hwa2, hwb2]; ring_nf; rw [hs2]; ring
  obtain ⟨h0, h1, h2, h3, h4⟩ :=
    case2Search_pi_pi_mulVec_eval M N n (case2EigenvectorTheta M N n θ)
  have hv0 : case2EigenvectorTheta M N n θ 0 = Complex.I * wa * lam⁻¹ / sθ := rfl
  have hv1 : case2EigenvectorTheta M N n θ 1 = -Complex.I * wa / sθ := rfl
  have hv2 : case2EigenvectorTheta M N n θ 2 = wb / cθ := rfl
  have hv3 : case2EigenvectorTheta M N n θ 3 = wb * lam⁻¹ / cθ := rfl
  have hv4 : case2EigenvectorTheta M N n θ 4 = 2 * wc / (1 + lam) := rfl
  ext i
  fin_cases i
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorTheta M N n θ) 0 =
        lam * case2EigenvectorTheta M N n θ 0
    rw [h0, hv0, hv1]; field_simp [hlam_ne, hsθ_ne]
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorTheta M N n θ) 1 =
        lam * case2EigenvectorTheta M N n θ 1
    rw [h1, hs_eq, hv0, hv1, hlam_inv, hlam]; field_simp [hsθ_ne]
    ring_nf; rw [Complex.I_sq]; ring
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorTheta M N n θ) 2 =
        lam * case2EigenvectorTheta M N n θ 2
    rw [h2, hs_eq, hv2, hv3, hlam_inv, hlam]; field_simp [hcθ_ne]; ring
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorTheta M N n θ) 3 =
        lam * case2EigenvectorTheta M N n θ 3
    rw [h3, hv2, hv3]; field_simp [hlam_ne, hcθ_ne]
  · change (case2Search M N n Real.pi Real.pi *ᵥ case2EigenvectorTheta M N n θ) 4 =
        lam * case2EigenvectorTheta M N n θ 4
    rw [h4, hs_eq, hv4]; field_simp [h1lam_ne]; ring

private lemma norm_sq_one_add_exp_I (θ : ℝ) :
    ‖1 + Complex.exp (Complex.I * (θ : ℂ))‖ ^ 2 = 2 * (1 + Real.cos θ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (1 + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re = 1 + Real.cos θ := by
    simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
  have him : (1 + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im = Real.sin θ := by
    simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
  have hss := Real.sin_sq_add_cos_sq θ
  linarith

theorem norm_sq_case2EigenvectorThetaPlus_four {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n)
    (hnN : n < N) :
    ‖case2EigenvectorTheta M N n (case2ThetaPlus M N n) 4‖ ^ 2 =
      2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n) := by
  set θ : ℝ := case2ThetaPlus M N n
  have hcos : Real.cos θ = case2CosPlus M N n := cos_case2ThetaPlus hM hn hnN
  have hc_pos : 0 < case2CosPlus M N n := by
    have := (case2CosPlus_bounds hM hn hnN).1; linarith [sq_nonneg (case2Wc M)]
  change ‖2 * (case2Wc M : ℂ) / (1 + Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 = _
  rw [norm_div, div_pow, norm_mul, mul_pow, norm_sq_one_add_exp_I, hcos]
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp [show (1 + case2CosPlus M N n : ℝ) ≠ 0 by linarith]

/-- Exact squared norm `N₊ = 2 + 2 w_b² / c₊²` of the `e^{iθ₊}` eigenvector. -/
theorem norm_sq_case2EigenvectorThetaPlus {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    (∑ k : Fin 5, ‖case2EigenvectorTheta M N n (case2ThetaPlus M N n) k‖ ^ 2) =
      2 + 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by
  set θ : ℝ := case2ThetaPlus M N n
  have hcos : Real.cos θ = case2CosPlus M N n := cos_case2ThetaPlus hM hn hnN
  have hc_pos : 0 < case2CosPlus M N n := by
    have := (case2CosPlus_bounds hM hn hnN).1; linarith [sq_nonneg (case2Wc M)]
  have hc_lt1 : case2CosPlus M N n < 1 := (case2CosPlus_bounds hM hn hnN).2
  have hsin_sq : Real.sin θ ^ 2 = (1 - case2CosPlus M N n) * (1 + case2CosPlus M N n) := by
    have := Real.sin_sq_add_cos_sq θ
    rw [hcos] at this; linarith
  have hlam_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [Fin.sum_univ_five]
  have h0 : ‖case2EigenvectorTheta M N n θ 0‖ ^ 2 = case2Wa M N n ^ 2 / Real.sin θ ^ 2 := by
    change ‖Complex.I * (case2Wa M N n : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ /
        (Real.sin θ : ℂ)‖ ^ 2 = _
    rw [norm_div, norm_mul, norm_mul, norm_inv, hlam_norm, inv_one, mul_one, Complex.norm_I,
      one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      div_pow, sq_abs, sq_abs]
  have h1 : ‖case2EigenvectorTheta M N n θ 1‖ ^ 2 = case2Wa M N n ^ 2 / Real.sin θ ^ 2 := by
    change ‖-Complex.I * (case2Wa M N n : ℂ) / (Real.sin θ : ℂ)‖ ^ 2 = _
    rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
  have h2 : ‖case2EigenvectorTheta M N n θ 2‖ ^ 2 = case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by
    change ‖(case2Wb M N n : ℂ) / (Real.cos θ : ℂ)‖ ^ 2 = _
    rw [hcos, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      div_pow, sq_abs, sq_abs]
  have h3 : ‖case2EigenvectorTheta M N n θ 3‖ ^ 2 = case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by
    change ‖(case2Wb M N n : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ / (Real.cos θ : ℂ)‖ ^ 2 = _
    rw [hcos, norm_div, norm_mul, norm_inv, hlam_norm, inv_one, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
  have h4 := norm_sq_case2EigenvectorThetaPlus_four hM hn hnN
  rw [h0, h1, h2, h3, h4, hsin_sq]
  have hquad := case2CosPlus_quad M N n
  have hsum := case2W_sq_sum hM hnN.le (by omega)
  have h1mc : 1 - case2CosPlus M N n ≠ 0 := by linarith
  have h1pc : 1 + case2CosPlus M N n ≠ 0 := by linarith
  field_simp [h1mc, h1pc, hc_pos.ne']
  linear_combination 2 * case2CosPlus M N n ^ 2 * (hsum + hquad)

private lemma mulVec_pow_of_eigenvector5 {A : Matrix (Fin 5) (Fin 5) ℂ} {v : Fin 5 → ℂ} {μ : ℂ}
    (hv : A *ᵥ v = μ • v) (t : ℕ) : (A ^ t) *ᵥ v = (μ ^ t) • v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, mul_comm,
      ← pow_succ']

/-- Exact 2-eigenvector projection of `U^t |cc⟩` onto `span{e(θ₊), e(-θ₊)}`:
the residual squared Euclidean norm is constant in `t` and bounded by `6 / (M - 1)` for all
`M ≥ 3`, `1 ≤ n < N`, `t : ℕ`. -/
theorem case2_pow_cc_proj_err {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) (t : ℕ) :
    let θ : ℝ := case2ThetaPlus M N n
    let eP : Fin 5 → ℂ := case2EigenvectorTheta M N n θ
    let eM : Fin 5 → ℂ := case2EigenvectorTheta M N n (-θ)
    let NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
    let proj : Fin 5 → ℂ :=
      (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
      (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
    (∑ k : Fin 5, ‖((case2Search M N n Real.pi Real.pi) ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k -
        proj k‖ ^ 2) ≤ 6 / ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set θ : ℝ := case2ThetaPlus M N n
  set eP : Fin 5 → ℂ := case2EigenvectorTheta M N n θ
  set eM : Fin 5 → ℂ := case2EigenvectorTheta M N n (-θ)
  set NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
  have hθ := case2ThetaPlus_bounds hM hn hnN
  have hcos : Real.cos θ = case2CosPlus M N n := cos_case2ThetaPlus hM hn hnN
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos])
  have hc_pos : 0 < case2CosPlus M N n := by
    have := (case2CosPlus_bounds hM hn hnN).1; linarith [sq_nonneg (case2Wc M)]
  have hquad := case2CosPlus_quad M N n
  have heigP : case2Search M N n Real.pi Real.pi *ᵥ eP =
      Complex.exp (Complex.I * (θ : ℂ)) • eP :=
    case2Search_eigenvectorTheta hM hnN.le (by omega)
      (by rwa [hcos]) hsin_pos.ne' (by rw [hcos]; exact hc_pos.ne') (by rw [hcos]; linarith)
  have heigM : case2Search M N n Real.pi Real.pi *ᵥ eM =
      Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) • eM :=
    case2Search_eigenvectorTheta hM hnN.le (by omega)
      (by rw [Real.cos_neg, hcos]; exact hquad)
      (by rw [Real.sin_neg]; exact neg_ne_zero.mpr hsin_pos.ne')
      (by rw [Real.cos_neg, hcos]; exact hc_pos.ne')
      (by rw [Real.cos_neg, hcos]; linarith)
  have hNP_eq : NP = 2 + 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 :=
    norm_sq_case2EigenvectorThetaPlus hM hn hnN
  have hNP_ge2 : 2 ≤ NP := by
    rw [hNP_eq]
    have : 0 ≤ 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by positivity
    linarith
  have hNP_ne : (NP : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  set cP : ℂ := star (eP 4) / (NP : ℂ)
  set cM : ℂ := eP 4 / (NP : ℂ)
  set rem : Fin 5 → ℂ := (![0, 0, 0, 0, 1] : Fin 5 → ℂ) - (cP • eP + cM • eM)
  have hpow_rem : (case2Search M N n Real.pi Real.pi) ^ t *ᵥ rem =
      (case2Search M N n Real.pi Real.pi) ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ) -
        ((Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * cP) • eP +
         (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * cM) • eM) := by
    dsimp only [rem]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      mulVec_pow_of_eigenvector5 heigP t, mulVec_pow_of_eigenvector5 heigM t,
      smul_smul, smul_smul]
    have hp1 : Complex.exp (Complex.I * (θ : ℂ)) ^ t =
        Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hp2 : Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) ^ t =
        Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hp1, hp2, mul_comm cP, mul_comm cM]
  have hnorm_eq : (∑ k : Fin 5, ‖((case2Search M N n Real.pi Real.pi) ^ t *ᵥ
        (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k -
      ((Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * cP) • eP +
       (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * cM) • eM) k‖ ^ 2) =
      ∑ k : Fin 5, ‖rem k‖ ^ 2 := by
    have h1 : ∀ k : Fin 5,
        ((case2Search M N n Real.pi Real.pi) ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k -
        ((Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * cP) • eP +
         (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * cM) • eM) k =
        ((case2Search M N n Real.pi Real.pi) ^ t *ᵥ rem) k := fun k ↦ by
      rw [hpow_rem]; rfl
    simp_rw [h1]
    exact norm_sq_case2Search_pow_mulVec hM hn hnN Real.pi Real.pi t rem
  rw [hnorm_eq]
  have horth : ∑ k : Fin 5, star (eP k) * eM k = 0 := by
    have hinner_eq : @inner ℂ _ _ (case2Embed M N n eP) (case2Embed M N n eM) =
        @inner ℂ _ _ (applyMatrix (completeEquipartiteGraph M N)
            (searchMatrix (completeEquipartiteGraph M N) (isMarkedCase2 M N n) Real.pi Real.pi)
            (case2Embed M N n eP))
          (applyMatrix (completeEquipartiteGraph M N)
            (searchMatrix (completeEquipartiteGraph M N) (isMarkedCase2 M N n) Real.pi Real.pi)
            (case2Embed M N n eM)) := by
      symm
      exact inner_applyMatrix_of_mem_unitaryGroup _
        (searchMatrix_mem_unitaryGroup _ _ Real.pi Real.pi) _ _
    rw [applyMatrix_searchMatrix_case2Embed hM hn hnN,
      applyMatrix_searchMatrix_case2Embed hM hn hnN, heigP, heigM] at hinner_eq
    have hsmul : ∀ (a : ℂ) (v : Fin 5 → ℂ), case2Embed M N n (a • v) = a • case2Embed M N n v := by
      intro a v; ext d; simp [mul_div_assoc]
    rw [hsmul, hsmul, inner_smul_left, inner_smul_right] at hinner_eq
    have hconj : star (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    have hprod_ne : star (Complex.exp (Complex.I * (θ : ℂ))) *
        Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) ≠ 1 := by
      rw [hconj, ← Complex.exp_add]
      have harg : -Complex.I * (θ : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) =
          ((-2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      intro h1
      have him := congrArg Complex.im h1
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin] at him
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero, Complex.one_im] at him
      have hsin2 : 0 < Real.sin (2 * θ) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
      rw [show -2 * θ = -(2 * θ) by ring, Real.sin_neg] at him
      linarith
    have hzero_inner : @inner ℂ _ _ (case2Embed M N n eP) (case2Embed M N n eM) = 0 := by
      have hmul : (star (Complex.exp (Complex.I * (θ : ℂ))) *
          Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) - 1) *
          @inner ℂ _ _ (case2Embed M N n eP) (case2Embed M N n eM) = 0 := by
        have h' : @inner ℂ _ _ (case2Embed M N n eP) (case2Embed M N n eM) =
            (star (Complex.exp (Complex.I * (θ : ℂ))) *
              Complex.exp (Complex.I * ((-θ : ℝ) : ℂ))) *
            @inner ℂ _ _ (case2Embed M N n eP) (case2Embed M N n eM) := by
          simpa [mul_assoc, Complex.star_def] using hinner_eq
        linear_combination -h'
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hprod_ne)
    have hinner_sum : @inner ℂ _ _ (case2Embed M N n eP) (case2Embed M N n eM) =
        ∑ k : Fin 5, star (eP k) * eM k := by
      rw [case2Embed_eq_sum_basis M N n eP, sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_left, inner_case2Basis_case2Embed hM hn hnN]
      rfl
    exact hinner_sum.symm.trans hzero_inner
  have hrem_sq : (∑ k : Fin 5, ‖rem k‖ ^ 2) = 1 - 2 * ‖eP 4‖ ^ 2 / NP := by
    have hnorm_eM : (∑ k : Fin 5, ‖eM k‖ ^ 2) = NP := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [eM, eP]
      rw [case2EigenvectorTheta_neg, norm_star]
    have hc_eq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = star z * z := fun z ↦ by
      rw [Complex.star_def, Complex.conj_mul']
    have hNP_c : (NP : ℂ) = ∑ k : Fin 5, star (eP k) * eP k := by
      dsimp only [NP]; push_cast
      exact Finset.sum_congr rfl fun k _ ↦ hc_eq (eP k)
    have hNM_c : (NP : ℂ) = ∑ k : Fin 5, star (eM k) * eM k := by
      rw [← hnorm_eM]; push_cast
      exact Finset.sum_congr rfl fun k _ ↦ hc_eq (eM k)
    have horth' : ∑ k : Fin 5, star (eM k) * eP k = 0 := by
      have := congrArg star horth
      simp only [star_sum, star_mul', star_star, star_zero] at this
      exact (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _).trans this
    have heM4 : eM 4 = star (eP 4) := case2EigenvectorTheta_neg M N n θ 4
    have hrem_c : ((∑ k : Fin 5, ‖rem k‖ ^ 2 : ℝ) : ℂ) =
        ((1 - 2 * ‖eP 4‖ ^ 2 / NP : ℝ) : ℂ) := by
      push_cast
      have h1 : (∑ k : Fin 5, ((‖rem k‖ : ℂ) ^ 2)) = ∑ k : Fin 5, star (rem k) * rem k :=
        Finset.sum_congr rfl fun k _ ↦ hc_eq (rem k)
      rw [h1]
      have hexp : ∀ k : Fin 5, star (rem k) * rem k =
          star ((![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) * (![0, 0, 0, 0, 1] : Fin 5 → ℂ) k -
          cP * (star ((![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) * eP k) -
          cM * (star ((![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) * eM k) -
          star cP * (star (eP k) * (![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) -
          star cM * (star (eM k) * (![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) +
          (star cP * cP) * (star (eP k) * eP k) +
          (star cM * cM) * (star (eM k) * eM k) +
          (star cP * cM) * (star (eP k) * eM k) +
          (star cM * cP) * (star (eM k) * eP k) := fun k ↦ by
        dsimp only [rem]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          star_sub, star_add, star_mul']
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← hNP_c, ← hNM_c, horth, horth']
      have hcc_sq : (∑ k : Fin 5, star ((![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) *
          (![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) = 1 := by simp [Fin.sum_univ_five]
      have hcc_P : (∑ k : Fin 5, star ((![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) * eP k) = eP 4 := by
        simp [Fin.sum_univ_five]
      have hcc_M : (∑ k : Fin 5, star ((![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) * eM k) = star (eP 4) := by
        simp [Fin.sum_univ_five, heM4]
      have hP_cc : (∑ k : Fin 5, star (eP k) * (![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) = star (eP 4) := by
        simp [Fin.sum_univ_five]
      have hM_cc : (∑ k : Fin 5, star (eM k) * (![0, 0, 0, 0, 1] : Fin 5 → ℂ) k) = eP 4 := by
        simp [Fin.sum_univ_five, heM4]
      rw [hcc_sq, hcc_P, hcc_M, hP_cc, hM_cc]
      have hscP : star cP = eP 4 / (NP : ℂ) := by
        dsimp only [cP]; rw [star_div₀, star_star, Complex.star_def, Complex.conj_ofReal]
      have hscM : star cM = star (eP 4) / (NP : ℂ) := by
        dsimp only [cM]; rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [hscP, hscM]; dsimp only [cP, cM]
      rw [hc_eq (eP 4)]; field_simp [hNP_ne]; ring
    exact_mod_cast hrem_c
  rw [hrem_sq, norm_sq_case2EigenvectorThetaPlus_four hM hn hnN]
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hwc_ge : (1 / 2 : ℝ) ≤ case2Wc M ^ 2 := by
    rw [case2Wc_sq, div_le_div_iff₀ (by norm_num) hM1pos]
    have hM3 : (M - 1 : ℕ) ≤ 2 * (M - 2) := by omega
    have hcast : ((M - 1 : ℕ) : ℝ) ≤ 2 * ((M - 2 : ℕ) : ℝ) := by exact_mod_cast hM3
    linarith
  have hc_ge : (1 / 2 : ℝ) < case2CosPlus M N n :=
    lt_of_le_of_lt hwc_ge (case2CosPlus_bounds hM hn hnN).1
  have hc_lt1 : case2CosPlus M N n < 1 := (case2CosPlus_bounds hM hn hnN).2
  have h1mwc : 1 - case2Wc M ^ 2 = 1 / ((M - 1 : ℕ) : ℝ) := by
    rw [case2Wc_sq]
    have hM2 : ((M - 2 : ℕ) : ℝ) + 1 = ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M - 2 + 1 = M - 1)
    field_simp [hM1pos.ne']; linarith
  have hwb_le : case2Wb M N n ^ 2 ≤ 1 / ((M - 1 : ℕ) : ℝ) := by
    rw [case2Wb_sq]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ (mul_pos hM1pos hNpos) hM1pos]
    have hle : ((N - n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - n ≤ N)
    nlinarith
  have hdiff : NP - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) ≤
      12 / ((M - 1 : ℕ) : ℝ) := by
    rw [hNP_eq]
    have hpart1 : 2 - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) ≤
        4 / ((M - 1 : ℕ) : ℝ) := by
      have h1pc : 0 < 1 + case2CosPlus M N n := by linarith
      have heq : 2 - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) =
          2 * (1 + case2CosPlus M N n - 2 * case2Wc M ^ 2) / (1 + case2CosPlus M N n) := by
        field_simp [h1pc.ne']
      rw [heq]
      have hnum : 1 + case2CosPlus M N n - 2 * case2Wc M ^ 2 ≤ 2 / ((M - 1 : ℕ) : ℝ) := by
        have h2m : 2 - 2 * case2Wc M ^ 2 = 2 / ((M - 1 : ℕ) : ℝ) := by
          calc 2 - 2 * case2Wc M ^ 2 = 2 * (1 - case2Wc M ^ 2) := by ring
            _ = 2 * (1 / ((M - 1 : ℕ) : ℝ)) := by rw [h1mwc]
            _ = 2 / ((M - 1 : ℕ) : ℝ) := by ring
        linarith [hc_lt1]
      calc 2 * (1 + case2CosPlus M N n - 2 * case2Wc M ^ 2) / (1 + case2CosPlus M N n)
          ≤ 2 * (2 / ((M - 1 : ℕ) : ℝ)) / 1 := by
            rw [div_le_div_iff₀ h1pc (by norm_num)]
            have hnum0 : 0 ≤ 1 + case2CosPlus M N n - 2 * case2Wc M ^ 2 := by
              have := (case2CosPlus_bounds hM hn hnN).1
              have hwc_le1 : case2Wc M ^ 2 ≤ 1 := by
                linarith [h1mwc, div_pos (by norm_num : (0 : ℝ) < 1) hM1pos]
              linarith
            nlinarith
        _ = 4 / ((M - 1 : ℕ) : ℝ) := by ring
    have hpart2 : 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) := by
      have hc2 : (1 / 4 : ℝ) < case2CosPlus M N n ^ 2 := by nlinarith
      rw [div_le_div_iff₀ (by positivity) hM1pos]
      have hwb' : case2Wb M N n ^ 2 * ((M - 1 : ℕ) : ℝ) ≤ 1 := by
        rwa [le_div_iff₀ hM1pos] at hwb_le
      nlinarith
    calc 2 + 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 -
          2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n))
        = (2 - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n))) +
          2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by ring
      _ ≤ 4 / ((M - 1 : ℕ) : ℝ) + 8 / ((M - 1 : ℕ) : ℝ) := add_le_add hpart1 hpart2
      _ = 12 / ((M - 1 : ℕ) : ℝ) := by ring
  have h1 : 1 - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) / NP =
      (NP - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n))) / NP := by
    field_simp [show NP ≠ 0 by linarith]
  rw [h1]
  calc (NP - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n))) / NP
      ≤ (12 / ((M - 1 : ℕ) : ℝ)) / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        have hpos_num : 0 ≤ NP - 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) := by
          have : 0 ≤ ∑ k : Fin 5, ‖rem k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          rw [hrem_sq, norm_sq_case2EigenvectorThetaPlus_four hM hn hnN] at this
          rw [sub_nonneg, div_le_one (by linarith)] at this
          linarith
        nlinarith
    _ = 6 / ((M - 1 : ℕ) : ℝ) := by ring

private lemma case2_proj23_bounds {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    let θ := case2ThetaPlus M N n
    let t := Nat.floor (Real.pi / (2 * θ))
    let eP := case2EigenvectorTheta M N n θ
    let eM := case2EigenvectorTheta M N n (-θ)
    let NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
    let proj : Fin 5 → ℂ :=
      (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
      (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
    ‖proj 2‖ ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) ∧
    ‖proj 3‖ ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set θ := case2ThetaPlus M N n
  set t := Nat.floor (Real.pi / (2 * θ))
  set eP := case2EigenvectorTheta M N n θ
  set eM := case2EigenvectorTheta M N n (-θ)
  set NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
  set proj : Fin 5 → ℂ :=
    (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
    (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
  have hcos : Real.cos θ = case2CosPlus M N n := cos_case2ThetaPlus hM hn hnN
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNP_eq : NP = 2 + 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 :=
    norm_sq_case2EigenvectorThetaPlus hM hn hnN
  have hNP_ge2 : 2 ≤ NP := by
    rw [hNP_eq]
    have : 0 ≤ 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by positivity
    linarith
  have h4_eq : ‖eP 4‖ ^ 2 = 2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n) :=
    norm_sq_case2EigenvectorThetaPlus_four hM hn hnN
  have h4_le2 : ‖eP 4‖ ^ 2 ≤ 2 := by
    rw [h4_eq]
    have hc0 : 0 < case2CosPlus M N n := by
      have := (case2CosPlus_bounds hM hn hnN).1; linarith [sq_nonneg (case2Wc M)]
    have hwc1 : case2Wc M ^ 2 ≤ 1 := by
      rw [case2Wc_sq, div_le_one hM1pos]; exact_mod_cast (by omega : M - 2 ≤ M - 1)
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hwc_ge : (1 / 2 : ℝ) ≤ case2Wc M ^ 2 := by
    rw [case2Wc_sq, div_le_div_iff₀ (by norm_num) hM1pos]
    have : ((M - 1 : ℕ) : ℝ) ≤ 2 * ((M - 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M - 1 ≤ 2 * (M - 2))
    linarith
  have hc_ge : (1 / 2 : ℝ) < case2CosPlus M N n :=
    lt_of_le_of_lt hwc_ge (case2CosPlus_bounds hM hn hnN).1
  have hwb_le : case2Wb M N n ^ 2 ≤ 1 / ((M - 1 : ℕ) : ℝ) := by
    rw [case2Wb_sq, div_le_div_iff₀ (mul_pos hM1pos hNpos) hM1pos]
    have : ((N - n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - n ≤ N)
    nlinarith
  have hproj_k : ∀ k : Fin 5, ‖proj k‖ ≤ 2 * (‖eP 4‖ / NP) * ‖eP k‖ := fun k ↦ by
    dsimp only [proj]
    have h1 : ‖Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ))‖ = 1 := by
      rw [show -Complex.I * ((θ * t : ℝ) : ℂ) = ((-(θ * t) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have heM_norm : ‖eM k‖ = ‖eP k‖ := by
      dsimp only [eM, eP]; rw [case2EigenvectorTheta_neg, norm_star]
    calc ‖(Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) * eP k +
          (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) * eM k‖
        ≤ ‖(Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) * eP k‖ +
          ‖(Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) * eM k‖ :=
          norm_add_le _ _
      _ = 2 * (‖eP 4‖ / NP) * ‖eP k‖ := by
          simp only [norm_mul, norm_div, h1, h2, one_mul, norm_star, heM_norm,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < NP by linarith)]
          ring
  obtain ⟨_, _, he2_ent, he3_ent, _⟩ := case2EigenvectorTheta_entries M N n θ
  have hlam_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have he2_sq : ‖eP 2‖ ^ 2 ≤ 4 / ((M - 1 : ℕ) : ℝ) := by
    have h2 : ‖eP 2‖ ^ 2 = case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by
      rw [show eP 2 = (case2Wb M N n : ℂ) / (Real.cos θ : ℂ) from he2_ent, hcos, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, div_pow,
        sq_abs, sq_abs]
    rw [h2, div_le_div_iff₀ (by positivity) hM1pos]
    have hwb' : case2Wb M N n ^ 2 * ((M - 1 : ℕ) : ℝ) ≤ 1 := by
      rwa [le_div_iff₀ hM1pos] at hwb_le
    nlinarith
  have he3_sq : ‖eP 3‖ ^ 2 ≤ 4 / ((M - 1 : ℕ) : ℝ) := by
    have h3 : ‖eP 3‖ ^ 2 = case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by
      rw [show eP 3 = (case2Wb M N n : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ /
          (Real.cos θ : ℂ) from he3_ent,
        hcos, norm_div, norm_mul, norm_inv, hlam_norm, inv_one, mul_one, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, div_pow, sq_abs, sq_abs]
    rw [h3, div_le_div_iff₀ (by positivity) hM1pos]
    have hwb' : case2Wb M N n ^ 2 * ((M - 1 : ℕ) : ℝ) ≤ 1 := by
      rwa [le_div_iff₀ hM1pos] at hwb_le
    nlinarith
  have hfac : (2 * (‖eP 4‖ / NP)) ^ 2 ≤ 2 := by
    rw [← mul_div_assoc, div_pow, mul_pow, div_le_iff₀ (sq_pos_of_pos (by linarith))]
    nlinarith [sq_nonneg (NP - 2)]
  have hp2_sq : ‖proj 2‖ ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) := by
    calc ‖proj 2‖ ^ 2 ≤ (2 * (‖eP 4‖ / NP) * ‖eP 2‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hproj_k 2) 2
      _ = (2 * (‖eP 4‖ / NP)) ^ 2 * ‖eP 2‖ ^ 2 := mul_pow _ _ 2
      _ ≤ 2 * (4 / ((M - 1 : ℕ) : ℝ)) := mul_le_mul hfac he2_sq (sq_nonneg _) (by norm_num)
      _ = 8 / ((M - 1 : ℕ) : ℝ) := by ring
  have hp3_sq : ‖proj 3‖ ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) := by
    calc ‖proj 3‖ ^ 2 ≤ (2 * (‖eP 4‖ / NP) * ‖eP 3‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hproj_k 3) 2
      _ = (2 * (‖eP 4‖ / NP)) ^ 2 * ‖eP 3‖ ^ 2 := mul_pow _ _ 2
      _ ≤ 2 * (4 / ((M - 1 : ℕ) : ℝ)) := mul_le_mul hfac he3_sq (sq_nonneg _) (by norm_num)
      _ = 8 / ((M - 1 : ℕ) : ℝ) := by ring
  exact ⟨hp2_sq, hp3_sq⟩

private lemma case2_proj4_bound {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    let θ := case2ThetaPlus M N n
    let t := Nat.floor (Real.pi / (2 * θ))
    let eP := case2EigenvectorTheta M N n θ
    let eM := case2EigenvectorTheta M N n (-θ)
    let NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
    let proj : Fin 5 → ℂ :=
      (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
      (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
    ‖proj 4‖ ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) := by
  dsimp only
  set θ := case2ThetaPlus M N n
  set t := Nat.floor (Real.pi / (2 * θ))
  set eP := case2EigenvectorTheta M N n θ
  set eM := case2EigenvectorTheta M N n (-θ)
  set NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
  set proj : Fin 5 → ℂ :=
    (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
    (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
  have hθ := case2ThetaPlus_bounds hM hn hnN
  have hθ_pos : 0 < θ := hθ.1
  have hθ_lt : θ < Real.pi / 2 := hθ.2
  have hcos : Real.cos θ = case2CosPlus M N n := cos_case2ThetaPlus hM hn hnN
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hgap := case2_one_sub_cosPlus_bounds hM hn hnN
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 = (1 - case2CosPlus M N n) / 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hss := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos] at h2
    linarith
  have hNP_eq : NP = 2 + 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 :=
    norm_sq_case2EigenvectorThetaPlus hM hn hnN
  have hNP_ge2 : 2 ≤ NP := by
    rw [hNP_eq]
    have : 0 ≤ 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by positivity
    linarith
  have h4_eq : ‖eP 4‖ ^ 2 = 2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n) :=
    norm_sq_case2EigenvectorThetaPlus_four hM hn hnN
  have heM4 : eM 4 = star (eP 4) := case2EigenvectorTheta_neg M N n θ 4
  have hcos_sum : Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) +
      Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) = 2 * (Real.cos (θ * t) : ℂ) := by
    have h1 : Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) =
        (Real.cos (θ * t) : ℂ) + Complex.I * (Real.sin (θ * t) : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]; ring
    have h2 : Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) =
        (Real.cos (θ * t) : ℂ) - Complex.I * (Real.sin (θ * t) : ℂ) := by
      rw [show -Complex.I * ((θ * t : ℝ) : ℂ) = ((-(θ * t) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [h1, h2]; ring
  have hp4_eq : proj 4 = (((2 * ‖eP 4‖ ^ 2 / NP) * Real.cos (θ * t) : ℝ) : ℂ) := by
    dsimp only [proj]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, heM4]
    have hst : star (eP 4) * eP 4 = ((‖eP 4‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    calc Complex.exp (Complex.I * ↑(θ * ↑t)) * (star (eP 4) / ↑NP) * eP 4 +
          Complex.exp (-Complex.I * ↑(θ * ↑t)) * (eP 4 / ↑NP) * star (eP 4)
        = (Complex.exp (Complex.I * ↑(θ * ↑t)) + Complex.exp (-Complex.I * ↑(θ * ↑t))) *
            ((star (eP 4) * eP 4) / (NP : ℂ)) := by ring
      _ = (2 * (Real.cos (θ * t) : ℂ)) * (((‖eP 4‖ ^ 2 : ℝ) : ℂ) / (NP : ℂ)) := by
          rw [hcos_sum, hst]
      _ = (((2 * ‖eP 4‖ ^ 2 / NP) * Real.cos (θ * t) : ℝ) : ℂ) := by push_cast; ring
  have hfl1 : Real.pi / (2 * θ) - 1 < (t : ℝ) := by
    have := Nat.lt_floor_add_one (Real.pi / (2 * θ)); linarith
  have hfl2 : (t : ℝ) ≤ Real.pi / (2 * θ) :=
    Nat.floor_le (div_nonneg Real.pi_pos.le (by linarith))
  have hprod1 : Real.pi / 2 - θ < θ * (t : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hfl1 hθ_pos
    have hEq : θ * (Real.pi / (2 * θ) - 1) = Real.pi / 2 - θ := by
      field_simp [hθ_pos.ne']
    linarith
  have hprod2 : θ * (t : ℝ) ≤ Real.pi / 2 := by
    have hmul := mul_le_mul_of_nonneg_left hfl2 hθ_pos.le
    have hEq : θ * (Real.pi / (2 * θ)) = Real.pi / 2 := by
      field_simp [hθ_pos.ne']
    linarith
  have hcos_le : |Real.cos (θ * t)| ≤ θ := by
    rw [← Real.sin_pi_div_two_sub]
    have h0 : 0 ≤ Real.pi / 2 - θ * (t : ℝ) := by linarith
    have hsin0 : 0 ≤ Real.sin (Real.pi / 2 - θ * (t : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
    rw [abs_of_nonneg hsin0]
    exact (Real.sin_le h0).trans (by linarith)
  have hθ_upper : θ ^ 2 ≤ 8 / ((M - 1 : ℕ) : ℝ) := by
    have hsin_ge : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
      Real.mul_le_sin (by linarith) (by linarith)
    have hgap2 : (1 - case2CosPlus M N n) / 2 ≤ 1 / (2 * ((M - 1 : ℕ) : ℝ)) := by
      have h1 : (n : ℝ) / (((M - 1 : ℕ) : ℝ) * (N : ℝ)) ≤ 1 / ((M - 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (mul_pos hM1pos hNpos) hM1pos]
        have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN.le
        nlinarith
      have h2 : (1 / ((M - 1 : ℕ) : ℝ)) / 2 = 1 / (2 * ((M - 1 : ℕ) : ℝ)) := by ring
      linarith [hgap.2]
    have hsq1 : (θ / Real.pi) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
      have hEq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by field_simp [Real.pi_pos.ne']
      rw [hEq] at hsin_ge
      exact pow_le_pow_left₀ (div_nonneg hθ_pos.le Real.pi_pos.le) hsin_ge 2
    rw [hsin_half_sq, div_pow] at hsq1
    have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 / (2 * ((M - 1 : ℕ) : ℝ)) := by
      have h1 : θ ^ 2 ≤ Real.pi ^ 2 * ((1 - case2CosPlus M N n) / 2) := by
        rwa [div_le_iff₀ (sq_pos_of_pos Real.pi_pos), mul_comm] at hsq1
      calc θ ^ 2 ≤ Real.pi ^ 2 * (1 / (2 * ((M - 1 : ℕ) : ℝ))) :=
            h1.trans (mul_le_mul_of_nonneg_left hgap2 (sq_nonneg Real.pi))
        _ = Real.pi ^ 2 / (2 * ((M - 1 : ℕ) : ℝ)) := by ring
    have hpi2 : Real.pi ^ 2 ≤ 16 := by
      have hlt := Real.pi_lt_four
      nlinarith [Real.pi_pos]
    calc θ ^ 2 ≤ Real.pi ^ 2 / (2 * ((M - 1 : ℕ) : ℝ)) := hθ2
      _ ≤ 16 / (2 * ((M - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hpi2 (by positivity)
      _ = 8 / ((M - 1 : ℕ) : ℝ) := by ring
  have hratio_le : 2 * ‖eP 4‖ ^ 2 / NP ≤ 1 := by
    have hNP_gt : 0 < NP := by linarith
    rw [div_le_one hNP_gt, hNP_eq, h4_eq]
    have hwc1 : case2Wc M ^ 2 ≤ 1 := by
      rw [case2Wc_sq, div_le_one hM1pos]; exact_mod_cast (by omega : M - 2 ≤ M - 1)
    have h1 : 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) ≤ 2 := by
      have hc0 := (case2CosPlus_bounds hM hn hnN).1
      have h1pc : 0 < 1 + case2CosPlus M N n := by linarith [sq_nonneg (case2Wc M)]
      rw [show 2 * (2 * case2Wc M ^ 2 / (1 + case2CosPlus M N n)) =
          4 * case2Wc M ^ 2 / (1 + case2CosPlus M N n) by ring, div_le_iff₀ h1pc]
      linarith
    have h2 : 0 ≤ 2 * case2Wb M N n ^ 2 / case2CosPlus M N n ^ 2 := by positivity
    linarith
  rw [hp4_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (div_nonneg (by positivity) (by linarith)), mul_pow]
  have hcos_sq : |Real.cos (θ * t)| ^ 2 ≤ θ ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hcos_le 2
  have hr_sq : (2 * ‖eP 4‖ ^ 2 / NP) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ 2 * ‖eP 4‖ ^ 2 / NP := div_nonneg (by positivity) (by linarith)
    nlinarith
  calc (2 * ‖eP 4‖ ^ 2 / NP) ^ 2 * |Real.cos (θ * t)| ^ 2
      ≤ 1 * θ ^ 2 := mul_le_mul hr_sq hcos_sq (sq_nonneg _) zero_le_one
    _ ≤ 8 / ((M - 1 : ℕ) : ℝ) := by linarith

/-- **Section 3.2 Quadratic Speedup** (`main.tex:373-409`): for Case 2 on
`completeEquipartiteGraph M N` (`M ≥ 3`, `1 ≤ n < N`), choosing
`t = ⌊π / (2 θ₊)⌋` yields `t ≤ (π / 2) √(MN / (2n))` and success probability
`p_succ(t) ≥ 1 - 100 / (M - 1)` from the uniform superposition initial state. -/
theorem case2_nonrobust_quadratic_speedup {M N n : ℕ} (hM : 3 ≤ M) (hn : 1 ≤ n) (hnN : n < N) :
    let t : ℕ := Nat.floor (Real.pi / (2 * case2ThetaPlus M N n))
    (t : ℝ) ≤ (Real.pi / 2) * Real.sqrt ((M : ℝ) * (N : ℝ) / (2 * (n : ℝ))) ∧
    1 - 100 / ((M - 1 : ℕ) : ℝ) ≤
      successProb (completeEquipartiteGraph M N) (isMarkedCase2 M N n)
        (walkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) t
          (uniformInitialState (completeEquipartiteGraph M N))) := by
  dsimp only
  set θ : ℝ := case2ThetaPlus M N n
  set t : ℕ := Nat.floor (Real.pi / (2 * θ))
  have hθ := case2ThetaPlus_bounds hM hn hnN
  have hcos : Real.cos θ = case2CosPlus M N n := cos_case2ThetaPlus hM hn hnN
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hM1pos : (0 : ℝ) < (M - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hgap := case2_one_sub_cosPlus_bounds hM hn hnN
  have hsin_half_sq : Real.sin (θ / 2) ^ 2 = (1 - case2CosPlus M N n) / 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have hss := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring, hcos] at h2
    linarith
  have hθ_lower : Real.sqrt (2 * (n : ℝ) / ((M : ℝ) * (N : ℝ))) < θ := by
    have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le (by linarith [hθ.1])
    have hsin_pos : 0 < Real.sin (θ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have hsq : 2 * (n : ℝ) / ((M : ℝ) * (N : ℝ)) < θ ^ 2 := by
      have h1 : (n : ℝ) / (2 * (M : ℝ) * (N : ℝ)) < Real.sin (θ / 2) ^ 2 := by
        rw [hsin_half_sq]
        have : (n : ℝ) / (2 * (M : ℝ) * (N : ℝ)) = ((n : ℝ) / ((M : ℝ) * (N : ℝ))) / 2 := by ring
        rw [this]; linarith [hgap.1]
      have h2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by nlinarith
      have h4 : 2 * (n : ℝ) / ((M : ℝ) * (N : ℝ)) = 4 * ((n : ℝ) / (2 * (M : ℝ) * (N : ℝ))) := by
        ring
      nlinarith
    calc Real.sqrt (2 * (n : ℝ) / ((M : ℝ) * (N : ℝ)))
        < Real.sqrt (θ ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq
      _ = θ := Real.sqrt_sq hθ.1.le
  constructor
  · have hfl : (t : ℝ) ≤ Real.pi / (2 * θ) :=
      Nat.floor_le (div_nonneg Real.pi_pos.le (by linarith [hθ.1]))
    have hinv : Real.pi / (2 * θ) ≤
        (Real.pi / 2) * Real.sqrt ((M : ℝ) * (N : ℝ) / (2 * (n : ℝ))) := by
      have hrecip : (Real.sqrt (2 * (n : ℝ) / ((M : ℝ) * (N : ℝ))))⁻¹ =
          Real.sqrt ((M : ℝ) * (N : ℝ) / (2 * (n : ℝ))) := by
        rw [← Real.sqrt_inv, inv_div]
      rw [← hrecip, show Real.pi / (2 * θ) = (Real.pi / 2) * θ⁻¹ by ring]
      exact mul_le_mul_of_nonneg_left
        ((inv_lt_inv₀ hθ.1 (Real.sqrt_pos.mpr (by positivity))).mpr hθ_lower).le
        (by positivity)
    exact hfl.trans hinv
  · by_cases hM_small : M ≤ 100
    · have hle0 : 1 - 100 / ((M - 1 : ℕ) : ℝ) ≤ 0 := by
        have hM1le : ((M - 1 : ℕ) : ℝ) ≤ 100 := by exact_mod_cast (by omega : M - 1 ≤ 100)
        have h1 : (1 : ℝ) ≤ 100 / ((M - 1 : ℕ) : ℝ) := (one_le_div hM1pos).mpr hM1le
        linarith
      have hsp0 := successProb_nonneg (completeEquipartiteGraph M N) (isMarkedCase2 M N n)
        (walkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) t
          (uniformInitialState (completeEquipartiteGraph M N)))
      linarith
    · push Not at hM_small
      set U : Matrix (Fin 5) (Fin 5) ℂ := case2Search M N n Real.pi Real.pi
      set eP : Fin 5 → ℂ := case2EigenvectorTheta M N n θ
      set eM : Fin 5 → ℂ := case2EigenvectorTheta M N n (-θ)
      set NP : ℝ := ∑ k : Fin 5, ‖eP k‖ ^ 2
      set proj : Fin 5 → ℂ :=
        (Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ)) * (star (eP 4) / (NP : ℂ))) • eP +
        (Complex.exp (-Complex.I * ((θ * t : ℝ) : ℂ)) * (eP 4 / (NP : ℂ))) • eM
      set u : Fin 5 → ℂ := U ^ t *ᵥ case2UniformVec M N n
      have hstate : walkState (completeEquipartiteGraph M N) (isMarkedCase2 M N n) t
            (uniformInitialState (completeEquipartiteGraph M N)) = case2Embed M N n u := by
        rw [uniformInitialState_eq_case2Embed hM hn hnN, walkState_case2Embed hM hn hnN]
      have hD : Nonempty (completeEquipartiteGraph M N).Dart :=
        nonempty_dart_completeEquipartiteGraph (by omega) (by omega)
      have hunorm : ∑ k : Fin 5, ‖u k‖ ^ 2 = 1 := by
        rw [← norm_sq_case2Embed hM hn hnN, ← hstate, norm_walkState,
          norm_uniformInitialState _ hD, one_pow]
      rw [hstate, successProb_case2Embed hM hn hnN]
      have hsucc_eq : ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 = 1 - (‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 4‖ ^ 2) := by
        rw [Fin.sum_univ_five] at hunorm; linarith
      rw [hsucc_eq]
      have hdiff_cc : ∑ k : Fin 5, ‖u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2 ≤
          4 / ((M - 1 : ℕ) : ℝ) := by
        have hsub : ∀ k : Fin 5,
            u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k =
              (U ^ t *ᵥ (case2UniformVec M N n - (![0, 0, 0, 0, 1] : Fin 5 → ℂ))) k := fun k ↦ by
          rw [Matrix.mulVec_sub]; rfl
        simp_rw [hsub]
        rw [norm_sq_case2Search_pow_mulVec hM hn hnN]
        calc ∑ k : Fin 5, ‖(case2UniformVec M N n - (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2
            ≤ 4 / (M : ℝ) := norm_sq_case2UniformVec_sub_cc hM hnN
          _ ≤ 4 / ((M - 1 : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ hMpos hM1pos]
              have : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : M - 1 ≤ M)
              linarith
      have hdiff_proj : ∑ k : Fin 5,
          ‖(U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k‖ ^ 2 ≤
          6 / ((M - 1 : ℕ) : ℝ) := case2_pow_cc_proj_err hM hn hnN t
      have hdiff_u_proj : ∑ k : Fin 5, ‖u k - proj k‖ ^ 2 ≤ 20 / ((M - 1 : ℕ) : ℝ) := by
        have htri : ∀ k : Fin 5, ‖u k - proj k‖ ^ 2 ≤
            2 * ‖u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2 +
            2 * ‖(U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k‖ ^ 2 := fun k ↦ by
          have h1 : ‖u k - proj k‖ ≤
              ‖u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ +
              ‖(U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k‖ := by
            have := norm_add_le (u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k)
              ((U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k)
            simpa [sub_add_sub_cancel] using this
          nlinarith [norm_nonneg (u k - proj k),
            norm_nonneg (u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k),
            norm_nonneg ((U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k),
            sq_nonneg (‖u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ -
              ‖(U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k‖)]
        calc ∑ k : Fin 5, ‖u k - proj k‖ ^ 2
            ≤ ∑ k : Fin 5, (2 * ‖u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2 +
                2 * ‖(U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k‖ ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ htri k
          _ = 2 * (∑ k : Fin 5, ‖u k - (U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k‖ ^ 2) +
              2 * (∑ k : Fin 5, ‖(U ^ t *ᵥ (![0, 0, 0, 0, 1] : Fin 5 → ℂ)) k - proj k‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ 2 * (4 / ((M - 1 : ℕ) : ℝ)) + 2 * (6 / ((M - 1 : ℕ) : ℝ)) := by linarith
          _ = 20 / ((M - 1 : ℕ) : ℝ) := by ring
      obtain ⟨hp2_sq, hp3_sq⟩ := case2_proj23_bounds hM hn hnN
      have hp4_sq := case2_proj4_bound hM hn hnN
      have hunm_le : ‖u 2‖ ^ 2 + ‖u 3‖ ^ 2 + ‖u 4‖ ^ 2 ≤ 100 / ((M - 1 : ℕ) : ℝ) := by
        have htri : ∀ k : Fin 5, ‖u k‖ ^ 2 ≤ 2 * ‖proj k‖ ^ 2 + 2 * ‖u k - proj k‖ ^ 2 := fun k ↦ by
          have h1 : ‖u k‖ ≤ ‖proj k‖ + ‖u k - proj k‖ := by
            have := norm_add_le (proj k) (u k - proj k)
            simpa [add_sub_cancel] using this
          nlinarith [norm_nonneg (u k), norm_nonneg (proj k), norm_nonneg (u k - proj k),
            sq_nonneg (‖proj k‖ - ‖u k - proj k‖)]
        have hsub_err : ‖u 2 - proj 2‖ ^ 2 + ‖u 3 - proj 3‖ ^ 2 + ‖u 4 - proj 4‖ ^ 2 ≤
            20 / ((M - 1 : ℕ) : ℝ) := by
          rw [Fin.sum_univ_five] at hdiff_u_proj
          nlinarith [sq_nonneg ‖u 0 - proj 0‖, sq_nonneg ‖u 1 - proj 1‖]
        have hsum_frac : 2 * (8 / ((M - 1 : ℕ) : ℝ)) + 2 * (8 / ((M - 1 : ℕ) : ℝ)) +
            2 * (8 / ((M - 1 : ℕ) : ℝ)) + 2 * (20 / ((M - 1 : ℕ) : ℝ)) =
            88 / ((M - 1 : ℕ) : ℝ) := by ring
        have h88 : 88 / ((M - 1 : ℕ) : ℝ) ≤ 100 / ((M - 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff_of_pos_right hM1pos]; norm_num
        linarith [htri 2, htri 3, htri 4]
      linarith

end Case2Spectrum

end Papers.arxiv_2410_04924
