module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Zheng, Nicolas Loizou, Pengcheng
   You, Enrique Mallada, "Dissipative Gradient Descent Ascent Method: A Control Theory Inspired
   Algorithm for Min-max Optimization", arXiv:2403.09090, https://arxiv.org/abs/2403.09090.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09090.Defs

public import PaperLib.Optimization.GameTheory.VariationalInequality

import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Convex.Strong

/-!
# Linear Convergence of DGDA for Strongly Convex–Strongly Concave Min-Max Problems

Formalization of Section 4.2 (`subsec: Str Convergence Analysis`), Theorem 2
(`thm: Strongly monotone linear convergence`), and Corollary 1
(`cor:Str montonte comparison with known rates` and Appendix D) of Zheng, Loizou, You, and
Mallada (`arXiv:2403.09090`).

## Main declarations

- **Strong monotonicity of the saddle operator**: `saddleOp_stronglyMonotone`,
  `isStronglyMonotoneOperatorOn_saddleOperator`.
- **Theorem 2 (repaired)**: `dgdaScscRate`, `dgdaScscRate_mem_Ico`, `dgdaScscRate_asymptotic_le`,
  `dgdaIter_scsc_linear_rate` (on arbitrary real Hilbert spaces `X`, `Y`, with explicit prefactor
  `C = 30` and the paper's exact contraction factor `dgdaScscRate μ L`).
- **Rate comparison (Corollary 1)**: `dgdaScscRate_le_eg_rate`
  (`dgdaScscRate μ L ≤ 1 - 1 / (4 * κ)` for all `κ = L / μ ≥ 2`).

## Source correspondence

- Theorem 2:
  `saddleOp_stronglyMonotone`, `isStronglyMonotoneOperatorOn_saddleOperator`, `dgdaScscRate`,
  `dgdaScscRate_mem_Ico`, `dgdaIter_scsc_linear_rate`, `dgdaScscRate_asymptotic_le`.
- Corollary 1 (`\label{cor:Str montonte comparison with known rates}`, Appendix D):
  `dgdaScscRate_le_eg_rate`.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2403_09090

section RateAlgebra

/-- Exact contraction factor `α²` from Theorem 2:
`α² = (3 L² + 2 L μ + 3 μ² + √((L + μ)⁴ + 16 L² μ²)) / (4 (L + μ)²)`. -/
noncomputable def dgdaScscRate (μ L : ℝ) : ℝ :=
  (3 * L ^ 2 + 2 * L * μ + 3 * μ ^ 2 + Real.sqrt ((L + μ) ^ 4 + 16 * L ^ 2 * μ ^ 2)) /
    (4 * (L + μ) ^ 2)

/-- Definitional unfolding of `dgdaScscRate`. -/
theorem dgdaScscRate_def (μ L : ℝ) :
    dgdaScscRate μ L =
      (3 * L ^ 2 + 2 * L * μ + 3 * μ ^ 2 + Real.sqrt ((L + μ) ^ 4 + 16 * L ^ 2 * μ ^ 2)) /
        (4 * (L + μ) ^ 2) := by
  unfold dgdaScscRate; rfl

/-- Polynomial lower-bound surrogate `a₂(s) = 1 - s + s² + (3/2) s² (1 - s)²` for
`s = μ / (L + μ)`. -/
private noncomputable def popovRatePoly (s : ℝ) : ℝ :=
  1 - s + s ^ 2 + (3 / 2 : ℝ) * s ^ 2 * (1 - s) ^ 2

private lemma popovRatePoly_mem_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) :
    popovRatePoly s ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  dsimp only [popovRatePoly]
  have hx0 : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
  have hx1 : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (1 / 2 - s)]
  have hid : 1 - s + s ^ 2 + (3 / 2 : ℝ) * s ^ 2 * (1 - s) ^ 2 =
      1 - (s * (1 - s)) * (1 - (3 / 2 : ℝ) * (s * (1 - s))) := by ring
  rw [hid]
  have hfac_lo : 5 / 8 ≤ 1 - (3 / 2 : ℝ) * (s * (1 - s)) := by linarith
  have hfac_hi : 1 - (3 / 2 : ℝ) * (s * (1 - s)) < 1 := by linarith
  constructor
  · nlinarith [hx0, hx1]
  · nlinarith [hx0, hfac_lo]

private lemma popovRatePoly_le_dgdaScscRate {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    popovRatePoly (μ / (L + μ)) ≤ dgdaScscRate μ L := by
  have hLpμ : 0 < L + μ := by linarith
  set s : ℝ := μ / (L + μ)
  have hs0 : 0 < s := div_pos hμ hLpμ
  have hs1 : s ≤ 1 / 2 := by
    dsimp only [s]; rw [div_le_iff₀ hLpμ]; linarith
  set x : ℝ := s * (1 - s)
  have hx0 : 0 < x := mul_pos hs0 (by linarith)
  have hx1 : x ≤ 1 / 4 := by
    dsimp only [x]; nlinarith [sq_nonneg (1 / 2 - s)]
  have hsqrt : 1 + 6 * x ^ 2 ≤ Real.sqrt (1 + 16 * x ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h4 : 36 * x ^ 4 ≤ (36 / 16 : ℝ) * x ^ 2 := by
      have hsq : x ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg x]
    nlinarith [sq_nonneg x]
  have hs_id : 1 - s = L / (L + μ) := by
    dsimp only [s]; field_simp [hLpμ.ne']; ring
  have hrate_s : dgdaScscRate μ L = (3 - 4 * x + Real.sqrt (1 + 16 * x ^ 2)) / 4 := by
    dsimp only [dgdaScscRate]
    have hx_eq : x = (L * μ) / (L + μ) ^ 2 := by
      dsimp only [x]; rw [hs_id]; dsimp only [s]; field_simp [hLpμ.ne']
    have hsqrt_scale : Real.sqrt ((L + μ) ^ 4 + 16 * L ^ 2 * μ ^ 2) =
        (L + μ) ^ 2 * Real.sqrt (1 + 16 * x ^ 2) := by
      rw [← Real.sqrt_sq (sq_nonneg (L + μ)), ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [hx_eq]
      field_simp [hLpμ.ne']
    rw [hsqrt_scale, hx_eq]
    field_simp [hLpμ.ne']
    ring
  have hpoly_x : popovRatePoly s = (3 - 4 * x + (1 + 6 * x ^ 2)) / 4 := by
    dsimp only [popovRatePoly, x]; ring
  rw [hrate_s, hpoly_x]
  linarith

/-- Strict bound `dgdaScscRate μ L < 1` for `0 < μ ≤ L`. -/
theorem dgdaScscRate_mem_Ico {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    dgdaScscRate μ L ∈ Set.Ico (0 : ℝ) 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hLpμ : 0 < L + μ := by linarith
  have hpop := popovRatePoly_le_dgdaScscRate hμ hμL
  have hs0 : 0 < μ / (L + μ) := div_pos hμ hLpμ
  have hs1 : μ / (L + μ) ≤ 1 / 2 := by rw [div_le_iff₀ hLpμ]; linarith
  have hmem := popovRatePoly_mem_Ioo hs0 hs1
  refine ⟨by linarith [hmem.1, hpop], ?_⟩
  have hsqrt_lt : Real.sqrt ((L + μ) ^ 4 + 16 * L ^ 2 * μ ^ 2) <
      (L + μ) ^ 2 + 2 * L * μ := by
    rw [Real.sqrt_lt' (by positivity)]
    have h1 : 4 * L * μ * (L + μ) ^ 2 - 12 * L ^ 2 * μ ^ 2 =
        4 * L * μ * (L ^ 2 - L * μ + μ ^ 2) := by ring
    have h2 : 0 < L ^ 2 - L * μ + μ ^ 2 := by nlinarith [hμ, hμL]
    nlinarith [mul_pos (mul_pos hL hμ) h2]
  dsimp only [dgdaScscRate]
  rw [div_lt_one (by positivity)]
  nlinarith [hsqrt_lt]

/-- Asymptotic expansion `dgdaScscRate μ L = 1 - κ⁻¹ + O(κ⁻²)`: specifically, for all
`0 < μ ≤ L` (with `κ = L / μ`), `dgdaScscRate μ L ≤ 1 - 1 / κ + 4 / κ²`. -/
theorem dgdaScscRate_asymptotic_le {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) :
    let κ := scscCondNum μ L
    dgdaScscRate μ L ≤ 1 - κ⁻¹ + 4 * κ⁻¹ ^ 2 := by
  intro κ
  have hL : 0 < L := hμ.trans_le hμL
  have hκ_ge1 : 1 ≤ κ := by dsimp only [κ]; rw [scscCondNum_def]; exact (one_le_div hμ).2 hμL
  set t : ℝ := κ⁻¹
  have ht_eq : t = μ / L := by dsimp only [t, κ]; rw [scscCondNum_def, inv_div]
  have ht0 : 0 < t := by rw [ht_eq]; exact div_pos hμ hL
  have ht1 : t ≤ 1 := by rw [ht_eq]; exact (div_le_one hL).2 hμL
  have hsqrt : Real.sqrt ((L + μ) ^ 4 + 16 * L ^ 2 * μ ^ 2) ≤
      (L + μ) ^ 2 + 8 * L ^ 2 * μ ^ 2 / (L + μ) ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hnn : 0 ≤ (8 * L ^ 2 * μ ^ 2 / (L + μ) ^ 2) ^ 2 := sq_nonneg _
    have hdiv : 2 * (L + μ) ^ 2 * (8 * L ^ 2 * μ ^ 2 / (L + μ) ^ 2) = 16 * L ^ 2 * μ ^ 2 := by
      have : L + μ ≠ 0 := by linarith
      field_simp [this]; ring
    nlinarith [hnn, hdiv]
  have hrate1 : dgdaScscRate μ L ≤
      (3 * L ^ 2 + 2 * L * μ + 3 * μ ^ 2 + (L + μ) ^ 2 +
        8 * L ^ 2 * μ ^ 2 / (L + μ) ^ 2) / (4 * (L + μ) ^ 2) := by
    dsimp only [dgdaScscRate]
    exact div_le_div_of_nonneg_right (by linarith [hsqrt]) (by positivity)
  have hid1 : (3 * L ^ 2 + 2 * L * μ + 3 * μ ^ 2 + (L + μ) ^ 2 +
      8 * L ^ 2 * μ ^ 2 / (L + μ) ^ 2) / (4 * (L + μ) ^ 2) =
      1 - t / (1 + t) + t ^ 2 / (1 + t) ^ 2 + 2 * t ^ 2 / (1 + t) ^ 4 := by
    rw [ht_eq]
    have hLpμ : L + μ ≠ 0 := by linarith
    field_simp [hL.ne', hLpμ]
    ring
  rw [hid1] at hrate1
  have hcomb : 1 - t / (1 + t) + t ^ 2 / (1 + t) ^ 2 + 2 * t ^ 2 / (1 + t) ^ 4 ≤
      1 - t + 4 * t ^ 2 := by
    have h1 : 1 - t / (1 + t) = 1 - t + t ^ 2 / (1 + t) := by
      have : 1 + t ≠ 0 := by linarith
      field_simp [this]; ring
    rw [h1]
    have h2 : t ^ 2 / (1 + t) ≤ t ^ 2 := div_le_self (sq_nonneg t) (by linarith)
    have h2' : t ^ 2 / (1 + t) ^ 2 ≤ t ^ 2 := by
      refine div_le_self (sq_nonneg t) ?_
      have : (1 : ℝ) ≤ 1 + t := by linarith
      nlinarith
    have h3 : 2 * t ^ 2 / (1 + t) ^ 4 ≤ 2 * t ^ 2 := by
      refine div_le_self (by positivity) ?_
      have : (1 : ℝ) ≤ 1 + t := by linarith
      nlinarith
    linarith
  exact hrate1.trans hcomb

/-- **Corollary 1 (`cor:Str montonte comparison with known rates`)**:
for `L ≥ 2 * μ > 0` (i.e. `κ = L / μ ≥ 2`), `dgdaScscRate μ L ≤ 1 - 1 / (4 * κ)`. -/
theorem dgdaScscRate_le_eg_rate {μ L : ℝ} (hμ : 0 < μ) (h2μL : 2 * μ ≤ L) :
    dgdaScscRate μ L ≤ 1 - 1 / (4 * scscCondNum μ L) := by
  set κ := scscCondNum μ L
  have hκ : 2 ≤ κ := by
    dsimp only [κ]; rw [scscCondNum_def]; exact (le_div_iff₀ hμ).2 (by linarith)
  have hL : 0 < L := by linarith
  have hrate_κ : dgdaScscRate μ L =
      (3 * κ ^ 2 + 2 * κ + 3 + Real.sqrt ((κ + 1) ^ 4 + 16 * κ ^ 2)) / (4 * (κ + 1) ^ 2) := by
    dsimp only [dgdaScscRate, κ]
    rw [scscCondNum_def]
    have hsqrt : Real.sqrt ((L + μ) ^ 4 + 16 * L ^ 2 * μ ^ 2) =
        μ ^ 2 * Real.sqrt ((L / μ + 1) ^ 4 + 16 * (L / μ) ^ 2) := by
      have hμ2 : 0 ≤ μ ^ 2 := sq_nonneg μ
      conv_rhs => rw [← Real.sqrt_sq hμ2, ← Real.sqrt_mul (sq_nonneg (μ ^ 2))]
      congr 1; field_simp [hμ.ne']
    rw [hsqrt]
    field_simp [hμ.ne']
  rw [hrate_κ]
  have hrhs_nn : 0 ≤ κ ^ 3 + 5 * κ ^ 2 - κ - 1 := by nlinarith [hκ]
  have hsq_diff : (κ ^ 3 + 5 * κ ^ 2 - κ - 1) ^ 2 - κ ^ 2 * ((κ + 1) ^ 4 + 16 * κ ^ 2) =
      6 * κ ^ 5 + κ ^ 4 - 16 * κ ^ 3 - 10 * κ ^ 2 + 2 * κ + 1 := by ring
  have hpoly_pos : 0 ≤ 6 * κ ^ 5 + κ ^ 4 - 16 * κ ^ 3 - 10 * κ ^ 2 + 2 * κ + 1 := by
    have ht : 0 ≤ κ - 2 := by linarith
    have hid : 6 * κ ^ 5 + κ ^ 4 - 16 * κ ^ 3 - 10 * κ ^ 2 + 2 * κ + 1 =
        6 * (κ - 2) ^ 5 + 61 * (κ - 2) ^ 4 + 232 * (κ - 2) ^ 3 + 398 * (κ - 2) ^ 2 +
          282 * (κ - 2) + 45 := by ring
    rw [hid]; positivity
  have hsqrt_le : κ * Real.sqrt ((κ + 1) ^ 4 + 16 * κ ^ 2) ≤ κ ^ 3 + 5 * κ ^ 2 - κ - 1 := by
    have hsq : (κ * Real.sqrt ((κ + 1) ^ 4 + 16 * κ ^ 2)) ^ 2 ≤
        (κ ^ 3 + 5 * κ ^ 2 - κ - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith [hsq_diff, hpoly_pos]
    have hprod_nn : 0 ≤ κ * Real.sqrt ((κ + 1) ^ 4 + 16 * κ ^ 2) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    nlinarith
  have h1 : κ * (3 * κ ^ 2 + 2 * κ + 3 + Real.sqrt ((κ + 1) ^ 4 + 16 * κ ^ 2)) ≤
      (4 * κ - 1) * (κ + 1) ^ 2 := by nlinarith [hsqrt_le]
  have hden1 : 0 < 4 * (κ + 1) ^ 2 := by positivity
  have hden2 : 0 < 4 * κ := by positivity
  rw [show 1 - 1 / (4 * κ) = (4 * κ - 1) / (4 * κ) by field_simp [hden2.ne']]
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith [h1]

end RateAlgebra

section H3BernsteinPositivity

/-- Degree-5 Bernstein representation of `det₂(H₃) / s` showing strict positivity on `(0, 1/2]`. -/
private noncomputable def det2DivS (s : ℝ) : ℝ :=
  (96 * (1 - 2 * s) ^ 5 + 448 * (1 - 2 * s) ^ 4 * (2 * s) +
   856 * (1 - 2 * s) ^ 3 * (2 * s) ^ 2 + 804 * (1 - 2 * s) ^ 2 * (2 * s) ^ 3 +
   370 * (1 - 2 * s) * (2 * s) ^ 4 + 67 * (2 * s) ^ 5) / 64

/-- Degree-9 Bernstein representation of `det₃(H₃) / s³` showing strict positivity on `(0, 1/2]`. -/
private noncomputable def det3DivS3 (s : ℝ) : ℝ :=
  (18432 * (1 - 2 * s) ^ 9 + 145408 * (1 - 2 * s) ^ 8 * (2 * s) +
   511488 * (1 - 2 * s) ^ 7 * (2 * s) ^ 2 + 1046752 * (1 - 2 * s) ^ 6 * (2 * s) ^ 3 +
   1368864 * (1 - 2 * s) ^ 5 * (2 * s) ^ 4 + 1185024 * (1 - 2 * s) ^ 4 * (2 * s) ^ 5 +
   679408 * (1 - 2 * s) ^ 3 * (2 * s) ^ 6 + 249062 * (1 - 2 * s) ^ 2 * (2 * s) ^ 7 +
   53058 * (1 - 2 * s) * (2 * s) ^ 8 + 5013 * (2 * s) ^ 9) / 8192

private lemma det2DivS_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) : 0 < det2DivS s := by
  have ht : 0 < 2 * s := by linarith
  have hv : 0 ≤ 1 - 2 * s := by linarith
  dsimp only [det2DivS]
  have hterm : 0 < 67 * (2 * s) ^ 5 := by positivity
  have hrest : 0 ≤ 96 * (1 - 2 * s) ^ 5 + 448 * (1 - 2 * s) ^ 4 * (2 * s) +
      856 * (1 - 2 * s) ^ 3 * (2 * s) ^ 2 + 804 * (1 - 2 * s) ^ 2 * (2 * s) ^ 3 +
      370 * (1 - 2 * s) * (2 * s) ^ 4 := by positivity
  linarith

private lemma det3DivS3_nonneg {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) : 0 ≤ det3DivS3 s := by
  have ht : 0 ≤ 2 * s := by linarith
  have hv : 0 ≤ 1 - 2 * s := by linarith
  dsimp only [det3DivS3]
  positivity

/-- Core 3-vector quadratic form inequality in any real inner product space: for `s ∈ (0, 1/2]`
and `a = popovRatePoly s`, `H₃(u, d, p) ≥ 0` identically for all `u, d, p : E`. -/
private lemma popov_H3_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (u d p : E) :
    let a := popovRatePoly s
    let h00 := a - 1 + s - s ^ 2 / 2
    let h11 := a - (1 - s) ^ 2 / 2
    let h22 := (1 / 2 : ℝ) + s - s ^ 2
    let h01 := -a * s / 2
    let h02 := -s * (1 - s) / 2
    let h12 := (1 - s) ^ 2 / 2
    0 ≤ h00 * ‖u‖ ^ 2 + h11 * ‖d‖ ^ 2 + h22 * ‖p‖ ^ 2 +
      2 * h01 * ⟪u, d⟫_ℝ + 2 * h02 * ⟪u, p⟫_ℝ + 2 * h12 * ⟪d, p⟫_ℝ := by
  intro a h00 h11 h22 h01 h02 h12
  let det2 := s * det2DivS s
  let det3 := s ^ 3 * det3DivS3 s
  have hh22_pos : 0 < h22 := by dsimp only [h22]; nlinarith
  have hdet2_pos : 0 < det2 := mul_pos hs0 (det2DivS_pos hs0 hs1)
  have hdet3_nn : 0 ≤ det3 := mul_nonneg (pow_nonneg hs0.le 3) (det3DivS3_nonneg hs0 hs1)
  have hdet2_id : det2 = h11 * h22 - h12 ^ 2 := by
    dsimp only [det2, det2DivS, h11, h22, h12, a, popovRatePoly]
    ring
  have hdet3_id : det3 = h00 * (h11 * h22 - h12 ^ 2) -
      h01 * (h01 * h22 - h02 * h12) + h02 * (h01 * h12 - h02 * h11) := by
    dsimp only [det3, det3DivS3, h00, h11, h22, h01, h02, h12, a, popovRatePoly]
    ring
  let g01 := h01 * h22 - h02 * h12
  set Q : ℝ := h00 * ‖u‖ ^ 2 + h11 * ‖d‖ ^ 2 + h22 * ‖p‖ ^ 2 +
    2 * h01 * ⟪u, d⟫_ℝ + 2 * h02 * ⟪u, p⟫_ℝ + 2 * h12 * ⟪d, p⟫_ℝ
  set v1 : E := h22 • p + h12 • d + h02 • u
  set v2 : E := det2 • d + g01 • u
  have hv1 : ‖v1‖ ^ 2 = h22 ^ 2 * ‖p‖ ^ 2 + h12 ^ 2 * ‖d‖ ^ 2 + h02 ^ 2 * ‖u‖ ^ 2 +
      2 * h22 * h12 * ⟪d, p⟫_ℝ + 2 * h22 * h02 * ⟪u, p⟫_ℝ + 2 * h12 * h02 * ⟪u, d⟫_ℝ := by
    simp only [v1, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm p d, real_inner_comm p u,
      real_inner_comm d u]
    ring
  have hv2 : ‖v2‖ ^ 2 = det2 ^ 2 * ‖d‖ ^ 2 + 2 * det2 * g01 * ⟪u, d⟫_ℝ + g01 ^ 2 * ‖u‖ ^ 2 := by
    simp only [v2, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm d u]
    ring
  have hjacobi : h22 * det2 * Q = det2 * ‖v1‖ ^ 2 + ‖v2‖ ^ 2 + h22 * det3 * ‖u‖ ^ 2 := by
    rw [hv1, hv2, hdet2_id, hdet3_id]
    dsimp only [Q, g01]
    ring
  have hrhs_nn : 0 ≤ det2 * ‖v1‖ ^ 2 + ‖v2‖ ^ 2 + h22 * det3 * ‖u‖ ^ 2 := by
    have h1 : 0 ≤ det2 * ‖v1‖ ^ 2 := mul_nonneg hdet2_pos.le (sq_nonneg _)
    have h2 : 0 ≤ ‖v2‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ h22 * det3 * ‖u‖ ^ 2 :=
      mul_nonneg (mul_nonneg hh22_pos.le hdet3_nn) (sq_nonneg _)
    linarith
  have hmul_nn : 0 ≤ (h22 * det2) * Q := by rw [hjacobi]; exact hrhs_nn
  exact nonneg_of_mul_nonneg_right hmul_nn (mul_pos hh22_pos hdet2_pos)

end H3BernsteinPositivity

section StronglyMonotoneTheorem2

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Strong monotonicity of the saddle operator**: under `IsStronglyConvexConcaveSmooth f
gradX gradY μ L`, the operator `F = MonotoneEquation.saddleOperator gradX gradY` on
`WithLp 2 (X × Y)` is `μ`-strongly monotone:
`μ * ‖z - z'‖² ≤ ⟪F z - F z', z - z'⟫_ℝ` for all `z, z'`. -/
theorem saddleOp_stronglyMonotone {f : X → Y → ℝ} {gradX : X → Y → X} {gradY : X → Y → Y}
    {μ L : ℝ} (hf : IsStronglyConvexConcaveSmooth f gradX gradY μ L)
    (z z' : WithLp 2 (X × Y)) :
    μ * ‖z - z'‖ ^ 2 ≤
      ⟪MonotoneEquation.saddleOperator gradX gradY z -
          MonotoneEquation.saddleOperator gradX gradY z', z - z'⟫_ℝ := by
  set x := z.fst; set y := z.snd; set x' := z'.fst; set y' := z'.snd
  have hx_y := (hf.strongConvex_left y).add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ x) (Set.mem_univ x') (hf.hasFDeriv_left x y).hasFDerivWithinAt
  have hx'_y' := (hf.strongConvex_left y').add_add_le_of_hasFDerivWithinAt
    (Set.mem_univ x') (Set.mem_univ x) (hf.hasFDeriv_left x' y').hasFDerivWithinAt
  have hy_x := Optimization.le_add_inner_sub_half_of_strongConcaveOn (hf.strongConcave_right x)
    (Set.mem_univ y) (Set.mem_univ y') (hf.hasFDeriv_right x y)
  have hy'_x' := Optimization.le_add_inner_sub_half_of_strongConcaveOn (hf.strongConcave_right x')
    (Set.mem_univ y') (Set.mem_univ y) (hf.hasFDeriv_right x' y')
  simp only [innerSL_apply_apply] at hx_y hx'_y'
  have hrevx : x' - x = -(x - x') := by abel
  have hrevy : y' - y = -(y - y') := by abel
  rw [hrevx, inner_neg_right, norm_neg] at hx_y
  rw [hrevy, inner_neg_right, norm_neg] at hy_x
  have hsum : μ * (‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2) ≤
      ⟪gradX x y - gradX x' y', x - x'⟫_ℝ + ⟪(-gradY x y) - (-gradY x' y'), y - y'⟫_ℝ := by
    rw [inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left]
    linarith [hx_y, hx'_y', hy_x, hy'_x']
  have hnorm : ‖z - z'‖ ^ 2 = ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hinn : ⟪MonotoneEquation.saddleOperator gradX gradY z -
      MonotoneEquation.saddleOperator gradX gradY z', z - z'⟫_ℝ =
      ⟪gradX x y - gradX x' y', x - x'⟫_ℝ + ⟪(-gradY x y) - (-gradY x' y'), y - y'⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    rfl
  rw [hnorm, hinn]
  exact hsum

/-- Bridge to `PaperLib.Optimization.GameTheory.VariationalInequality`: under
`IsStronglyConvexConcaveSmooth f gradX gradY μ L`, `MonotoneEquation.saddleOperator gradX gradY`
satisfies `GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ`. -/
theorem isStronglyMonotoneOperatorOn_saddleOperator {f : X → Y → ℝ}
    {gradX : X → Y → X} {gradY : X → Y → Y} {μ L : ℝ}
    (hf : IsStronglyConvexConcaveSmooth f gradX gradY μ L) :
    GameTheory.IsStronglyMonotoneOperatorOn Set.univ μ
      (MonotoneEquation.saddleOperator gradX gradY) :=
  fun z _ z' _ ↦ saddleOp_stronglyMonotone hf z z'

/-- Popov Lyapunov functional `E_k = ‖u‖² - s ⟪u, d⟫ + ‖d‖²`. -/
private def popovEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (u d : E) : ℝ :=
  ‖u‖ ^ 2 - s * ⟪u, d⟫_ℝ + ‖d‖ ^ 2

private lemma popovEnergy_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (u d : E) :
    (3 / 4 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) ≤ popovEnergy s u d ∧
      popovEnergy s u d ≤ (5 / 4 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := by
  dsimp only [popovEnergy]
  have hcs : |⟪u, d⟫_ℝ| ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := by
    have h1 := abs_real_inner_le_norm u d
    have hsq : ‖u‖ * ‖d‖ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u‖ - ‖d‖)]
    exact h1.trans hsq
  have hlo : s * ⟪u, d⟫_ℝ ≤ (1 / 4 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := by
    have hle : ⟪u, d⟫_ℝ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := (abs_le.mp hcs).2
    nlinarith [mul_le_mul_of_nonneg_left hle hs0, hs1, sq_nonneg ‖u‖, sq_nonneg ‖d‖]
  have hhi : -(s * ⟪u, d⟫_ℝ) ≤ (1 / 4 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := by
    have hle : -⟪u, d⟫_ℝ ≤ (1 / 2 : ℝ) * (‖u‖ ^ 2 + ‖d‖ ^ 2) := by linarith [(abs_le.mp hcs).1]
    nlinarith [mul_le_mul_of_nonneg_left hle hs0, hs1, sq_nonneg ‖u‖, sq_nonneg ‖d‖]
  exact ⟨by linarith, by linarith⟩

/-- One-step Popov Lyapunov contraction lemma for any real inner product space `E`, operator
`F : E → E` with `F zStar = 0`, `μ`-strong monotonicity, and `L`-Lipschitzness. -/
private lemma popov_one_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (u d p W : E)
    (hc1 : (μ / (L + μ)) * ‖u - p‖ ^ 2 ≤ 2 * ⟪u - p, W⟫_ℝ)
    (hc6 : ‖W - p‖ ^ 2 ≤ ((1 - μ / (L + μ)) / 2) ^ 2 * ‖d - p‖ ^ 2) :
    popovEnergy (μ / (L + μ)) (u - W) (p - W) ≤
      popovRatePoly (μ / (L + μ)) * popovEnergy (μ / (L + μ)) u d := by
  have hLpμ : 0 < L + μ := by linarith
  set s : ℝ := μ / (L + μ)
  have hs0 : 0 < s := div_pos hμ hLpμ
  have hs1 : s ≤ 1 / 2 := by dsimp only [s]; rw [div_le_iff₀ hLpμ]; linarith
  set a : ℝ := popovRatePoly s
  set lam1 : ℝ := 1 - s / 2
  set lam6 : ℝ := 2
  have hlam1_nn : 0 ≤ lam1 := by dsimp only [lam1]; linarith
  set C1 : ℝ := 2 * ⟪u - p, W⟫_ℝ - s * ‖u - p‖ ^ 2
  set C6 : ℝ := ((1 - s) / 2) ^ 2 * ‖d - p‖ ^ 2 - ‖W - p‖ ^ 2
  have hC1_nn : 0 ≤ C1 := sub_nonneg.2 hc1
  have hC6_nn : 0 ≤ C6 := sub_nonneg.2 hc6
  let h00 := a - 1 + s - s ^ 2 / 2
  let h11 := a - (1 - s) ^ 2 / 2
  let h22 := (1 / 2 : ℝ) + s - s ^ 2
  let h01 := -a * s / 2
  let h02 := -s * (1 - s) / 2
  let h12 := (1 - s) ^ 2 / 2
  have hid : a * popovEnergy s u d - popovEnergy s (u - W) (p - W) - lam1 * C1 - lam6 * C6 =
      s * ‖W - p‖ ^ 2 + (h00 * ‖u‖ ^ 2 + h11 * ‖d‖ ^ 2 + h22 * ‖p‖ ^ 2 +
        2 * h01 * ⟪u, d⟫_ℝ + 2 * h02 * ⟪u, p⟫_ℝ + 2 * h12 * ⟪d, p⟫_ℝ) := by
    simp only [popovEnergy, C1, C6, lam1, lam6, h00, h11, h22, h01, h02, h12,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      real_inner_comm W u, real_inner_comm W p, real_inner_comm p d,
      real_inner_comm p u, real_inner_comm d u]
    ring
  have hH3_nn : 0 ≤ h00 * ‖u‖ ^ 2 + h11 * ‖d‖ ^ 2 + h22 * ‖p‖ ^ 2 +
      2 * h01 * ⟪u, d⟫_ℝ + 2 * h02 * ⟪u, p⟫_ℝ + 2 * h12 * ⟪d, p⟫_ℝ :=
    popov_H3_nonneg hs0 hs1 u d p
  have hrhs_nn : 0 ≤ s * ‖W - p‖ ^ 2 + (h00 * ‖u‖ ^ 2 + h11 * ‖d‖ ^ 2 + h22 * ‖p‖ ^ 2 +
      2 * h01 * ⟪u, d⟫_ℝ + 2 * h02 * ⟪u, p⟫_ℝ + 2 * h12 * ⟪d, p⟫_ℝ) := by
    linarith [mul_nonneg hs0.le (sq_nonneg ‖W - p‖), hH3_nn]
  linarith [hid, mul_nonneg hlam1_nn hC1_nn, mul_nonneg (by positivity : (0 : ℝ) ≤ lam6) hC6_nn]

/-- **Theorem 2 (`thm: Strongly monotone linear convergence`, repaired with explicit prefactor)**:
Let Assumption 1 (`IsStronglyConvexConcaveSmooth f gradX gradY μ L`) hold with `0 < μ ≤ L`,
and let `(xStar, yStar)` be a saddle point of `f`. Running `dgdaIter gradX gradY η ρ` with
`ρ = 1 / 2` and `η = 1 / (L + μ)` yields for every `k : ℕ`:
`V_k ≤ 30 * (dgdaScscRate μ L) ^ k * V_0`,
where `dgdaScscRate μ L = (3L² + 2Lμ + 3μ² + √((L + μ)⁴ + 16L²μ²)) / (4(L + μ)²) < 1`.
(Note: the prefactor `30` repairs equation (12), which omits the leading constant and fails at
`k = 1` for `κ ≥ 2`.) -/
theorem dgdaIter_scsc_linear_rate {f : X → Y → ℝ} {gradX : X → Y → X} {gradY : X → Y → Y}
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : IsStronglyConvexConcaveSmooth f gradX gradY μ L)
    (x₀ xhat₀ xStar : X) (y₀ yhat₀ yStar : Y)
    (hsp : IsSaddlePoint f xStar yStar) (k : ℕ) :
    dgdaLyapunov
        (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ k) xStar yStar ≤
      30 * (dgdaScscRate μ L) ^ k * dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar yStar := by
  let E := WithLp 2 (X × Y)
  let F : E → E := MonotoneEquation.saddleOperator gradX gradY
  let zStar : E := WithLp.toLp 2 (xStar, yStar)
  have hzStar : F zStar = 0 := by
    have hsp0 : gradX xStar yStar = 0 ∧ gradY xStar yStar = 0 :=
      (isSaddlePoint_iff_grad_eq_zero hf.hasFDeriv_left hf.hasFDeriv_right
        (fun y ↦ (hf.strongConvex_left y).convexOn (fun _ ↦ by positivity))
        (fun x ↦ ⟨(hf.strongConcave_right x).1, fun y₁ _ y₂ _ a b ha hb hab ↦ by
          have h := (hf.strongConcave_right x).2 (Set.mem_univ y₁) (Set.mem_univ y₂) ha hb hab
          dsimp only at h ⊢
          have hnn : 0 ≤ a * b * (μ / 2 * ‖y₁ - y₂‖ ^ 2) := by positivity
          linarith⟩)
        xStar yStar).1 hsp
    exact MonotoneEquation.saddleOperator_eq_zero_iff.2 hsp0
  have hLpμ : 0 < L + μ := by linarith
  set γ : ℝ := 1 / (2 * (L + μ))
  set s : ℝ := μ / (L + μ)
  have hγ_pos : 0 < γ := div_pos one_pos (by linarith)
  have hs0 : 0 < s := div_pos hμ hLpμ
  have hs1 : s ≤ 1 / 2 := by dsimp only [s]; rw [div_le_iff₀ hLpμ]; linarith
  have hrate_bounds := dgdaScscRate_mem_Ico hμ hμL
  have hpop_le_rate := popovRatePoly_le_dgdaScscRate hμ hμL
  have hpop_mem := popovRatePoly_mem_Ioo hs0 hs1
  -- Embed DGDA iterates in `E`: `z t`, `zhat t`, `u t := (1/2) • (z t + zhat t)`
  let z : ℕ → E := fun t ↦
    let st := dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t
    WithLp.toLp 2 (st.1, st.2.2.1)
  let zhat : ℕ → E := fun t ↦
    let st := dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t
    WithLp.toLp 2 (st.2.1, st.2.2.2)
  let u : ℕ → E := fun t ↦ (1 / 2 : ℝ) • (z t + zhat t)
  have hstep_rel : ∀ t : ℕ,
      z (t + 1) = u t - (2 * γ) • F (z t) ∧
      zhat (t + 1) = u t ∧
      u (t + 1) = u t - γ • F (z t) := fun t ↦ by
    have h2γ : 2 * γ = 1 / (L + μ) := by dsimp only [γ]; field_simp [hLpμ.ne']
    have hrec_x : (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ (t + 1)).1 =
        (1 / 2 : ℝ) • ((dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).1 +
          (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.1) -
          (1 / (L + μ)) • gradX
            (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).1
            (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.1 := by
      rw [dgdaIter_succ, dgdaStep_apply]
      module
    have hrec_xhat : (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ (t + 1)).2.1 =
        (1 / 2 : ℝ) • ((dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).1 +
          (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.1) := by
      rw [dgdaIter_succ, dgdaStep_apply]
      module
    have hrec_y : (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ (t + 1)).2.2.1 =
        (1 / 2 : ℝ) • ((dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.1 +
          (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.2) -
          (1 / (L + μ)) • (-gradY
            (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).1
            (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.1) := by
      rw [dgdaIter_succ, dgdaStep_apply]
      module
    have hrec_yhat : (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ (t + 1)).2.2.2 =
        (1 / 2 : ℝ) • ((dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.1 +
          (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.2) := by
      rw [dgdaIter_succ, dgdaStep_apply]
      module
    have hz1 : z (t + 1) = u t - (2 * γ) • F (z t) := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ ?_
      · dsimp only [z, zhat, u, F]
        rw [h2γ]
        exact hrec_x
      · dsimp only [z, zhat, u, F]
        rw [h2γ]
        exact hrec_y
    have hzhat1 : zhat (t + 1) = u t := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext hrec_xhat hrec_yhat
    refine ⟨hz1, hzhat1, ?_⟩
    dsimp only [u]
    rw [hz1, hzhat1]
    module
  have hEk_step : ∀ m : ℕ,
      popovEnergy s (u (m + 2) - zStar) (u (m + 2) - z (m + 1)) ≤
        popovRatePoly s * popovEnergy s (u (m + 1) - zStar) (u (m + 1) - z m) := fun m ↦ by
    rcases hstep_rel (m + 1) with ⟨hz_m2, _, hu_m2⟩
    rcases hstep_rel m with ⟨_, _, hu_m1⟩
    set uu : E := u (m + 1) - zStar
    set dd : E := u (m + 1) - z m
    set pp : E := u (m + 1) - z (m + 1)
    set WW : E := γ • F (z (m + 1))
    have h_u_next : u (m + 2) - zStar = uu - WW := by
      rw [hu_m2]; dsimp only [uu, WW]; abel
    have h_d_next : u (m + 2) - z (m + 1) = pp - WW := by
      rw [hu_m2]; dsimp only [pp, WW]; abel
    have h_p_eq : pp = γ • F (z m) := by
      rcases hstep_rel m with ⟨hz_m1, _, hu_m1'⟩
      dsimp only [pp]
      rw [hu_m1', hz_m1]
      module
    have h_u_m_p : uu - pp = z (m + 1) - zStar := by
      dsimp only [uu, pp]; abel
    have h_d_m_p : dd - pp = z (m + 1) - z m := by
      dsimp only [dd, pp]; abel
    have hc1 : s * ‖uu - pp‖ ^ 2 ≤ 2 * ⟪uu - pp, WW⟫_ℝ := by
      rw [h_u_m_p]
      have hsm : μ * ‖z (m + 1) - zStar‖ ^ 2 ≤ ⟪F (z (m + 1)) - F zStar, z (m + 1) - zStar⟫_ℝ :=
        saddleOp_stronglyMonotone hf (z (m + 1)) zStar
      rw [hzStar, sub_zero] at hsm
      have hs_eq : s = 2 * γ * μ := by dsimp only [s, γ]; field_simp [hLpμ.ne']
      rw [hs_eq]
      have hinn : ⟪z (m + 1) - zStar, WW⟫_ℝ = γ * ⟪F (z (m + 1)), z (m + 1) - zStar⟫_ℝ := by
        dsimp only [WW]; rw [real_inner_smul_right, real_inner_comm]
      rw [hinn]
      nlinarith [mul_le_mul_of_nonneg_left hsm hγ_pos.le]
    have hc6 : ‖WW - pp‖ ^ 2 ≤ ((1 - s) / 2) ^ 2 * ‖dd - pp‖ ^ 2 := by
      rw [h_d_m_p, h_p_eq]
      dsimp only [WW]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
      have hlip := (isLipschitzOp_def L F).mp hf.lipschitz_saddleOp (z (m + 1)) (z m)
      have hLnn : 0 ≤ L := by linarith
      have hsq : ‖F (z (m + 1)) - F (z m)‖ ^ 2 ≤ L ^ 2 * ‖z (m + 1) - z m‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        simpa only [mul_pow] using this
      have hγL : γ * L = (1 - s) / 2 := by
        dsimp only [γ, s]; field_simp [hLpμ.ne']; ring
      calc
        γ ^ 2 * ‖F (z (m + 1)) - F (z m)‖ ^ 2
            ≤ γ ^ 2 * (L ^ 2 * ‖z (m + 1) - z m‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
        _ = (γ * L) ^ 2 * ‖z (m + 1) - z m‖ ^ 2 := by ring
        _ = ((1 - s) / 2) ^ 2 * ‖z (m + 1) - z m‖ ^ 2 := by rw [hγL]
    rw [h_u_next, h_d_next]
    exact popov_one_step hμ hμL uu dd pp WW hc1 hc6
  -- Induction to get `E_{k} ≤ (popovRatePoly s)^{k - 1} E_1` for `k ≥ 1`.
  have hEk_pow : ∀ m : ℕ,
      popovEnergy s (u (m + 1) - zStar) (u (m + 1) - z m) ≤
        (popovRatePoly s) ^ m * popovEnergy s (u 1 - zStar) (u 1 - z 0) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      have h1 := hEk_step m
      have h2 : popovRatePoly s * popovEnergy s (u (m + 1) - zStar) (u (m + 1) - z m) ≤
          popovRatePoly s * ((popovRatePoly s) ^ m * popovEnergy s (u 1 - zStar) (u 1 - z 0)) :=
        mul_le_mul_of_nonneg_left ih (by linarith [hpop_mem.1])
      linarith
  have hV_eq : ∀ t : ℕ, dgdaLyapunov
      (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t) xStar yStar =
      ‖z t - zStar‖ ^ 2 + ‖zhat t - zStar‖ ^ 2 := fun t ↦ by
    simpa [z, zhat, zStar] using dgdaLyapunov_eq_withLp
      (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).1
      (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.1
      xStar
      (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.1
      (dgdaIter gradX gradY (1 / (L + μ)) (1 / 2) x₀ xhat₀ y₀ yhat₀ t).2.2.2
      yStar
  have hFz_bound : ∀ w : E, ‖γ • F w‖ ≤ (1 / 2 : ℝ) * ‖w - zStar‖ := fun w ↦ by
    have h1 := (isLipschitzOp_def L F).mp hf.lipschitz_saddleOp w zStar
    rw [hzStar, sub_zero] at h1
    rw [norm_smul, Real.norm_of_nonneg hγ_pos.le]
    have hγL : γ * L ≤ 1 / 2 := by
      dsimp only [γ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc
      γ * ‖F w‖ ≤ γ * (L * ‖w - zStar‖) := mul_le_mul_of_nonneg_left h1 hγ_pos.le
      _ = (γ * L) * ‖w - zStar‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖w - zStar‖ := mul_le_mul_of_nonneg_right hγL (norm_nonneg _)
  have hE1_le_V0 : popovEnergy s (u 1 - zStar) (u 1 - z 0) ≤
      (15 / 4 : ℝ) * (‖z 0 - zStar‖ ^ 2 + ‖zhat 0 - zStar‖ ^ 2) := by
    rcases hstep_rel 0 with ⟨_, _, hu1⟩
    set a := z 0 - zStar
    set b := zhat 0 - zStar
    set w := γ • F (z 0)
    have hu1_eq : u 1 - zStar = (1 / 2 : ℝ) • (a + b) - w := by
      rw [hu1]; dsimp only [u, a, b, w]; module
    have hd0_eq : u 1 - z 0 = (1 / 2 : ℝ) • (b - a) - w := by
      rw [hu1]; dsimp only [u, a, b, w]; module
    have hw : ‖w‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖a‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hFz_bound (z 0)) 2
      simpa only [mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using h
    have hpar_add : ‖(1 / 2 : ℝ) • (a + b)‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      have hp : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        have h := parallelogram_law_with_norm ℝ a b
        linarith [sq_nonneg ‖a - b‖]
      linarith
    have hpar_sub : ‖(1 / 2 : ℝ) • (b - a)‖ ^ 2 ≤ (1 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
      have hp : ‖b - a‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        have h := parallelogram_law_with_norm ℝ a b
        rw [norm_sub_rev b a]
        linarith [sq_nonneg ‖a + b‖]
      linarith
    have hcs2 : ∀ x y : E, ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
      have h := parallelogram_law_with_norm ℝ x y
      linarith [sq_nonneg ‖x + y‖]
    have hnu : ‖u 1 - zStar‖ ^ 2 ≤ (3 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [hu1_eq]
      have h := hcs2 ((1 / 2 : ℝ) • (a + b)) w
      linarith [hpar_add, hw, sq_nonneg ‖b‖]
    have hnd : ‖u 1 - z 0‖ ^ 2 ≤ (3 / 2 : ℝ) * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      rw [hd0_eq]
      have h := hcs2 ((1 / 2 : ℝ) • (b - a)) w
      linarith [hpar_sub, hw, sq_nonneg ‖b‖]
    have hup := (popovEnergy_bounds hs0.le hs1 (u 1 - zStar) (u 1 - z 0)).2
    linarith [hup, hnu, hnd]
  cases k with
  | zero =>
    rw [pow_zero, mul_one]
    simp only [dgdaIter_zero]
    have hnn := dgdaLyapunov_nonneg (x₀, xhat₀, y₀, yhat₀) xStar yStar
    linarith
  | succ k' =>
    have hVk : ‖z (k' + 1) - zStar‖ ^ 2 + ‖zhat (k' + 1) - zStar‖ ^ 2 ≤
        4 * popovEnergy s (u (k' + 1) - zStar) (u (k' + 1) - z k') := by
      rcases hstep_rel k' with ⟨hzk1, hzhatk1, huk1⟩
      have hz_eq : z (k' + 1) - zStar = (u (k' + 1) - zStar) - γ • F (z k') := by
        rw [hzk1, huk1]; module
      have hzhat_eq : zhat (k' + 1) - zStar = (u (k' + 1) - zStar) + γ • F (z k') := by
        rw [hzhatk1, huk1]; module
      have hpar : ‖z (k' + 1) - zStar‖ ^ 2 + ‖zhat (k' + 1) - zStar‖ ^ 2 =
          2 * ‖u (k' + 1) - zStar‖ ^ 2 + 2 * ‖γ • F (z k')‖ ^ 2 := by
        rw [hz_eq, hzhat_eq]
        have hp := parallelogram_law_with_norm ℝ (u (k' + 1) - zStar) (γ • F (z k'))
        linarith
      have hzk_eq : z k' - zStar = (u (k' + 1) - zStar) - (u (k' + 1) - z k') := by abel
      have hcs2 : ‖z k' - zStar‖ ^ 2 ≤
          2 * ‖u (k' + 1) - zStar‖ ^ 2 + 2 * ‖u (k' + 1) - z k'‖ ^ 2 := by
        rw [hzk_eq]
        have h := parallelogram_law_with_norm ℝ (u (k' + 1) - zStar) (u (k' + 1) - z k')
        linarith [sq_nonneg ‖(u (k' + 1) - zStar) + (u (k' + 1) - z k')‖]
      have hF_bd : 2 * ‖γ • F (z k')‖ ^ 2 ≤
          ‖u (k' + 1) - zStar‖ ^ 2 + ‖u (k' + 1) - z k'‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hFz_bound (z k')) 2
        rw [mul_pow, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at h1
        linarith [hcs2]
      have hE_lo := (popovEnergy_bounds hs0.le hs1 (u (k' + 1) - zStar) (u (k' + 1) - z k')).1
      linarith [hpar, hF_bd, hE_lo, sq_nonneg ‖u (k' + 1) - z k'‖]
    have hpow_pop : (popovRatePoly s) ^ k' ≤ 2 * (dgdaScscRate μ L) ^ (k' + 1) := by
      have h1 : (popovRatePoly s) ^ k' ≤ (dgdaScscRate μ L) ^ k' :=
        pow_le_pow_left₀ (by linarith [hpop_mem.1]) hpop_le_rate k'
      have h2 : (1 / 2 : ℝ) ≤ dgdaScscRate μ L := by linarith [hpop_mem.1, hpop_le_rate]
      have h3 : (dgdaScscRate μ L) ^ k' ≤ 2 * (dgdaScscRate μ L) ^ (k' + 1) := by
        rw [pow_succ']
        nlinarith [pow_nonneg hrate_bounds.1 k', h2]
      exact h1.trans h3
    have hV0_eq : dgdaLyapunov (x₀, xhat₀, y₀, yhat₀) xStar yStar =
        ‖z 0 - zStar‖ ^ 2 + ‖zhat 0 - zStar‖ ^ 2 := by
      simpa [dgdaIter_zero] using hV_eq 0
    have hV0_nn : 0 ≤ ‖z 0 - zStar‖ ^ 2 + ‖zhat 0 - zStar‖ ^ 2 := by positivity
    have hEk_le := hEk_pow k'
    have hE1_nn : 0 ≤ popovEnergy s (u 1 - zStar) (u 1 - z 0) :=
      le_trans (by positivity) (popovEnergy_bounds hs0.le hs1 (u 1 - zStar) (u 1 - z 0)).1
    have hrate_pow_nn : 0 ≤ 2 * (dgdaScscRate μ L) ^ (k' + 1) :=
      mul_nonneg (by norm_num) (pow_nonneg hrate_bounds.1 (k' + 1))
    have hprod_le : (popovRatePoly s) ^ k' * popovEnergy s (u 1 - zStar) (u 1 - z 0) ≤
        (2 * (dgdaScscRate μ L) ^ (k' + 1)) *
          ((15 / 4 : ℝ) * (‖z 0 - zStar‖ ^ 2 + ‖zhat 0 - zStar‖ ^ 2)) :=
      mul_le_mul hpow_pop hE1_le_V0 hE1_nn hrate_pow_nn
    rw [hV_eq (k' + 1), hV0_eq]
    calc
      ‖z (k' + 1) - zStar‖ ^ 2 + ‖zhat (k' + 1) - zStar‖ ^ 2
          ≤ 4 * popovEnergy s (u (k' + 1) - zStar) (u (k' + 1) - z k') := hVk
      _ ≤ 4 * ((popovRatePoly s) ^ k' * popovEnergy s (u 1 - zStar) (u 1 - z 0)) := by
          linarith [hEk_le]
      _ ≤ 4 * ((2 * (dgdaScscRate μ L) ^ (k' + 1)) *
            ((15 / 4 : ℝ) * (‖z 0 - zStar‖ ^ 2 + ‖zhat 0 - zStar‖ ^ 2))) := by
          linarith [hprod_le]
      _ = 30 * (dgdaScscRate μ L) ^ (k' + 1) * (‖z 0 - zStar‖ ^ 2 + ‖zhat 0 - zStar‖ ^ 2) := by
          ring

end StronglyMonotoneTheorem2

end Papers.arxiv_2403_09090
