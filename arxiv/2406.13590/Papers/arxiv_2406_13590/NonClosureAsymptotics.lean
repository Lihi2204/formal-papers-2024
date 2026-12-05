module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Caleb J. Anderson,
   Michael S. Dimitriyev, "Chirality Effects in Molecular Chainmail", arXiv:2406.13590 (v1),
   https://arxiv.org/abs/2406.13590, DOI: https://doi.org/10.1039/D4SM00729H. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_13590.DiscreteConnection

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small-Angle Non-Closure Asymptotics and Optimal Bending Angles

This module formalizes the quartic small-angle asymptotics of the ring-center non-closure defect
`|\mathbf{u}|^2 / R^2` for alternating and non-alternating square-lattice chainmail sheets, the
exact minimization of the quartic approximations, rigorous `O(\varepsilon^6)` Taylor remainder
bounds, the qualitative comparison between alternating and non-alternating residual stresses, and
the numerical verification at `\psi = \pi / 10`, `\theta = 0.513`.

## Main declarations

- `altQuarticDelta`, `altQuarticApprox`, `nonAltQuarticApprox`: quartic polynomial approximations
  to the alternating relative non-closure, total alternating non-closure, and non-alternating
  non-closure.
- `altQuarticDelta_ge`, `altQuarticDelta_eq_iff`, `altQuarticApprox_at_optimal`,
  `nonAltQuarticApprox_ge`, `nonAltQuarticApprox_eq_iff`: exact minimization of the quartic
  models at `\theta^* = \pm \sqrt{5/2}\,\psi` (alternating) and `\theta = 0` (non-alternating).
- `altNonClosureNormSq_eq_cos`, `nonAltNonClosureNormSq_eq_cos`: exact closed-form reductions of
  the squared non-closure norms to polynomials in `1 - \cos\theta` and `1 - \cos\psi`.
- `altNonClosureNormSq_zero_approx`, `altDeltaNonClosureNormSq_approx`,
  `altNonClosureNormSq_approx`, `nonAltNonClosureNormSq_approx`: rigorous `O(\varepsilon^6)`
  Taylor error bounds.
- `altNonClosureNormSq_optimal_lt_zero`, `nonAltNonClosureNormSq_lt_altNonClosureNormSq`,
  `nonAltNonClosureNormSq_zero_le_of_abs_le`, `nonAltNonClosureNormSq_zero_lt_of_abs_le`:
  true-function qualitative and global-minimality theorems for non-alternating and alternating
  sheets.
- `altNonClosureNormSq_pi_div_ten_lt`, `nonAltNonClosureNormSq_pi_div_ten_lt_alt`: rigorous
  numerical inequalities at `\psi = \pi / 10` and `\theta = 0.513`.

## Source correspondence

Formalizes Section "Link chirality and Gaussian curvature" of
`main.tex` (`arXiv:2406.13590v1`), lines 326–343 and Fig. 10:
- `altQuarticDelta`, `altDeltaNonClosureNormSq_approx`: Eq. (8) (line 336).
- `altQuarticDelta_ge`, `altQuarticDelta_eq_iff`: optimal alternating bend `\pm \sqrt{5/2}\,\psi`
  (line 338).
- `altQuarticApprox_at_optimal`, `nonAltQuarticApprox`, `nonAltQuarticApprox_ge`,
  `nonAltQuarticApprox_eq_iff`, `nonAltNonClosureNormSq_approx`: lines 333, 342.
- `altNonClosureNormSq_optimal_lt_zero`, `nonAltNonClosureNormSq_lt_altNonClosureNormSq`,
  `nonAltNonClosureNormSq_zero_le_of_abs_le`, `nonAltNonClosureNormSq_zero_lt_of_abs_le`:
  lines 332–343 and Fig. 10.
- `altNonClosureNormSq_pi_div_ten_lt`, `nonAltNonClosureNormSq_pi_div_ten_lt_alt`: line 331 and
  Fig. 10(a)–(b) at `\psi = \pi / 10`, `\theta \approx 0.513`.
-/

public section

namespace Papers.arxiv_2406_13590

open Matrix

noncomputable section

/-! ### Quartic Polynomial Approximations and Exact Minimization -/

/-- Quartic polynomial approximation to the alternating relative degree of non-closure
`\Delta |\mathbf{u}(\theta,\psi)|^2 / R^2 \approx -\frac{5}{2}\psi^2\theta^2 + \frac{1}{2}\theta^4`
(Eq. (8)). -/
def altQuarticDelta (θ ψ : ℝ) : ℝ :=
  -(5 / 2 : ℝ) * ψ ^ 2 * θ ^ 2 + (1 / 2 : ℝ) * θ ^ 4

/-- Quartic polynomial approximation to the total alternating squared non-closure
`|\mathbf{u}(\theta,\psi)|^2 / R^2`. -/
def altQuarticApprox (θ ψ : ℝ) : ℝ :=
  4 * ψ ^ 2 - (5 / 6 : ℝ) * ψ ^ 4 + altQuarticDelta θ ψ

/-- Quartic polynomial approximation to the non-alternating squared non-closure
`|\mathbf{u}(\theta,\psi)|^2 / R^2 \approx`
`\frac{1}{2}\theta^4 + \frac{3}{2}\theta^2\psi^2 + \frac{1}{2}\psi^4`. -/
def nonAltQuarticApprox (θ ψ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * θ ^ 4 + (3 / 2 : ℝ) * θ ^ 2 * ψ ^ 2 + (1 / 2 : ℝ) * ψ ^ 4

/-- Definitional unfolding of `altQuarticDelta`. -/
theorem altQuarticDelta_def (θ ψ : ℝ) :
    altQuarticDelta θ ψ = -(5 / 2 : ℝ) * ψ ^ 2 * θ ^ 2 + (1 / 2 : ℝ) * θ ^ 4 := by rfl

/-- Definitional unfolding of `altQuarticApprox`. -/
theorem altQuarticApprox_def (θ ψ : ℝ) :
    altQuarticApprox θ ψ = 4 * ψ ^ 2 - (5 / 6 : ℝ) * ψ ^ 4 + altQuarticDelta θ ψ := by rfl

/-- Definitional unfolding of `nonAltQuarticApprox`. -/
theorem nonAltQuarticApprox_def (θ ψ : ℝ) :
    nonAltQuarticApprox θ ψ =
      (1 / 2 : ℝ) * θ ^ 4 + (3 / 2 : ℝ) * θ ^ 2 * ψ ^ 2 + (1 / 2 : ℝ) * ψ ^ 4 := by rfl

@[simp]
theorem altQuarticDelta_zero_left (ψ : ℝ) : altQuarticDelta 0 ψ = 0 := by
  simp [altQuarticDelta_def]

@[simp]
theorem altQuarticDelta_neg_left (θ ψ : ℝ) : altQuarticDelta (-θ) ψ = altQuarticDelta θ ψ := by
  rw [altQuarticDelta_def, altQuarticDelta_def]; ring

@[simp]
theorem altQuarticApprox_neg_left (θ ψ : ℝ) :
    altQuarticApprox (-θ) ψ = altQuarticApprox θ ψ := by
  simp [altQuarticApprox_def]

@[simp]
theorem nonAltQuarticApprox_neg_left (θ ψ : ℝ) :
    nonAltQuarticApprox (-θ) ψ = nonAltQuarticApprox θ ψ := by
  rw [nonAltQuarticApprox_def, nonAltQuarticApprox_def]; ring

/-- Lower bound `-(25 / 8) * ψ ^ 4 ≤ altQuarticDelta θ ψ` attained at the optimal bend angle. -/
theorem altQuarticDelta_ge (θ ψ : ℝ) : -(25 / 8 : ℝ) * ψ ^ 4 ≤ altQuarticDelta θ ψ := by
  rw [altQuarticDelta_def]
  have h : -(5 / 2 : ℝ) * ψ ^ 2 * θ ^ 2 + (1 / 2 : ℝ) * θ ^ 4 - -(25 / 8 : ℝ) * ψ ^ 4 =
      (1 / 2 : ℝ) * (θ ^ 2 - (5 / 2 : ℝ) * ψ ^ 2) ^ 2 := by ring
  linarith [sq_nonneg (θ ^ 2 - (5 / 2 : ℝ) * ψ ^ 2)]

/-- Characterization of the global minimizers `\theta^* = \pm \sqrt{5/2}\,\psi` of
`altQuarticDelta`. -/
theorem altQuarticDelta_eq_iff (θ ψ : ℝ) :
    altQuarticDelta θ ψ = -(25 / 8 : ℝ) * ψ ^ 4 ↔
      θ = Real.sqrt (5 / 2) * ψ ∨ θ = -Real.sqrt (5 / 2) * ψ := by
  have hdiff : altQuarticDelta θ ψ - -(25 / 8 : ℝ) * ψ ^ 4 =
      (1 / 2 : ℝ) * (θ ^ 2 - (5 / 2 : ℝ) * ψ ^ 2) ^ 2 := by rw [altQuarticDelta_def]; ring
  have hsq : (Real.sqrt (5 / 2) * ψ) ^ 2 = (5 / 2 : ℝ) * ψ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · intro h
    have h0 : θ ^ 2 - (5 / 2 : ℝ) * ψ ^ 2 = 0 := by
      have : (1 / 2 : ℝ) * (θ ^ 2 - (5 / 2 : ℝ) * ψ ^ 2) ^ 2 = 0 := by linarith
      nlinarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show θ ^ 2 = (Real.sqrt (5 / 2) * ψ) ^ 2 by linarith)
      with h1 | h1
    · exact Or.inl h1
    · right; linarith
  · intro h
    have h0 : θ ^ 2 = (5 / 2 : ℝ) * ψ ^ 2 := by
      rcases h with rfl | rfl
      · exact hsq
      · rw [show -Real.sqrt (5 / 2) * ψ = -(Real.sqrt (5 / 2) * ψ) by ring, neg_sq, hsq]
    have hz : (θ ^ 2 - (5 / 2 : ℝ) * ψ ^ 2) ^ 2 = 0 := by
      rw [h0, sub_self, zero_pow two_ne_zero]
    linarith [hdiff, hz]

/-- For nonzero twist `\psi \ne 0`, both optimal alternating bend angles
`\pm \sqrt{5/2}\,\psi` are nonzero. -/
theorem altQuarticDelta_optimal_ne_zero {ψ : ℝ} (hψ : ψ ≠ 0) :
    Real.sqrt (5 / 2) * ψ ≠ 0 ∧ -Real.sqrt (5 / 2) * ψ ≠ 0 := by
  have hs : Real.sqrt (5 / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  exact ⟨mul_ne_zero hs hψ, mul_ne_zero (neg_ne_zero.mpr hs) hψ⟩

/-- Value of the alternating quartic approximation at the optimal bend `\pm \sqrt{5/2}\,\psi`:
`4 \psi^2 - \frac{95}{24}\psi^4`. -/
theorem altQuarticApprox_at_optimal (θ ψ : ℝ)
    (h : θ = Real.sqrt (5 / 2) * ψ ∨ θ = -Real.sqrt (5 / 2) * ψ) :
    altQuarticApprox θ ψ = 4 * ψ ^ 2 - (95 / 24 : ℝ) * ψ ^ 4 := by
  rw [altQuarticApprox_def, (altQuarticDelta_eq_iff θ ψ).mpr h]; ring

/-- Global lower bound
`4 \psi^2 - \frac{95}{24}\psi^4 \le \mathrm{altQuarticApprox}\,\theta\,\psi`. -/
theorem altQuarticApprox_ge (θ ψ : ℝ) :
    4 * ψ ^ 2 - (95 / 24 : ℝ) * ψ ^ 4 ≤ altQuarticApprox θ ψ := by
  rw [altQuarticApprox_def]; linarith [altQuarticDelta_ge θ ψ]

/-- Lower bound `\frac{1}{2}\psi^4 \le \mathrm{nonAltQuarticApprox}\,\theta\,\psi`. -/
theorem nonAltQuarticApprox_ge (θ ψ : ℝ) :
    (1 / 2 : ℝ) * ψ ^ 4 ≤ nonAltQuarticApprox θ ψ := by
  rw [nonAltQuarticApprox_def]
  linarith [show 0 ≤ (1 / 2 : ℝ) * θ ^ 4 by positivity,
    show 0 ≤ (3 / 2 : ℝ) * θ ^ 2 * ψ ^ 2 by positivity]

/-- Non-alternating quartic approximation attains its minimum `\frac{1}{2}\psi^4` if and only
if the bend angle vanishes (`\theta = 0`). -/
theorem nonAltQuarticApprox_eq_iff (θ ψ : ℝ) :
    nonAltQuarticApprox θ ψ = (1 / 2 : ℝ) * ψ ^ 4 ↔ θ = 0 := by
  rw [nonAltQuarticApprox_def]
  constructor
  · intro h
    have h2 : 0 ≤ (3 / 2 : ℝ) * θ ^ 2 * ψ ^ 2 := by positivity
    have h4 : θ ^ 4 = 0 := le_antisymm (by linarith) (by positivity)
    exact sq_eq_zero_iff.mp (sq_eq_zero_iff.mp (by linear_combination h4))
  · rintro rfl; ring

/-! ### Exact Closed-Form Trigonometric Polynomial Reductions -/

private lemma sin_sq_eq (x : ℝ) : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq x]

private lemma sin_cube_eq (x : ℝ) : Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) := by
  rw [pow_succ, sin_sq_eq]; ring

private lemma step2_eq_mat (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁ =
      Matrix.of
        ![![Real.cos ψ₂ * Real.cos θ₁ + Real.sin ψ₂ * Real.sin θ₁,
            Real.cos ψ₂ * (-Real.sin θ₁ * Real.sin ψ₁) + Real.sin ψ₂ * (Real.cos θ₁ * Real.sin ψ₁),
            Real.cos ψ₂ * (-Real.sin θ₁ * Real.cos ψ₁) + Real.sin ψ₂ * (Real.cos θ₁ * Real.cos ψ₁)],
          ![Real.sin θ₂ * Real.sin ψ₂ * Real.cos θ₁ - Real.sin θ₂ * Real.cos ψ₂ * Real.sin θ₁,
            Real.sin θ₂ * Real.sin ψ₂ * (-Real.sin θ₁ * Real.sin ψ₁) + Real.cos θ₂ * Real.cos ψ₁ -
              Real.sin θ₂ * Real.cos ψ₂ * (Real.cos θ₁ * Real.sin ψ₁),
            Real.sin θ₂ * Real.sin ψ₂ * (-Real.sin θ₁ * Real.cos ψ₁) - Real.cos θ₂ * Real.sin ψ₁ -
              Real.sin θ₂ * Real.cos ψ₂ * (Real.cos θ₁ * Real.cos ψ₁)],
          ![-Real.cos θ₂ * Real.sin ψ₂ * Real.cos θ₁ + Real.cos θ₂ * Real.cos ψ₂ * Real.sin θ₁,
            -Real.cos θ₂ * Real.sin ψ₂ * (-Real.sin θ₁ * Real.sin ψ₁) +
              Real.sin θ₂ * Real.cos ψ₁ + Real.cos θ₂ * Real.cos ψ₂ * (Real.cos θ₁ * Real.sin ψ₁),
            -Real.cos θ₂ * Real.sin ψ₂ * (-Real.sin θ₁ * Real.cos ψ₁) - Real.sin θ₂ * Real.sin ψ₁ +
              Real.cos θ₂ * Real.cos ψ₂ * (Real.cos θ₁ * Real.cos ψ₁)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma scaledNonClosure_unfold (θ₁ ψ₁ θ₂ ψ₂ : ℝ) (k : Fin 3) :
    2 * scaledNonClosure θ₁ ψ₁ θ₂ ψ₂ k =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) 0 k + connectionR1 θ₁ ψ₁ 0 k) +
        (connectionR1 θ₁ ψ₁ 1 k + (connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁) 1 k) -
        ((connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁) 0 k +
          ((connectionR1 θ₁ ψ₁)ᵀ * (connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁)) 0 k) -
        (((connectionR1 θ₁ ψ₁)ᵀ * (connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁)) 1 k +
          ((connectionR2 θ₂ ψ₂)ᵀ *
            ((connectionR1 θ₁ ψ₁)ᵀ * (connectionR2 θ₂ ψ₂ * connectionR1 θ₁ ψ₁))) 1 k) := by
  simp only [scaledNonClosure_apply, frameStep0_eq, frameStep1_eq, frameStep2_eq,
    frameStep3_eq, frameStep4_eq_circuitHolonomy, circuitHolonomy_eq, Matrix.mul_assoc]
  ring

private lemma scaledNonClosure_alt_zero (θ ψ : ℝ) :
    2 * scaledNonClosure θ ψ θ ψ 0 =
      2 - Real.cos ψ + 3 * Real.cos θ - 2 * Real.cos θ * Real.cos ψ - Real.cos θ ^ 2 -
        Real.cos θ ^ 2 * Real.cos ψ ^ 2 - Real.cos θ ^ 3 + Real.cos θ ^ 3 * Real.cos ψ -
        Real.cos θ ^ 3 * Real.cos ψ ^ 2 + Real.cos θ ^ 4 +
        Real.sin θ * Real.sin ψ * (-1 + Real.cos θ ^ 2 - Real.cos θ ^ 2 * Real.cos ψ) := by
  rw [scaledNonClosure_unfold, step2_eq_mat]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [sin_sq_eq]; ring

private lemma scaledNonClosure_alt_one (θ ψ : ℝ) :
    2 * scaledNonClosure θ ψ θ ψ 1 =
      -1 + Real.cos ψ ^ 2 - 2 * Real.cos θ + Real.cos θ * Real.cos ψ -
        Real.cos θ ^ 2 * Real.cos ψ ^ 2 + Real.cos θ ^ 2 * Real.cos ψ ^ 3 + Real.cos θ ^ 3 -
        Real.cos θ ^ 3 * Real.cos ψ + Real.cos θ ^ 3 * Real.cos ψ ^ 3 +
        Real.sin θ * Real.sin ψ * (-2 + Real.cos ψ + Real.cos θ + Real.cos θ ^ 2 -
          2 * Real.cos θ ^ 2 * Real.cos ψ + Real.cos θ ^ 2 * Real.cos ψ ^ 2 -
          Real.cos θ ^ 3) := by
  rw [scaledNonClosure_unfold, step2_eq_mat]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [sin_sq_eq, sin_cube_eq]; ring

private lemma scaledNonClosure_alt_two (θ ψ : ℝ) :
    2 * scaledNonClosure θ ψ θ ψ 2 =
      Real.sin ψ * (-Real.cos ψ - Real.cos θ - Real.cos θ ^ 2 + Real.cos θ ^ 2 * Real.cos ψ -
        Real.cos θ ^ 2 * Real.cos ψ ^ 2 - Real.cos θ ^ 3 * Real.cos ψ ^ 2) +
      Real.sin θ * (-2 * Real.cos ψ + Real.cos ψ ^ 2 + Real.cos θ * Real.cos ψ +
        Real.cos θ ^ 2 + Real.cos θ ^ 2 * Real.cos ψ - 2 * Real.cos θ ^ 2 * Real.cos ψ ^ 2 +
        Real.cos θ ^ 2 * Real.cos ψ ^ 3 - Real.cos θ ^ 3 * Real.cos ψ) := by
  rw [scaledNonClosure_unfold, step2_eq_mat]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [sin_sq_eq, sin_cube_eq]; ring

/-- Exact closed-form reduction of the alternating squared non-closure to a polynomial in
`1 - \cos\theta` and `1 - \cos\psi`. -/
theorem altNonClosureNormSq_eq_cos (θ ψ : ℝ) :
    altNonClosureNormSq θ ψ =
      8 * (1 - Real.cos ψ) - 2 * (1 - Real.cos ψ) ^ 2 -
        10 * (1 - Real.cos θ) * (1 - Real.cos ψ) + 2 * (1 - Real.cos θ) ^ 2 +
        5 * (1 - Real.cos θ) * (1 - Real.cos ψ) ^ 2 +
        5 * (1 - Real.cos θ) ^ 2 * (1 - Real.cos ψ) - 2 * (1 - Real.cos θ) ^ 3 -
        4 * (1 - Real.cos θ) ^ 2 * (1 - Real.cos ψ) ^ 2 -
        (1 - Real.cos θ) ^ 3 * (1 - Real.cos ψ) + (1 / 2 : ℝ) * (1 - Real.cos θ) ^ 4 +
        (1 - Real.cos θ) ^ 3 * (1 - Real.cos ψ) ^ 2 := by
  have h4 : 4 * altNonClosureNormSq θ ψ = (2 * scaledNonClosure θ ψ θ ψ 0) ^ 2 +
      (2 * scaledNonClosure θ ψ θ ψ 1) ^ 2 + (2 * scaledNonClosure θ ψ θ ψ 2) ^ 2 := by
    rw [altNonClosureNormSq_def, nonClosureNormSq_eq_sum]; ring
  rw [scaledNonClosure_alt_zero, scaledNonClosure_alt_one, scaledNonClosure_alt_two] at h4
  have hcos : 4 * altNonClosureNormSq θ ψ =
      10 - 8 * Real.cos ψ + 12 * Real.cos θ - 12 * Real.cos θ * Real.cos ψ -
        4 * Real.cos θ ^ 2 * Real.cos ψ ^ 2 + 4 * Real.cos θ ^ 3 * Real.cos ψ -
        4 * Real.cos θ ^ 3 * Real.cos ψ ^ 2 + 2 * Real.cos θ ^ 4 := by
    rw [h4]; ring_nf; simp only [sin_sq_eq]; ring
  linarith [hcos]

/-- Exact formula for the zero-bend alternating squared non-closure:
`8 (1 - \cos\psi) - 2 (1 - \cos\psi)^2`. -/
theorem altNonClosureNormSq_zero_left_eq (ψ : ℝ) :
    altNonClosureNormSq 0 ψ = 8 * (1 - Real.cos ψ) - 2 * (1 - Real.cos ψ) ^ 2 := by
  have h := altNonClosureNormSq_eq_cos 0 ψ
  rw [Real.cos_zero, sub_self] at h; linarith [h]

/-- Exact factored form of the alternating relative non-closure
`\Delta |\mathbf{u}(\theta,\psi)|^2 / R^2` in `1 - \cos\theta` and `1 - \cos\psi`. -/
theorem altDeltaNonClosureNormSq_eq_cos (θ ψ : ℝ) :
    altDeltaNonClosureNormSq θ ψ =
      (1 - Real.cos θ) * (-10 * (1 - Real.cos ψ) + 2 * (1 - Real.cos θ) +
        5 * (1 - Real.cos ψ) ^ 2 + 5 * (1 - Real.cos θ) * (1 - Real.cos ψ) -
        2 * (1 - Real.cos θ) ^ 2 - 4 * (1 - Real.cos θ) * (1 - Real.cos ψ) ^ 2 -
        (1 - Real.cos θ) ^ 2 * (1 - Real.cos ψ) + (1 / 2 : ℝ) * (1 - Real.cos θ) ^ 3 +
        (1 - Real.cos θ) ^ 2 * (1 - Real.cos ψ) ^ 2) := by
  rw [altDeltaNonClosureNormSq_def, altNonClosureNormSq_eq_cos, altNonClosureNormSq_zero_left_eq]
  ring

private lemma scaledNonClosure_nonAlt_zero (θ ψ : ℝ) :
    2 * scaledNonClosure θ ψ (-θ) (-ψ) 0 =
      Real.cos ψ - Real.cos θ - 2 * Real.cos θ * Real.cos ψ + Real.cos θ ^ 2 -
        2 * Real.cos θ ^ 2 * Real.cos ψ + Real.cos θ ^ 2 * Real.cos ψ ^ 2 + Real.cos θ ^ 3 +
        Real.cos θ ^ 3 * Real.cos ψ + Real.cos θ ^ 3 * Real.cos ψ ^ 2 - Real.cos θ ^ 4 +
        Real.sin θ * Real.sin ψ *
          (1 + 2 * Real.cos θ - Real.cos θ ^ 2 - Real.cos θ ^ 2 * Real.cos ψ) := by
  rw [scaledNonClosure_unfold, step2_eq_mat]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [sin_sq_eq]; ring

private lemma scaledNonClosure_nonAlt_one (θ ψ : ℝ) :
    2 * scaledNonClosure θ ψ (-θ) (-ψ) 1 =
      -1 + 2 * Real.cos ψ + Real.cos ψ ^ 2 + 2 * Real.cos θ + Real.cos θ * Real.cos ψ -
        4 * Real.cos θ * Real.cos ψ ^ 2 + 2 * Real.cos θ ^ 2 - 2 * Real.cos θ ^ 2 * Real.cos ψ -
        3 * Real.cos θ ^ 2 * Real.cos ψ ^ 2 + Real.cos θ ^ 2 * Real.cos ψ ^ 3 - Real.cos θ ^ 3 -
        Real.cos θ ^ 3 * Real.cos ψ + 2 * Real.cos θ ^ 3 * Real.cos ψ ^ 2 +
        Real.cos θ ^ 3 * Real.cos ψ ^ 3 +
        Real.sin θ * Real.sin ψ * (Real.cos ψ - Real.cos θ + 2 * Real.cos θ * Real.cos ψ -
          Real.cos θ ^ 2 - Real.cos θ ^ 2 * Real.cos ψ ^ 2 + Real.cos θ ^ 3) := by
  rw [scaledNonClosure_unfold, step2_eq_mat]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [sin_sq_eq, sin_cube_eq]; ring

private lemma scaledNonClosure_nonAlt_two (θ ψ : ℝ) :
    2 * scaledNonClosure θ ψ (-θ) (-ψ) 2 =
      Real.sin ψ * (-2 - Real.cos ψ - Real.cos θ + 4 * Real.cos θ * Real.cos ψ +
        Real.cos θ ^ 2 + 3 * Real.cos θ ^ 2 * Real.cos ψ - Real.cos θ ^ 2 * Real.cos ψ ^ 2 -
        2 * Real.cos θ ^ 3 * Real.cos ψ - Real.cos θ ^ 3 * Real.cos ψ ^ 2) +
      Real.sin θ * (Real.cos ψ ^ 2 - Real.cos θ * Real.cos ψ + 2 * Real.cos θ * Real.cos ψ ^ 2 -
        Real.cos θ ^ 2 - Real.cos θ ^ 2 * Real.cos ψ - Real.cos θ ^ 2 * Real.cos ψ ^ 3 +
        Real.cos θ ^ 3 * Real.cos ψ) := by
  rw [scaledNonClosure_unfold, step2_eq_mat]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring_nf; simp only [sin_sq_eq, sin_cube_eq]; ring

/-- Exact closed-form reduction of the non-alternating squared non-closure to a polynomial in
`1 - \cos\theta` and `1 - \cos\psi`. -/
theorem nonAltNonClosureNormSq_eq_cos (θ ψ : ℝ) :
    nonAltNonClosureNormSq θ ψ =
      2 * (1 - Real.cos ψ) ^ 2 + 6 * (1 - Real.cos θ) * (1 - Real.cos ψ) +
        2 * (1 - Real.cos θ) ^ 2 - 5 * (1 - Real.cos θ) * (1 - Real.cos ψ) ^ 2 -
        9 * (1 - Real.cos θ) ^ 2 * (1 - Real.cos ψ) +
        4 * (1 - Real.cos θ) ^ 2 * (1 - Real.cos ψ) ^ 2 +
        3 * (1 - Real.cos θ) ^ 3 * (1 - Real.cos ψ) - (1 / 2 : ℝ) * (1 - Real.cos θ) ^ 4 -
        (1 - Real.cos θ) ^ 3 * (1 - Real.cos ψ) ^ 2 := by
  have h4 : 4 * nonAltNonClosureNormSq θ ψ = (2 * scaledNonClosure θ ψ (-θ) (-ψ) 0) ^ 2 +
      (2 * scaledNonClosure θ ψ (-θ) (-ψ) 1) ^ 2 +
      (2 * scaledNonClosure θ ψ (-θ) (-ψ) 2) ^ 2 := by
    rw [nonAltNonClosureNormSq_def, nonClosureNormSq_eq_sum]; ring
  rw [scaledNonClosure_nonAlt_zero, scaledNonClosure_nonAlt_one,
    scaledNonClosure_nonAlt_two] at h4
  have hcos : 4 * nonAltNonClosureNormSq θ ψ =
      6 + 4 * Real.cos θ - 12 * Real.cos θ * Real.cos ψ -
        8 * Real.cos θ ^ 2 * Real.cos ψ + 4 * Real.cos θ ^ 2 * Real.cos ψ ^ 2 +
        4 * Real.cos θ ^ 3 * Real.cos ψ + 4 * Real.cos θ ^ 3 * Real.cos ψ ^ 2 -
        2 * Real.cos θ ^ 4 := by
    rw [h4]; ring_nf; simp only [sin_sq_eq]; ring
  linarith [hcos]

/-- Exact formula for the zero-bend non-alternating squared non-closure: `2 (1 - \cos\psi)^2`. -/
theorem nonAltNonClosureNormSq_zero_left_eq (ψ : ℝ) :
    nonAltNonClosureNormSq 0 ψ = 2 * (1 - Real.cos ψ) ^ 2 := by
  have h := nonAltNonClosureNormSq_eq_cos 0 ψ
  rw [Real.cos_zero, sub_self] at h; linarith [h]

/-! ### Rigorous `O(\varepsilon^6)` Taylor Remainder Bounds -/

private lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos x :=
  sub_nonneg.mpr (Real.cos_le_one x)

private lemma one_sub_cos_le_sq_div_two (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

private lemma one_sub_cos_le_one {x : ℝ} (hx : |x| ≤ 1) : 1 - Real.cos x ≤ 1 := by
  have hsq : x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  linarith [one_sub_cos_le_sq_div_two x]

private lemma abs_one_sub_cos_sub_sq_div_two_le (x : ℝ) :
    |(1 - Real.cos x) - x ^ 2 / 2| ≤ |x| ^ 4 / 24 := by
  rw [show (1 - Real.cos x) - x ^ 2 / 2 = -(Real.cos x - (1 - x ^ 2 / 2)) by ring, abs_neg]
  exact abs_cos_sub_quad_le x

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring

private lemma abs_pow_six (x : ℝ) : |x| ^ 6 = x ^ 6 := by
  rw [show |x| ^ 6 = (|x| ^ 2) ^ 3 by ring, sq_abs]; ring

private lemma mul_le_of_le_one' {a b c : ℝ} (hc : a = b * c) (h0 : 0 ≤ c) (hb : b ≤ 1) :
    a ≤ c := hc ▸ mul_le_of_le_one_left h0 hb

private lemma abs_sq_sub_quartic_le (x : ℝ) :
    |(1 - Real.cos x) ^ 2 - x ^ 4 / 4| ≤ x ^ 6 / 24 := by
  have h0 := one_sub_cos_nonneg x
  have h1 := one_sub_cos_le_sq_div_two x
  have hsum : |1 - Real.cos x + x ^ 2 / 2| ≤ x ^ 2 := by
    rw [abs_of_nonneg (by linarith [sq_nonneg x])]; linarith
  rw [show (1 - Real.cos x) ^ 2 - x ^ 4 / 4 =
      ((1 - Real.cos x) - x ^ 2 / 2) * (1 - Real.cos x + x ^ 2 / 2) by ring, abs_mul]
  calc |1 - Real.cos x - x ^ 2 / 2| * |1 - Real.cos x + x ^ 2 / 2|
      ≤ (|x| ^ 4 / 24) * x ^ 2 :=
        mul_le_mul (abs_one_sub_cos_sub_sq_div_two_le x) hsum (abs_nonneg _) (by positivity)
    _ = x ^ 6 / 24 := by rw [abs_pow_four]; ring

private lemma abs_mul_sub_quartic_le (θ ψ : ℝ) :
    |(1 - Real.cos θ) * (1 - Real.cos ψ) - θ ^ 2 * ψ ^ 2 / 4| ≤
      (θ ^ 2 * ψ ^ 4 + θ ^ 4 * ψ ^ 2) / 48 := by
  have ht0 := one_sub_cos_nonneg θ
  have ht1 := one_sub_cos_le_sq_div_two θ
  rw [show (1 - Real.cos θ) * (1 - Real.cos ψ) - θ ^ 2 * ψ ^ 2 / 4 =
      (1 - Real.cos θ) * ((1 - Real.cos ψ) - ψ ^ 2 / 2) +
        (ψ ^ 2 / 2) * ((1 - Real.cos θ) - θ ^ 2 / 2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (by positivity : 0 ≤ ψ ^ 2 / 2)]
  have hb1 := mul_le_mul ht1 (abs_one_sub_cos_sub_sq_div_two_le ψ) (abs_nonneg _) (by positivity)
  have hb2 := mul_le_mul (le_refl (ψ ^ 2 / 2)) (abs_one_sub_cos_sub_sq_div_two_le θ)
    (abs_nonneg _) (by positivity)
  rw [abs_pow_four] at hb1 hb2; linarith

private lemma sq_add_sq_le_sq_abs_add (θ ψ : ℝ) : θ ^ 2 + ψ ^ 2 ≤ (|θ| + |ψ|) ^ 2 := by
  calc θ ^ 2 + ψ ^ 2 = |θ| ^ 2 + |ψ| ^ 2 := by rw [sq_abs, sq_abs]
    _ ≤ (|θ| + |ψ|) ^ 2 := by linarith [show 0 ≤ 2 * |θ| * |ψ| by positivity]

private lemma one_sub_cos_cubic_bounds {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : |ψ| ≤ 1) :
    let ut := 1 - Real.cos θ
    let up := 1 - Real.cos ψ
    ut * up ^ 2 ≤ θ ^ 2 * ψ ^ 4 / 8 ∧ ut ^ 2 * up ≤ θ ^ 4 * ψ ^ 2 / 8 ∧
      ut ^ 3 ≤ θ ^ 6 / 8 ∧ ut * up ^ 2 ≤ up ^ 2 ∧ ut ^ 2 * up ≤ ut * up ∧
      ut ^ 3 ≤ ut ^ 2 ∧ ut ^ 2 * up ^ 2 ≤ ut * up ^ 2 ∧ ut ^ 3 * up ≤ ut ^ 2 * up ∧
      ut ^ 4 ≤ ut ^ 3 ∧ ut ^ 3 * up ^ 2 ≤ ut ^ 2 * up := by
  have hut0 := one_sub_cos_nonneg θ
  have hup0 := one_sub_cos_nonneg ψ
  have hut_sq := one_sub_cos_le_sq_div_two θ
  have hup_sq := one_sub_cos_le_sq_div_two ψ
  have hut1 := one_sub_cos_le_one hθ
  have hup1 := one_sub_cos_le_one hψ
  have hutup1 : (1 - Real.cos θ) * (1 - Real.cos ψ) ≤ 1 :=
    (mul_le_mul hut1 hup1 hup0 zero_le_one).trans_eq (one_mul 1)
  refine ⟨?_, ?_, ?_,
    mul_le_of_le_one' rfl (by positivity) hut1, mul_le_of_le_one' (by ring) (by positivity) hut1,
    mul_le_of_le_one' (by ring) (by positivity) hut1,
    mul_le_of_le_one' (by ring) (by positivity) hut1,
    mul_le_of_le_one' (by ring) (by positivity) hut1,
    mul_le_of_le_one' (by ring) (by positivity) hut1,
    mul_le_of_le_one' (by ring) (by positivity) hutup1⟩
  · exact (mul_le_mul hut_sq (pow_le_pow_left₀ hup0 hup_sq 2) (by positivity)
      (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul (pow_le_pow_left₀ hut0 hut_sq 2) hup_sq hup0 (by positivity)).trans_eq
      (by ring)
  · exact (pow_le_pow_left₀ hut0 hut_sq 3).trans_eq (by ring)

private lemma abs_lin7_le {a b c d e f g : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    |a + b - c - d - e + f + g| ≤ a + b + c + d + e + f + g :=
  abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_lin6_le {a b c d e f : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    |-a - b + c + d - e - f| ≤ a + b + c + d + e + f :=
  abs_le.mpr ⟨by linarith, by linarith⟩

/-- Rigorous `O(\psi^6)` Taylor remainder bound for the zero-bend alternating squared
non-closure `|\mathbf{u}(0,\psi)|^2 / R^2 \approx 4\psi^2 - \frac{5}{6}\psi^4`. -/
theorem altNonClosureNormSq_zero_approx :
    ∃ C > 0, ∀ ψ : ℝ, |ψ| ≤ 1 →
      |altNonClosureNormSq 0 ψ - (4 * ψ ^ 2 - (5 / 6 : ℝ) * ψ ^ 4)| ≤ C * |ψ| ^ 6 := by
  refine ⟨17 / 180, by norm_num, fun ψ _ ↦ ?_⟩
  rw [altNonClosureNormSq_zero_left_eq,
    show 8 * (1 - Real.cos ψ) - 2 * (1 - Real.cos ψ) ^ 2 - (4 * ψ ^ 2 - (5 / 6 : ℝ) * ψ ^ 4) =
      8 * (-(Real.cos ψ - (1 - ψ ^ 2 / 2 + ψ ^ 4 / 24))) -
        2 * ((1 - Real.cos ψ) ^ 2 - ψ ^ 4 / 4) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow_six]
  have hb1 := abs_cos_sub_quartic_le ψ; have hb2 := abs_sq_sub_quartic_le ψ
  rw [abs_pow_six] at hb1; linarith

/-- Stronger factored `O(\theta^2 (\theta^2 + \psi^2)^2)` Taylor error bound for the
alternating relative degree of non-closure (Eq. (8)). -/
theorem altDeltaNonClosureNormSq_approx_mul_sq :
    ∃ C > 0, ∀ θ ψ : ℝ, |θ| ≤ 1 → |ψ| ≤ 1 →
      |altDeltaNonClosureNormSq θ ψ - altQuarticDelta θ ψ| ≤
        C * θ ^ 2 * (θ ^ 2 + ψ ^ 2) ^ 2 := by
  refine ⟨2, by norm_num, fun θ ψ hθ hψ ↦ ?_⟩
  rw [altDeltaNonClosureNormSq_eq_cos, altQuarticDelta_def]
  set ut := 1 - Real.cos θ; set up := 1 - Real.cos ψ
  have hut0 := one_sub_cos_nonneg θ; have hup0 := one_sub_cos_nonneg ψ
  have hut_sq := one_sub_cos_le_sq_div_two θ; have hup_sq := one_sub_cos_le_sq_div_two ψ
  obtain ⟨_, _, _, h12, h21, h30, h22, _, _, _⟩ := one_sub_cos_cubic_bounds hθ hψ
  have h_lead : |-10 * (ut * up - θ ^ 2 * ψ ^ 2 / 4) + 2 * (ut ^ 2 - θ ^ 4 / 4)| ≤
      (13 / 24 : ℝ) * θ ^ 2 * (θ ^ 2 + ψ ^ 2) ^ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hm := abs_mul_sub_quartic_le θ ψ; have hs := abs_sq_sub_quartic_le θ
    have hp : 0 ≤ (11 / 24 : ℝ) * θ ^ 6 + (7 / 8 : ℝ) * θ ^ 4 * ψ ^ 2 +
        (1 / 3 : ℝ) * θ ^ 2 * ψ ^ 4 := by positivity
    linarith [show (13 / 24 : ℝ) * θ ^ 2 * (θ ^ 2 + ψ ^ 2) ^ 2 -
      (10 * ((θ ^ 2 * ψ ^ 4 + θ ^ 4 * ψ ^ 2) / 48) + 2 * (θ ^ 6 / 24)) =
      (11 / 24 : ℝ) * θ ^ 6 + (7 / 8 : ℝ) * θ ^ 4 * ψ ^ 2 + (1 / 3 : ℝ) * θ ^ 2 * ψ ^ 4 by ring]
  have h_rem :
      |ut * (5 * up ^ 2 + 5 * (ut * up) - 2 * ut ^ 2 - 4 * (ut * up ^ 2) - ut ^ 2 * up +
          (1 / 2 : ℝ) * ut ^ 3 + ut ^ 2 * up ^ 2)| ≤
        (9 / 8 : ℝ) * θ ^ 2 * (θ ^ 2 + ψ ^ 2) ^ 2 := by
    rw [abs_mul, abs_of_nonneg hut0]
    have h22' : ut ^ 2 * up ^ 2 ≤ ut * up :=
      h22.trans (mul_le_of_le_one' (by ring) (by positivity) (one_sub_cos_le_one hψ))
    have htri : |5 * up ^ 2 + 5 * (ut * up) - 2 * ut ^ 2 - 4 * (ut * up ^ 2) - ut ^ 2 * up +
        (1 / 2 : ℝ) * ut ^ 3 + ut ^ 2 * up ^ 2| ≤
        9 * up ^ 2 + 7 * (ut * up) + (5 / 2 : ℝ) * ut ^ 2 := by
      have hlin := abs_lin7_le (by positivity : 0 ≤ 5 * up ^ 2)
        (by positivity : 0 ≤ 5 * (ut * up)) (by positivity : 0 ≤ 2 * ut ^ 2)
        (by positivity : 0 ≤ 4 * (ut * up ^ 2)) (by positivity : 0 ≤ ut ^ 2 * up)
        (by positivity : 0 ≤ (1 / 2 : ℝ) * ut ^ 3) (by positivity : 0 ≤ ut ^ 2 * up ^ 2)
      linarith
    have ha := pow_le_pow_left₀ hup0 hup_sq 2
    have hb := mul_le_mul hut_sq hup_sq hup0 (by positivity)
    have hc := pow_le_pow_left₀ hut0 hut_sq 2
    have hp : 0 ≤ (13 / 8 : ℝ) * θ ^ 4 + (11 / 4 : ℝ) * θ ^ 2 * ψ ^ 2 := by positivity
    have hbr2 : 9 * up ^ 2 + 7 * (ut * up) + (5 / 2 : ℝ) * ut ^ 2 ≤
        (9 / 4 : ℝ) * (θ ^ 2 + ψ ^ 2) ^ 2 := by
      linarith [show (9 / 4 : ℝ) * (θ ^ 2 + ψ ^ 2) ^ 2 -
        (9 * (ψ ^ 2 / 2) ^ 2 + 7 * ((θ ^ 2 / 2) * (ψ ^ 2 / 2)) + (5 / 2 : ℝ) * (θ ^ 2 / 2) ^ 2) =
        (13 / 8 : ℝ) * θ ^ 4 + (11 / 4 : ℝ) * θ ^ 2 * ψ ^ 2 by ring]
    linarith [mul_le_mul hut_sq (htri.trans hbr2) (abs_nonneg _) (by positivity)]
  rw [show ut * (-10 * up + 2 * ut + 5 * up ^ 2 + 5 * ut * up - 2 * ut ^ 2 -
        4 * ut * up ^ 2 - ut ^ 2 * up + (1 / 2 : ℝ) * ut ^ 3 + ut ^ 2 * up ^ 2) -
      (-(5 / 2 : ℝ) * ψ ^ 2 * θ ^ 2 + (1 / 2 : ℝ) * θ ^ 4) =
      (-10 * (ut * up - θ ^ 2 * ψ ^ 2 / 4) + 2 * (ut ^ 2 - θ ^ 4 / 4)) +
        ut * (5 * up ^ 2 + 5 * (ut * up) - 2 * ut ^ 2 - 4 * (ut * up ^ 2) - ut ^ 2 * up +
          (1 / 2 : ℝ) * ut ^ 3 + ut ^ 2 * up ^ 2) by ring]
  have hnon : 0 ≤ θ ^ 2 * (θ ^ 2 + ψ ^ 2) ^ 2 := by positivity
  exact ((abs_add_le _ _).trans (add_le_add h_lead h_rem)).trans (by linarith)

/-- Rigorous `O((\lvert \theta \rvert + \lvert \psi \rvert)^6)` Taylor error bound for the
alternating relative degree of non-closure (Eq. (8)). -/
theorem altDeltaNonClosureNormSq_approx :
    ∃ C > 0, ∀ θ ψ : ℝ, |θ| ≤ 1 → |ψ| ≤ 1 →
      |altDeltaNonClosureNormSq θ ψ - altQuarticDelta θ ψ| ≤ C * (|θ| + |ψ|) ^ 6 := by
  obtain ⟨C, hC, hbound⟩ := altDeltaNonClosureNormSq_approx_mul_sq
  refine ⟨C, hC, fun θ ψ hθ hψ ↦ (hbound θ ψ hθ hψ).trans ?_⟩
  have h1 : θ ^ 2 ≤ (|θ| + |ψ|) ^ 2 := by
    rw [← sq_abs θ]; nlinarith [abs_nonneg θ, abs_nonneg ψ]
  have h2 := pow_le_pow_left₀ (by positivity) (sq_add_sq_le_sq_abs_add θ ψ) 2
  have h3 : θ ^ 2 * (θ ^ 2 + ψ ^ 2) ^ 2 ≤ (|θ| + |ψ|) ^ 6 :=
    (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  nlinarith

/-- Rigorous `O((\lvert \theta \rvert + \lvert \psi \rvert)^6)` Taylor error bound for the total
alternating squared non-closure `|\mathbf{u}(\theta,\psi)|^2 / R^2`. -/
theorem altNonClosureNormSq_approx :
    ∃ C > 0, ∀ θ ψ : ℝ, |θ| ≤ 1 → |ψ| ≤ 1 →
      |altNonClosureNormSq θ ψ - altQuarticApprox θ ψ| ≤ C * (|θ| + |ψ|) ^ 6 := by
  obtain ⟨C0, hC0, hb0⟩ := altNonClosureNormSq_zero_approx
  obtain ⟨C1, hC1, hb1⟩ := altDeltaNonClosureNormSq_approx
  refine ⟨C0 + C1, add_pos hC0 hC1, fun θ ψ hθ hψ ↦ ?_⟩
  rw [show altNonClosureNormSq θ ψ - altQuarticApprox θ ψ =
      (altNonClosureNormSq 0 ψ - (4 * ψ ^ 2 - (5 / 6 : ℝ) * ψ ^ 4)) +
        (altDeltaNonClosureNormSq θ ψ - altQuarticDelta θ ψ) by
    rw [altDeltaNonClosureNormSq_def, altQuarticApprox_def]; ring]
  have hψ6 : |ψ| ^ 6 ≤ (|θ| + |ψ|) ^ 6 :=
    pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg θ]) 6
  refine (abs_add_le _ _).trans ((add_le_add (hb0 ψ hψ) (hb1 θ ψ hθ hψ)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hψ6 hC0.le]

/-- Rigorous `O((\lvert \theta \rvert + \lvert \psi \rvert)^6)` Taylor error bound for the
non-alternating squared non-closure `|\mathbf{u}(\theta,\psi)|^2 / R^2`. -/
theorem nonAltNonClosureNormSq_approx :
    ∃ C > 0, ∀ θ ψ : ℝ, |θ| ≤ 1 → |ψ| ≤ 1 →
      |nonAltNonClosureNormSq θ ψ - nonAltQuarticApprox θ ψ| ≤ C * (|θ| + |ψ|) ^ 6 := by
  refine ⟨4, by norm_num, fun θ ψ hθ hψ ↦ ?_⟩
  rw [nonAltNonClosureNormSq_eq_cos, nonAltQuarticApprox_def]
  set ut := 1 - Real.cos θ; set up := 1 - Real.cos ψ
  have hut0 := one_sub_cos_nonneg θ; have hup0 := one_sub_cos_nonneg ψ
  obtain ⟨hc1, hc2, hc3, _, _, _, h22, h31, h40, h32⟩ := one_sub_cos_cubic_bounds hθ hψ
  have h_lead : |2 * (up ^ 2 - ψ ^ 4 / 4) + 6 * (ut * up - θ ^ 2 * ψ ^ 2 / 4) +
      2 * (ut ^ 2 - θ ^ 4 / 4)| ≤ (5 / 12 : ℝ) * (θ ^ 2 + ψ ^ 2) ^ 3 := by
    have t1 := abs_add_le (2 * (up ^ 2 - ψ ^ 4 / 4) + 6 * (ut * up - θ ^ 2 * ψ ^ 2 / 4))
      (2 * (ut ^ 2 - θ ^ 4 / 4))
    have t2 := abs_add_le (2 * (up ^ 2 - ψ ^ 4 / 4)) (6 * (ut * up - θ ^ 2 * ψ ^ 2 / 4))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1 t2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t2
    have hb_p := abs_sq_sub_quartic_le ψ; have hb_m := abs_mul_sub_quartic_le θ ψ
    have hb_t := abs_sq_sub_quartic_le θ
    have hp : 0 ≤ (1 / 3 : ℝ) * θ ^ 6 + (9 / 8 : ℝ) * θ ^ 4 * ψ ^ 2 +
        (9 / 8 : ℝ) * θ ^ 2 * ψ ^ 4 + (1 / 3 : ℝ) * ψ ^ 6 := by positivity
    linarith [show (5 / 12 : ℝ) * (θ ^ 2 + ψ ^ 2) ^ 3 -
      (2 * (ψ ^ 6 / 24) + 6 * ((θ ^ 2 * ψ ^ 4 + θ ^ 4 * ψ ^ 2) / 48) + 2 * (θ ^ 6 / 24)) =
      (1 / 3 : ℝ) * θ ^ 6 + (9 / 8 : ℝ) * θ ^ 4 * ψ ^ 2 + (9 / 8 : ℝ) * θ ^ 2 * ψ ^ 4 +
        (1 / 3 : ℝ) * ψ ^ 6 by ring]
  have h_rem : |-(5 * (ut * up ^ 2)) - 9 * (ut ^ 2 * up) + 4 * (ut ^ 2 * up ^ 2) +
      3 * (ut ^ 3 * up) - (1 / 2 : ℝ) * ut ^ 4 - ut ^ 3 * up ^ 2| ≤
      (45 / 16 : ℝ) * (θ ^ 2 + ψ ^ 2) ^ 3 := by
    have hlin := abs_lin6_le (by positivity : 0 ≤ 5 * (ut * up ^ 2))
      (by positivity : 0 ≤ 9 * (ut ^ 2 * up)) (by positivity : 0 ≤ 4 * (ut ^ 2 * up ^ 2))
      (by positivity : 0 ≤ 3 * (ut ^ 3 * up)) (by positivity : 0 ≤ (1 / 2 : ℝ) * ut ^ 4)
      (by positivity : 0 ≤ ut ^ 3 * up ^ 2)
    have htri : |-(5 * (ut * up ^ 2)) - 9 * (ut ^ 2 * up) + 4 * (ut ^ 2 * up ^ 2) +
        3 * (ut ^ 3 * up) - (1 / 2 : ℝ) * ut ^ 4 - ut ^ 3 * up ^ 2| ≤
        9 * (ut * up ^ 2) + 13 * (ut ^ 2 * up) + (1 / 2 : ℝ) * ut ^ 3 := by linarith
    have hp : 0 ≤ (11 / 4 : ℝ) * θ ^ 6 + (109 / 16 : ℝ) * θ ^ 4 * ψ ^ 2 +
        (117 / 16 : ℝ) * θ ^ 2 * ψ ^ 4 + (45 / 16 : ℝ) * ψ ^ 6 := by positivity
    linarith [show (45 / 16 : ℝ) * (θ ^ 2 + ψ ^ 2) ^ 3 -
      (9 * (θ ^ 2 * ψ ^ 4 / 8) + 13 * (θ ^ 4 * ψ ^ 2 / 8) + (1 / 2 : ℝ) * (θ ^ 6 / 8)) =
      (11 / 4 : ℝ) * θ ^ 6 + (109 / 16 : ℝ) * θ ^ 4 * ψ ^ 2 +
        (117 / 16 : ℝ) * θ ^ 2 * ψ ^ 4 + (45 / 16 : ℝ) * ψ ^ 6 by ring]
  have hS3 : (θ ^ 2 + ψ ^ 2) ^ 3 ≤ (|θ| + |ψ|) ^ 6 :=
    (pow_le_pow_left₀ (by positivity) (sq_add_sq_le_sq_abs_add θ ψ) 3).trans_eq (by ring)
  rw [show 2 * up ^ 2 + 6 * ut * up + 2 * ut ^ 2 - 5 * ut * up ^ 2 - 9 * ut ^ 2 * up +
        4 * ut ^ 2 * up ^ 2 + 3 * ut ^ 3 * up - (1 / 2 : ℝ) * ut ^ 4 - ut ^ 3 * up ^ 2 -
      ((1 / 2 : ℝ) * θ ^ 4 + (3 / 2 : ℝ) * θ ^ 2 * ψ ^ 2 + (1 / 2 : ℝ) * ψ ^ 4) =
      (2 * (up ^ 2 - ψ ^ 4 / 4) + 6 * (ut * up - θ ^ 2 * ψ ^ 2 / 4) +
          2 * (ut ^ 2 - θ ^ 4 / 4)) +
        (-(5 * (ut * up ^ 2)) - 9 * (ut ^ 2 * up) + 4 * (ut ^ 2 * up ^ 2) +
          3 * (ut ^ 3 * up) - (1 / 2 : ℝ) * ut ^ 4 - ut ^ 3 * up ^ 2) by ring]
  have hp : 0 ≤ (θ ^ 2 + ψ ^ 2) ^ 3 := by positivity
  exact ((abs_add_le _ _).trans (add_le_add h_lead h_rem)).trans (by nlinarith)

/-! ### Qualitative Non-Closure Comparison and `ψ = π / 10` Verification -/

private lemma abs_sqrt_five_halves_mul_le_one {ψ : ℝ} (hψ : |ψ| < 1 / 2) :
    |Real.sqrt (5 / 2) * ψ| ≤ 1 := by
  have hsqrt_le : Real.sqrt (5 / 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul := mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg ψ)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith

private lemma mul_sq_lt_inv_sq {C ψ k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hψ : |ψ| < 1 / (k * (C + 1))) : C * ψ ^ 2 < 1 / k ^ 2 := by
  have hsq : ψ ^ 2 < (1 / (k * (C + 1))) ^ 2 := by
    rw [← sq_abs ψ]; exact pow_lt_pow_left₀ hψ (abs_nonneg _) two_ne_zero
  have heq : (1 / (k * (C + 1))) ^ 2 = 1 / (k ^ 2 * (C + 1) ^ 2) := by
    rw [div_pow, one_pow, mul_pow]
  have hC1 : C / (k ^ 2 * (C + 1) ^ 2) ≤ 1 / k ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2 : 0 ≤ k ^ 2 := by positivity
    nlinarith [sq_nonneg C]
  have hmul : C * ψ ^ 2 < C * (1 / (k ^ 2 * (C + 1) ^ 2)) :=
    mul_lt_mul_of_pos_left (heq ▸ hsq) hC
  linarith [show C * (1 / (k ^ 2 * (C + 1) ^ 2)) = C / (k ^ 2 * (C + 1) ^ 2) by ring]

/-- For all sufficiently small nonzero twist angles `\psi`, the alternating sheet strictly lowers
its squared non-closure at both optimal bends `\theta^* = \pm\sqrt{5/2}\,\psi` relative to
`\theta = 0`, showing that `\theta = 0` is not a minimizer for alternating chainmail. -/
theorem altNonClosureNormSq_optimal_lt_zero :
    ∃ δ > 0, ∀ ψ : ℝ, 0 < |ψ| → |ψ| < δ →
      altNonClosureNormSq (Real.sqrt (5 / 2) * ψ) ψ < altNonClosureNormSq 0 ψ ∧
      altNonClosureNormSq (-(Real.sqrt (5 / 2) * ψ)) ψ < altNonClosureNormSq 0 ψ := by
  obtain ⟨C, hC, hbound⟩ := altDeltaNonClosureNormSq_approx_mul_sq
  refine ⟨min (1 / 2) (1 / (8 * (C + 1))), lt_min (by norm_num) (by positivity), fun ψ hψ0 hψ ↦ ?_⟩
  have hψ_half : |ψ| < 1 / 2 := hψ.trans_le (min_le_left _ _)
  have hrem := hbound (Real.sqrt (5 / 2) * ψ) ψ (abs_sqrt_five_halves_mul_le_one hψ_half)
    (hψ_half.le.trans (by norm_num))
  have hq : altQuarticDelta (Real.sqrt (5 / 2) * ψ) ψ = -(25 / 8 : ℝ) * ψ ^ 4 :=
    (altQuarticDelta_eq_iff (Real.sqrt (5 / 2) * ψ) ψ).mpr (Or.inl rfl)
  have hθsq : (Real.sqrt (5 / 2) * ψ) ^ 2 = (5 / 2 : ℝ) * ψ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [hq, show C * (Real.sqrt (5 / 2) * ψ) ^ 2 * ((Real.sqrt (5 / 2) * ψ) ^ 2 + ψ ^ 2) ^ 2 =
      (245 / 8 : ℝ) * C * ψ ^ 6 by rw [hθsq]; ring] at hrem
  have hle : altDeltaNonClosureNormSq (Real.sqrt (5 / 2) * ψ) ψ ≤
      -(25 / 8 : ℝ) * ψ ^ 4 + (245 / 8 : ℝ) * C * ψ ^ 6 := by linarith [(abs_le.mp hrem).2]
  have hψ2_lt := mul_sq_lt_inv_sq hC (by norm_num : (0 : ℝ) < 8) (hψ.trans_le (min_le_right _ _))
  have hψ4_pos : 0 < ψ ^ 4 := by have := abs_pos.mp hψ0; positivity
  have hneg := mul_neg_of_pos_of_neg hψ4_pos
    (by linarith : (245 / 8 : ℝ) * C * ψ ^ 2 - 25 / 8 < 0)
  rw [altDeltaNonClosureNormSq_def] at hle
  have hlt : altNonClosureNormSq (Real.sqrt (5 / 2) * ψ) ψ < altNonClosureNormSq 0 ψ := by
    linarith [show ψ ^ 4 * ((245 / 8 : ℝ) * C * ψ ^ 2 - 25 / 8) =
      -(25 / 8 : ℝ) * ψ ^ 4 + (245 / 8 : ℝ) * C * ψ ^ 6 by ring]
  exact ⟨hlt, by rwa [altNonClosureNormSq_neg_left]⟩

/-- For all sufficiently small nonzero twist angles `\psi`, the non-alternating optimal closure
defect (`O(\psi^4)`) is strictly smaller than the alternating optimal closure defect
(`4 \psi^2 + O(\psi^4)`). -/
theorem nonAltNonClosureNormSq_lt_altNonClosureNormSq :
    ∃ δ > 0, ∀ ψ : ℝ, 0 < |ψ| → |ψ| < δ →
      nonAltNonClosureNormSq 0 ψ < altNonClosureNormSq (Real.sqrt (5 / 2) * ψ) ψ := by
  obtain ⟨C, hC, hbound⟩ := altNonClosureNormSq_approx
  have hsqrt_le : Real.sqrt (5 / 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine ⟨min (1 / 2) (1 / (16 * (C + 1))), lt_min (by norm_num) (by positivity), fun ψ hψ0 hψ ↦ ?_⟩
  have hψ_half : |ψ| < 1 / 2 := hψ.trans_le (min_le_left _ _)
  have hnon : nonAltNonClosureNormSq 0 ψ ≤ (1 / 2 : ℝ) * ψ ^ 4 := by
    rw [nonAltNonClosureNormSq_zero_left_eq]
    linarith [pow_le_pow_left₀ (one_sub_cos_nonneg ψ) (one_sub_cos_le_sq_div_two ψ) 2]
  have hrem := hbound (Real.sqrt (5 / 2) * ψ) ψ (abs_sqrt_five_halves_mul_le_one hψ_half)
    (hψ_half.le.trans (by norm_num))
  have hopt := altQuarticApprox_at_optimal (Real.sqrt (5 / 2) * ψ) ψ (Or.inl rfl)
  have hsum_le : (|Real.sqrt (5 / 2) * ψ| + |ψ|) ^ 6 ≤ 729 * ψ ^ 6 := by
    have hmul := mul_le_mul_of_nonneg_right hsqrt_le (abs_nonneg ψ)
    have hle3 : |Real.sqrt (5 / 2) * ψ| + |ψ| ≤ 3 * |ψ| := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; linarith
    have hpow := pow_le_pow_left₀ (by positivity) hle3 6
    rw [mul_pow, abs_pow_six, show (3 : ℝ) ^ 6 = 729 by norm_num] at hpow; exact hpow
  have halt_ge : 4 * ψ ^ 2 - (95 / 24 : ℝ) * ψ ^ 4 - 729 * C * ψ ^ 6 ≤
      altNonClosureNormSq (Real.sqrt (5 / 2) * ψ) ψ := by
    have := (abs_le.mp hrem).1; rw [hopt] at this; nlinarith
  have hψ2_pos : 0 < ψ ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hψ0)
  have h1 : ψ ^ 2 < 1 / 4 := by rw [← sq_abs ψ]; nlinarith [abs_nonneg ψ]
  have h2 : ψ ^ 4 ≤ ψ ^ 2 * (1 / 4) := by nlinarith [sq_nonneg ψ]
  have h3 := mul_sq_lt_inv_sq hC (by norm_num : (0 : ℝ) < 16) (hψ.trans_le (min_le_right _ _))
  have hquad : (107 / 24 : ℝ) * ψ ^ 2 + 729 * C * ψ ^ 4 < 4 := by nlinarith [sq_nonneg ψ]
  have hpos := mul_pos hψ2_pos (by linarith : 0 < 4 - ((107 / 24 : ℝ) * ψ ^ 2 + 729 * C * ψ ^ 4))
  linarith [show 4 * ψ ^ 2 - (107 / 24 : ℝ) * ψ ^ 4 - 729 * C * ψ ^ 6 =
    ψ ^ 2 * (4 - ((107 / 24 : ℝ) * ψ ^ 2 + 729 * C * ψ ^ 4)) by ring]

private lemma pi_div_ten_ut_up_bounds :
    let ut := 1 - Real.cos (513 / 1000)
    let up := 1 - Real.cos (Real.pi / 10)
    (1 / 8 : ℝ) ≤ ut ∧ ut ≤ 132 / 1000 ∧ (48 / 1000 : ℝ) ≤ up ∧ up ≤ 1 / 20 ∧
      up ^ 2 ≤ (1 / 20 : ℝ) ^ 2 ∧ (1 / 8 : ℝ) ^ 2 ≤ ut ^ 2 ∧ ut ^ 3 ≤ (132 / 1000 : ℝ) ^ 3 ∧
      ut * up ≤ (132 / 1000 : ℝ) * (1 / 20) ∧
      ut ^ 2 * up ^ 2 ≤ (132 / 1000 : ℝ) ^ 2 * (1 / 20) ^ 2 ∧
      ut ^ 3 * up ≤ (132 / 1000 : ℝ) ^ 3 * (1 / 20) := by
  have hq1 := abs_one_sub_cos_sub_sq_div_two_le (513 / 1000)
  have h1 := one_sub_cos_le_sq_div_two (513 / 1000)
  rw [abs_le] at hq1
  have hpi_lo : (314 / 1000 : ℝ) < Real.pi / 10 := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi / 10 < 315 / 1000 := by linarith [Real.pi_lt_d2]
  have hq2 := abs_one_sub_cos_sub_sq_div_two_le (Real.pi / 10)
  have h2 := one_sub_cos_le_sq_div_two (Real.pi / 10)
  have hsq_lo : (314 / 1000 : ℝ) ^ 2 < (Real.pi / 10) ^ 2 := by nlinarith
  have hsq_hi : (Real.pi / 10) ^ 2 < (315 / 1000 : ℝ) ^ 2 := by nlinarith
  have h4_hi : |Real.pi / 10| ^ 4 < (315 / 1000 : ℝ) ^ 4 := by
    rw [show |Real.pi / 10| ^ 4 = ((Real.pi / 10) ^ 2) ^ 2 by rw [← sq_abs (Real.pi / 10)]; ring]
    nlinarith
  rw [abs_le] at hq2
  norm_num at hq1 h1 hsq_lo hsq_hi h4_hi hq2 h2
  have hut_lo : (1 / 8 : ℝ) ≤ 1 - Real.cos (513 / 1000) := by linarith
  have hut_hi : 1 - Real.cos (513 / 1000) ≤ 132 / 1000 := by linarith
  have hup_lo : (48 / 1000 : ℝ) ≤ 1 - Real.cos (Real.pi / 10) := by linarith
  have hup_hi : 1 - Real.cos (Real.pi / 10) ≤ 1 / 20 := by linarith
  have hup2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - Real.cos (Real.pi / 10)) hup_hi 2
  have hut2_lo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 8) hut_lo 2
  have hut2_hi := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - Real.cos (513 / 1000)) hut_hi 2
  have hut3_hi := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - Real.cos (513 / 1000)) hut_hi 3
  exact ⟨hut_lo, hut_hi, hup_lo, hup_hi, hup2, hut2_lo, hut3_hi,
    mul_le_mul hut_hi hup_hi (by linarith) (by norm_num),
    mul_le_mul hut2_hi hup2 (by positivity) (by positivity),
    mul_le_mul hut3_hi hup_hi (by linarith) (by positivity)⟩

/-- Numerical verification at `\psi = \pi / 10` and `\theta = 0.513` (Fig. 10(a) and line 331):
the alternating sheet has strictly smaller non-closure at `\theta = 0.513` than at `\theta = 0`. -/
theorem altNonClosureNormSq_pi_div_ten_lt :
    altNonClosureNormSq (513 / 1000) (Real.pi / 10) < altNonClosureNormSq 0 (Real.pi / 10) := by
  obtain ⟨hut_lo, _, hup_lo, _, hup2, hut2_lo, hut3_hi, hutup, hut2up2, _⟩ :=
    pi_div_ten_ut_up_bounds
  set ut := 1 - Real.cos (513 / 1000); set up := 1 - Real.cos (Real.pi / 10)
  norm_num at hup2 hut2_lo hut3_hi hutup hut2up2
  have hdelta : altDeltaNonClosureNormSq (513 / 1000) (Real.pi / 10) < 0 := by
    rw [altDeltaNonClosureNormSq_eq_cos]
    exact mul_neg_of_pos_of_neg (by linarith)
      (by linarith [mul_nonneg (by linarith : 0 ≤ ut) (sq_nonneg up),
        mul_nonneg (sq_nonneg ut) (by linarith : 0 ≤ up)])
  rw [altDeltaNonClosureNormSq_def] at hdelta; linarith

/-- Numerical verification at `\psi = \pi / 10` and `\theta = 0.513` (Fig. 10(b) and line 342):
the non-alternating sheet at `\theta = 0` has strictly smaller squared non-closure than the
alternating sheet at `\theta = 0.513`. -/
theorem nonAltNonClosureNormSq_pi_div_ten_lt_alt :
    nonAltNonClosureNormSq 0 (Real.pi / 10) <
      altNonClosureNormSq (513 / 1000) (Real.pi / 10) := by
  obtain ⟨hut_lo, _, hup_lo, hup_hi, hup2, hut2_lo, hut3_hi, hutup, hut2up2, hut3up⟩ :=
    pi_div_ten_ut_up_bounds
  set ut := 1 - Real.cos (513 / 1000); set up := 1 - Real.cos (Real.pi / 10)
  have hnon_hi : nonAltNonClosureNormSq 0 (Real.pi / 10) ≤ 1 / 200 := by
    rw [nonAltNonClosureNormSq_zero_left_eq]; nlinarith
  norm_num at hup2 hut2_lo hut3_hi hutup hut2up2 hut3up
  have halt_lo : 3 / 10 < altNonClosureNormSq (513 / 1000) (Real.pi / 10) := by
    rw [altNonClosureNormSq_eq_cos]
    linarith [mul_nonneg (by linarith : 0 ≤ ut) (sq_nonneg up),
      mul_nonneg (sq_nonneg ut) (by linarith : 0 ≤ up),
      show (0 : ℝ) ≤ ut ^ 4 by positivity,
      mul_nonneg (pow_nonneg (by linarith : 0 ≤ ut) 3) (sq_nonneg up)]
  linarith

private lemma nonAlt_diff_eq (θ ψ : ℝ) :
    let ut := 1 - Real.cos θ
    let up := 1 - Real.cos ψ
    nonAltNonClosureNormSq θ ψ - nonAltNonClosureNormSq 0 ψ =
      ut * (up * (3 - 5 * up) + 3 * (1 / 2 - up) * ut + (1 / 2) * ut * (1 - ut ^ 2) +
        3 * up * (1 - ut) ^ 2 + up ^ 2 * ut * (4 - ut)) := by
  rw [nonAltNonClosureNormSq_eq_cos, nonAltNonClosureNormSq_zero_left_eq]
  ring

private lemma one_sub_cos_le_quarter_of_pi_div_six {ψ : ℝ} (hψ : |ψ| ≤ Real.pi / 6) :
    1 - Real.cos ψ ≤ 1 / 4 := by
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsq : ψ ^ 2 ≤ (3.15 / 6 : ℝ) ^ 2 := by
    rw [← sq_abs ψ]
    exact pow_le_pow_left₀ (abs_nonneg _) (hψ.trans (by linarith)) 2
  linarith [one_sub_cos_le_sq_div_two ψ]

/-- Exact global minimality at `\theta = 0` for the full non-alternating closure defect on the
domain `|\theta| \le \pi / 2`, `|\psi| \le \pi / 6` (Fig. 10(a)–(b)). -/
theorem nonAltNonClosureNormSq_zero_le_of_abs_le {θ ψ : ℝ}
    (hθ : |θ| ≤ Real.pi / 2) (hψ : |ψ| ≤ Real.pi / 6) :
    nonAltNonClosureNormSq 0 ψ ≤ nonAltNonClosureNormSq θ ψ := by
  have hcos_θ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
  have hut0 : 0 ≤ 1 - Real.cos θ := one_sub_cos_nonneg θ
  have hut1 : 1 - Real.cos θ ≤ 1 := by linarith
  have hup0 : 0 ≤ 1 - Real.cos ψ := one_sub_cos_nonneg ψ
  have hup_q : 1 - Real.cos ψ ≤ 1 / 4 := one_sub_cos_le_quarter_of_pi_div_six hψ
  have hdiff := nonAlt_diff_eq θ ψ
  set ut := 1 - Real.cos θ
  set up := 1 - Real.cos ψ
  have h1 : 0 ≤ up * (3 - 5 * up) := mul_nonneg hup0 (by linarith)
  have h2 : 0 ≤ 3 * (1 / 2 - up) * ut := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hut0
  have h3 : 0 ≤ (1 / 2 : ℝ) * ut * (1 - ut ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hut0) (by nlinarith)
  have h4 : 0 ≤ 3 * up * (1 - ut) ^ 2 := by positivity
  have h5 : 0 ≤ up ^ 2 * ut * (4 - ut) := mul_nonneg (mul_nonneg (sq_nonneg _) hut0) (by linarith)
  have hprod : 0 ≤ ut * (up * (3 - 5 * up) + 3 * (1 / 2 - up) * ut +
      (1 / 2) * ut * (1 - ut ^ 2) + 3 * up * (1 - ut) ^ 2 + up ^ 2 * ut * (4 - ut)) :=
    mul_nonneg hut0 (by linarith)
  linarith

/-- Strict global minimality at `\theta = 0` for the full non-alternating closure defect whenever
`0 < |\theta| \le \pi / 2` and `|\psi| \le \pi / 6` (Fig. 10(a)). -/
theorem nonAltNonClosureNormSq_zero_lt_of_abs_le {θ ψ : ℝ}
    (hθ0 : θ ≠ 0) (hθ : |θ| ≤ Real.pi / 2) (hψ : |ψ| ≤ Real.pi / 6) :
    nonAltNonClosureNormSq 0 ψ < nonAltNonClosureNormSq θ ψ := by
  have hcos_θ : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
  have habs_pos : 0 < |θ| := abs_pos.mpr hθ0
  have hsin_abs : 0 < Real.sin |θ| :=
    Real.sin_pos_of_pos_of_lt_pi habs_pos (hθ.trans_lt (half_lt_self Real.pi_pos))
  have hsin_sq : 0 < Real.sin θ ^ 2 := by
    have hs : Real.sin θ ^ 2 = Real.sin |θ| ^ 2 := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_neg h0, Real.sin_neg, neg_sq]
    rw [hs]; exact sq_pos_of_pos hsin_abs
  have hcos_lt : Real.cos θ < 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hut_pos : 0 < 1 - Real.cos θ := sub_pos.mpr hcos_lt
  have hut1 : 1 - Real.cos θ ≤ 1 := by linarith
  have hup0 : 0 ≤ 1 - Real.cos ψ := one_sub_cos_nonneg ψ
  have hup_q : 1 - Real.cos ψ ≤ 1 / 4 := one_sub_cos_le_quarter_of_pi_div_six hψ
  have hdiff := nonAlt_diff_eq θ ψ
  set ut := 1 - Real.cos θ
  set up := 1 - Real.cos ψ
  have h1 : 0 ≤ up * (3 - 5 * up) := mul_nonneg hup0 (by linarith)
  have h2 : 0 < 3 * (1 / 2 - up) * ut :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hut_pos
  have h3 : 0 ≤ (1 / 2 : ℝ) * ut * (1 - ut ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) hut_pos.le) (by nlinarith)
  have h4 : 0 ≤ 3 * up * (1 - ut) ^ 2 := by positivity
  have h5 : 0 ≤ up ^ 2 * ut * (4 - ut) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hut_pos.le) (by linarith)
  have hprod : 0 < ut * (up * (3 - 5 * up) + 3 * (1 / 2 - up) * ut +
      (1 / 2) * ut * (1 - ut ^ 2) + 3 * up * (1 - ut) ^ 2 + up ^ 2 * ut * (4 - ut)) :=
    mul_pos hut_pos (by linarith)
  linarith

end

end Papers.arxiv_2406_13590
