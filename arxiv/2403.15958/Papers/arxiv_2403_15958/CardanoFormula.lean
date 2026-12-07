module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, Miroslav
   Krstic, Emmanuel Witrant, "Convection-Enabled Boundary Control of a 2D Channel Flow",
   arXiv:2403.15958 (v2), https://arxiv.org/abs/2403.15958. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cardano-Lyapunov Feedback Formulas and Grönwall Exponential Decay

This module formalizes the Cardano-Lyapunov boundary feedback controller quantities from Section
II.B (`\eqref{pPsi}`–`\eqref{g_thm}`), the depressed cubic equation and discriminant analysis from
Section III.C (`\eqref{cubic_eq_proof}` and line 451), and the differential Grönwall exponential
stabilization inequality on `[0, ∞)` for Mohamed Camil Belhadjoudja, Miroslav Krstic, and Emmanuel
Witrant, *"Convection-Enabled Boundary Control of a 2D Channel Flow"* (`arXiv:2403.15958v2`), under
standard Lean axioms.

The signed real cube root `Real.signedCbrt` and Cardano's depressed cubic root formula
`Real.cardanoRoot` are reused directly from `PaperLib.Analysis.Real.CardanoCubic`.

## Main declarations

* `Papers.arxiv_2403_15958.gammaVal`, `betaVal`, `qVal`, `cardanoPsiVal`:
  Cardano-Lyapunov controller quantities (`\eqref{beta_thm}`, `\eqref{q_thm}`, `\eqref{g_thm}`,
  `\eqref{cardano_thm}`).
* `Papers.arxiv_2403_15958.feedbackPsiPrintedVal`, `feedbackPsiVal`: the boundary feedback law
  as printed in `\eqref{pPsi}` with a leading minus sign and its sign-consistent counterpart.
* `Papers.arxiv_2403_15958.cardanoDiscriminant_qVal_eq`, `cardanoDiscriminant_qVal_nonneg`,
  `cardanoDiscriminant_qVal_pos`: exact decomposition and positivity of the Cardano radicand
  `Real.depressedCubicRadicand β (qVal Γ β) = q ^ 2 / 4 + β ^ 3 / 27`.
* `Papers.arxiv_2403_15958.cardanoPsiVal_cubic_eq_zero`,
  `Papers.arxiv_2403_15958.cardanoPsiVal_unique_of_pos`,
  `Papers.arxiv_2403_15958.cubic_eq_zero_unique_of_zero`: existence and uniqueness of the real
  root of `\eqref{cubic_eq_proof}`.
* `Papers.arxiv_2403_15958.feedbackPsiVal_change_of_var`,
  `Papers.arxiv_2403_15958.feedbackPsiPrintedVal_change_of_var`,
  `Papers.arxiv_2403_15958.energy_rate_bound_of_cubic_root`,
  `Papers.arxiv_2403_15958.energy_rate_bound_feedbackPsiVal`: change-of-variable and energy-rate
  reduction to `≤ -α * E`.
* `Papers.arxiv_2403_15958.exponential_decay_of_deriv_le`: Grönwall exponential decay
  `E t ≤ E 0 * exp (-α * t)` for all `t ≥ 0` given `ContinuousOn E (Set.Ici 0)` and
  `E' t ≤ -α * E t` on `(0, ∞)`.

## Source correspondence

* `\label{pPsi}` — `feedbackPsiPrintedVal`, `feedbackPsiVal`,
  `feedbackPsiPrintedVal_change_of_var`, `feedbackPsiVal_change_of_var`
* `\label{cardano_thm}` — `cardanoPsiVal`, `cardanoPsiVal_cubic_eq_zero`,
  `cardanoPsiVal_unique_of_pos`
* `\label{beta_thm}` — `betaVal`
* `\label{q_thm}` — `qVal`, `qVal_zero_zero`
* `\label{g_thm}` — `gammaVal`, `gammaVal_nonneg`, `gammaVal_pos`
* `\label{cubic_eq_proof}` (Section III.C, lines 430–462) — `cardanoDiscriminant_qVal_eq`,
  `cardanoDiscriminant_qVal_nonneg`, `cardanoDiscriminant_qVal_pos`,
  `energy_rate_bound_of_cubic_root`, `energy_rate_bound_feedbackPsiVal`
* `\label{exp_stab}`, `\label{thm1}` — `exponential_decay_of_deriv_le`
-/

public section

namespace Papers.arxiv_2403_15958

/-! ### Cardano-Lyapunov Controller Quantities -/

/-- The non-negative energy-shear quantity `Γ = α * E + |shearInt|` (`\eqref{g_thm}`). -/
def gammaVal (α E shearInt : ℝ) : ℝ :=
  α * E + |shearInt|

theorem gammaVal_def (α E shearInt : ℝ) :
    gammaVal α E shearInt = α * E + |shearInt| := by rfl

/-- The normalized pressure boundary coefficient `β = pressureBoundaryInt / ∛cubicMeanF`
(`\eqref{beta_thm}`), using canonical `Real.signedCbrt`. -/
noncomputable def betaVal (pressureBoundaryInt cubicMeanF : ℝ) : ℝ :=
  pressureBoundaryInt / Real.signedCbrt cubicMeanF

theorem betaVal_def (pressureBoundaryInt cubicMeanF : ℝ) :
    betaVal pressureBoundaryInt cubicMeanF =
      pressureBoundaryInt / Real.signedCbrt cubicMeanF := by rfl

/-- The constant term `q = Γ + (2 * √3 / 9) * |β| ^ (3 / 2)` of the Cardano-Lyapunov cubic
(`\eqref{q_thm}`). -/
noncomputable def qVal (Γ β : ℝ) : ℝ :=
  Γ + (2 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2)

theorem qVal_def (Γ β : ℝ) :
    qVal Γ β = Γ + (2 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2) := by rfl

/-- The auxiliary cubic root `Ψ` (`\eqref{cardano_thm}`) evaluated via canonical `Real.cardanoRoot`
at `β = betaVal pressureBoundaryInt cubicMeanF` and `q = qVal (gammaVal α E shearInt) β`. -/
noncomputable def cardanoPsiVal
    (α E shearInt pressureBoundaryInt cubicMeanF : ℝ) : ℝ :=
  Real.cardanoRoot (betaVal pressureBoundaryInt cubicMeanF)
    (qVal (gammaVal α E shearInt) (betaVal pressureBoundaryInt cubicMeanF))

theorem cardanoPsiVal_def (α E shearInt pressureBoundaryInt cubicMeanF : ℝ) :
    cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF =
      Real.cardanoRoot (betaVal pressureBoundaryInt cubicMeanF)
        (qVal (gammaVal α E shearInt) (betaVal pressureBoundaryInt cubicMeanF)) := by rfl

/-- The boundary control amplitude `ψ = -Ψ / ∛cubicMeanF` as printed in `\eqref{pPsi}`. -/
noncomputable def feedbackPsiPrintedVal (Ψ cubicMeanF : ℝ) : ℝ :=
  -Ψ / Real.signedCbrt cubicMeanF

theorem feedbackPsiPrintedVal_def (Ψ cubicMeanF : ℝ) :
    feedbackPsiPrintedVal Ψ cubicMeanF = -Ψ / Real.signedCbrt cubicMeanF := by rfl

/-- The sign-consistent boundary control amplitude `ψ = Ψ / ∛cubicMeanF`. -/
noncomputable def feedbackPsiVal (Ψ cubicMeanF : ℝ) : ℝ :=
  Ψ / Real.signedCbrt cubicMeanF

theorem feedbackPsiVal_def (Ψ cubicMeanF : ℝ) :
    feedbackPsiVal Ψ cubicMeanF = Ψ / Real.signedCbrt cubicMeanF := by rfl

/-! ### Discriminant Decomposition and Cardano Cubic Equation Proofs -/

/-- Squaring `|β| ^ (3 / 2)` yields `|β| ^ 3` for every real `β`. -/
theorem abs_rpow_three_halves_sq (β : ℝ) :
    (|β| ^ ((3 : ℝ) / 2)) ^ 2 = |β| ^ 3 := by
  have hβ : 0 ≤ |β| := abs_nonneg β
  calc
    (|β| ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) = (|β| ^ ((3 : ℝ) / 2)) ^ ((2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
    _ = |β| ^ (((3 : ℝ) / 2) * ((2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hβ]
    _ = |β| ^ ((3 : ℕ) : ℝ) := by norm_num
    _ = |β| ^ 3 := by rw [Real.rpow_natCast]

/-- For every real `β`, `|β| ^ 3 + β ^ 3` is non-negative. -/
theorem abs_cube_add_cube_nonneg (β : ℝ) : 0 ≤ |β| ^ 3 + β ^ 3 := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ]
    positivity
  · rw [abs_of_nonpos hβ]
    linarith [show (-β) ^ 3 + β ^ 3 = 0 by ring]

/-- For every real `β`, `|β| ^ 3 - β ^ 3` is non-negative. -/
theorem abs_cube_sub_cube_nonneg (β : ℝ) : 0 ≤ |β| ^ 3 - β ^ 3 := by
  rcases le_total 0 β with hβ | hβ
  · rw [abs_of_nonneg hβ, sub_self]
  · rw [abs_of_nonpos hβ]
    have hnb : 0 ≤ -β := by linarith
    have hcube : 0 ≤ (-β) ^ 3 := pow_nonneg hnb 3
    linarith [show (-β) ^ 3 - β ^ 3 = 2 * (-β) ^ 3 by ring]

/-- Exact decomposition of the Cardano radicand `q ^ 2 / 4 + β ^ 3 / 27`
(`Real.depressedCubicRadicand β (qVal Γ β)`) when
`q = qVal Γ β = Γ + (2 * √3 / 9) * |β| ^ (3 / 2)`. -/
theorem cardanoDiscriminant_qVal_eq (Γ β : ℝ) :
    Real.depressedCubicRadicand β (qVal Γ β) =
      (1 / 4) * (Γ ^ 2 + (4 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2) * Γ) +
        (1 / 27) * (|β| ^ 3 + β ^ 3) := by
  rw [Real.depressedCubicRadicand_def, qVal_def]
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hβ : (|β| ^ ((3 : ℝ) / 2)) ^ 2 = |β| ^ 3 := abs_rpow_three_halves_sq β
  calc
    (Γ + 2 * Real.sqrt 3 / 9 * |β| ^ ((3 : ℝ) / 2)) ^ 2 / 4 + β ^ 3 / 27
      = (1 / 4) * (Γ ^ 2 + (4 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2) * Γ) +
          (1 / 81) * (Real.sqrt 3) ^ 2 * (|β| ^ ((3 : ℝ) / 2)) ^ 2 + β ^ 3 / 27 := by ring
    _ = (1 / 4) * (Γ ^ 2 + (4 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2) * Γ) +
          (1 / 27) * (|β| ^ 3 + β ^ 3) := by
      rw [h3, hβ]
      ring

/-- When `Γ ≥ 0`, the Cardano radicand `q ^ 2 / 4 + β ^ 3 / 27` is non-negative for all `β`. -/
theorem cardanoDiscriminant_qVal_nonneg {Γ : ℝ} (hΓ : 0 ≤ Γ) (β : ℝ) :
    0 ≤ Real.depressedCubicRadicand β (qVal Γ β) := by
  rw [cardanoDiscriminant_qVal_eq]
  have h1 : 0 ≤ |β| ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg β) _
  have h2 : 0 ≤ |β| ^ 3 + β ^ 3 := abs_cube_add_cube_nonneg β
  positivity

/-- When `Γ > 0`, the Cardano radicand `q ^ 2 / 4 + β ^ 3 / 27` is strictly positive for all
`β`. -/
theorem cardanoDiscriminant_qVal_pos {Γ : ℝ} (hΓ : 0 < Γ) (β : ℝ) :
    0 < Real.depressedCubicRadicand β (qVal Γ β) := by
  rw [cardanoDiscriminant_qVal_eq]
  have h1 : 0 ≤ |β| ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg β) _
  have h2 : 0 ≤ |β| ^ 3 + β ^ 3 := abs_cube_add_cube_nonneg β
  have hΓ2 : 0 < Γ ^ 2 := sq_pos_of_pos hΓ
  have hmid : 0 ≤ (4 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2) * Γ := by positivity
  linarith

/-- For non-negative decay rate `α` and energy `E`, `gammaVal α E shearInt` is non-negative. -/
theorem gammaVal_nonneg {α E : ℝ} (hα : 0 ≤ α) (hE : 0 ≤ E) (shearInt : ℝ) :
    0 ≤ gammaVal α E shearInt := by
  rw [gammaVal_def]
  have : 0 ≤ |shearInt| := abs_nonneg shearInt
  positivity

/-- For strictly positive decay rate `α` and energy `E`, `gammaVal α E shearInt` is strictly
positive. -/
theorem gammaVal_pos {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (shearInt : ℝ) :
    0 < gammaVal α E shearInt := by
  rw [gammaVal_def]
  have h1 : 0 < α * E := mul_pos hα hE
  have h2 : 0 ≤ |shearInt| := abs_nonneg shearInt
  linarith

/-- For any `Γ ≥ 0` and `β : ℝ`, `Real.cardanoRoot β (qVal Γ β)` satisfies the Cardano-Lyapunov
depressed cubic equation `Ψ ^ 3 + β * Ψ + qVal Γ β = 0`. -/
theorem cardanoRoot_qVal_cubic_eq_zero {Γ : ℝ} (hΓ : 0 ≤ Γ) (β : ℝ) :
    (Real.cardanoRoot β (qVal Γ β)) ^ 3 +
      β * (Real.cardanoRoot β (qVal Γ β)) + qVal Γ β = 0 := by
  have hrad := cardanoDiscriminant_qVal_nonneg hΓ β
  have hdisc : Real.depressedCubicDiscriminant β (qVal Γ β) ≤ 0 :=
    (Real.depressedCubicRadicand_nonneg_iff_discriminant_nonpos β (qVal Γ β)).mp hrad
  simpa only [Real.depressedCubic_def] using Real.depressedCubic_cardanoRoot hdisc

/-- When `Γ > 0`, `Real.cardanoRoot β (qVal Γ β)` is the unique real root of
`X ^ 3 + β * X + qVal Γ β = 0`. -/
theorem cardanoRoot_qVal_unique {Γ : ℝ} (hΓ : 0 < Γ) (β x : ℝ)
    (hx : x ^ 3 + β * x + qVal Γ β = 0) :
    x = Real.cardanoRoot β (qVal Γ β) := by
  have hrad := cardanoDiscriminant_qVal_pos hΓ β
  have hdisc : Real.depressedCubicDiscriminant β (qVal Γ β) < 0 := by
    rw [Real.depressedCubicRadicand_eq_neg_discriminant_div] at hrad
    linarith
  exact (Real.depressedCubic_eq_zero_iff_eq_cardanoRoot_of_discriminant_neg hdisc x).mp
    (by simpa only [Real.depressedCubic_def] using hx)

@[simp]
theorem qVal_zero_zero : qVal 0 0 = 0 := by
  simp [qVal]

/-- At the zero equilibrium `(q = 0, β = 0)`, `x = 0` is the unique real root of
`x ^ 3 + 0 * x + 0 = 0`. -/
theorem cubic_eq_zero_unique_of_zero {x : ℝ} (hx : x ^ 3 + 0 * x + 0 = 0) :
    x = 0 := by
  have hx3 : x ^ 3 = 0 := by linarith
  calc
    x = Real.signedCbrt (x ^ 3) := (Real.signedCbrt_cube x).symm
    _ = Real.signedCbrt 0 := by rw [hx3]
    _ = 0 := Real.signedCbrt_zero

/-- For non-negative `α` and `E`, `cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF`
is a root of the Cardano-Lyapunov cubic equation (`\eqref{cubic_eq_proof}`). -/
theorem cardanoPsiVal_cubic_eq_zero {α E shearInt pressureBoundaryInt cubicMeanF : ℝ}
    (hα : 0 ≤ α) (hE : 0 ≤ E) :
    (cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF) ^ 3 +
      betaVal pressureBoundaryInt cubicMeanF *
        (cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF) +
      qVal (gammaVal α E shearInt) (betaVal pressureBoundaryInt cubicMeanF) = 0 :=
  cardanoRoot_qVal_cubic_eq_zero (gammaVal_nonneg hα hE shearInt) _

/-- When `α > 0` and `E > 0`, `cardanoPsiVal` is the unique real root of
`\eqref{cubic_eq_proof}`. -/
theorem cardanoPsiVal_unique_of_pos {α E shearInt pressureBoundaryInt cubicMeanF x : ℝ}
    (hα : 0 < α) (hE : 0 < E)
    (hx : x ^ 3 + betaVal pressureBoundaryInt cubicMeanF * x +
      qVal (gammaVal α E shearInt) (betaVal pressureBoundaryInt cubicMeanF) = 0) :
    x = cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF :=
  cardanoRoot_qVal_unique (gammaVal_pos hα hE shearInt) _ x hx

/-! ### Section III.C Energy-Derivative Reduction -/

/-- Under the sign-consistent feedback substitution `ψ = Ψ / ∛cubicMeanF` (`feedbackPsiVal`) with
`cubicMeanF ≠ 0`, the boundary pressure and cubic convection terms transform into
`β * Ψ + Ψ ^ 3`. -/
theorem feedbackPsiVal_change_of_var {pressureBoundaryInt cubicMeanF Ψ : ℝ}
    (hF : cubicMeanF ≠ 0) :
    pressureBoundaryInt * feedbackPsiVal Ψ cubicMeanF +
      cubicMeanF * (feedbackPsiVal Ψ cubicMeanF) ^ 3 =
      betaVal pressureBoundaryInt cubicMeanF * Ψ + Ψ ^ 3 := by
  rw [feedbackPsiVal_def, betaVal_def]
  have hcube : (Real.signedCbrt cubicMeanF) ^ 3 = cubicMeanF := Real.signedCbrt_pow_three cubicMeanF
  calc
    pressureBoundaryInt * (Ψ / Real.signedCbrt cubicMeanF) +
        cubicMeanF * (Ψ / Real.signedCbrt cubicMeanF) ^ 3
      = (pressureBoundaryInt / Real.signedCbrt cubicMeanF) * Ψ +
          cubicMeanF / (Real.signedCbrt cubicMeanF) ^ 3 * Ψ ^ 3 := by ring
    _ = (pressureBoundaryInt / Real.signedCbrt cubicMeanF) * Ψ +
          cubicMeanF / cubicMeanF * Ψ ^ 3 := by rw [hcube]
    _ = (pressureBoundaryInt / Real.signedCbrt cubicMeanF) * Ψ + Ψ ^ 3 := by
      rw [div_self hF, one_mul]

/-- Under the printed feedback substitution `ψ = -Ψ / ∛cubicMeanF` (`feedbackPsiPrintedVal`) with
`cubicMeanF ≠ 0`, the sum `pressureBoundaryInt * ψ + cubicMeanF * ψ ^ 3` equals
`-(β * Ψ + Ψ ^ 3)`. -/
theorem feedbackPsiPrintedVal_change_of_var {pressureBoundaryInt cubicMeanF Ψ : ℝ}
    (hF : cubicMeanF ≠ 0) :
    pressureBoundaryInt * feedbackPsiPrintedVal Ψ cubicMeanF +
      cubicMeanF * (feedbackPsiPrintedVal Ψ cubicMeanF) ^ 3 =
      -(betaVal pressureBoundaryInt cubicMeanF * Ψ + Ψ ^ 3) := by
  rw [feedbackPsiPrintedVal_def, betaVal_def]
  have hcube : (Real.signedCbrt cubicMeanF) ^ 3 = cubicMeanF := Real.signedCbrt_pow_three cubicMeanF
  calc
    pressureBoundaryInt * (-Ψ / Real.signedCbrt cubicMeanF) +
        cubicMeanF * (-Ψ / Real.signedCbrt cubicMeanF) ^ 3
      = -((pressureBoundaryInt / Real.signedCbrt cubicMeanF) * Ψ +
          cubicMeanF / (Real.signedCbrt cubicMeanF) ^ 3 * Ψ ^ 3) := by ring
    _ = -((pressureBoundaryInt / Real.signedCbrt cubicMeanF) * Ψ +
          cubicMeanF / cubicMeanF * Ψ ^ 3) := by rw [hcube]
    _ = -((pressureBoundaryInt / Real.signedCbrt cubicMeanF) * Ψ + Ψ ^ 3) := by
      rw [div_self hF, one_mul]

/-- If `Ψ` is a real root of `Ψ ^ 3 + β * Ψ + q = 0` with `q = qVal (gammaVal α E shearInt) β`,
then `-shearInt + β * Ψ + Ψ ^ 3 ≤ -α * E`. -/
theorem energy_rate_bound_of_cubic_root {α E shearInt β q Ψ : ℝ}
    (hq : q = qVal (gammaVal α E shearInt) β) (hroot : Ψ ^ 3 + β * Ψ + q = 0) :
    -shearInt + β * Ψ + Ψ ^ 3 ≤ -α * E := by
  rw [hq, qVal_def, gammaVal_def] at hroot
  have habs : -shearInt ≤ |shearInt| := neg_le_abs shearInt
  have hβ_nonneg : 0 ≤ (2 * Real.sqrt 3 / 9) * |β| ^ ((3 : ℝ) / 2) := by
    have : 0 ≤ |β| ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg β) _
    positivity
  linarith

/-- Evaluating the boundary feedback law `feedbackPsiVal` at `cardanoPsiVal` bounds the
combined shear, pressure-boundary, and cubic-convection energy rate by `-α * E`. -/
theorem energy_rate_bound_feedbackPsiVal
    {α E shearInt pressureBoundaryInt cubicMeanF : ℝ}
    (hα : 0 ≤ α) (hE : 0 ≤ E) (hF : cubicMeanF ≠ 0) :
    -shearInt +
      pressureBoundaryInt *
        feedbackPsiVal (cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF) cubicMeanF +
      cubicMeanF *
        (feedbackPsiVal (cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF)
          cubicMeanF) ^ 3 ≤
      -α * E := by
  have hcov :=
    feedbackPsiVal_change_of_var (pressureBoundaryInt := pressureBoundaryInt)
      (Ψ := cardanoPsiVal α E shearInt pressureBoundaryInt cubicMeanF) hF
  have hroot :=
    cardanoPsiVal_cubic_eq_zero (shearInt := shearInt)
      (pressureBoundaryInt := pressureBoundaryInt) (cubicMeanF := cubicMeanF) hα hE
  have hbound := energy_rate_bound_of_cubic_root rfl hroot
  linarith

/-! ### Grönwall Exponential Decay Inequality -/

/-- Differential Grönwall inequality on `[0, ∞)`: if `E : ℝ → ℝ` is continuous on `[0, ∞)` and
has derivative `E' t` satisfying `E' t ≤ -α * E t` for all `t > 0`, then
`E t ≤ E 0 * exp (-α * t)` for all `t ≥ 0`. -/
theorem exponential_decay_of_deriv_le {E E' : ℝ → ℝ} {α : ℝ}
    (hcont : ContinuousOn E (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt E (E' t) t)
    (hbound : ∀ t > 0, E' t ≤ -α * E t) {t : ℝ} (ht : 0 ≤ t) :
    E t ≤ E 0 * Real.exp (-α * t) := by
  let g : ℝ → ℝ := fun s ↦ E s * Real.exp (α * s)
  let g' : ℝ → ℝ := fun s ↦ E' s * Real.exp (α * s) + E s * (Real.exp (α * s) * α)
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hg_within :
      ∀ s ∈ interior (Set.Ici (0 : ℝ)),
        HasDerivWithinAt g (g' s) (interior (Set.Ici (0 : ℝ))) s := by
    intro s hs
    rw [interior_Ici] at hs
    have hexp : HasDerivAt (fun u ↦ Real.exp (α * u)) (Real.exp (α * s) * α) s := by
      simpa only [mul_one] using (HasDerivAt.const_mul α (hasDerivAt_id' s)).exp
    exact ((hderiv s hs).mul hexp).hasDerivWithinAt
  have hg'_nonpos : ∀ s ∈ interior (Set.Ici (0 : ℝ)), g' s ≤ 0 := by
    intro s hs
    rw [interior_Ici] at hs
    have hb : E' s + α * E s ≤ 0 := by linarith [hbound s hs]
    have hexp_pos : 0 ≤ Real.exp (α * s) := le_of_lt (Real.exp_pos (α * s))
    have hEq : g' s = (E' s + α * E s) * Real.exp (α * s) := by
      dsimp [g']
      ring
    rw [hEq]
    exact mul_nonpos_of_nonpos_of_nonneg hb hexp_pos
  have hanti : AntitoneOn g (Set.Ici (0 : ℝ)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hg_cont hg_within hg'_nonpos
  have hgt : g t ≤ g 0 := hanti (Set.mem_Ici.mpr (le_refl 0)) ht ht
  have hg0 : g 0 = E 0 := by simp [g]
  rw [hg0] at hgt
  have hmul :
      E t * Real.exp (α * t) * Real.exp (-α * t) ≤ E 0 * Real.exp (-α * t) :=
    mul_le_mul_of_nonneg_right hgt (le_of_lt (Real.exp_pos (-α * t)))
  have hexp_cancel : E t * Real.exp (α * t) * Real.exp (-α * t) = E t := by
    rw [mul_assoc, ← Real.exp_add]
    simp
  linarith

end Papers.arxiv_2403_15958
