module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park,
   Gaofeng Pan, "3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS
   Channel", arXiv:2406.01313 (v1), https://arxiv.org/abs/2406.01313v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.TangentMinorant
public import Papers.arxiv_2406_01313.LogRateConvexity
public import Papers.arxiv_2406_01313.SystemModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive Convex Approximation Inequalities and Slack Conservativeness

This module formalizes under standard Lean axioms the successive convex approximation (SCA)
surrogates, supporting-hyperplane inequalities, convexity/concavity certificates, and slack
conservativeness lemmas from Sections IV-C and IV-D of *3D Trajectory Design for Energy-constrained
Aerial CRNs Under Probabilistic LoS Channel* (`arXiv:2406.01313v1`).

## Main declarations

- `canonicalLambdaB`, `canonicalLambdaB_pos`, `canonicalLambdaB_sq_eq_inv`,
  `horPropPower_eq_canonicalLambdaB`, `canonicalLambdaB_le_of_inv_sq_le`,
  `horPropPower_avg_le_of_lambda_slacks`, `lambdaScaRHS`, `lambdaScaRHS_self`,
  `lambdaScaRHS_le`, `convex_lambdaScaSet`: horizontal propulsion slack `(14a)`–`(14b)` and SCA
  bound `(15)`.
- `scaF1`, `scaF1_le_exp`, `scaF2Corr`, `scaF2Corr_le_exp`: exponential tangent minorants
  `(17a)` (`F_1`) and repaired `(17b)` (`F_2`).
- `dist3D_rpow_eq`, `convexOn_dist3D`, `convexOn_dist3D_rpow`, `scaF3Corr`, `scaF3Corr_le`,
  `convexOn_sqrt_sq_add_sq`, `convexOn_sq_add_sq_rpow`, `scaF6`, `scaF6_le`: distance-power
  tangent minorants (repaired `(17c)` `F_{3,h}` and `(24a)` `F_{6,h}`).
- `scaArctanHorTaylor`, `scaArctanHorTaylor_le_arctan`, `concaveOn_scaArctanHorTaylor`,
  `convex_hypograph_scaArctanHorTaylor`, `scaF7`, `strictConcaveOn_arctan_div_const`,
  `concaveOn_arctan_div_const`, `arctan_div_le_scaF7`, `elevationAngle_le_of_scaF7_le`:
  arctangent tangent bounds `(17d)` `F_5`, `(20)` `F_4`, `(24b)`/`(25b)` `F_7`.
- `interference_le_of_slacks`, `rateSlackTaylor_le_slotRateLB`: conservative reformulation
  lemmas for `(9)` and `(4)`.
- `scaInequalities_witness`: Table II non-vacuity and strict-gap witness.

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: Sections IV-C and IV-D (`\label{shuipingslack}`–`\label{F7}`,
  compiled eqs. `(14a)`–`(25b)`).

## Formalization Notes

- Incorporates repairs for the sign error in `F_2` (`\label{f02}`, `(17b)`), the stray `+` in
  `F_{3,h}` (`\label{f03}`, `(17c)`), and the reversed inequality in `(24b)`; see
  `ErrataCounterexamples.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_01313

open Set

/-! ### 1. Horizontal Propulsion Slack `(14a)`–`(14b)` and SCA `(15)` -/

/-- Exact canonical value of the horizontal propulsion slack variable `λ_B[n]` matching
`horPropPower` in `(5)` and `(14a)`–`(14b)`. -/
noncomputable def canonicalLambdaB {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2))

/-- Definitional unfolding of `canonicalLambdaB`. -/
theorem canonicalLambdaB_def {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) :
    canonicalLambdaB sys v =
      Real.sqrt
        (Real.sqrt (1 + ‖v‖ ^ 4 / (4 * sys.v0 ^ 4)) - ‖v‖ ^ 2 / (2 * sys.v0 ^ 2)) := by
  rfl

/-- At zero horizontal velocity, `canonicalLambdaB sys 0 = 1`. -/
@[simp]
theorem canonicalLambdaB_zero {R : ℕ} (sys : SystemParams R) :
    canonicalLambdaB sys 0 = 1 := by
  simp [canonicalLambdaB_def]

/-- Strict positivity of `canonicalLambdaB`. -/
theorem canonicalLambdaB_pos {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) : 0 < canonicalLambdaB sys v := by
  rw [canonicalLambdaB_def]
  exact Real.sqrt_pos.mpr (horPropPower_inner_pos sys v)

/-- Equality case of `(14b)`: `1 / (canonicalLambdaB sys v)^2 =
(canonicalLambdaB sys v)^2 + ‖v‖^2 / v₀^2`. -/
theorem canonicalLambdaB_sq_eq_inv {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) :
    1 / canonicalLambdaB sys v ^ 2 =
      canonicalLambdaB sys v ^ 2 + ‖v‖ ^ 2 / sys.v0 ^ 2 := by
  set u := ‖v‖ ^ 2 / (2 * sys.v0 ^ 2)
  have hu2 : ‖v‖ ^ 4 / (4 * sys.v0 ^ 4) = u ^ 2 := by
    simp only [u]
    ring
  have h2u : ‖v‖ ^ 2 / sys.v0 ^ 2 = 2 * u := by
    simp only [u]
    ring
  have hinner_pos : 0 < Real.sqrt (1 + u ^ 2) - u := by
    simpa only [← hu2] using horPropPower_inner_pos sys v
  have hlam_pos : 0 < canonicalLambdaB sys v := canonicalLambdaB_pos sys v
  have hsq : canonicalLambdaB sys v ^ 2 = Real.sqrt (1 + u ^ 2) - u := by
    rw [canonicalLambdaB_def, hu2]
    exact Real.sq_sqrt hinner_pos.le
  have hprod :
      (canonicalLambdaB sys v ^ 2 + ‖v‖ ^ 2 / sys.v0 ^ 2) * canonicalLambdaB sys v ^ 2 = 1 := by
    rw [hsq, h2u]
    have hdiff :
        (Real.sqrt (1 + u ^ 2) - u + 2 * u) * (Real.sqrt (1 + u ^ 2) - u) =
          Real.sqrt (1 + u ^ 2) ^ 2 - u ^ 2 := by
      ring
    rw [hdiff, Real.sq_sqrt (by positivity)]
    ring
  exact (div_eq_iff (pow_ne_zero 2 hlam_pos.ne')).mpr hprod.symm

/-- Rewriting `horPropPower sys v` in terms of `canonicalLambdaB sys v` (`(14a)`). -/
theorem horPropPower_eq_canonicalLambdaB {R : ℕ} (sys : SystemParams R)
    (v : EuclideanSpace ℝ (Fin 2)) :
    horPropPower sys v =
      sys.p0 * (1 + 3 * ‖v‖ ^ 2 / sys.uTip ^ 2) +
        (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v‖ ^ 3 +
        sys.p1 * canonicalLambdaB sys v := by
  rw [horPropPower_def, canonicalLambdaB_def]

/-- Conservativeness of `(14b)`: any positive `lam` satisfying `1 / lam^2 ≤ lam^2 + ‖v‖^2 / v₀^2`
upper-bounds `canonicalLambdaB sys v`. -/
theorem canonicalLambdaB_le_of_inv_sq_le {R : ℕ} (sys : SystemParams R)
    {v : EuclideanSpace ℝ (Fin 2)} {lam : ℝ} (hlam : 0 < lam)
    (hle : 1 / lam ^ 2 ≤ lam ^ 2 + ‖v‖ ^ 2 / sys.v0 ^ 2) :
    canonicalLambdaB sys v ≤ lam := by
  by_contra! hlt
  have hc_pos : 0 < canonicalLambdaB sys v := canonicalLambdaB_pos sys v
  have hsq_lt : lam ^ 2 < canonicalLambdaB sys v ^ 2 := by nlinarith
  have hinv_lt : 1 / canonicalLambdaB sys v ^ 2 < 1 / lam ^ 2 :=
    one_div_lt_one_div_of_lt (sq_pos_of_pos hlam) hsq_lt
  have heq := canonicalLambdaB_sq_eq_inv sys v
  linarith

/-- Slotwise conservativeness of `(14a)`–`(14b)` for `horPropPower`. -/
theorem horPropPower_le_of_inv_sq_le {R : ℕ} (sys : SystemParams R)
    (hp1 : 0 ≤ sys.p1) {v : EuclideanSpace ℝ (Fin 2)} {lam : ℝ} (hlam : 0 < lam)
    (hle : 1 / lam ^ 2 ≤ lam ^ 2 + ‖v‖ ^ 2 / sys.v0 ^ 2) :
    horPropPower sys v ≤
      sys.p0 * (1 + 3 * ‖v‖ ^ 2 / sys.uTip ^ 2) +
        (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖v‖ ^ 3 +
        sys.p1 * lam := by
  rw [horPropPower_eq_canonicalLambdaB]
  have hle_lam := canonicalLambdaB_le_of_inv_sq_le sys hlam hle
  linarith [mul_le_mul_of_nonneg_left hle_lam hp1]

/-- Conservativeness of `(14a)` + `(14b)` ⇒ `(10d)`: average horizontal propulsion power budget
follows from the relaxed slack constraints across all `N` slots. -/
theorem horPropPower_avg_le_of_lambda_slacks {R : ℕ} (sys : SystemParams R)
    (hp1 : 0 ≤ sys.p1) (vXY : Fin sys.N → EuclideanSpace ℝ (Fin 2)) (lam : Fin sys.N → ℝ)
    (hlam_pos : ∀ n, 0 < lam n)
    (h13b : ∀ n, 1 / lam n ^ 2 ≤ lam n ^ 2 + ‖vXY n‖ ^ 2 / sys.v0 ^ 2)
    (h13a :
      (∑ n : Fin sys.N,
        (sys.p0 * (1 + 3 * ‖vXY n‖ ^ 2 / sys.uTip ^ 2) +
          (1 / 2) * sys.d0 * sys.rhoAir * sys.sRotor * sys.aDisc * ‖vXY n‖ ^ 3 +
          sys.p1 * lam n)) / sys.N ≤ sys.pHorAve) :
    (∑ n : Fin sys.N, horPropPower sys (vXY n)) / sys.N ≤ sys.pHorAve := by
  refine le_trans ?_ h13a
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun n _ ↦
    horPropPower_le_of_inv_sq_le sys hp1 (hlam_pos n) (h13b n)

/-- First-order affine SCA lower bound on the RHS of `(14b)`, matching `(15)` (`\label{lambdasca}`,
`double.tex:573–576`). -/
noncomputable def lambdaScaRHS (v0 lam0 lam : ℝ)
    (vXY0 vXY : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam0 ^ 2 + 2 * lam0 * (lam - lam0) +
    ‖vXY0‖ ^ 2 / v0 ^ 2 + (2 / v0 ^ 2) * inner ℝ vXY0 (vXY - vXY0)

/-- Definitional unfolding of `lambdaScaRHS`. -/
theorem lambdaScaRHS_def (v0 lam0 lam : ℝ) (vXY0 vXY : EuclideanSpace ℝ (Fin 2)) :
    lambdaScaRHS v0 lam0 lam vXY0 vXY =
      lam0 ^ 2 + 2 * lam0 * (lam - lam0) +
        ‖vXY0‖ ^ 2 / v0 ^ 2 + (2 / v0 ^ 2) * inner ℝ vXY0 (vXY - vXY0) := by
  rfl

/-- Exact agreement of `lambdaScaRHS` at the expansion point `(lam0, vXY0)`. -/
@[simp, grind =]
theorem lambdaScaRHS_self (v0 lam0 : ℝ) (vXY0 : EuclideanSpace ℝ (Fin 2)) :
    lambdaScaRHS v0 lam0 lam0 vXY0 vXY0 = lam0 ^ 2 + ‖vXY0‖ ^ 2 / v0 ^ 2 := by
  simp [lambdaScaRHS_def]

/-- Global first-order lower bound `(15)`: `lambdaScaRHS ≤ lam^2 + ‖vXY‖^2 / v₀^2`. -/
theorem lambdaScaRHS_le (v0 lam0 lam : ℝ) (vXY0 vXY : EuclideanSpace ℝ (Fin 2)) :
    lambdaScaRHS v0 lam0 lam vXY0 vXY ≤ lam ^ 2 + ‖vXY‖ ^ 2 / v0 ^ 2 := by
  rw [lambdaScaRHS_def]
  have h1 : lam0 ^ 2 + 2 * lam0 * (lam - lam0) ≤ lam ^ 2 := by
    nlinarith [sq_nonneg (lam - lam0)]
  have hnorm_id :
      ‖vXY - vXY0‖ ^ 2 = ‖vXY‖ ^ 2 - 2 * inner ℝ vXY0 vXY + ‖vXY0‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner_sub :
      inner ℝ vXY0 (vXY - vXY0) = inner ℝ vXY0 vXY - inner ℝ vXY0 vXY0 :=
    inner_sub_right vXY0 vXY vXY0
  have hself : inner ℝ vXY0 vXY0 = ‖vXY0‖ ^ 2 := real_inner_self_eq_norm_sq vXY0
  have hnum :
      ‖vXY0‖ ^ 2 + 2 * inner ℝ vXY0 (vXY - vXY0) ≤ ‖vXY‖ ^ 2 := by
    rw [hinner_sub, hself]
    linarith [sq_nonneg ‖vXY - vXY0‖, hnorm_id]
  have h2 :
      ‖vXY0‖ ^ 2 / v0 ^ 2 + (2 / v0 ^ 2) * inner ℝ vXY0 (vXY - vXY0) ≤ ‖vXY‖ ^ 2 / v0 ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg v0)
    convert hdiv using 1
    ring
  linarith

private lemma hasDerivAt_neg_two_div_cube {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ 1 / x ^ 2) (-2 / t ^ 3) t := by
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hinv := hsq.inv (pow_ne_zero 2 ht)
  convert hinv using 1
  · ext x; simp [one_div]
  · field_simp [ht]

private lemma hasDerivAt_six_div_pow_four {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ -2 / x ^ 3) (6 / t ^ 4) t := by
  have hcube : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
    simpa using hasDerivAt_pow 3 t
  have hinv := (hcube.inv (pow_ne_zero 3 ht)).const_mul (-2 : ℝ)
  convert hinv using 1
  · ext x; simp [div_eq_mul_inv]
  · field_simp [ht]; norm_num

/-- Convexity of `t ↦ 1 / t^2` on `(0, ∞)`. -/
theorem convexOn_one_div_sq_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ 1 / t ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ioi 0)
    (f' := fun t : ℝ ↦ -2 / t ^ 3)
    (f'' := fun t : ℝ ↦ 6 / t ^ 4)
    (fun t ht ↦
      (hasDerivAt_neg_two_div_cube (mem_Ioi.mp ht).ne').continuousAt.continuousWithinAt)
    ?_ ?_ ?_
  · rw [interior_Ioi]
    intro t ht
    exact (hasDerivAt_neg_two_div_cube (mem_Ioi.mp ht).ne').hasDerivWithinAt
  · rw [interior_Ioi]
    intro t ht
    exact (hasDerivAt_six_div_pow_four (mem_Ioi.mp ht).ne').hasDerivWithinAt
  · rw [interior_Ioi]
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    positivity

/-- Convexity of the SCA constraint set `(15)` in `(λ_B[n], v_{xy}[n])`. -/
theorem convex_lambdaScaSet (v0 lam0 : ℝ) (vXY0 : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      0 < p.1 ∧ 1 / p.1 ^ 2 ≤ lambdaScaRHS v0 lam0 p.1 vXY0 p.2} := by
  intro p hp q hq a b ha hb hab
  rcases hp with ⟨hp1, hp2⟩
  rcases hq with ⟨hq1, hq2⟩
  have h1 : 0 < (a • p + b • q).1 := by
    change 0 < a * p.1 + b * q.1
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]
      simpa using hq1
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp1) (mul_nonneg hb hq1.le)
  refine ⟨h1, ?_⟩
  have hconv := convexOn_one_div_sq_Ioi.2 (mem_Ioi.mpr hp1) (mem_Ioi.mpr hq1) ha hb hab
  have hle_rhs :
      a * (1 / p.1 ^ 2) + b * (1 / q.1 ^ 2) ≤
        a * lambdaScaRHS v0 lam0 p.1 vXY0 p.2 + b * lambdaScaRHS v0 lam0 q.1 vXY0 q.2 :=
    add_le_add (mul_le_mul_of_nonneg_left hp2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
  have haff :
      a * lambdaScaRHS v0 lam0 p.1 vXY0 p.2 + b * lambdaScaRHS v0 lam0 q.1 vXY0 q.2 =
        lambdaScaRHS v0 lam0 (a * p.1 + b * q.1) vXY0 (a • p.2 + b • q.2) := by
    have hv : a • p.2 + b • q.2 - vXY0 = a • (p.2 - vXY0) + b • (q.2 - vXY0) := by
      calc a • p.2 + b • q.2 - vXY0
          = a • p.2 + b • q.2 - (a + b) • vXY0 := by rw [hab, one_smul]
        _ = a • (p.2 - vXY0) + b • (q.2 - vXY0) := by module
    simp only [lambdaScaRHS_def, hv, inner_add_right, inner_smul_right]
    linear_combination (lam0 ^ 2 - 2 * lam0 * lam0 + ‖vXY0‖ ^ 2 / v0 ^ 2) * hab
  change 1 / (a * p.1 + b * q.1) ^ 2 ≤
    lambdaScaRHS v0 lam0 (a * p.1 + b * q.1) vXY0 (a • p.2 + b • q.2)
  exact le_trans hconv (hle_rhs.trans_eq haff)

/-! ### 2. Exponential Tangent Bounds `(17a)` and Repaired `(17b)` -/

/-- First-order Taylor minorant `F_1^{(κ)}[n]` of `θ ↦ exp (-b θ)` from `(17a)`
(`\label{f01}`, `double.tex:616`). -/
noncomputable def scaF1 (b theta0 theta : ℝ) : ℝ :=
  Optimization.expAffineTaylor (-b) 0 theta0 theta

/-- Definitional unfolding of `scaF1`. -/
theorem scaF1_def (b theta0 theta : ℝ) :
    scaF1 b theta0 theta = Optimization.expAffineTaylor (-b) 0 theta0 theta := by
  rfl

/-- Explicit algebraic form of `scaF1`. -/
theorem scaF1_eq (b theta0 theta : ℝ) :
    scaF1 b theta0 theta =
      Real.exp (-b * theta0) - b * Real.exp (-b * theta0) * (theta - theta0) := by
  rw [scaF1_def, Optimization.expAffineTaylor_def]
  ring_nf

/-- Exact agreement of `scaF1` at the expansion point `theta0`. -/
@[simp, grind =]
theorem scaF1_self (b theta0 : ℝ) :
    scaF1 b theta0 theta0 = Real.exp (-b * theta0) := by
  simp [scaF1_def]

/-- Global first-order lower bound `(17a)`: `scaF1 b theta0 theta ≤ Real.exp (-b * theta)`. -/
theorem scaF1_le_exp (b theta0 theta : ℝ) :
    scaF1 b theta0 theta ≤ Real.exp (-b * theta) := by
  rw [scaF1_def]
  simpa [neg_mul] using Optimization.expAffineTaylor_le_exp (-b) 0 theta0 theta

/-- Repaired first-order Taylor minorant `F_2^{(κ)}[n]` of `φ ↦ exp (b φ)` from `(17b)`,
repairing the `-b` sign typo in `double.tex:617`. -/
noncomputable def scaF2Corr (b phi0 phi : ℝ) : ℝ :=
  Optimization.expAffineTaylor b 0 phi0 phi

/-- Definitional unfolding of `scaF2Corr`. -/
theorem scaF2Corr_def (b phi0 phi : ℝ) :
    scaF2Corr b phi0 phi = Optimization.expAffineTaylor b 0 phi0 phi := by
  rfl

/-- Explicit algebraic form of `scaF2Corr`. -/
theorem scaF2Corr_eq (b phi0 phi : ℝ) :
    scaF2Corr b phi0 phi =
      Real.exp (b * phi0) + b * Real.exp (b * phi0) * (phi - phi0) := by
  rw [scaF2Corr_def, Optimization.expAffineTaylor_def]
  simp

/-- Exact agreement of `scaF2Corr` at the expansion point `phi0`. -/
@[simp, grind =]
theorem scaF2Corr_self (b phi0 : ℝ) :
    scaF2Corr b phi0 phi0 = Real.exp (b * phi0) := by
  simp [scaF2Corr_def]

/-- Global first-order lower bound (repaired `(17b)`): `scaF2Corr b phi0 phi ≤ Real.exp (b * phi)`.
-/
theorem scaF2Corr_le_exp (b phi0 phi : ℝ) :
    scaF2Corr b phi0 phi ≤ Real.exp (b * phi) := by
  rw [scaF2Corr_def]
  simpa using Optimization.expAffineTaylor_le_exp b 0 phi0 phi

/-! ### 3. Distance-Power Tangent Bounds: Repaired `(17c)` and `(24a)` -/

/-- Equivalence between `dist3D z q w ^ alpha` and `(‖q - w‖^2 + z^2)^(alpha / 2)`. -/
theorem dist3D_rpow_eq (alpha z : ℝ) (q w : EuclideanSpace ℝ (Fin 2)) :
    dist3D z q w ^ alpha = (‖q - w‖ ^ 2 + z ^ 2) ^ (alpha / 2) := by
  rw [dist3D_def, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), add_comm (z ^ 2)]
  congr 1
  ring

private lemma sqrt_sq_add_sq_convex_aux (z r₁ r₂ a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ a * r₁ + b * r₂) :
    Real.sqrt (r ^ 2 + z ^ 2) ≤
      a * Real.sqrt (r₁ ^ 2 + z ^ 2) + b * Real.sqrt (r₂ ^ 2 + z ^ 2) := by
  have hRHS : 0 ≤ a * Real.sqrt (r₁ ^ 2 + z ^ 2) + b * Real.sqrt (r₂ ^ 2 + z ^ 2) := by
    positivity
  refine (Real.sqrt_le_iff).mpr ⟨hRHS, ?_⟩
  have hcs_sq : (r₁ * r₂ + z ^ 2) ^ 2 ≤ (r₁ ^ 2 + z ^ 2) * (r₂ ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (z * (r₁ - r₂))]
  have hcs : r₁ * r₂ + z ^ 2 ≤ Real.sqrt (r₁ ^ 2 + z ^ 2) * Real.sqrt (r₂ ^ 2 + z ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le hcs_sq
  have hr_sq : r ^ 2 ≤ (a * r₁ + b * r₂) ^ 2 :=
    pow_le_pow_left₀ hr0 hr 2
  have hz_eq : z ^ 2 = (a + b) ^ 2 * z ^ 2 := by rw [hab, one_pow, one_mul]
  have hsq1 : Real.sqrt (r₁ ^ 2 + z ^ 2) ^ 2 = r₁ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (r₂ ^ 2 + z ^ 2) ^ 2 = r₂ ^ 2 + z ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : 2 * a * b * (r₁ * r₂ + z ^ 2) ≤
      2 * a * b * (Real.sqrt (r₁ ^ 2 + z ^ 2) * Real.sqrt (r₂ ^ 2 + z ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  have hexpand :
      (a * Real.sqrt (r₁ ^ 2 + z ^ 2) + b * Real.sqrt (r₂ ^ 2 + z ^ 2)) ^ 2 =
        a ^ 2 * (r₁ ^ 2 + z ^ 2) + b ^ 2 * (r₂ ^ 2 + z ^ 2) +
          2 * a * b * (Real.sqrt (r₁ ^ 2 + z ^ 2) * Real.sqrt (r₂ ^ 2 + z ^ 2)) := by
    calc
      (a * Real.sqrt (r₁ ^ 2 + z ^ 2) + b * Real.sqrt (r₂ ^ 2 + z ^ 2)) ^ 2
          = a ^ 2 * Real.sqrt (r₁ ^ 2 + z ^ 2) ^ 2 +
              b ^ 2 * Real.sqrt (r₂ ^ 2 + z ^ 2) ^ 2 +
              2 * a * b * (Real.sqrt (r₁ ^ 2 + z ^ 2) * Real.sqrt (r₂ ^ 2 + z ^ 2)) := by ring
      _ = a ^ 2 * (r₁ ^ 2 + z ^ 2) + b ^ 2 * (r₂ ^ 2 + z ^ 2) +
            2 * a * b * (Real.sqrt (r₁ ^ 2 + z ^ 2) * Real.sqrt (r₂ ^ 2 + z ^ 2)) := by
        rw [hsq1, hsq2]
  calc r ^ 2 + z ^ 2
      ≤ (a * r₁ + b * r₂) ^ 2 + (a + b) ^ 2 * z ^ 2 := by linarith [hr_sq, hz_eq]
    _ = a ^ 2 * (r₁ ^ 2 + z ^ 2) + b ^ 2 * (r₂ ^ 2 + z ^ 2) + 2 * a * b * (r₁ * r₂ + z ^ 2) := by
      ring
    _ ≤ a ^ 2 * (r₁ ^ 2 + z ^ 2) + b ^ 2 * (r₂ ^ 2 + z ^ 2) +
          2 * a * b * (Real.sqrt (r₁ ^ 2 + z ^ 2) * Real.sqrt (r₂ ^ 2 + z ^ 2)) := by
      linarith
    _ = (a * Real.sqrt (r₁ ^ 2 + z ^ 2) + b * Real.sqrt (r₂ ^ 2 + z ^ 2)) ^ 2 :=
      hexpand.symm

/-- Convexity of `q ↦ dist3D z q w` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_dist3D (z : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 2) ↦ dist3D z q w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt : a • x + b • y - w = a • (x - w) + b • (y - w) := by
    calc a • x + b • y - w
        = a • x + b • y - (a + b) • w := by rw [hab, one_smul]
      _ = a • (x - w) + b • (y - w) := by module
  have htri : ‖a • x + b • y - w‖ ≤ a * ‖x - w‖ + b * ‖y - w‖ := by
    rw [hpt]
    calc ‖a • (x - w) + b • (y - w)‖
        ≤ ‖a • (x - w)‖ + ‖b • (y - w)‖ := norm_add_le _ _
      _ = a * ‖x - w‖ + b * ‖y - w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmain := sqrt_sq_add_sq_convex_aux |z| ‖x - w‖ ‖y - w‖ a b ha hb hab (norm_nonneg _) htri
  simpa only [dist3D_def, sq_abs, add_comm (z ^ 2), smul_eq_mul] using hmain

/-- Convexity of `q ↦ (‖q - w‖^2 + z^2)^(alpha / 2)` on `EuclideanSpace ℝ (Fin 2)` for
`1 ≤ alpha`. -/
theorem convexOn_dist3D_rpow {alpha : ℝ} (halpha : 1 ≤ alpha) (z : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ (‖q - w‖ ^ 2 + z ^ 2) ^ (alpha / 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have heq : ∀ q, (‖q - w‖ ^ 2 + z ^ 2) ^ (alpha / 2) = dist3D z q w ^ alpha := fun q ↦
    (dist3D_rpow_eq alpha z q w).symm
  simp only [heq, smul_eq_mul]
  have hd_conv := (convexOn_dist3D z w).2 (mem_univ x) (mem_univ y) ha hb hab
  have hrpow_mono :
      dist3D z (a • x + b • y) w ^ alpha ≤
        (a * dist3D z x w + b * dist3D z y w) ^ alpha :=
    Real.rpow_le_rpow (dist3D_nonneg _ _ _) hd_conv (by linarith)
  have hx_mem : dist3D z x w ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (dist3D_nonneg z x w)
  have hy_mem : dist3D z y w ∈ Set.Ici (0 : ℝ) := mem_Ici.mpr (dist3D_nonneg z y w)
  have hrpow_conv := (convexOn_rpow halpha).2 hx_mem hy_mem ha hb hab
  exact hrpow_mono.trans hrpow_conv

/-- Fréchet derivative of `q ↦ (‖q - w‖^2 + z^2)^(alpha / 2)` at `q0` whenever
`z ≠ 0 ∨ q0 ≠ w`. -/
theorem hasFDerivAt_dist3D_rpow {alpha z : ℝ} {w q0 : EuclideanSpace ℝ (Fin 2)}
    (hne : z ≠ 0 ∨ q0 ≠ w) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ (‖q - w‖ ^ 2 + z ^ 2) ^ (alpha / 2))
      ((alpha * dist3D z q0 w ^ (alpha - 2)) • innerSL ℝ (q0 - w)) q0 := by
  have hpos : 0 < ‖q0 - w‖ ^ 2 + z ^ 2 := by
    rcases hne with hz | hq
    · have : 0 < z ^ 2 := sq_pos_of_ne_zero hz
      linarith [sq_nonneg ‖q0 - w‖]
    · have : 0 < ‖q0 - w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))
      linarith [sq_nonneg z]
  have hsub : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q - w)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) q0 :=
    (hasFDerivAt_id q0).sub_const w
  have hnorm_sq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - w‖ ^ 2)
      (2 • (innerSL ℝ (q0 - w)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) q0 :=
    hsub.norm_sq
  have hinner : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ ‖q - w‖ ^ 2 + z ^ 2)
      (2 • (innerSL ℝ (q0 - w)).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) q0 :=
    hnorm_sq.add_const (z ^ 2)
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (alpha / 2))
      ((alpha / 2) * (‖q0 - w‖ ^ 2 + z ^ 2) ^ (alpha / 2 - 1)) (‖q0 - w‖ ^ 2 + z ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := hrpow.comp_hasFDerivAt q0 hinner
  refine hcomp.congr_fderiv ?_
  have hd_rpow : dist3D z q0 w ^ (alpha - 2) = (‖q0 - w‖ ^ 2 + z ^ 2) ^ (alpha / 2 - 1) := by
    rw [dist3D_rpow_eq]
    congr 1
    ring
  rw [hd_rpow]
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq,
    innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Repaired first-order Taylor minorant `F_{3,h}^{(κ)}[n]` from `(17c)`,
repairing the stray `+` typo in `double.tex:618`. -/
noncomputable def scaF3Corr (alpha : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (q0 q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let d0 := dist3D z q0 w
  d0 ^ alpha + alpha * d0 ^ (alpha - 2) * inner ℝ (q0 - w) (q - q0)

/-- Definitional unfolding of `scaF3Corr`. -/
theorem scaF3Corr_def (alpha : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (q0 q : EuclideanSpace ℝ (Fin 2)) :
    scaF3Corr alpha w z q0 q =
      dist3D z q0 w ^ alpha +
        alpha * dist3D z q0 w ^ (alpha - 2) * inner ℝ (q0 - w) (q - q0) := by
  rfl

/-- Exact agreement of `scaF3Corr` at the expansion point `q0`. -/
@[simp, grind =]
theorem scaF3Corr_self (alpha : ℝ) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ)
    (q0 : EuclideanSpace ℝ (Fin 2)) :
    scaF3Corr alpha w z q0 q0 = dist3D z q0 w ^ alpha := by
  simp [scaF3Corr_def]

/-- Global first-order lower bound (repaired `(17c)`): for `1 ≤ alpha`,
`scaF3Corr alpha w z q0 q ≤ (‖q - w‖^2 + z^2)^(alpha / 2)`. -/
theorem scaF3Corr_le {alpha : ℝ} (halpha : 1 ≤ alpha) (w : EuclideanSpace ℝ (Fin 2))
    (z : ℝ) (q0 q : EuclideanSpace ℝ (Fin 2)) :
    scaF3Corr alpha w z q0 q ≤ (‖q - w‖ ^ 2 + z ^ 2) ^ (alpha / 2) := by
  by_cases hne : z ≠ 0 ∨ q0 ≠ w
  · have htan := (convexOn_dist3D_rpow halpha z w).add_fderiv_le_of_hasFDerivAt
      (mem_univ q0) (mem_univ q) (hasFDerivAt_dist3D_rpow hne)
    rw [← dist3D_rpow_eq] at htan
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul] at htan
    rw [scaF3Corr_def]
    linarith
  · push Not at hne
    rcases hne with ⟨hz0, hq0⟩
    rw [hz0, hq0]
    have hd0 : dist3D 0 w w = 0 := by simp [dist3D_def]
    have halpha_ne : alpha ≠ 0 := by linarith
    rw [scaF3Corr_def, hd0, Real.zero_rpow halpha_ne, sub_self, inner_zero_left, mul_zero,
      add_zero]
    positivity

/-- Convexity of `z ↦ √(r^2 + z^2)` on `ℝ`. -/
theorem convexOn_sqrt_sq_add_sq (r : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ Real.sqrt (r ^ 2 + z ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y|
        ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hmain := sqrt_sq_add_sq_convex_aux |r| |x| |y| a b ha hb hab (abs_nonneg _) htri
  simpa only [sq_abs, add_comm (r ^ 2), smul_eq_mul] using hmain

/-- Convexity of `z ↦ (r^2 + z^2)^(alpha / 2)` on `ℝ` for `1 ≤ alpha`. -/
theorem convexOn_sq_add_sq_rpow {alpha : ℝ} (halpha : 1 ≤ alpha) (r : ℝ) :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ (r ^ 2 + z ^ 2) ^ (alpha / 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have heq : ∀ z : ℝ, (r ^ 2 + z ^ 2) ^ (alpha / 2) = Real.sqrt (r ^ 2 + z ^ 2) ^ alpha :=
    fun z ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
  simp only [heq, smul_eq_mul]
  have hconv := (convexOn_sqrt_sq_add_sq r).2 (mem_univ x) (mem_univ y) ha hb hab
  have hmono :
      Real.sqrt (r ^ 2 + (a * x + b * y) ^ 2) ^ alpha ≤
        (a * Real.sqrt (r ^ 2 + x ^ 2) + b * Real.sqrt (r ^ 2 + y ^ 2)) ^ alpha :=
    Real.rpow_le_rpow (Real.sqrt_nonneg _) hconv (by linarith)
  have hx_mem : Real.sqrt (r ^ 2 + x ^ 2) ∈ Set.Ici (0 : ℝ) :=
    mem_Ici.mpr (Real.sqrt_nonneg _)
  have hy_mem : Real.sqrt (r ^ 2 + y ^ 2) ∈ Set.Ici (0 : ℝ) :=
    mem_Ici.mpr (Real.sqrt_nonneg _)
  have hrpow := (convexOn_rpow halpha).2 hx_mem hy_mem ha hb hab
  exact hmono.trans hrpow

/-- Derivative of `z ↦ (r^2 + z^2)^(alpha / 2)` at `z0` whenever `r ≠ 0 ∨ z0 ≠ 0`. -/
theorem hasDerivAt_sq_add_sq_rpow {alpha r z0 : ℝ} (hne : r ≠ 0 ∨ z0 ≠ 0) :
    HasDerivAt (fun z : ℝ ↦ (r ^ 2 + z ^ 2) ^ (alpha / 2))
      (alpha * Real.sqrt (r ^ 2 + z0 ^ 2) ^ (alpha - 2) * z0) z0 := by
  have hpos : 0 < r ^ 2 + z0 ^ 2 := by
    rcases hne with hr | hz
    · linarith [sq_pos_of_ne_zero hr, sq_nonneg z0]
    · linarith [sq_pos_of_ne_zero hz, sq_nonneg r]
  have hinner : HasDerivAt (fun z : ℝ ↦ r ^ 2 + z ^ 2) (2 * z0) z0 := by
    simpa using (hasDerivAt_pow 2 z0).const_add (r ^ 2)
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (alpha / 2))
      ((alpha / 2) * (r ^ 2 + z0 ^ 2) ^ (alpha / 2 - 1)) (r ^ 2 + z0 ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp := hrpow.comp z0 hinner
  refine hcomp.congr_deriv ?_
  have hsqrt : Real.sqrt (r ^ 2 + z0 ^ 2) ^ (alpha - 2) =
      (r ^ 2 + z0 ^ 2) ^ (alpha / 2 - 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [hsqrt]
  ring

/-- First-order Taylor minorant `F_{6,h}^{(κ)}[n]` in vertical coordinate `z` from `(24a)`
(`\label{F06}`, `double.tex:726`). -/
noncomputable def scaF6 (alpha r z0 z : ℝ) : ℝ :=
  let d0 := Real.sqrt (r ^ 2 + z0 ^ 2)
  d0 ^ alpha + alpha * d0 ^ (alpha - 2) * z0 * (z - z0)

/-- Definitional unfolding of `scaF6`. -/
theorem scaF6_def (alpha r z0 z : ℝ) :
    scaF6 alpha r z0 z =
      Real.sqrt (r ^ 2 + z0 ^ 2) ^ alpha +
        alpha * Real.sqrt (r ^ 2 + z0 ^ 2) ^ (alpha - 2) * z0 * (z - z0) := by
  rfl

/-- Exact agreement of `scaF6` at the expansion point `z0`. -/
@[simp, grind =]
theorem scaF6_self (alpha r z0 : ℝ) :
    scaF6 alpha r z0 z0 = Real.sqrt (r ^ 2 + z0 ^ 2) ^ alpha := by
  simp [scaF6_def]

/-- Global first-order lower bound `(24a)`: for `1 ≤ alpha`,
`scaF6 alpha r z0 z ≤ (r^2 + z^2)^(alpha / 2)`. -/
theorem scaF6_le {alpha : ℝ} (halpha : 1 ≤ alpha) (r z0 z : ℝ) :
    scaF6 alpha r z0 z ≤ (r ^ 2 + z ^ 2) ^ (alpha / 2) := by
  by_cases hne : r ≠ 0 ∨ z0 ≠ 0
  · have htan := (convexOn_sq_add_sq_rpow halpha r).add_mul_le_of_hasDerivAt
      (mem_univ z0) (mem_univ z) (hasDerivAt_sq_add_sq_rpow hne)
    have heq0 : (r ^ 2 + z0 ^ 2) ^ (alpha / 2) = Real.sqrt (r ^ 2 + z0 ^ 2) ^ alpha := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    rw [heq0] at htan
    simpa [scaF6_def] using htan
  · push Not at hne
    rcases hne with ⟨hr0, hz0⟩
    rw [hr0, hz0]
    have halpha_ne : alpha ≠ 0 := by linarith
    rw [scaF6_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero,
      Real.zero_rpow halpha_ne, mul_zero, zero_mul]
    positivity

/-! ### 4. Arctangent Tangent Bounds: `F_4`, `F_5`, and `F_7` -/

/-- First-order Taylor minorant `F_4^{(κ)}[n]` / `F_5^{(κ)}[n]` of
`q ↦ arctan (z / ‖q - w‖)` around `q0` (`double.tex:612, 620, 657, 660`). -/
noncomputable def scaArctanHorTaylor (z : ℝ) (w q0 q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Optimization.invArctanTaylor z ‖q0 - w‖ ‖q - w‖

/-- Definitional unfolding of `scaArctanHorTaylor`. -/
theorem scaArctanHorTaylor_def (z : ℝ) (w q0 q : EuclideanSpace ℝ (Fin 2)) :
    scaArctanHorTaylor z w q0 q = Optimization.invArctanTaylor z ‖q0 - w‖ ‖q - w‖ := by
  rfl

/-- Explicit algebraic form of `scaArctanHorTaylor`. -/
theorem scaArctanHorTaylor_eq (z : ℝ) (w q0 q : EuclideanSpace ℝ (Fin 2)) :
    scaArctanHorTaylor z w q0 q =
      Real.arctan (z / ‖q0 - w‖) -
        (z / (‖q0 - w‖ ^ 2 + z ^ 2)) * (‖q - w‖ - ‖q0 - w‖) := by
  rw [scaArctanHorTaylor_def, Optimization.invArctanTaylor_def]

/-- Exact agreement of `scaArctanHorTaylor` at the expansion point `q0`. -/
@[simp, grind =]
theorem scaArctanHorTaylor_self (z : ℝ) (w q0 : EuclideanSpace ℝ (Fin 2)) :
    scaArctanHorTaylor z w q0 q0 = Real.arctan (z / ‖q0 - w‖) := by
  simp [scaArctanHorTaylor_def]

/-- Global first-order lower bound `(17d)` / `(20)`: for `0 < z`, `q0 ≠ w`, `q ≠ w`,
`scaArctanHorTaylor z w q0 q ≤ Real.arctan (z / ‖q - w‖)`. -/
theorem scaArctanHorTaylor_le_arctan {z : ℝ} (hz : 0 < z)
    {w q0 q : EuclideanSpace ℝ (Fin 2)} (hq0 : q0 ≠ w) (hq : q ≠ w) :
    scaArctanHorTaylor z w q0 q ≤ Real.arctan (z / ‖q - w‖) := by
  rw [scaArctanHorTaylor_def]
  exact Optimization.invArctanTaylor_le_arctan hz
    (norm_pos_iff.mpr (sub_ne_zero.mpr hq0)) (norm_pos_iff.mpr (sub_ne_zero.mpr hq))

/-- Elevation-angle lower bound from `scaArctanHorTaylor` (`(18c)` `\label{17cF5}` / `(20)`
`\label{F4}`). -/
theorem le_elevationAngle_of_le_scaArctanHorTaylor {z theta : ℝ} (hz : 0 < z)
    {w q0 q : EuclideanSpace ℝ (Fin 2)} (hq0 : q0 ≠ w) (hq : q ≠ w)
    (hle : theta ≤ (180 / Real.pi) * scaArctanHorTaylor z w q0 q) :
    theta ≤ elevationAngle z q w := by
  rw [elevationAngle_def]
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  exact hle.trans (mul_le_mul_of_nonneg_left (scaArctanHorTaylor_le_arctan hz hq0 hq) hpi)

/-- Concavity of `q ↦ scaArctanHorTaylor z w q0 q` for `0 ≤ z`. -/
theorem concaveOn_scaArctanHorTaylor {z : ℝ} (hz : 0 ≤ z)
    (w q0 : EuclideanSpace ℝ (Fin 2)) :
    ConcaveOn ℝ Set.univ (fun q : EuclideanSpace ℝ (Fin 2) ↦ scaArctanHorTaylor z w q0 q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt : a • x + b • y - w = a • (x - w) + b • (y - w) := by
    calc a • x + b • y - w
        = a • x + b • y - (a + b) • w := by rw [hab, one_smul]
      _ = a • (x - w) + b • (y - w) := by module
  have htri : ‖a • x + b • y - w‖ ≤ a * ‖x - w‖ + b * ‖y - w‖ := by
    rw [hpt]
    calc ‖a • (x - w) + b • (y - w)‖
        ≤ ‖a • (x - w)‖ + ‖b • (y - w)‖ := norm_add_le _ _
      _ = a * ‖x - w‖ + b * ‖y - w‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  set c : ℝ := z / (‖q0 - w‖ ^ 2 + z ^ 2)
  have hc : 0 ≤ c := div_nonneg hz (by positivity)
  have hmul := mul_le_mul_of_nonneg_left htri hc
  simp only [scaArctanHorTaylor_eq, smul_eq_mul]
  change a * (Real.arctan (z / ‖q0 - w‖) - c * (‖x - w‖ - ‖q0 - w‖)) +
      b * (Real.arctan (z / ‖q0 - w‖) - c * (‖y - w‖ - ‖q0 - w‖)) ≤
    Real.arctan (z / ‖q0 - w‖) - c * (‖a • x + b • y - w‖ - ‖q0 - w‖)
  linear_combination hmul + (Real.arctan (z / ‖q0 - w‖) + c * ‖q0 - w‖) * hab

/-- Convexity of the elevation-angle hypograph `{(θ, q) | θ ≤ (180/π) * scaArctanHorTaylor}` for
`0 ≤ z`. -/
theorem convex_hypograph_scaArctanHorTaylor {z : ℝ} (hz : 0 ≤ z)
    (w q0 : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ {p : ℝ × EuclideanSpace ℝ (Fin 2) |
      p.1 ≤ (180 / Real.pi) * scaArctanHorTaylor z w q0 p.2} := by
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  have hconc : ConcaveOn ℝ Set.univ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ (180 / Real.pi) * scaArctanHorTaylor z w q0 q) := by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hbase := (concaveOn_scaArctanHorTaylor hz w q0).2 hx hy ha hb hab
    simpa only [smul_eq_mul, mul_add, mul_left_comm] using mul_le_mul_of_nonneg_left hbase hpi
  exact Optimization.convex_hypograph_minorant hconc

/-- First-order Taylor tangent line `F_7^{(κ)}[n]` of `z ↦ arctan (z / r)` from `(24b)` / `(25b)`
(`\label{F08}`, `double.tex:727`). -/
noncomputable def scaF7 (r z0 z : ℝ) : ℝ :=
  Real.arctan (z0 / r) + r * (z - z0) / (r ^ 2 + z0 ^ 2)

/-- Definitional unfolding of `scaF7`. -/
theorem scaF7_def (r z0 z : ℝ) :
    scaF7 r z0 z = Real.arctan (z0 / r) + r * (z - z0) / (r ^ 2 + z0 ^ 2) := by
  rfl

/-- Exact agreement of `scaF7` at the expansion point `z0`. -/
@[simp, grind =]
theorem scaF7_self (r z0 : ℝ) :
    scaF7 r z0 z0 = Real.arctan (z0 / r) := by
  simp [scaF7_def]

/-- Derivative of `z ↦ Real.arctan (z / r)` for `r ≠ 0`. -/
theorem hasDerivAt_arctan_div_const {r : ℝ} (hr : r ≠ 0) (z : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan (x / r)) (r / (r ^ 2 + z ^ 2)) z := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / r) r⁻¹ z := by
    simpa using (hasDerivAt_id z).div_const r
  have harc := hdiv.arctan
  refine harc.congr_deriv ?_
  have hsum : r ^ 2 + z ^ 2 ≠ 0 := by
    have h1 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    positivity
  field_simp [hr, hsum]

/-- Strict concavity of `z ↦ Real.arctan (z / r)` on `[0, ∞)` for `0 < r`. -/
theorem strictConcaveOn_arctan_div_const {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ Real.arctan (z / r)) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · intro z _
    exact (hasDerivAt_arctan_div_const hr.ne' z).continuousAt.continuousWithinAt
  · rw [interior_Ici]
    intro z₁ hz₁ z₂ hz₂ hlt
    have hz₁_pos : 0 < z₁ := mem_Ioi.mp hz₁
    have hz₂_pos : 0 < z₂ := mem_Ioi.mp hz₂
    rw [(hasDerivAt_arctan_div_const hr.ne' z₁).deriv,
      (hasDerivAt_arctan_div_const hr.ne' z₂).deriv]
    have hden1 : 0 < r ^ 2 + z₁ ^ 2 := by positivity
    have hden2 : r ^ 2 + z₁ ^ 2 < r ^ 2 + z₂ ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left hr hden1 hden2

/-- Concavity of `z ↦ Real.arctan (z / r)` on `[0, ∞)` for `0 < r`. -/
theorem concaveOn_arctan_div_const {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ ↦ Real.arctan (z / r)) :=
  (strictConcaveOn_arctan_div_const hr).concaveOn

/-- Repaired upper tangent bound for `(24b)`: for `0 < r`, `0 ≤ z0`, `0 ≤ z`,
`Real.arctan (z / r) ≤ scaF7 r z0 z`. -/
theorem arctan_div_le_scaF7 {r z0 z : ℝ} (hr : 0 < r) (hz0 : 0 ≤ z0) (hz : 0 ≤ z) :
    Real.arctan (z / r) ≤ scaF7 r z0 z := by
  have htan := (concaveOn_arctan_div_const hr).le_add_mul_of_hasDerivAt
    (mem_Ici.mpr hz0) (mem_Ici.mpr hz) (hasDerivAt_arctan_div_const hr.ne' z0)
  rw [scaF7_def]
  have hid : r / (r ^ 2 + z0 ^ 2) * (z - z0) = r * (z - z0) / (r ^ 2 + z0 ^ 2) := by ring
  linarith

/-- Conservativeness of `(25b)` (`\label{F7}`, `double.tex:735`):
`(180 / π) * scaF7 ‖q - w‖ z0 z ≤ theta` implies `(16c)` (`\label{eq15cthetabd1}`,
`elevationAngle z q w ≤ theta`). -/
theorem elevationAngle_le_of_scaF7_le {z z0 theta : ℝ} {q w : EuclideanSpace ℝ (Fin 2)}
    (hq : q ≠ w) (hz0 : 0 ≤ z0) (hz : 0 ≤ z)
    (hle : (180 / Real.pi) * scaF7 ‖q - w‖ z0 z ≤ theta) :
    elevationAngle z q w ≤ theta := by
  rw [elevationAngle_def]
  have hr : 0 < ‖q - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hpi : 0 ≤ 180 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
  exact (mul_le_mul_of_nonneg_left (arctan_div_le_scaF7 hr hz0 hz) hpi).trans hle

/-! ### 5. Conservative Reformulation Lemmas for `(9)` and `(4)` -/

private lemma nlosProb_antitone_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Antitone (nlosProb a b) := by
  intro t₁ t₂ ht
  rw [nlosProb_def, nlosProb_def, losProb_def, losProb_def]
  have hpos : 0 < 1 + a * Real.exp (-b * (t₂ - a)) := by positivity
  have hexp : Real.exp (-b * (t₂ - a)) ≤ Real.exp (-b * (t₁ - a)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hinv :
      (1 + a * Real.exp (-b * (t₁ - a)))⁻¹ ≤ (1 + a * Real.exp (-b * (t₂ - a)))⁻¹ :=
    inv_anti₀ hpos (by linarith [mul_le_mul_of_nonneg_left hexp ha])
  linarith

/-- Conservativeness of `(16a)`–`(16f)` for the primary-user interference constraint `(9)`. -/
theorem interference_le_of_slacks {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) (ha : 0 < sys.a) (hb : 0 ≤ sys.b) (hg : 0 ≤ sys.gamma)
    (hm : 0 ≤ sys.mu) (hpB : 0 ≤ s.pB n)
    {pL pN tDL tDN phiBD : ℝ}
    (hpL : 0 < pL) (hpN : 0 < pN) (htDL : 0 < tDL) (htDN : 0 < tDN)
    (h15a :
      s.pB n * sys.gamma / (pL * tDL) + s.pB n * sys.gamma * sys.mu / (pN * tDN) ≤
        sys.gammaThresh)
    (h15b : pL ≤ 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * s.thetaBD n))
    (h15c : elevationAngle (s.zB n) (s.qB n) sys.wD ≤ s.thetaBD n)
    (h15d : pN ≤ 1 + sys.a⁻¹ * Real.exp (-sys.a * sys.b) * Real.exp (sys.b * phiBD))
    (h15e : phiBD ≤ elevationAngle (s.zB n) (s.qB n) sys.wD)
    (h15fL : tDL ≤ (‖s.qB n - sys.wD‖ ^ 2 + s.zB n ^ 2) ^ (sys.alphaL / 2))
    (h15fN : tDN ≤ (‖s.qB n - sys.wD‖ ^ 2 + s.zB n ^ 2) ^ (sys.alphaN / 2)) :
    interferenceAtPU sys s n ≤ sys.gammaThresh := by
  rw [interferenceAtPU_def]
  set d := dist3D (s.zB n) (s.qB n) sys.wD
  have hlos_le : losProb sys.a sys.b (s.thetaBD n) ≤ pL⁻¹ := by
    rw [losProb_eq_inv]
    exact inv_anti₀ hpL h15b
  have hnlos_le : nlosProb sys.a sys.b (s.thetaBD n) ≤ pN⁻¹ := by
    have hphi_le : phiBD ≤ s.thetaBD n := h15e.trans h15c
    have hmono := nlosProb_antitone_of_nonneg ha.le hb hphi_le
    have hinv : nlosProb sys.a sys.b phiBD ≤ pN⁻¹ := by
      rw [nlosProb_eq_inv ha]
      exact inv_anti₀ hpN h15d
    exact hmono.trans hinv
  have hdL_le : (d ^ sys.alphaL)⁻¹ ≤ tDL⁻¹ := by
    rw [dist3D_rpow_eq]
    exact inv_anti₀ htDL h15fL
  have hdN_le : (d ^ sys.alphaN)⁻¹ ≤ tDN⁻¹ := by
    rw [dist3D_rpow_eq]
    exact inv_anti₀ htDN h15fN
  have hL_term :
      losProb sys.a sys.b (s.thetaBD n) * (s.pB n * sys.gamma / d ^ sys.alphaL) ≤
        s.pB n * sys.gamma / (pL * tDL) := by
    have h1 :
        losProb sys.a sys.b (s.thetaBD n) * (d ^ sys.alphaL)⁻¹ ≤ pL⁻¹ * tDL⁻¹ :=
      mul_le_mul hlos_le hdL_le (inv_nonneg.mpr (Real.rpow_nonneg (dist3D_nonneg _ _ _) _))
        (inv_nonneg.mpr hpL.le)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hpB hg)
    convert h2 using 1 <;> ring
  have hN_term :
      nlosProb sys.a sys.b (s.thetaBD n) * (s.pB n * sys.gamma * sys.mu / d ^ sys.alphaN) ≤
        s.pB n * sys.gamma * sys.mu / (pN * tDN) := by
    have h1 :
        nlosProb sys.a sys.b (s.thetaBD n) * (d ^ sys.alphaN)⁻¹ ≤ pN⁻¹ * tDN⁻¹ :=
      mul_le_mul hnlos_le hdN_le (inv_nonneg.mpr (Real.rpow_nonneg (dist3D_nonneg _ _ _) _))
        (inv_nonneg.mpr hpN.le)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (mul_nonneg hpB hg) hm)
    convert h2 using 1 <;> ring
  linarith

/-- Conservativeness of `(19b)`–`(19d)` and `(21)` for `slotRateLB` (when
`theta ≤ s.thetaBU r n`), usable whenever
`s.thetaBU r n = elevationAngle (s.zB n) (s.qB n) (sys.wU r)`. -/
theorem rateSlackTaylor_le_slotRateLB_of_le {R : ℕ} (sys : SystemParams R)
    (s : CRNState sys.N R) (r : Fin R) (n : Fin sys.N)
    (ha : 0 ≤ sys.a) (hb : 0 ≤ sys.b) (hg : 0 ≤ sys.gamma) (hpB : 0 ≤ s.pB n)
    (hd : 0 < dist3D (s.zB n) (s.qB n) (sys.wU r))
    {x0 t0 x t theta : ℝ} (hx0 : 0 < x0) (ht0 : 0 < t0) (hx : 0 < x) (ht : 0 < t)
    (h19b : 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * theta) ≤ x)
    (htheta_le : theta ≤ s.thetaBU r n)
    (h19d : (‖s.qB n - sys.wU r‖ ^ 2 + s.zB n ^ 2) ^ (sys.alphaL / 2) ≤ t) :
    rateSlackTaylor (s.pB n * sys.gamma) x0 t0 x t ≤ slotRateLB sys s r n := by
  have hP : 0 ≤ s.pB n * sys.gamma := mul_nonneg hpB hg
  set xAct := 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * s.thetaBU r n)
  set tAct := dist3D (s.zB n) (s.qB n) (sys.wU r) ^ sys.alphaL
  have hxAct_pos : 0 < xAct := by positivity
  have htAct_pos : 0 < tAct := Real.rpow_pos_of_pos hd _
  have hxAct_le : xAct ≤ x := by
    have hexp : Real.exp (-sys.b * s.thetaBU r n) ≤ Real.exp (-sys.b * theta) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hcoeff : 0 ≤ sys.a * Real.exp (sys.a * sys.b) := by positivity
    have hmul :
        sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * s.thetaBU r n) ≤
          sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * theta) :=
      mul_le_mul_of_nonneg_left hexp hcoeff
    linarith
  have htAct_le : tAct ≤ t := by
    dsimp only [tAct]
    rwa [dist3D_rpow_eq]
  have h1 := rateSlackTaylor_le hP hx0 ht0 hx ht
  have h2 := logRateKernel_antitone_right hP hx.le htAct_pos htAct_le
  have h3 := logRateKernel_antitone_left hP htAct_pos.le hxAct_pos hxAct_le
  have heq : logRateKernel (s.pB n * sys.gamma) xAct tAct = slotRateLB sys s r n := by
    rw [slotRateLB_def, losProb_eq_inv, losRate_def, logRateKernel_def, one_div]
  exact h1.trans (h2.trans (h3.trans_eq heq))

/-- Conservativeness of `(19b)`–`(19d)` + `(1a)` + `(21)` for `slotRateLB`: from `(19b)`,
`(19c)`, `(19d)` and exact elevation consistency `(1a)`, `rateSlackTaylor ≤ slotRateLB`. -/
theorem rateSlackTaylor_le_slotRateLB {R : ℕ} (sys : SystemParams R)
    (s : CRNState sys.N R) (r : Fin R) (n : Fin sys.N)
    (ha : 0 ≤ sys.a) (hb : 0 ≤ sys.b) (hg : 0 ≤ sys.gamma) (hpB : 0 ≤ s.pB n)
    (hd : 0 < dist3D (s.zB n) (s.qB n) (sys.wU r))
    {x0 t0 x t theta : ℝ} (hx0 : 0 < x0) (ht0 : 0 < t0) (hx : 0 < x) (ht : 0 < t)
    (h19b : 1 + sys.a * Real.exp (sys.a * sys.b) * Real.exp (-sys.b * theta) ≤ x)
    (h19c : theta ≤ elevationAngle (s.zB n) (s.qB n) (sys.wU r))
    (htheta_eq : s.thetaBU r n = elevationAngle (s.zB n) (s.qB n) (sys.wU r))
    (h19d : (‖s.qB n - sys.wU r‖ ^ 2 + s.zB n ^ 2) ^ (sys.alphaL / 2) ≤ t) :
    rateSlackTaylor (s.pB n * sys.gamma) x0 t0 x t ≤ slotRateLB sys s r n :=
  rateSlackTaylor_le_slotRateLB_of_le sys s r n ha hb hg hpB hd hx0 ht0 hx ht h19b
    (htheta_eq ▸ h19c) h19d

/-! ### 6. Non-Vacuity and Strict-Gap Witness on Table II -/

/-- Non-vacuity and strict-gap witness verifying the SCA inequalities on `table1Params` and
`table1HoverState`. -/
theorem scaInequalities_witness :
    let n0 : Fin table1Params.N := ⟨0, table1Params_physical.one_le_N⟩
    let q0 := table1HoverState.qB n0
    let z0 := table1HoverState.zB n0
    let x0 := 1 + table1Params.a * Real.exp (table1Params.a * table1Params.b) *
      Real.exp (-table1Params.b * table1HoverState.thetaBU 0 n0)
    let t0 := dist3D z0 q0 (table1Params.wU 0) ^ table1Params.alphaL
    canonicalLambdaB table1Params 0 = 1 ∧
      lambdaScaRHS table1Params.v0 1 2 0 0 <
        2 ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / table1Params.v0 ^ 2 ∧
      scaF1 table1Params.b 0 1 < Real.exp (-table1Params.b * 1) ∧
      scaF2Corr table1Params.b 0 1 < Real.exp (table1Params.b * 1) ∧
      scaF3Corr table1Params.alphaL table1Params.wD z0 q0 !₂[337, 187] ≤
        (‖!₂[337, 187] - table1Params.wD‖ ^ 2 + z0 ^ 2) ^ (table1Params.alphaL / 2) ∧
      scaF6 table1Params.alphaL 10 z0 60 ≤
        ((10 : ℝ) ^ 2 + 60 ^ 2) ^ (table1Params.alphaL / 2) ∧
      scaArctanHorTaylor z0 table1Params.wD q0 q0 ≤ Real.arctan (z0 / ‖q0 - table1Params.wD‖) ∧
      Real.arctan ((60 : ℝ) / 10) ≤ scaF7 10 30 60 ∧
      interferenceAtPU table1Params table1HoverState n0 ≤ table1Params.gammaThresh ∧
      rateSlackTaylor (table1HoverState.pB n0 * table1Params.gamma) x0 t0 x0 t0 ≤
        slotRateLB table1Params table1HoverState 0 n0 := by
  intro n0 q0 z0 x0 t0
  have hz0_pos : 0 < z0 := lt_of_lt_of_le table1Params_physical.hMin_pos
    (table1HoverState_feasible.zB_ge_hMin n0)
  refine ⟨canonicalLambdaB_zero table1Params, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lambdaScaRHS_def]
    simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, inner_zero_left, mul_zero]
    norm_num
  · have hstrict : (0 : ℝ) < Real.exp (-table1Params.b * 1) - scaF1 table1Params.b 0 1 := by
      rw [scaF1_eq]
      simp only [mul_zero, Real.exp_zero, sub_zero, mul_one]
      have hne : -table1Params.b ≠ 0 := neg_ne_zero.mpr table1Params_physical.b_pos.ne'
      have hexp := Real.add_one_lt_exp hne
      linarith
    linarith
  · have hstrict :
        (0 : ℝ) < Real.exp (table1Params.b * 1) - scaF2Corr table1Params.b 0 1 := by
      rw [scaF2Corr_eq]
      simp only [mul_zero, Real.exp_zero, mul_one, sub_zero]
      have hne : table1Params.b ≠ 0 := table1Params_physical.b_pos.ne'
      have hexp := Real.add_one_lt_exp hne
      linarith
    linarith
  · exact scaF3Corr_le table1Params_physical.one_le_alphaL table1Params.wD z0 q0 _
  · exact scaF6_le table1Params_physical.one_le_alphaL 10 z0 60
  · exact scaArctanHorTaylor_le_arctan hz0_pos
      (table1HoverState_avoids_users.ne_wD n0) (table1HoverState_avoids_users.ne_wD n0)
  · exact arctan_div_le_scaF7 (by norm_num) (by norm_num) (by norm_num)
  · refine interference_le_of_slacks table1Params table1HoverState n0
      table1Params_physical.a_pos table1Params_physical.b_pos.le
      table1Params_physical.gamma_nonneg table1Params_physical.mu_nonneg
      (table1HoverState_feasible.pB_nonneg n0)
      (pL := (losProb table1Params.a table1Params.b (table1HoverState.thetaBD n0))⁻¹)
      (pN := (nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n0))⁻¹)
      (tDL := dist3D z0 q0 table1Params.wD ^ table1Params.alphaL)
      (tDN := dist3D z0 q0 table1Params.wD ^ table1Params.alphaN)
      (phiBD := table1HoverState.thetaBD n0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact inv_pos.mpr (losProb_pos table1Params_physical.a_pos.le)
    · exact inv_pos.mpr (nlosProb_pos table1Params_physical.a_pos)
    · exact Real.rpow_pos_of_pos (dist3D_pos_of_z_pos hz0_pos _ _) _
    · exact Real.rpow_pos_of_pos (dist3D_pos_of_z_pos hz0_pos _ _) _
    · have hinterf := table1HoverState_feasible.interference_le n0
      rw [interferenceAtPU_def] at hinterf
      have heq :
          table1HoverState.pB n0 * table1Params.gamma /
              ((losProb table1Params.a table1Params.b (table1HoverState.thetaBD n0))⁻¹ *
                dist3D z0 q0 table1Params.wD ^ table1Params.alphaL) +
            table1HoverState.pB n0 * table1Params.gamma * table1Params.mu /
              ((nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n0))⁻¹ *
                dist3D z0 q0 table1Params.wD ^ table1Params.alphaN) =
            losProb table1Params.a table1Params.b (table1HoverState.thetaBD n0) *
                (table1HoverState.pB n0 * table1Params.gamma /
                  dist3D z0 q0 table1Params.wD ^ table1Params.alphaL) +
              nlosProb table1Params.a table1Params.b (table1HoverState.thetaBD n0) *
                (table1HoverState.pB n0 * table1Params.gamma * table1Params.mu /
                  dist3D z0 q0 table1Params.wD ^ table1Params.alphaN) := by
        simp only [div_eq_mul_inv, mul_inv, inv_inv]
        ring
      exact heq.le.trans hinterf
    · rw [losProb_eq_inv, inv_inv]
    · exact (table1HoverState_feasible.thetaBD_eq n0).ge
    · rw [nlosProb_eq_inv table1Params_physical.a_pos, inv_inv]
    · exact (table1HoverState_feasible.thetaBD_eq n0).le
    · rw [dist3D_rpow_eq]
    · rw [dist3D_rpow_eq]
  · have ha := table1Params_physical.a_pos.le
    have hx0 : 0 < x0 := by
      dsimp only [x0]
      positivity
    have ht0 : 0 < t0 := Real.rpow_pos_of_pos (dist3D_pos_of_z_pos hz0_pos _ _) _
    exact rateSlackTaylor_le_slotRateLB table1Params table1HoverState 0 n0
      ha table1Params_physical.b_pos.le table1Params_physical.gamma_nonneg
      (table1HoverState_feasible.pB_nonneg n0) (dist3D_pos_of_z_pos hz0_pos _ _)
      hx0 ht0 hx0 ht0
      (theta := table1HoverState.thetaBU 0 n0)
      le_rfl
      (table1HoverState_feasible.thetaBU_eq 0 n0).le
      (table1HoverState_feasible.thetaBU_eq 0 n0)
      (dist3D_rpow_eq _ _ _ _).symm.le

end Papers.arxiv_2406_01313
