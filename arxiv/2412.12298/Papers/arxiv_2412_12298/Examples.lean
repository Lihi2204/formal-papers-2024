module

/- Source paper attribution (adapted work):
Adapted from Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova,
"A Novel Route to Oscillations via non-central SNICeroclinic Bifurcation: Unfolding the
Separatrix Loop Between a Saddle-Node and a Saddle", arXiv:2412.12298
(https://arxiv.org/abs/2412.12298; SIAM J. Appl. Dyn. Syst., DOI: 10.1137/24m1719438).
Copyright © 2024–2026 Kateryna Nechyporenko, Peter Ashwin, and Krasimira Tsaneva-Atanasova.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
This Lean 4 formalization is an AI-generated adapted work, provided without warranties
(see Section 5 of CC BY 4.0), and does not imply endorsement by the original authors. -/

public import Papers.arxiv_2412_12298.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Motivating Examples of Non-Central SNICeroclinic Loops

Formalization of the two planar vector-field examples of non-central SNICeroclinic loops from
Nechyporenko, Ashwin, and Tsaneva-Atanasova, *A Novel Route to Oscillations via non-central
SNICeroclinic Bifurcation: Unfolding the Separatrix Loop Between a Saddle-Node and a Saddle*
(arXiv:2412.12298, Section 2):

1. The polynomial fast-slow system (`\label{eq:poly}`), including its critical-manifold folds,
   drop points, unique singular-limit tangency parameters `(2 / 9, 1, -8 / 9)`, explicit
   Jacobians at `pq₁ = (-2, -2)` and `p₂ = (2, 2)`, non-vanishing quadratic center coefficient
   `104 / 3 * ε`, planar saddle-node (`H1`) and hyperbolic saddle (`H2`) verifications, Type I
   classification, and concrete parameter specializations at `ε = 1` and `ε = 1 / 100`.
2. The GTPase activation model (`\label{eq:GTPase}`), including rest-length and Hill-feedback
   positivity bounds, `C^∞` smoothness, Intermediate Value Theorem equilibrium existence (for
   general admissible parameters and for the Table 2 parameter values), and the time-reversal
   Type IV ↔ Type I bridge.

## Main declarations

- **Polynomial fast-slow system (Section 2.1)**: `polySlowFastF`, `polySlowFastG`,
  `polySlowFastField`, `contDiff_polySlowFastField`, `polySlowFast_folds_iff`,
  `polySlowFast_foldPoints`, `polySlowFast_dropPoints_iff`, `polySlowFast_singular_params_iff`,
  `polySlowFast_erratum_inconsistent_nullcline`, `polySlowFast_eq_zero_pq1`,
  `polySlowFast_eq_zero_p2`, `hasFDerivAt_polySlowFastField_pq1`,
  `hasFDerivAt_polySlowFastField_p2`, `polySlowFast_pq1_quadratic_pairing`,
  `polySlowFast_pq1_hasNonzeroQuadraticCenter`, `polySlowFast_pq1_isPlanarSaddleNode`,
  `polySlowFast_p2_isPlanarHyperbolicSaddle`, `polySlowFast_singular_eps_one`,
  `polySlowFast_singular_eps_hundredth`.
- **GTPase activation model (Section 2.2)**: `gtpaseRestLength`, `gtpaseHill`, `gtpaseField`,
  `gtpaseTable2Field`, `sub_le_gtpaseRestLength_of_nonneg`, `gtpaseRestLength_pos_of_nonneg`,
  `gtpaseHill_denom_pos`, `gtpaseField_contDiffAt`, `gtpaseField_contDiffAt_of_even`,
  `gtpaseField_contDiffOn`, `gtpase_exists_equilibrium`, `gtpaseTable2_exists_equilibrium`,
  `gtpaseTable2_exists_localFlow`, `gtpase_time_reversal_typeIV_to_typeI`,
  `gtpase_time_reversal_typeIV_iff_typeI`.

## Source correspondence

Corresponds to `main-rev.tex`:
- Section 2.1 (`\label{eq:poly}`): `polySlowFastF`, `polySlowFastG`, `polySlowFastField`,
  `contDiff_polySlowFastField`, `polySlowFast_folds_iff`, `polySlowFast_foldPoints`,
  `polySlowFast_dropPoints_iff`, `polySlowFast_singular_params_iff`,
  `polySlowFast_erratum_inconsistent_nullcline`, `polySlowFast_eq_zero_pq1`,
  `polySlowFast_eq_zero_p2`, `hasFDerivAt_polySlowFastField_pq1`,
  `hasFDerivAt_polySlowFastField_p2`, `polySlowFast_pq1_quadratic_pairing`,
  `polySlowFast_pq1_hasNonzeroQuadraticCenter`, `polySlowFast_pq1_isPlanarSaddleNode`,
  `polySlowFast_p2_isPlanarHyperbolicSaddle`, `polySlowFast_singular_eps_one`,
  `polySlowFast_singular_eps_hundredth`.
- Section 2.2 (`\label{sec:gtp}`, `\label{eq:GTPase}`, `\label{tab:gtp_par}`):
  `gtpaseRestLength`, `gtpaseHill`, `gtpaseField`, `gtpaseTable2Field`,
  `sub_le_gtpaseRestLength_of_nonneg`, `gtpaseRestLength_pos_of_nonneg`, `gtpaseHill_denom_pos`,
  `gtpaseField_contDiffAt`, `gtpaseField_contDiffAt_of_even`, `gtpaseField_contDiffOn`,
  `gtpase_exists_equilibrium`, `gtpaseTable2_exists_equilibrium`,
  `gtpaseTable2_exists_localFlow`, `gtpase_time_reversal_typeIV_to_typeI`,
  `gtpase_time_reversal_typeIV_iff_typeI`.

## Formalization notes

In Section 2.1 (`main-rev.tex`, line 113), the two equations for
the `x`-nullcline passing through `(-2, -2)` and `(2, 2)` are misprinted as
`-2 = 4a + 3b + c` and `2 = 4a + 3b + c`, which admit no simultaneous real solution
(`polySlowFast_erratum_inconsistent_nullcline`). Evaluating `y = a x² + b x + c` at `(-2, -2)`
and `(2, 2)` yields `4a - 2b + c = -2` and `4a + 2b + c = 2`, which together with tangency
`-4a + b = 1 / 9` uniquely determine `(a, b, c) = (2 / 9, 1, -8 / 9)`
(`polySlowFast_singular_params_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2412_12298

open Filter Function Set Topology
open scoped InnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Planar calculus and inner-product helpers -/
section PlanarHelpers

private noncomputable def proj0 : E₂ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
private noncomputable def proj1 : E₂ →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma proj0_apply (v : E₂) : proj0 v = v 0 := rfl
private lemma proj1_apply (v : E₂) : proj1 v = v 1 := rfl

private lemma inner_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪vec2 x₁ y₁, vec2 x₂ y₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma mat2x2CLM_adjoint (a b c d : ℝ) :
    (mat2x2CLM a b c d).adjoint = mat2x2CLM a c b d := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← vec2_eta u, ← vec2_eta v]
  simp only [mat2x2CLM_apply, inner_vec2, vec2_apply_zero, vec2_apply_one]
  ring

private lemma hasFDerivAt_vec2 {g₁ g₂ : E₂ → ℝ} {d₁ d₂ : E₂ →L[ℝ] ℝ} {z : E₂}
    (hg₁ : HasFDerivAt g₁ d₁ z) (hg₂ : HasFDerivAt g₂ d₂ z) :
    HasFDerivAt (fun v ↦ vec2 (g₁ v) (g₂ v))
      (mat2x2CLM (d₁ (vec2 1 0)) (d₁ (vec2 0 1)) (d₂ (vec2 1 0)) (d₂ (vec2 0 1))) z := by
  have hfun : (fun v ↦ vec2 (g₁ v) (g₂ v)) =
      fun v ↦ g₁ v • vec2 1 0 + g₂ v • vec2 0 1 := by
    ext v i; fin_cases i <;> simp
  have hop : d₁.smulRight (vec2 1 0) + d₂.smulRight (vec2 0 1) =
      mat2x2CLM (d₁ (vec2 1 0)) (d₁ (vec2 0 1)) (d₂ (vec2 1 0)) (d₂ (vec2 0 1)) := by
    ext h i
    have heta : h = h 0 • vec2 1 0 + h 1 • vec2 0 1 := by
      ext j; fin_cases j <;> simp
    have hd₁ : d₁ h = d₁ (vec2 1 0) * h 0 + d₁ (vec2 0 1) * h 1 := by
      calc d₁ h = d₁ (h 0 • vec2 1 0 + h 1 • vec2 0 1) := congrArg d₁ heta
        _ = h 0 * d₁ (vec2 1 0) + h 1 * d₁ (vec2 0 1) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = d₁ (vec2 1 0) * h 0 + d₁ (vec2 0 1) * h 1 := by ring
    have hd₂ : d₂ h = d₂ (vec2 1 0) * h 0 + d₂ (vec2 0 1) * h 1 := by
      calc d₂ h = d₂ (h 0 • vec2 1 0 + h 1 • vec2 0 1) := congrArg d₂ heta
        _ = h 0 * d₂ (vec2 1 0) + h 1 * d₂ (vec2 0 1) := by
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = d₂ (vec2 1 0) * h 0 + d₂ (vec2 0 1) * h 1 := by ring
    fin_cases i <;> simp [hd₁, hd₂, mat2x2CLM_apply]
  rw [hfun, ← hop]
  exact (hg₁.smul_const (vec2 1 0)).add (hg₂.smul_const (vec2 0 1))

private lemma vec2_ne_zero_of_left {x y : ℝ} (hx : x ≠ 0) : vec2 x y ≠ 0 := by
  intro h
  rw [← vec2_zero, vec2_ext_iff] at h
  exact hx h.1

end PlanarHelpers

/-! ### Section 2.1: Polynomial fast-slow system (`eq:poly`) -/
section PolynomialFastSlow

/-- Cubic fast-variable function `f(y) = y³ - 3y` of the polynomial fast-slow system. -/
def polySlowFastF (y : ℝ) : ℝ := y ^ 3 - 3 * y

lemma polySlowFastF_def (y : ℝ) : polySlowFastF y = y ^ 3 - 3 * y := rfl

/-- Quadratic slow-variable function `g(x) = a x² + b x + c` of the polynomial fast-slow
system. -/
def polySlowFastG (a b c x : ℝ) : ℝ := a * x ^ 2 + b * x + c

lemma polySlowFastG_def (a b c x : ℝ) : polySlowFastG a b c x = a * x ^ 2 + b * x + c := rfl

/-- Planar polynomial fast-slow vector field `(ε (g(x) - y), x - f(y))` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polySlowFastField (ε a b c : ℝ) (v : E₂) : E₂ :=
  vec2 (ε * (polySlowFastG a b c (v 0) - v 1)) (v 0 - polySlowFastF (v 1))

lemma polySlowFastField_def (ε a b c : ℝ) (v : E₂) : polySlowFastField ε a b c v =
    vec2 (ε * (polySlowFastG a b c (v 0) - v 1)) (v 0 - polySlowFastF (v 1)) := rfl

@[simp] theorem polySlowFastField_apply_zero (ε a b c : ℝ) (v : E₂) :
    polySlowFastField ε a b c v 0 = ε * (polySlowFastG a b c (v 0) - v 1) := rfl

@[simp] theorem polySlowFastField_apply_one (ε a b c : ℝ) (v : E₂) :
    polySlowFastField ε a b c v 1 = v 0 - polySlowFastF (v 1) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `polySlowFastField ε a b c`. -/
theorem contDiff_polySlowFastField (ε a b c : ℝ) :
    ContDiff ℝ ⊤ (polySlowFastField ε a b c) := by
  have hg : ContDiff ℝ ⊤ (fun v : E₂ ↦ ε * (polySlowFastG a b c (v 0) - v 1)) :=
    contDiff_const.mul
      (((contDiff_const.mul (proj0.contDiff.pow 2)).add
        (contDiff_const.mul proj0.contDiff)).add contDiff_const |>.sub proj1.contDiff)
  have hf : ContDiff ℝ ⊤ (fun v : E₂ ↦ v 0 - polySlowFastF (v 1)) :=
    proj0.contDiff.sub ((proj1.contDiff.pow 3).sub (contDiff_const.mul proj1.contDiff))
  exact contDiff_vec2 hg hf

private lemma hasDerivAt_polySlowFastF (y : ℝ) :
    HasDerivAt polySlowFastF (3 * y ^ 2 - 3) y := by
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * y ^ 2) y := by
    simpa using hasDerivAt_pow 3 y
  have hlin : HasDerivAt (fun t : ℝ ↦ 3 * t) 3 y := by
    simpa using (hasDerivAt_id y).const_mul 3
  exact hpow.sub hlin

private lemma hasDerivAt_polySlowFastG (a b c x : ℝ) :
    HasDerivAt (polySlowFastG a b c) (2 * a * x + b) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ a * t ^ 2) (2 * a * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul a) using 1; ring
  have hlin : HasDerivAt (fun t : ℝ ↦ b * t) b x := by
    simpa using (hasDerivAt_id x).const_mul b
  exact (hsq.add hlin).add_const c

/-- Critical-manifold folds of `x = f(y) = y³ - 3y` occur precisely at `y = 1` and `y = -1`
(corresponding to fold points `(-2, 1)` and `(2, -1)`). -/
theorem polySlowFast_folds_iff (y : ℝ) :
    deriv polySlowFastF y = 0 ↔ y = 1 ∨ y = -1 := by
  rw [(hasDerivAt_polySlowFastF y).deriv]
  have hfac : 3 * y ^ 2 - 3 = 3 * ((y - 1) * (y + 1)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  constructor
  · rintro (h3 | h1 | hneg1)
    · norm_num at h3
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · right; left; norm_num
    · right; right; norm_num

/-- Values of `polySlowFastF` at the two fold coordinates `y = 1` and `y = -1`, locating the fold
points `(-2, 1)` and `(2, -1)` on the critical manifold `x = f(y)`. -/
theorem polySlowFast_foldPoints : polySlowFastF 1 = -2 ∧ polySlowFastF (-1) = 2 := by
  simp only [polySlowFastF_def]
  constructor <;> norm_num

/-- Drop points on the critical manifold `x = f(y)` from the folds `(-2, 1)` and `(2, -1)`:
`f(y) = -2 ↔ y = 1 ∨ y = -2` (giving `pq₁ = (-2, -2)`) and `f(y) = 2 ↔ y = -1 ∨ y = 2`
(giving `p₂ = (2, 2)`). -/
theorem polySlowFast_dropPoints_iff (y : ℝ) :
    (polySlowFastF y = -2 ↔ y = 1 ∨ y = -2) ∧ (polySlowFastF y = 2 ↔ y = -1 ∨ y = 2) := by
  constructor
  · have hfac : polySlowFastF y - (-2) = (y - 1) ^ 2 * (y + 2) := by
      rw [polySlowFastF_def]; ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, add_eq_zero_iff_eq_neg]
  · have hfac : polySlowFastF y - 2 = (y + 1) ^ 2 * (y - 2) := by
      rw [polySlowFastF_def]; ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, sq_eq_zero_iff, add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- Characterization of the singular-limit parameters `(a, b, c) = (2 / 9, 1, -8 / 9)` by the
nullcline intersection constraints at `(-2, -2)` and `(2, 2)` together with nullcline tangency
at `(-2, -2)`. -/
theorem polySlowFast_singular_params_iff (a b c : ℝ) :
    polySlowFastG a b c (-2) = -2 ∧ polySlowFastG a b c 2 = 2 ∧
      deriv (polySlowFastG a b c) (-2) = 1 / 9 ↔
        a = 2 / 9 ∧ b = 1 ∧ c = -8 / 9 := by
  rw [(hasDerivAt_polySlowFastG a b c (-2)).deriv, polySlowFastG_def, polySlowFastG_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Vector-field characterization for `ε ≠ 0`: `(-2, -2)` and `(2, 2)` are equilibria of
`polySlowFastField ε a b c` with nullcline tangency `deriv (polySlowFastG a b c) (-2) = 1 / 9`
if and only if `(a, b, c) = (2 / 9, 1, -8 / 9)`. -/
theorem polySlowFast_singular_equilibria_iff {ε : ℝ} (hε : ε ≠ 0) (a b c : ℝ) :
    polySlowFastField ε a b c (vec2 (-2) (-2)) = 0 ∧
      polySlowFastField ε a b c (vec2 2 2) = 0 ∧
      deriv (polySlowFastG a b c) (-2) = 1 / 9 ↔
        a = 2 / 9 ∧ b = 1 ∧ c = -8 / 9 := by
  have hpq1 : polySlowFastField ε a b c (vec2 (-2) (-2)) = 0 ↔ polySlowFastG a b c (-2) = -2 := by
    rw [← vec2_zero, polySlowFastField_def, vec2_ext_iff]
    simp only [vec2_apply_zero, vec2_apply_one, polySlowFastF_def, mul_eq_zero, hε, false_or,
      sub_eq_zero]
    norm_num
  have hp2 : polySlowFastField ε a b c (vec2 2 2) = 0 ↔ polySlowFastG a b c 2 = 2 := by
    rw [← vec2_zero, polySlowFastField_def, vec2_ext_iff]
    simp only [vec2_apply_zero, vec2_apply_one, polySlowFastF_def, mul_eq_zero, hε, false_or,
      sub_eq_zero]
    norm_num
  rw [hpq1, hp2]
  exact polySlowFast_singular_params_iff a b c

/-- Source erratum witness (Section 2.1, line 113): no `(a, b, c) : ℝ × ℝ × ℝ` satisfies the
misprinted nullcline equations `-2 = 4a + 3b + c` and `2 = 4a + 3b + c`. -/
theorem polySlowFast_erratum_inconsistent_nullcline :
    ¬ ∃ a b c : ℝ, (-2 : ℝ) = 4 * a + 3 * b + c ∧ (2 : ℝ) = 4 * a + 3 * b + c := by
  rintro ⟨a, b, c, h1, h2⟩
  linarith

/-- At the singular-limit parameters `(2 / 9, 1, -8 / 9)`, `pq₁ = (-2, -2)` is an equilibrium of
`polySlowFastField ε (2 / 9) 1 (-8 / 9)` for all `ε : ℝ`. -/
theorem polySlowFast_eq_zero_pq1 (ε : ℝ) :
    polySlowFastField ε (2 / 9) 1 (-8 / 9) (vec2 (-2) (-2)) = 0 := by
  rw [← vec2_zero]
  apply vec2_ext
  · simp [polySlowFastG_def]; norm_num
  · simp [polySlowFastF_def]; norm_num

/-- At the singular-limit parameters `(2 / 9, 1, -8 / 9)`, `p₂ = (2, 2)` is an equilibrium of
`polySlowFastField ε (2 / 9) 1 (-8 / 9)` for all `ε : ℝ`. -/
theorem polySlowFast_eq_zero_p2 (ε : ℝ) :
    polySlowFastField ε (2 / 9) 1 (-8 / 9) (vec2 2 2) = 0 := by
  rw [← vec2_zero]
  apply vec2_ext
  · simp [polySlowFastG_def]; norm_num
  · simp [polySlowFastF_def]; norm_num

private lemma hasFDerivAt_polySlowFastField (ε a b c : ℝ) (z : E₂) :
    HasFDerivAt (polySlowFastField ε a b c)
      (mat2x2CLM (ε * (2 * a * z 0 + b)) (-ε) 1 (-(3 * z 1 ^ 2 - 3))) z := by
  have hp0 : HasFDerivAt (fun v : E₂ ↦ v 0) proj0 z := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : E₂ ↦ v 1) proj1 z := proj1.hasFDerivAt
  have hg₀ : HasFDerivAt (fun v : E₂ ↦ polySlowFastG a b c (v 0))
      ((2 * a * z 0 + b) • proj0) z := by
    simpa only [Function.comp_def] using
      (hasDerivAt_polySlowFastG a b c (z 0)).comp_hasFDerivAt z hp0
  have hg : HasFDerivAt (fun v : E₂ ↦ ε * (polySlowFastG a b c (v 0) - v 1))
      (ε • ((2 * a * z 0 + b) • proj0 - proj1)) z :=
    (hg₀.fun_sub hp1).const_mul ε
  have hf₀ : HasFDerivAt (fun v : E₂ ↦ polySlowFastF (v 1)) ((3 * z 1 ^ 2 - 3) • proj1) z := by
    simpa only [Function.comp_def] using
      (hasDerivAt_polySlowFastF (z 1)).comp_hasFDerivAt z hp1
  have hf : HasFDerivAt (fun v : E₂ ↦ v 0 - polySlowFastF (v 1))
      (proj0 - (3 * z 1 ^ 2 - 3) • proj1) z :=
    hp0.fun_sub hf₀
  rw [show polySlowFastField ε a b c = fun v : E₂ ↦
      vec2 (ε * (polySlowFastG a b c (v 0) - v 1)) (v 0 - polySlowFastF (v 1)) from rfl]
  convert hasFDerivAt_vec2 hg hf using 1
  ext h i
  fin_cases i <;> simp [mat2x2CLM_apply, proj0_apply, proj1_apply]

/-- Explicit Fréchet derivative `mat2x2CLM (ε / 9) (-ε) 1 (-9)` of
`polySlowFastField ε (2 / 9) 1 (-8 / 9)` at `pq₁ = (-2, -2)`. -/
theorem hasFDerivAt_polySlowFastField_pq1 (ε : ℝ) :
    HasFDerivAt (polySlowFastField ε (2 / 9) 1 (-8 / 9))
      (mat2x2CLM (ε / 9) (-ε) 1 (-9)) (vec2 (-2) (-2)) := by
  convert hasFDerivAt_polySlowFastField ε (2 / 9) 1 (-8 / 9) (vec2 (-2) (-2)) using 2
  all_goals simp; ring

/-- Explicit Fréchet derivative `mat2x2CLM (17 * ε / 9) (-ε) 1 (-9)` of
`polySlowFastField ε (2 / 9) 1 (-8 / 9)` at `p₂ = (2, 2)`. -/
theorem hasFDerivAt_polySlowFastField_p2 (ε : ℝ) :
    HasFDerivAt (polySlowFastField ε (2 / 9) 1 (-8 / 9))
      (mat2x2CLM (17 * ε / 9) (-ε) 1 (-9)) (vec2 2 2) := by
  convert hasFDerivAt_polySlowFastField ε (2 / 9) 1 (-8 / 9) (vec2 2 2) using 2
  all_goals simp; ring

/-- Exact quadratic center pairing at `pq₁ = (-2, -2)` using right null vector `v₀ = vec2 9 1` and
left null vector `w₀ = vec2 1 (-ε / 9)`: the second-derivative pairing equals `104 / 3 * ε`. -/
theorem polySlowFast_pq1_quadratic_pairing (ε : ℝ) :
    ⟪vec2 1 (-ε / 9),
      fderiv ℝ (fun x ↦ fderiv ℝ (polySlowFastField ε (2 / 9) 1 (-8 / 9)) x (vec2 9 1))
        (vec2 (-2) (-2)) (vec2 9 1)⟫_ℝ = 104 / 3 * ε := by
  have hp0 : HasFDerivAt (fun v : E₂ ↦ v 0) proj0 (vec2 (-2) (-2)) := proj0.hasFDerivAt
  have hp1 : HasFDerivAt (fun v : E₂ ↦ v 1) proj1 (vec2 (-2) (-2)) := proj1.hasFDerivAt
  have hfn : (fun x ↦ fderiv ℝ (polySlowFastField ε (2 / 9) 1 (-8 / 9)) x (vec2 9 1)) =
      fun x ↦ vec2 (4 * ε * x 0 + 8 * ε) (12 - 3 * x 1 ^ 2) := by
    ext x i
    rw [(hasFDerivAt_polySlowFastField ε (2 / 9) 1 (-8 / 9) x).fderiv, mat2x2CLM_apply]
    fin_cases i <;> simp <;> ring
  have hd0 : HasFDerivAt (fun x : E₂ ↦ 4 * ε * x 0 + 8 * ε) ((4 * ε) • proj0) (vec2 (-2) (-2)) :=
    ((hp0.const_mul (4 * ε)).add_const (8 * ε))
  have hd1 : HasFDerivAt (fun x : E₂ ↦ 12 - 3 * x 1 ^ 2)
      ((12 : ℝ) • proj1) (vec2 (-2) (-2)) := by
    have h1d : HasDerivAt (fun t : ℝ ↦ 12 - 3 * t ^ 2) 12 (-2) := by
      have hp : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (-12) (-2) := by
        convert (hasDerivAt_pow 2 (-2 : ℝ)).const_mul 3 using 1; norm_num
      convert hp.const_sub 12 using 1; norm_num
    simpa only [Function.comp_def] using h1d.comp_hasFDerivAt (vec2 (-2) (-2)) hp1
  have hfd : HasFDerivAt (fun x ↦ fderiv ℝ (polySlowFastField ε (2 / 9) 1 (-8 / 9)) x (vec2 9 1))
      (mat2x2CLM (4 * ε) 0 0 12) (vec2 (-2) (-2)) := by
    rw [hfn]
    convert hasFDerivAt_vec2 hd0 hd1 using 1
    ext h i
    fin_cases i <;> simp [mat2x2CLM_apply, proj0_apply, proj1_apply]
  rw [hfd.fderiv, mat2x2CLM_apply, inner_vec2]
  simp only [vec2_apply_zero, vec2_apply_one]
  ring

/-- Non-degeneracy of the quadratic center term of `polySlowFastField ε (2 / 9) 1 (-8 / 9)` at
`pq₁ = (-2, -2)` for any `ε ≠ 0`. -/
theorem polySlowFast_pq1_hasNonzeroQuadraticCenter {ε : ℝ} (hε : ε ≠ 0) :
    HasNonzeroQuadraticCenter (polySlowFastField ε (2 / 9) 1 (-8 / 9)) (vec2 (-2) (-2)) := by
  rw [hasNonzeroQuadraticCenter_iff]
  refine ⟨vec2 9 1, vec2 1 (-ε / 9), vec2_ne_zero_of_left (by norm_num),
    vec2_ne_zero_of_left (by norm_num), ?_, ?_, ?_⟩
  · rw [(hasFDerivAt_polySlowFastField_pq1 ε).fderiv, mat2x2CLM_apply, ← vec2_zero]
    apply vec2_ext <;> simp
  · rw [(hasFDerivAt_polySlowFastField_pq1 ε).fderiv, mat2x2CLM_adjoint, mat2x2CLM_apply,
      ← vec2_zero]
    apply vec2_ext <;> simp <;> ring
  · rw [polySlowFast_pq1_quadratic_pairing]
    exact mul_ne_zero (by norm_num) hε

/-- At `(2 / 9, 1, -8 / 9)`, `pq₁ = (-2, -2)` is a planar saddle-node **H1** with non-central
eigenvalue `ε / 9 - 9 < 0` whenever `ε ≠ 0` and `ε < 81`. -/
theorem polySlowFast_pq1_isPlanarSaddleNode {ε : ℝ} (hε : ε ≠ 0) (hε81 : ε < 81) :
    IsPlanarSaddleNode (polySlowFastField ε (2 / 9) 1 (-8 / 9)) (vec2 (-2) (-2)) (ε / 9 - 9) ∧
      ε / 9 - 9 < 0 := by
  have htr : ε / 9 - 9 < 0 := by linarith
  refine ⟨isPlanarSaddleNode_of_mat2x2 (polySlowFast_eq_zero_pq1 ε)
    (hasFDerivAt_polySlowFastField_pq1 ε) (by ring) htr.ne
    ((contDiff_polySlowFastField ε (2 / 9) 1 (-8 / 9)).contDiffAt.of_le le_top)
    (polySlowFast_pq1_hasNonzeroQuadraticCenter hε), htr⟩

/-- At `(2 / 9, 1, -8 / 9)`, `p₂ = (2, 2)` is a planar hyperbolic saddle **H2** and the pair
`(pq₁, p₂)` has Type I (`ρ < 0` and `|lamU| < |lamS|`) whenever `0 < ε` and `ε < 81 / 17`. -/
theorem polySlowFast_p2_isPlanarHyperbolicSaddle {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 81 / 17) :
    ∃ lamS lamU : ℝ,
      IsPlanarHyperbolicSaddle (polySlowFastField ε (2 / 9) 1 (-8 / 9)) (vec2 2 2) lamS lamU ∧
        classifyType (ε / 9 - 9) lamS lamU = .typeI := by
  have hdet : (17 * ε / 9) * (-9) - (-ε) * 1 < 0 := by linarith
  have htr_neg : 17 * ε / 9 + (-9) < 0 := by linarith
  obtain ⟨lamS, lamU, hhyp, _, _, hdom⟩ := isPlanarHyperbolicSaddle_of_mat2x2
    (polySlowFast_eq_zero_p2 ε) (hasFDerivAt_polySlowFastField_p2 ε) hdet htr_neg.ne
    ((contDiff_polySlowFastField ε (2 / 9) 1 (-8 / 9)).contDiffAt.of_le le_top)
  have hρ : ε / 9 - 9 < 0 := by linarith
  exact ⟨lamS, lamU, hhyp, (classifyType_eq_typeI_iff _ _ _).mpr ⟨hρ, hdom.mpr htr_neg⟩⟩

/-- Concrete singular-limit specialization at `ε = 1`: `pq₁ = (-2, -2)` is a planar saddle-node
with non-central eigenvalue `-80 / 9 < 0` and `p₂ = (2, 2)` is a Type I planar hyperbolic saddle.
-/
theorem polySlowFast_singular_eps_one :
    IsPlanarSaddleNode (polySlowFastField 1 (2 / 9) 1 (-8 / 9)) (vec2 (-2) (-2)) (-80 / 9) ∧
      ∃ lamS lamU : ℝ,
        IsPlanarHyperbolicSaddle (polySlowFastField 1 (2 / 9) 1 (-8 / 9)) (vec2 2 2) lamS lamU ∧
          classifyType (-80 / 9) lamS lamU = .typeI := by
  have hsn := (polySlowFast_pq1_isPlanarSaddleNode (ε := 1) (by norm_num) (by norm_num)).1
  have hp2 := polySlowFast_p2_isPlanarHyperbolicSaddle (ε := 1) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) / 9 - 9 = -80 / 9 by norm_num] at hsn hp2
  exact ⟨hsn, hp2⟩

/-- Concrete singular-limit specialization at `ε = 1 / 100`: `pq₁ = (-2, -2)` is a planar
saddle-node with non-central eigenvalue `-8099 / 900 < 0` and `p₂ = (2, 2)` is a Type I planar
hyperbolic saddle. -/
theorem polySlowFast_singular_eps_hundredth :
    IsPlanarSaddleNode (polySlowFastField (1 / 100) (2 / 9) 1 (-8 / 9))
        (vec2 (-2) (-2)) (-8099 / 900) ∧
      ∃ lamS lamU : ℝ,
        IsPlanarHyperbolicSaddle (polySlowFastField (1 / 100) (2 / 9) 1 (-8 / 9))
          (vec2 2 2) lamS lamU ∧ classifyType (-8099 / 900) lamS lamU = .typeI := by
  have hsn := (polySlowFast_pq1_isPlanarSaddleNode (ε := 1 / 100)
    (by norm_num) (by norm_num)).1
  have hp2 := polySlowFast_p2_isPlanarHyperbolicSaddle (ε := 1 / 100) (by norm_num) (by norm_num)
  rw [show (1 / 100 : ℝ) / 9 - 9 = -8099 / 900 by norm_num] at hsn hp2
  exact ⟨hsn, hp2⟩

end PolynomialFastSlow

/-! ### Section 2.2: GTPase activation model (`eq:GTPase`) -/
section GTPaseModel

/-- Rest length `L₀(G, φ) = ℓ₀ - φ * (G ^ p / (Gₕ ^ p + G ^ p))` in the GTPase model. -/
noncomputable def gtpaseRestLength (G ℓ₀ φ Gₕ : ℝ) (p : ℕ) : ℝ :=
  ℓ₀ - φ * (G ^ p / (Gₕ ^ p + G ^ p))

lemma gtpaseRestLength_def (G ℓ₀ φ Gₕ : ℝ) (p : ℕ) :
    gtpaseRestLength G ℓ₀ φ Gₕ p = ℓ₀ - φ * (G ^ p / (Gₕ ^ p + G ^ p)) := rfl

/-- Mechanical feedback Hill function `f(L) = β * (L ^ m / (L₀G ^ m + L ^ m))` in the GTPase
model. -/
noncomputable def gtpaseHill (L L₀G β : ℝ) (m : ℕ) : ℝ :=
  β * (L ^ m / (L₀G ^ m + L ^ m))

lemma gtpaseHill_def (L L₀G β : ℝ) (m : ℕ) :
    gtpaseHill L L₀G β m = β * (L ^ m / (L₀G ^ m + L ^ m)) := rfl

/-- Planar GTPase-tension vector field (`v 0` = cell length `L`, `v 1` = active GTPase `G`). -/
noncomputable def gtpaseField (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) (v : E₂) : E₂ :=
  vec2
    (-ε * (v 0 - gtpaseRestLength (v 1) ℓ₀ φ₁ Gₕ p))
    ((b + gtpaseHill (v 0) (gtpaseRestLength (v 1) ℓ₀ φ₂ Gₕ p) β m +
      γ * (v 1 ^ n / (1 + v 1 ^ n))) * (G_T - v 1) - v 1)

lemma gtpaseField_def (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) (v : E₂) :
    gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m v =
      vec2
        (-ε * (v 0 - gtpaseRestLength (v 1) ℓ₀ φ₁ Gₕ p))
        ((b + gtpaseHill (v 0) (gtpaseRestLength (v 1) ℓ₀ φ₂ Gₕ p) β m +
          γ * (v 1 ^ n / (1 + v 1 ^ n))) * (G_T - v 1) - v 1) := rfl

@[simp] theorem gtpaseField_apply_zero (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) (v : E₂) :
    gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m v 0 =
      -ε * (v 0 - gtpaseRestLength (v 1) ℓ₀ φ₁ Gₕ p) := rfl

@[simp] theorem gtpaseField_apply_one (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) (v : E₂) :
    gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m v 1 =
      (b + gtpaseHill (v 0) (gtpaseRestLength (v 1) ℓ₀ φ₂ Gₕ p) β m +
        γ * (v 1 ^ n / (1 + v 1 ^ n))) * (G_T - v 1) - v 1 := rfl

/-- Exact Table 2 specialization of `gtpaseField`. -/
noncomputable def gtpaseTable2Field : E₂ → E₂ :=
  gtpaseField (52 / 10000) (253 / 1000) (8 / 5) 2 1 (9 / 10) 2 (2 / 5) (1 / 10) 4 4 4

lemma gtpaseTable2Field_def : gtpaseTable2Field =
    gtpaseField (52 / 10000) (253 / 1000) (8 / 5) 2 1 (9 / 10) 2 (2 / 5) (1 / 10) 4 4 4 := rfl

/-- Lower bound `ℓ₀ - φ ≤ gtpaseRestLength G ℓ₀ φ Gₕ p` for `0 ≤ G`, `0 < Gₕ`, and `0 ≤ φ`. -/
theorem sub_le_gtpaseRestLength_of_nonneg {G ℓ₀ φ Gₕ : ℝ} {p : ℕ}
    (hG : 0 ≤ G) (hGh : 0 < Gₕ) (hφ : 0 ≤ φ) :
    ℓ₀ - φ ≤ gtpaseRestLength G ℓ₀ φ Gₕ p := by
  have hGp : 0 ≤ G ^ p := pow_nonneg hG p
  have hGhp : 0 < Gₕ ^ p := pow_pos hGh p
  have hfrac : G ^ p / (Gₕ ^ p + G ^ p) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  rw [gtpaseRestLength_def]
  nlinarith

/-- Positivity `0 < gtpaseRestLength G ℓ₀ φ Gₕ p` for `0 ≤ G`, `0 < Gₕ`, `0 ≤ φ`, and `φ < ℓ₀`. -/
theorem gtpaseRestLength_pos_of_nonneg {G ℓ₀ φ Gₕ : ℝ} {p : ℕ}
    (hG : 0 ≤ G) (hGh : 0 < Gₕ) (hφ : 0 ≤ φ) (hφℓ : φ < ℓ₀) :
    0 < gtpaseRestLength G ℓ₀ φ Gₕ p :=
  lt_of_lt_of_le (sub_pos.mpr hφℓ) (sub_le_gtpaseRestLength_of_nonneg hG hGh hφ)

/-- Positivity of the Hill denominator `(gtpaseRestLength G ℓ₀ φ₂ Gₕ p) ^ m + L ^ m` for `0 < L`
and `Even m` (covering `m = 4` even when `gtpaseRestLength G ℓ₀ φ₂ Gₕ p ≤ 0`). -/
theorem gtpaseHill_denom_pos {G ℓ₀ φ₂ Gₕ L : ℝ} {p m : ℕ} (hL : 0 < L) (hm : Even m) :
    0 < (gtpaseRestLength G ℓ₀ φ₂ Gₕ p) ^ m + L ^ m :=
  add_pos_of_nonneg_of_pos (hm.pow_nonneg _) (pow_pos hL m)

private lemma contDiffAt_gtpaseRestLength {ℓ₀ φ Gₕ : ℝ} {p : ℕ} {G : ℝ}
    (hdenom : Gₕ ^ p + G ^ p ≠ 0) :
    ContDiffAt ℝ ⊤ (fun x ↦ gtpaseRestLength x ℓ₀ φ Gₕ p) G := by
  simp only [gtpaseRestLength_def]
  exact contDiffAt_const.sub (contDiffAt_const.mul
    ((contDiff_id.pow p).contDiffAt.div
      (contDiffAt_const.add (contDiff_id.pow p).contDiffAt) hdenom))

private lemma gtpaseField_contDiffAt_of_ne_zero (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) {n p m : ℕ}
    {v : E₂} (hden1 : Gₕ ^ p + v 1 ^ p ≠ 0)
    (hden2 : (gtpaseRestLength (v 1) ℓ₀ φ₂ Gₕ p) ^ m + v 0 ^ m ≠ 0)
    (hden3 : 1 + v 1 ^ n ≠ 0) :
    ContDiffAt ℝ ⊤ (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) v := by
  have hp1 : ContDiffAt ℝ ⊤ (fun w : E₂ ↦ w 1) v := proj1.contDiff.contDiffAt
  have hp0 : ContDiffAt ℝ ⊤ (fun w : E₂ ↦ w 0) v := proj0.contDiff.contDiffAt
  have hrest1 : ContDiffAt ℝ ⊤ (fun w : E₂ ↦ gtpaseRestLength (w 1) ℓ₀ φ₁ Gₕ p) v := by
    simpa only [Function.comp_def] using
      (contDiffAt_gtpaseRestLength (ℓ₀ := ℓ₀) (φ := φ₁) hden1).comp v hp1
  have hrest2 : ContDiffAt ℝ ⊤ (fun w : E₂ ↦ gtpaseRestLength (w 1) ℓ₀ φ₂ Gₕ p) v := by
    simpa only [Function.comp_def] using
      (contDiffAt_gtpaseRestLength (ℓ₀ := ℓ₀) (φ := φ₂) hden1).comp v hp1
  have hc0 : ContDiffAt ℝ ⊤
      (fun w : E₂ ↦ -ε * (w 0 - gtpaseRestLength (w 1) ℓ₀ φ₁ Gₕ p)) v :=
    contDiffAt_const.mul (hp0.sub hrest1)
  have hhill : ContDiffAt ℝ ⊤
      (fun w : E₂ ↦ gtpaseHill (w 0) (gtpaseRestLength (w 1) ℓ₀ φ₂ Gₕ p) β m) v := by
    simp only [gtpaseHill_def]
    exact contDiffAt_const.mul
      ((hp0.pow m).div ((hrest2.pow m).add (hp0.pow m)) hden2)
  have hfb : ContDiffAt ℝ ⊤ (fun w : E₂ ↦ γ * (w 1 ^ n / (1 + w 1 ^ n))) v :=
    contDiffAt_const.mul ((hp1.pow n).div (contDiffAt_const.add (hp1.pow n)) hden3)
  have hc1 : ContDiffAt ℝ ⊤
      (fun w : E₂ ↦
        (b + gtpaseHill (w 0) (gtpaseRestLength (w 1) ℓ₀ φ₂ Gₕ p) β m +
          γ * (w 1 ^ n / (1 + w 1 ^ n))) * (G_T - w 1) - w 1) v :=
    (((contDiffAt_const.add hhill).add hfb).mul (contDiffAt_const.sub hp1)).sub hp1
  exact contDiffAt_vec2 hc0 hc1

/-- `C^∞` smoothness of `gtpaseField` at any `(L, G)` with `0 < L`, `0 ≤ G`, `0 < Gₕ`, and
`Even m`. -/
theorem gtpaseField_contDiffAt (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) {v : E₂}
    (hL : 0 < v 0) (hG : 0 ≤ v 1) (hGh : 0 < Gₕ) (hm : Even m) :
    ContDiffAt ℝ ⊤ (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) v :=
  gtpaseField_contDiffAt_of_ne_zero β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε
    (ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos hGh p) (pow_nonneg hG p)))
    (ne_of_gt (gtpaseHill_denom_pos hL hm))
    (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hG n)))

/-- `C^∞` smoothness of `gtpaseField` at any `(L, G)` with `0 < L`, `Gₕ ≠ 0`, and even Hill
exponents `Even n`, `Even p`, `Even m` (covering arbitrary `G : ℝ`). -/
theorem gtpaseField_contDiffAt_of_even (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) {v : E₂}
    (hL : 0 < v 0) (hGh : Gₕ ≠ 0) (hn : Even n) (hp : Even p) (hm : Even m) :
    ContDiffAt ℝ ⊤ (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) v :=
  gtpaseField_contDiffAt_of_ne_zero β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε
    (ne_of_gt (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (hp.pow_nonneg Gₕ) (Ne.symm (pow_ne_zero p hGh)))
      (hp.pow_nonneg (v 1))))
    (ne_of_gt (gtpaseHill_denom_pos hL hm))
    (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (hn.pow_nonneg (v 1))))

/-- `C^∞` smoothness of `gtpaseField` on any subset `U ⊆ {v : E₂ | 0 < v 0 ∧ 0 ≤ v 1}` in the
physical domain when `0 < Gₕ` and `Even m`. -/
theorem gtpaseField_contDiffOn (β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ) (n p m : ℕ) {U : Set E₂}
    (hdom : U ⊆ {v : E₂ | 0 < v 0 ∧ 0 ≤ v 1}) (hGh : 0 < Gₕ) (hm : Even m) :
    ContDiffOn ℝ ⊤ (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) U :=
  fun _ hv ↦
    (gtpaseField_contDiffAt β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m
      (hdom hv).1 (hdom hv).2 hGh hm).contDiffWithinAt

/-- Equilibrium existence in `(0, G_T)` for `gtpaseField` via the Intermediate Value Theorem. -/
theorem gtpase_exists_equilibrium {β b γ G_T ℓ₀ φ₁ φ₂ Gₕ : ℝ} (ε : ℝ) {n p m : ℕ}
    (hβ : 0 ≤ β) (hb : 0 < b) (hγ : 0 ≤ γ) (hGT : 0 < G_T)
    (hφ₁ : 0 ≤ φ₁) (hφ₁ℓ : φ₁ < ℓ₀) (hGh : 0 < Gₕ) (hm : Even m) :
    ∃ GStar ∈ Set.Ioo (0 : ℝ) G_T,
      0 < gtpaseRestLength GStar ℓ₀ φ₁ Gₕ p ∧
      gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m
        (vec2 (gtpaseRestLength GStar ℓ₀ φ₁ Gₕ p) GStar) = 0 := by
  let L₁ : ℝ → ℝ := fun G ↦ gtpaseRestLength G ℓ₀ φ₁ Gₕ p
  let L₂ : ℝ → ℝ := fun G ↦ gtpaseRestLength G ℓ₀ φ₂ Gₕ p
  let Ψ : ℝ → ℝ := fun G ↦
    (b + gtpaseHill (L₁ G) (L₂ G) β m + γ * (G ^ n / (1 + G ^ n))) * (G_T - G) - G
  have hcont : ContinuousOn Ψ (Set.Icc 0 G_T) := by
    intro G hG
    have hG0 : 0 ≤ G := hG.1
    have hden_Gh : Gₕ ^ p + G ^ p ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos hGh p) (pow_nonneg hG0 p))
    have hL₁_pos : 0 < L₁ G := gtpaseRestLength_pos_of_nonneg hG0 hGh hφ₁ hφ₁ℓ
    have hden_m : L₂ G ^ m + L₁ G ^ m ≠ 0 := ne_of_gt (gtpaseHill_denom_pos hL₁_pos hm)
    have hden_n : 1 + G ^ n ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (pow_nonneg hG0 n))
    have hL₁_cont : ContinuousAt L₁ G := (contDiffAt_gtpaseRestLength hden_Gh).continuousAt
    have hL₂_cont : ContinuousAt L₂ G := (contDiffAt_gtpaseRestLength hden_Gh).continuousAt
    have hhill_cont : ContinuousAt (fun x ↦ gtpaseHill (L₁ x) (L₂ x) β m) G := by
      simp only [gtpaseHill_def]
      exact continuousAt_const.mul ((hL₁_cont.pow m).div
        ((hL₂_cont.pow m).add (hL₁_cont.pow m)) hden_m)
    have hfb_cont : ContinuousAt (fun x : ℝ ↦ γ * (x ^ n / (1 + x ^ n))) G :=
      continuousAt_const.mul ((continuousAt_id.pow n).div
        (continuousAt_const.add (continuousAt_id.pow n)) hden_n)
    exact ((((continuousAt_const.add hhill_cont).add hfb_cont).mul
      (continuousAt_const.sub continuousAt_id)).sub continuousAt_id).continuousWithinAt
  have hΨ0 : 0 < Ψ 0 := by
    have hL₁0 : 0 < L₁ 0 := gtpaseRestLength_pos_of_nonneg le_rfl hGh hφ₁ hφ₁ℓ
    have hhill0 : 0 ≤ gtpaseHill (L₁ 0) (L₂ 0) β m := by
      rw [gtpaseHill_def]
      exact mul_nonneg hβ (div_nonneg (pow_nonneg hL₁0.le m) (gtpaseHill_denom_pos hL₁0 hm).le)
    have hfb0 : 0 ≤ γ * ((0 : ℝ) ^ n / (1 + (0 : ℝ) ^ n)) := by positivity
    have hpos_coeff :
        0 < b + gtpaseHill (L₁ 0) (L₂ 0) β m + γ * ((0 : ℝ) ^ n / (1 + (0 : ℝ) ^ n)) := by
      linarith
    simpa [Ψ, sub_zero] using mul_pos hpos_coeff hGT
  have hΨGT : Ψ G_T < 0 := by
    simpa [Ψ, sub_self, mul_zero, zero_sub] using neg_lt_zero.mpr hGT
  obtain ⟨GStar, hGStar_mem, hGStar_eq⟩ :=
    intermediate_value_Icc' hGT.le hcont ⟨hΨGT.le, hΨ0.le⟩
  have hne0 : GStar ≠ 0 := fun h ↦ by rw [h] at hGStar_eq; linarith
  have hneGT : GStar ≠ G_T := fun h ↦ by rw [h] at hGStar_eq; linarith
  have hGStar_ioo : GStar ∈ Set.Ioo (0 : ℝ) G_T :=
    ⟨lt_of_le_of_ne hGStar_mem.1 hne0.symm, lt_of_le_of_ne hGStar_mem.2 hneGT⟩
  refine ⟨GStar, hGStar_ioo, gtpaseRestLength_pos_of_nonneg hGStar_ioo.1.le hGh hφ₁ hφ₁ℓ, ?_⟩
  rw [← vec2_zero]
  apply vec2_ext
  · simp
  · simpa [Ψ, L₁, L₂] using hGStar_eq

/-- Concrete equilibrium existence and `C^∞` regularity for the Table 2 GTPase model
`gtpaseTable2Field` on `(0, 2)`. -/
theorem gtpaseTable2_exists_equilibrium :
    ∃ GStar ∈ Set.Ioo (0 : ℝ) 2,
      0 < gtpaseRestLength GStar 1 (9 / 10) (2 / 5) 4 ∧
      gtpaseTable2Field (vec2 (gtpaseRestLength GStar 1 (9 / 10) (2 / 5) 4) GStar) = 0 ∧
      ContDiffAt ℝ ⊤ gtpaseTable2Field
        (vec2 (gtpaseRestLength GStar 1 (9 / 10) (2 / 5) 4) GStar) := by
  obtain ⟨GStar, hGStar, hL_pos, heq⟩ := gtpase_exists_equilibrium
    (β := 52 / 10000) (b := 253 / 1000) (γ := 8 / 5) (G_T := 2) (ℓ₀ := 1)
    (φ₁ := 9 / 10) (φ₂ := 2) (Gₕ := 2 / 5) (ε := 1 / 10) (n := 4) (p := 4) (m := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
  exact ⟨GStar, hGStar, hL_pos, heq, gtpaseField_contDiffAt _ _ _ _ _ _ _ _ _ 4 4 4
    (by simpa using hL_pos) (by simpa using hGStar.1.le) (by norm_num) (by decide)⟩

/-- Non-vacuity of `IsFlowOfOn` for the Table 2 GTPase model: around the interior positive-orthant
steady state `vStar = (L₀(G*, 9/10), G*)`, radial Lipschitz retraction constructs a genuine
`Flow ℝ E₂` satisfying `IsFlowOfOn U φ gtpaseTable2Field` on an open neighborhood `U` inside the
smooth physical quadrant `{v : E₂ | 0 < v 0 ∧ 0 < v 1}` where all Hill denominators are strictly
positive. -/
theorem gtpaseTable2_exists_localFlow :
    ∃ (U : Set E₂) (φ : Flow ℝ E₂) (vStar : E₂),
      vStar ∈ U ∧ U ⊆ {v : E₂ | 0 < v 0 ∧ 0 < v 1} ∧
      gtpaseTable2Field vStar = 0 ∧ IsFlowOfOn U φ gtpaseTable2Field := by
  obtain ⟨GStar, hGStar, hL_pos, heq, hcd⟩ := gtpaseTable2_exists_equilibrium
  set vStar : E₂ := vec2 (gtpaseRestLength GStar 1 (9 / 10) (2 / 5) 4) GStar
  have hv0 : 0 < vStar 0 := by simpa [vStar] using hL_pos
  have hv1 : 0 < vStar 1 := by simpa [vStar] using hGStar.1
  have hquad_open : IsOpen {v : E₂ | 0 < v 0 ∧ 0 < v 1} :=
    (isOpen_lt continuous_const proj0.continuous).inter
      (isOpen_lt continuous_const proj1.continuous)
  obtain ⟨K, t, ht, hvt⟩ :=
    ContDiffAt.exists_lipschitzOnWith (hcd.of_le le_top)
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem ht (hquad_open.mem_nhds ⟨hv0, hv1⟩))
  let g : E₂ → E₂ := gtpaseTable2Field ∘ TauCeti.centeredRadialRetraction vStar r
  have hgK : LipschitzWith (K * 2) g :=
    (hvt.mono (fun x hx ↦ (hrt hx).1)).comp_centeredRadialRetraction hr.le
  let φ : Flow ℝ E₂ :=
    { toFun := fun s x ↦ ODE.globalSolution g hgK x s
      cont' := ODE.continuous_globalSolution g hgK
      map_add' := fun t₁ t₂ x ↦ by
        rw [add_comm, ODE.globalSolution_add]
      map_zero' := fun x ↦ ODE.globalSolution_zero g hgK x }
  refine ⟨Metric.ball vStar r, φ, vStar, Metric.mem_ball_self hr,
    fun x hx ↦ (hrt (Metric.ball_subset_closedBall hx)).2, heq, Metric.isOpen_ball, fun x hx ↦ ?_⟩
  have hgx : g (φ 0 x) = gtpaseTable2Field x := by
    change g (ODE.globalSolution g hgK x 0) = gtpaseTable2Field x
    rw [ODE.globalSolution_zero]
    simp only [g, Function.comp_apply,
      TauCeti.centeredRadialRetraction_of_mem_closedBall (Metric.ball_subset_closedBall hx)]
  simpa only [φ, hgx] using ODE.hasDerivAt_globalSolution g hgK x 0

/-- Time-reversal Type IV to Type I bridge for the GTPase model on an open contour neighborhood
`U ⊆ {v : E₂ | 0 < v 0 ∧ 0 ≤ v 1}` in the smooth physical domain (`0 < Gₕ`, `Even m`): if
`gtpaseField` exhibits a Type IV non-central SNICeroclinic loop `(φ, pq₁, p₂)` within `U`, then
`-gtpaseField` is `C^∞` on `U` and exhibits a Type I non-central SNICeroclinic loop
`(φ.reverse, pq₁, p₂)` within `U`. -/
theorem gtpase_time_reversal_typeIV_to_typeI {β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ} {n p m : ℕ}
    {U : Set E₂} {φ : Flow ℝ E₂} {pq₁ p₂ : E₂} {ρ lamS lamU : ℝ}
    (hdom : U ⊆ {v : E₂ | 0 < v 0 ∧ 0 ≤ v 1}) (hGh : 0 < Gₕ) (hm : Even m)
    (hloop : IsNonCentralSniceroclinicLoop U φ
      (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ p₂)
    (hsn : IsPlanarSaddleNode (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ ρ)
    (hhyp : IsPlanarHyperbolicSaddle (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) p₂ lamS lamU)
    (htype : classifyType ρ lamS lamU = .typeIV) :
    ContDiffOn ℝ ⊤ (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) U ∧
      IsNonCentralSniceroclinicLoop U φ.reverse
        (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ p₂ ∧
      IsPlanarSaddleNode (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ (-ρ) ∧
      IsPlanarHyperbolicSaddle (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) p₂
        (-lamU) (-lamS) ∧
      classifyType (-ρ) (-lamU) (-lamS) = .typeI := by
  have hρ : ρ ≠ 0 := ((isPlanarSaddleNode_iff).mp hsn).2.2.1
  have hlam : |lamS| ≠ |lamU| := ((isPlanarHyperbolicSaddle_iff).mp hhyp).2.2.2.2.1
  refine ⟨(gtpaseField_contDiffOn β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m hdom hGh hm).neg,
    hloop.reverse, hsn.neg, hhyp.neg, ?_⟩
  rw [classifyType_neg hρ hlam, htype, SniceroclinicType.reverse_typeIV]

/-- Time-reversal Type IV ↔ Type I equivalence for the GTPase model on an open contour
neighborhood `U`: `gtpaseField` is `C^∞` on `U` and exhibits a Type IV non-central SNICeroclinic
loop `(φ, pq₁, p₂)` if and only if `-gtpaseField` is `C^∞` on `U` and exhibits a Type I
non-central SNICeroclinic loop `(φ.reverse, pq₁, p₂)`. -/
theorem gtpase_time_reversal_typeIV_iff_typeI {β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε : ℝ} {n p m : ℕ}
    {U : Set E₂} {φ : Flow ℝ E₂} {pq₁ p₂ : E₂} {ρ lamS lamU : ℝ} :
    (ContDiffOn ℝ ⊤ (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) U ∧
      IsNonCentralSniceroclinicLoop U φ (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ p₂ ∧
      IsPlanarSaddleNode (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ ρ ∧
      IsPlanarHyperbolicSaddle (gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) p₂ lamS lamU ∧
      classifyType ρ lamS lamU = .typeIV) ↔
    (ContDiffOn ℝ ⊤ (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) U ∧
      IsNonCentralSniceroclinicLoop U φ.reverse
        (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ p₂ ∧
      IsPlanarSaddleNode (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) pq₁ (-ρ) ∧
      IsPlanarHyperbolicSaddle (-gtpaseField β b γ G_T ℓ₀ φ₁ φ₂ Gₕ ε n p m) p₂
        (-lamU) (-lamS) ∧
      classifyType (-ρ) (-lamU) (-lamS) = .typeI) := by
  constructor
  · rintro ⟨hcd, h1, h2, h3, h4⟩
    have hρ : ρ ≠ 0 := ((isPlanarSaddleNode_iff).mp h2).2.2.1
    have hlam : |lamS| ≠ |lamU| := ((isPlanarHyperbolicSaddle_iff).mp h3).2.2.2.2.1
    refine ⟨hcd.neg, h1.reverse, h2.neg, h3.neg, ?_⟩
    rw [classifyType_neg hρ hlam, h4, SniceroclinicType.reverse_typeIV]
  · rintro ⟨hcd, h1, h2, h3, h4⟩
    have hρ : ρ ≠ 0 := neg_ne_zero.mp ((isPlanarSaddleNode_iff).mp h2).2.2.1
    have hlam : |lamS| ≠ |lamU| := by
      have h := ((isPlanarHyperbolicSaddle_iff).mp h3).2.2.2.2.1
      simpa [abs_neg] using h.symm
    refine ⟨by simpa only [Pi.neg_apply, neg_neg] using hcd.neg,
      isNonCentralSniceroclinicLoop_reverse_iff.mp h1, isPlanarSaddleNode_neg_iff.mp h2,
      isPlanarHyperbolicSaddle_neg_iff.mp h3, ?_⟩
    have hrev := classifyType_neg hρ hlam
    rw [h4] at hrev
    simpa using congrArg SniceroclinicType.reverse hrev.symm

end GTPaseModel

end Papers.arxiv_2412_12298
