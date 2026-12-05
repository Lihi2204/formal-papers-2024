module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Maria Alessi, Inmaculada Baldomá, Mar
   Giralt, Marcel Guardia, Alexandre Pousse, "On the role of the fast oscillations in the
   secular dynamics of the lunar coplanar perturbation on Galileo satellites", arXiv:2405.14593
   (v1), https://arxiv.org/abs/2405.14593. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14593.EccentricStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.PlanarStability
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization of Eccentric Critical Points (`\ref{prop:fixedpointscharacter}`)

Linearization of the slow-fast Delaunay $h$-averaged system `rHAVField` around eccentric
equilibria `(0, y)` and `(\pi, y)`, repaired Proposition `\ref{prop:fixedpointscharacter}`, and a
compiling genuine-carrier counterexample (`erratum_eccentric_stability_sign_galileo`) for the
missing minus sign in `arXiv:2405.14593v1` (compiled `Averaged.tex`, Section 4.8). The Section
3.1 classification (`\ref{thm:AveragedHam_generalcase}` and Remark 3.5) resides in
`EccentricClassification`.

## Main declarations

* **Section 4.8 linearization**: `gEcc`, `hEcc`, `X1Ecc`, `X2Ecc`, `eccJac`, `ECal`,
  `IsLinearCenter`, `IsLinearSaddle`, `IsNilpotentParabolic`, `rHAVFieldX_eq_ecc`,
  `rHAVFieldY_eq_ecc`, `FCal_eq_X1Ecc_add_X2Ecc`, `gEcc_pos`, `hEcc_pos`, `hEcc_circ_zero`,
  `contDiffAt_rHAVField`, `hasFDerivAt_rHAVField_ecc`, `eccJac_trace`, `eccJac_det`,
  `eccJac_charpoly_eval_iff`, `deriv_FCalPos_y_eq`, `deriv_FCalNeg_y_eq`, `ECal_pos_eq`,
  `ECal_neg_eq`.
* **Derivative signs & Section 4.8 stability**: `deriv_GammaEccPos_pos`, `deriv_GammaEccNeg_pos`,
  `deriv_GammaEccNeg_neg`, `deriv_GammaEccNeg_yHatMax_zero`, `prop_fixedpointscharacter`,
  `erratum_eccentric_stability_sign_galileo`.

## Source correspondence

- Compiled source `Averaged.tex` (`arXiv:2405.14593v1`), Section 4.8 (L2533–2615):
  linearization (`\eqref{finexprmathcalE}`) and `\label{prop:fixedpointscharacter}`.

## Notes

* In Section 4.8 (`Averaged.tex` L2568), multiplying the `(0, 1)` entry
  `-g[\partial_y X_1 \pm \partial_y X_2]` by the `(1, 0)` entry `\pm h` omits the leading minus
  sign, yielding `\lambda^2 = +g h \mathcal{E}_\pm` instead of the true eigenvalue equation
  `\lambda^2 = -g h \mathcal{E}_\pm`. Consequently, every saddle/center assignment in
  `\ref{prop:fixedpointscharacter}` and `\ref{thm:AveragedHam_generalcase}` is inverted:
  `(0, y_+)` and `(\pi, y_-^2)` are linear centers (`det > 0`), whereas `(\pi, y_-)` and
  `(\pi, y_-^1)` are Lyapunov-unstable saddles (`det < 0`).
* In Section 4.8 (`Averaged.tex` L2541), `h(y, \Gamma; L)` prints `\rho \alpha^3` where
  `\mathcal{A}_1 = d_1 Q_1` already carries `\rho`; the exact prefactor matching
  `\eqref{Eq:EMotMoy}` is `\rho_0 \alpha^3 / (128 L^4 y^5)`.
-/

public section

namespace Papers.arxiv_2405_14593

open Real Filter Set Matrix
open scoped ContDiff Topology

/-! ### Section 1: Linearization of `rHAVField` Around Eccentric Equilibria -/

/-- Radial prefactor `g(y; L) = \rho_0 / (256 L^4 y^6)` in Section 4.8. -/
noncomputable def gEcc (L y : ℝ) : ℝ := rho0 / (256 * L ^ 4 * y ^ 6)

/-- Angular prefactor `h(y, \Gamma; L) = (\rho_0 \alpha^3 / (128 L^4 y^5)) \sqrt{P_1} \mathcal{A}_1`
matching `rHAVFieldY` in Section 4.8. -/
noncomputable def hEcc (L y Γ : ℝ) : ℝ :=
  rho0 * (alpha L) ^ 3 / (128 * L ^ 4 * y ^ 5) * Real.sqrt (P1 y Γ) * calA1 L y Γ

/-- Secular term `X_1(y, \Gamma; L) = B_0 + \alpha^3 B_1` in Section 4.8. -/
noncomputable def X1Ecc (L y Γ : ℝ) : ℝ := B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ

/-- Resonant term `X_2(y, \Gamma; L) = \alpha^3 \mathcal{B}_1 / \sqrt{P_1}` in Section 4.8. -/
noncomputable def X2Ecc (L y Γ : ℝ) : ℝ := (alpha L) ^ 3 * (calB1 L y Γ / Real.sqrt (P1 y Γ))

/-- Variational matrix `M^L(y)` of `rHAVField L \Gamma` at an eccentric equilibrium with
`\cos x_0 = \mathrm{sgn}`, `\sin x_0 = 0`. -/
noncomputable def eccJac (sgn L y Γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 0 else -gEcc L y * deriv (fun t ↦ FCal sgn t Γ L) y)
    else (if j = 0 then sgn * hEcc L y Γ else 0)

/-- Signed linearization derivative `\mathcal{E}_{\mathrm{sgn}}(y; L) =
\mathrm{sgn} \, \partial_y \mathcal{F}_{\mathrm{sgn}}(y, \Gamma_{\mathrm{sgn}}(y; L); L)`. -/
noncomputable def ECal (sgn L y : ℝ) : ℝ :=
  sgn * deriv (fun t ↦ FCal sgn t (if sgn = 1 then GammaEccPos y L else GammaEccNeg y L) L) y

/-- Linear center predicate for a `2 × 2` real Jacobian: zero trace, positive determinant, and
purely imaginary nonzero conjugate characteristic roots `\pm i \omega_0`. -/
def IsLinearCenter (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < M.det ∧ M.trace = 0 ∧
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = Complex.I * (ω₀ : ℂ) ∨ μ = -Complex.I * (ω₀ : ℂ)

/-- Linear saddle predicate for a `2 × 2` real Jacobian: zero trace, negative determinant, and
opposite-sign nonzero real characteristic roots `\pm \lambda`. -/
def IsLinearSaddle (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.det < 0 ∧ M.trace = 0 ∧
    ∃ lam : ℝ, 0 < lam ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ = (lam : ℂ) ∨ μ = -(lam : ℂ)

/-- Parabolic (nilpotent nonzero) predicate for a `2 × 2` real Jacobian: zero trace, zero
determinant, `M^2 = 0`, and `M \ne 0`. -/
def IsNilpotentParabolic (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M.det = 0 ∧ M.trace = 0 ∧ M ^ 2 = 0 ∧ M ≠ 0

lemma gEcc_def (L y : ℝ) : gEcc L y = rho0 / (256 * L ^ 4 * y ^ 6) := by rfl

lemma hEcc_def (L y Γ : ℝ) :
    hEcc L y Γ =
      rho0 * (alpha L) ^ 3 / (128 * L ^ 4 * y ^ 5) * Real.sqrt (P1 y Γ) * calA1 L y Γ := by
  rfl

lemma X1Ecc_def (L y Γ : ℝ) : X1Ecc L y Γ = B0 L y Γ + (alpha L) ^ 3 * B1 L y Γ := by rfl

lemma X2Ecc_def (L y Γ : ℝ) :
    X2Ecc L y Γ = (alpha L) ^ 3 * (calB1 L y Γ / Real.sqrt (P1 y Γ)) := by rfl

lemma eccJac_def (sgn L y Γ : ℝ) :
    eccJac sgn L y Γ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 0 else -gEcc L y * deriv (fun t ↦ FCal sgn t Γ L) y)
        else (if j = 0 then sgn * hEcc L y Γ else 0) := by rfl

lemma ECal_def (sgn L y : ℝ) :
    ECal sgn L y =
      sgn *
        deriv (fun t ↦ FCal sgn t (if sgn = 1 then GammaEccPos y L else GammaEccNeg y L) L) y := by
  rfl

lemma isLinearCenter_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLinearCenter M =
      (0 < M.det ∧ M.trace = 0 ∧
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = Complex.I * (ω₀ : ℂ) ∨ μ = -Complex.I * (ω₀ : ℂ)) := by rfl

@[simp] lemma isLinearCenter_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsLinearCenter M ↔
      0 < M.det ∧ M.trace = 0 ∧
        ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = Complex.I * (ω₀ : ℂ) ∨ μ = -Complex.I * (ω₀ : ℂ) := by rfl

lemma isLinearSaddle_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsLinearSaddle M =
      (M.det < 0 ∧ M.trace = 0 ∧
        ∃ lam : ℝ, 0 < lam ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = (lam : ℂ) ∨ μ = -(lam : ℂ)) := by rfl

@[simp] lemma isLinearSaddle_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsLinearSaddle M ↔
      M.det < 0 ∧ M.trace = 0 ∧
        ∃ lam : ℝ, 0 < lam ∧ ∀ μ : ℂ, (M.map Complex.ofReal).charpoly.eval μ = 0 ↔
          μ = (lam : ℂ) ∨ μ = -(lam : ℂ) := by rfl

lemma isNilpotentParabolic_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    IsNilpotentParabolic M = (M.det = 0 ∧ M.trace = 0 ∧ M ^ 2 = 0 ∧ M ≠ 0) := by rfl

@[simp] lemma isNilpotentParabolic_iff {M : Matrix (Fin 2) (Fin 2) ℝ} :
    IsNilpotentParabolic M ↔ M.det = 0 ∧ M.trace = 0 ∧ M ^ 2 = 0 ∧ M ≠ 0 := by rfl

/-- Exact factored form of `rHAVFieldX` in terms of `gEcc`, `X1Ecc`, and `X2Ecc`. -/
theorem rHAVFieldX_eq_ecc {L y Γ x : ℝ} (hp1 : 0 < P1 y Γ) :
    rHAVFieldX L y Γ x = -gEcc L y * (X1Ecc L y Γ + X2Ecc L y Γ * Real.cos x) := by
  have hs_ne : Real.sqrt (P1 y Γ) ≠ 0 := (Real.sqrt_pos.mpr hp1).ne'
  rw [rHAVFieldX_def, gEcc_def, X1Ecc_def, X2Ecc_def, calB0Alpha_def]
  field_simp [hs_ne]

/-- Exact factored form of `rHAVFieldY` in terms of `hEcc`. -/
theorem rHAVFieldY_eq_ecc (L y Γ x : ℝ) :
    rHAVFieldY L y Γ x = hEcc L y Γ * Real.sin x := by
  rw [rHAVFieldY_def, hEcc_def]

/-- Exact decomposition `\mathcal{F}_{\mathrm{sgn}} = X_1 + \mathrm{sgn} \, X_2`. -/
theorem FCal_eq_X1Ecc_add_X2Ecc (sgn L y Γ : ℝ) :
    FCal sgn y Γ L = X1Ecc L y Γ + sgn * X2Ecc L y Γ := by
  rw [FCal_def, X1Ecc_def, X2Ecc_def]; ring

/-- Strict positivity of `gEcc L y` for `0 < L` and `0 < y`. -/
theorem gEcc_pos {L y : ℝ} (hL : 0 < L) (hy : 0 < y) : 0 < gEcc L y := by
  rw [gEcc_def]; have := rho0_pos; positivity

/-- Strict positivity of `P_1(y, \Gamma)` for `0 < y` and `\Gamma \in (0, y / 2)`. -/
lemma P1_pos_of_Ioo {y Γ : ℝ} (hy : 0 < y) (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) :
    0 < P1 y Γ := by
  rw [P1_def]; exact mul_pos (by linarith [hΓ.2]) (by linarith [hΓ.1])

/-- Strict positivity of `hEcc L y \Gamma` on the interior eccentric domain `0 < L`,
`y \in (0, L / 2)`, `\Gamma \in (0, y / 2)`. -/
theorem hEcc_pos {L y Γ : ℝ} (hL : 0 < L) (hy : y ∈ Set.Ioo (0 : ℝ) (L / 2))
    (hΓ : Γ ∈ Set.Ioo (0 : ℝ) (y / 2)) : 0 < hEcc L y Γ := by
  have hp1 := P1_pos_of_Ioo hy.1 hΓ
  have hsq : 0 < Real.sqrt (P1 y Γ) := Real.sqrt_pos.mpr hp1
  have hQ1 : 0 < Q1 L y Γ := by
    rw [Q1_def]
    have h1 : 0 < 3 * y + Γ := by linarith [hy.1, hΓ.1]
    have h2 : 0 < L - 2 * y := by linarith [hy.2]
    have h3 : 0 < L + 2 * y := by linarith [hL, hy.1]
    have h4 : 0 < y ^ 3 := pow_pos hy.1 3
    positivity
  have hA1 : 0 < calA1 L y Γ := by rw [calA1_def]; exact mul_pos d1_pos hQ1
  have hrho0 := rho0_pos; have hal := alpha_pos hL; have hy0 := hy.1
  rw [hEcc_def]; positivity

/-- Vanishing of `hEcc` on the circular boundary `y = L / 2`. -/
theorem hEcc_circ_zero (L Γ : ℝ) : hEcc L (L / 2) Γ = 0 := by
  rw [hEcc_def, calA1_def, Q1_def]; ring

/-- The eccentric variational matrix `eccJac` is traceless. -/
theorem eccJac_trace (sgn L y Γ : ℝ) : (eccJac sgn L y Γ).trace = 0 := by
  rw [Matrix.trace_fin_two, eccJac_def]; simp

/-- Exact determinant of `eccJac sgn L y \Gamma`. -/
theorem eccJac_det (sgn L y Γ : ℝ) :
    (eccJac sgn L y Γ).det =
      gEcc L y * hEcc L y Γ * (sgn * deriv (fun t ↦ FCal sgn t Γ L) y) := by
  rw [Matrix.det_fin_two, eccJac_def]; simp; ring

/-- Whenever `(eccJac sgn L y \Gamma).\mathrm{det} = 0`, its square vanishes. -/
theorem eccJac_sq_of_det_zero {sgn L y Γ : ℝ} (hdet : (eccJac sgn L y Γ).det = 0) :
    eccJac sgn L y Γ ^ 2 = 0 := by
  rw [eccJac_det] at hdet; rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-mul_eq_zero, Matrix.mul_apply, Fin.sum_univ_two, eccJac_def] <;>
    linear_combination hdet

/-- Exact characteristic polynomial root equation `\mu^2 + g h (\mathrm{sgn}\,\partial_y F) = 0`
for `eccJac` (note the sign opposite to `\lambda^2 = +g h \mathcal{E}_\pm` in Section 4.8). -/
theorem eccJac_charpoly_eval_iff (sgn L y Γ : ℝ) (μ : ℂ) :
    ((eccJac sgn L y Γ).map Complex.ofReal).charpoly.eval μ = 0 ↔
      μ ^ 2 +
        ((gEcc L y * hEcc L y Γ * (sgn * deriv (fun t ↦ FCal sgn t Γ L) y) : ℝ) : ℂ) = 0 := by
  rw [ODE.isPlanarCharRoot_iff_charpoly, ODE.isPlanarCharRoot_iff, ← Matrix.trace_fin_two,
    ← Matrix.det_fin_two, eccJac_trace, eccJac_det, Complex.ofReal_zero, zero_mul, sub_zero]

private lemma contDiffAt_X1Ecc_y {L y Γ : ℝ} :
    ContDiffAt ℝ 1 (fun t ↦ X1Ecc L t Γ) y := by
  simp_rw [X1Ecc_def, B0_def, B1_def, P0_def, P0'_def, Q0_def, Q0'_def]; fun_prop

private lemma contDiffAt_X2Ecc_y {L y Γ : ℝ} (hp1 : 0 < P1 y Γ) :
    ContDiffAt ℝ 1 (fun t ↦ X2Ecc L t Γ) y := by
  have hB1 : ContDiffAt ℝ 1 (fun t ↦ calB1 L t Γ) y := by
    simp_rw [calB1_def, P1_def, P1'_def, Q1_def, Q1'_def]; fun_prop
  have hsq : ContDiffAt ℝ 1 (fun t ↦ Real.sqrt (P1 t Γ)) y :=
    (by simp_rw [P1_def]; fun_prop : ContDiffAt ℝ 1 (fun t ↦ P1 t Γ) y).sqrt hp1.ne'
  simp_rw [X2Ecc_def]
  exact contDiffAt_const.mul (hB1.div hsq (Real.sqrt_pos.mpr hp1).ne')

private lemma contDiffAt_FCal_y {sgn L y Γ : ℝ} (hp1 : 0 < P1 y Γ) :
    ContDiffAt ℝ 1 (fun t ↦ FCal sgn t Γ L) y := by
  simp_rw [FCal_eq_X1Ecc_add_X2Ecc]
  exact contDiffAt_X1Ecc_y.add (contDiffAt_const.mul (contDiffAt_X2Ecc_y hp1))

private lemma contDiffAt_gEcc_y {L y : ℝ} (hL : 0 < L) (hy : 0 < y) :
    ContDiffAt ℝ 1 (fun t ↦ gEcc L t) y := by
  simp_rw [gEcc_def]
  exact contDiffAt_const.div (by fun_prop) (by positivity)

private lemma contDiffAt_hEcc_y {L y Γ : ℝ} (hL : 0 < L) (hy : 0 < y) (hp1 : 0 < P1 y Γ) :
    ContDiffAt ℝ 1 (fun t ↦ hEcc L t Γ) y := by
  have hpref : ContDiffAt ℝ 1 (fun t ↦ rho0 * (alpha L) ^ 3 / (128 * L ^ 4 * t ^ 5)) y :=
    contDiffAt_const.div (by fun_prop) (by positivity)
  have hsq : ContDiffAt ℝ 1 (fun t ↦ Real.sqrt (P1 t Γ)) y :=
    (by simp_rw [P1_def]; fun_prop : ContDiffAt ℝ 1 (fun t ↦ P1 t Γ) y).sqrt hp1.ne'
  have hA1 : ContDiffAt ℝ 1 (fun t ↦ calA1 L t Γ) y := by
    simp_rw [calA1_def, Q1_def]; fun_prop
  simp_rw [hEcc_def]
  exact (hpref.mul hsq).mul hA1

/-- `C^1` regularity of `rHAVField L \Gamma` at any point `(x_0, y)` with `0 < L`, `0 < y`, and
`0 < P_1(y, \Gamma)`. -/
theorem contDiffAt_rHAVField {L y Γ x₀ : ℝ} (hL : 0 < L) (hy : 0 < y) (hp1 : 0 < P1 y Γ) :
    ContDiffAt ℝ 1 (rHAVField L Γ) (x₀, y) := by
  have hev_p1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y), 0 < P1 p.2 Γ :=
    (by simp_rw [P1_def]; fun_prop : Continuous fun p : ℝ × ℝ ↦ P1 p.2 Γ).continuousAt.eventually
      (lt_mem_nhds hp1)
  have hev_eq : rHAVField L Γ =ᶠ[𝓝 (x₀, y)] fun p : ℝ × ℝ ↦
      (-gEcc L p.2 * (X1Ecc L p.2 Γ + X2Ecc L p.2 Γ * Real.cos p.1),
        hEcc L p.2 Γ * Real.sin p.1) := by
    filter_upwards [hev_p1] with p hp
    rw [rHAVField_def, rHAVFieldX_eq_ecc hp, rHAVFieldY_eq_ecc]
  have hg : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ gEcc L p.2) (x₀, y) :=
    (contDiffAt_gEcc_y hL hy).fun_comp (x₀, y) contDiffAt_snd
  have hX1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ X1Ecc L p.2 Γ) (x₀, y) :=
    (contDiffAt_X1Ecc_y (L := L) (Γ := Γ)).fun_comp (x₀, y) contDiffAt_snd
  have hX2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ X2Ecc L p.2 Γ) (x₀, y) :=
    ContDiffAt.fun_comp (g := fun t ↦ X2Ecc L t Γ) (f := Prod.snd) (x₀, y)
      (contDiffAt_X2Ecc_y (L := L) hp1) contDiffAt_snd
  have hcos : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.cos p.1) (x₀, y) :=
    Real.contDiff_cos.contDiffAt.fun_comp (x₀, y) contDiffAt_fst
  have hh : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ hEcc L p.2 Γ) (x₀, y) :=
    (contDiffAt_hEcc_y hL hy hp1).fun_comp (x₀, y) contDiffAt_snd
  have hsin : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.sin p.1) (x₀, y) :=
    Real.contDiff_sin.contDiffAt.fun_comp (x₀, y) contDiffAt_fst
  have h1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦
      -gEcc L p.2 * (X1Ecc L p.2 Γ + X2Ecc L p.2 Γ * Real.cos p.1)) (x₀, y) :=
    hg.neg.mul (hX1.add (hX2.mul hcos))
  have h2 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ hEcc L p.2 Γ * Real.sin p.1) (x₀, y) :=
    hh.mul hsin
  exact (h1.prodMk h2).congr_of_eventuallyEq hev_eq

private lemma hasFDerivAt_mul_of_zero {u v : ℝ × ℝ → ℝ} {L_v : (ℝ × ℝ) →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u p) (hv : HasFDerivAt v L_v p) (hv0 : v p = 0) :
    HasFDerivAt (fun q ↦ u q * v q) (u p • L_v) p := by
  have hm := hu.hasFDerivAt.mul hv
  refine hm.congr_fderiv ?_
  ext <;> simp [hv0]

/-- Exact Fréchet derivative of `rHAVField L \Gamma` at an eccentric equilibrium `(x_0, y)` with
`\sin x_0 = 0`, `\cos x_0 = \mathrm{sgn}`, and `\mathcal{F}_{\mathrm{sgn}}(y, \Gamma; L) = 0`. -/
theorem hasFDerivAt_rHAVField_ecc {sgn L y Γ x₀ : ℝ} (hsin : Real.sin x₀ = 0)
    (hcos : Real.cos x₀ = sgn) (hL : 0 < L) (hy : 0 < y) (hp1 : 0 < P1 y Γ)
    (hF0 : FCal sgn y Γ L = 0) :
    HasFDerivAt (rHAVField L Γ) (ODE.prodMatrixCLM (eccJac sgn L y Γ)) (x₀, y) := by
  have hev_p1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₀, y), 0 < P1 p.2 Γ :=
    (by simp_rw [P1_def]; fun_prop : Continuous fun p : ℝ × ℝ ↦ P1 p.2 Γ).continuousAt.eventually
      (lt_mem_nhds hp1)
  have hev_eq : rHAVField L Γ =ᶠ[𝓝 (x₀, y)] fun p : ℝ × ℝ ↦
      (-gEcc L p.2 * (FCal sgn p.2 Γ L + X2Ecc L p.2 Γ * (Real.cos p.1 - sgn)),
        hEcc L p.2 Γ * Real.sin p.1) := by
    filter_upwards [hev_p1] with p hp
    rw [rHAVField_def, rHAVFieldX_eq_ecc hp, rHAVFieldY_eq_ecc, FCal_eq_X1Ecc_add_X2Ecc]
    ext <;> ring
  have hF_d : HasDerivAt (fun t ↦ FCal sgn t Γ L) (deriv (fun t ↦ FCal sgn t Γ L) y) y :=
    ((contDiffAt_FCal_y hp1).differentiableAt (by simp)).hasDerivAt
  have hF_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ FCal sgn p.2 Γ L)
      (deriv (fun t ↦ FCal sgn t Γ L) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y) := by
    have h := hF_d.hasFDerivAt.comp (x₀, y) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h.congr_fderiv ?_
    ext <;> simp
  have hcos_fd :
      HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.1 - sgn) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x₀, y) := by
    have hd : HasDerivAt (fun x ↦ Real.cos x - sgn) 0 x₀ := by
      simpa [hsin] using (Real.hasDerivAt_cos x₀).sub_const sgn
    have h := hd.hasFDerivAt.comp (x₀, y) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h.congr_fderiv ?_
    ext <;> simp
  have hX2_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ X2Ecc L p.2 Γ) (x₀, y) :=
    (ContDiffAt.fun_comp (g := fun t ↦ X2Ecc L t Γ) (f := Prod.snd) (x₀, y)
      (contDiffAt_X2Ecc_y (L := L) hp1) contDiffAt_snd).differentiableAt (by simp)
  have hrem_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ X2Ecc L p.2 Γ * (Real.cos p.1 - sgn))
      (0 : (ℝ × ℝ) →L[ℝ] ℝ) (x₀, y) := by
    simpa only [smul_zero] using hasFDerivAt_mul_of_zero hX2_diff hcos_fd (by simp [hcos])
  have hB_fd :
      HasFDerivAt (fun p : ℝ × ℝ ↦ FCal sgn p.2 Γ L + X2Ecc L p.2 Γ * (Real.cos p.1 - sgn))
        (deriv (fun t ↦ FCal sgn t Γ L) y • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y) := by
    simpa only [add_zero] using hF_fd.fun_add hrem_fd
  have hg_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -gEcc L p.2) (x₀, y) :=
    ((contDiffAt_gEcc_y hL hy).fun_comp (x₀, y) contDiffAt_snd).neg.differentiableAt (by simp)
  have hf1 : HasFDerivAt
      (fun p : ℝ × ℝ ↦ -gEcc L p.2 * (FCal sgn p.2 Γ L + X2Ecc L p.2 Γ * (Real.cos p.1 - sgn)))
      ((-gEcc L y * deriv (fun t ↦ FCal sgn t Γ L) y) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀, y) := by
    have h := hasFDerivAt_mul_of_zero hg_diff hB_fd (by simp [hF0, hcos])
    rwa [smul_smul] at h
  have hh_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ hEcc L p.2 Γ) (x₀, y) :=
    ((contDiffAt_hEcc_y hL hy hp1).fun_comp (x₀, y) contDiffAt_snd).differentiableAt (by simp)
  have hsin_fd : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.1)
      (sgn • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y) := by
    have hd : HasDerivAt Real.sin sgn x₀ := hcos ▸ Real.hasDerivAt_sin x₀
    have h := hd.hasFDerivAt.comp (x₀, y) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    refine h.congr_fderiv ?_
    ext <;> simp
  have hf2 : HasFDerivAt (fun p : ℝ × ℝ ↦ hEcc L p.2 Γ * Real.sin p.1)
      ((sgn * hEcc L y Γ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (x₀, y) := by
    have h := hasFDerivAt_mul_of_zero hh_diff hsin_fd hsin
    rw [smul_smul, mul_comm (hEcc L y Γ) sgn] at h; exact h
  refine ((hf1.prodMk hf2).congr_fderiv ?_).congr_of_eventuallyEq hev_eq
  ext <;> simp [ODE.prodMatrixCLM_apply, eccJac_def]

/-! ### Section 2: Implicit Differentiation (`\eqref{finexprmathcalE}`) and Derivative Signs -/

/-- Rescaling identity `\Gamma_+(y; L) = L \hat\Gamma_+(y / L; L)` for `L \ne 0`. -/
lemma GammaEccPos_eq_mul_hatGammaPos {L : ℝ} (hL : L ≠ 0) (y : ℝ) :
    GammaEccPos y L = L * hatGammaPos (y / L) L := by
  rw [GammaEccPos_def, hatGammaPos_def]; field_simp [hL]

/-- Rescaling identity `\Gamma_-(y; L) = L \hat\Gamma_-(y / L; L)` for `L \ne 0`. -/
lemma GammaEccNeg_eq_mul_hatGammaNeg {L : ℝ} (hL : L ≠ 0) (y : ℝ) :
    GammaEccNeg y L = L * hatGammaNeg (y / L) L := by
  rw [GammaEccNeg_def, hatGammaNeg_def]; field_simp [hL]

/-- Exact derivative relation `\partial_y \Gamma_+(y; L) = \partial_{\hat y} \hat\Gamma_+(y/L; L)`.
-/
theorem deriv_GammaEccPos_eq {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    deriv (fun t ↦ GammaEccPos t L) y = deriv (fun yHat ↦ hatGammaPos yHat L) (y / L) := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hhat_diff : DifferentiableAt ℝ (fun yHat ↦ hatGammaPos yHat L) (y / L) := by
    have hs : ContDiffAt ℝ ω (fun yHat ↦ sPosFun yHat L) (y / L) :=
      ContDiffAt.comp (g := Function.uncurry sPosFun) (f := fun z ↦ (z, L)) (y / L)
        (sPosFun_contDiffAt_omega hyHat hL) (contDiffAt_id.prodMk contDiffAt_const)
    simp_rw [hatGammaPos_def]
    exact differentiableAt_id.mul (hs.differentiableAt (by simp))
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / L) (1 / L) y :=
    (hasDerivAt_id' y).div_const L
  have hcomp : HasDerivAt (fun t ↦ L * hatGammaPos (t / L) L)
      (L * (deriv (fun yHat ↦ hatGammaPos yHat L) (y / L) * (1 / L))) y := by
    simpa only [Function.comp_def] using (hhat_diff.hasDerivAt.comp y hdiv).const_mul L
  have heq : (fun t ↦ GammaEccPos t L) = fun t ↦ L * hatGammaPos (t / L) L :=
    funext (GammaEccPos_eq_mul_hatGammaPos hL.1.ne')
  rw [heq, hcomp.deriv]; field_simp [hL.1.ne']

/-- Exact derivative relation `\partial_y \Gamma_-(y; L) = \partial_{\hat y} \hat\Gamma_-(y/L; L)`.
-/
theorem deriv_GammaEccNeg_eq {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    deriv (fun t ↦ GammaEccNeg t L) y = deriv (fun yHat ↦ hatGammaNeg yHat L) (y / L) := by
  have hyHat : y / L ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hy.1 hL.1, (div_le_iff₀ hL.1).mpr (by linarith [hy.2])⟩
  have hhat_diff : DifferentiableAt ℝ (fun yHat ↦ hatGammaNeg yHat L) (y / L) := by
    have hs : ContDiffAt ℝ ω (fun yHat ↦ sNegFun yHat L) (y / L) :=
      ContDiffAt.comp (g := Function.uncurry sNegFun) (f := fun z ↦ (z, L)) (y / L)
        (sNegFun_contDiffAt_omega hyHat hL) (contDiffAt_id.prodMk contDiffAt_const)
    simp_rw [hatGammaNeg_def]
    exact differentiableAt_id.mul (hs.differentiableAt (by simp))
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / L) (1 / L) y :=
    (hasDerivAt_id' y).div_const L
  have hcomp : HasDerivAt (fun t ↦ L * hatGammaNeg (t / L) L)
      (L * (deriv (fun yHat ↦ hatGammaNeg yHat L) (y / L) * (1 / L))) y := by
    simpa only [Function.comp_def] using (hhat_diff.hasDerivAt.comp y hdiv).const_mul L
  have heq : (fun t ↦ GammaEccNeg t L) = fun t ↦ L * hatGammaNeg (t / L) L :=
    funext (GammaEccNeg_eq_mul_hatGammaNeg hL.1.ne')
  rw [heq, hcomp.deriv]; field_simp [hL.1.ne']

private lemma contDiffAt_FCal_pair {sgn L y Γ : ℝ} (hp1 : 0 < P1 y Γ) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ FCal sgn p.1 p.2 L) (y, Γ) := by
  have hX1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ B0 L p.1 p.2 + (alpha L) ^ 3 * B1 L p.1 p.2)
      (y, Γ) := by
    simp_rw [B0_def, B1_def, P0_def, P0'_def, Q0_def, Q0'_def]; fun_prop
  have hB1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ calB1 L p.1 p.2) (y, Γ) := by
    simp_rw [calB1_def, P1_def, P1'_def, Q1_def, Q1'_def]; fun_prop
  have hsq : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ Real.sqrt (P1 p.1 p.2)) (y, Γ) :=
    (by simp_rw [P1_def]; fun_prop : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ P1 p.1 p.2) (y, Γ)).sqrt
      hp1.ne'
  simp_rw [FCal_def]
  exact hX1.add (contDiffAt_const.mul (hB1.div hsq (Real.sqrt_pos.mpr hp1).ne'))

private lemma implicit_deriv_FCal_within {sgn L y : ℝ} {γ : ℝ → ℝ} (hy0 : 0 < y)
    (hp1 : 0 < P1 y (γ y)) (hγ_diff : DifferentiableAt ℝ γ y)
    (hzero_on : ∀ t ∈ Set.Ioc (0 : ℝ) y, FCal sgn t (γ t) L = 0) :
    deriv (fun t ↦ FCal sgn t (γ y) L) y =
      -deriv (fun g ↦ FCal sgn y g L) (γ y) * deriv γ y := by
  set F : ℝ × ℝ → ℝ := fun p ↦ FCal sgn p.1 p.2 L
  have hF_diff : DifferentiableAt ℝ F (y, γ y) :=
    (contDiffAt_FCal_pair hp1).differentiableAt (by simp)
  have hF_fd := hF_diff.hasFDerivAt
  have hcomp_t : HasDerivAt (fun t ↦ F (t, γ y)) (fderiv ℝ F (y, γ y) (1, 0)) y := by
    simpa only [Function.comp_def] using
      hF_fd.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk (hasDerivAt_const y (γ y)))
  have hcomp_g : HasDerivAt (fun g ↦ F (y, g)) (fderiv ℝ F (y, γ y) (0, 1)) (γ y) := by
    simpa only [Function.comp_def] using
      hF_fd.comp_hasDerivAt (γ y) ((hasDerivAt_const (γ y) y).prodMk (hasDerivAt_id' (γ y)))
  have hcomp_curve : HasDerivAt (fun t ↦ F (t, γ t)) (fderiv ℝ F (y, γ y) (1, deriv γ y)) y := by
    simpa only [Function.comp_def] using
      hF_fd.comp_hasDerivAt y ((hasDerivAt_id' y).prodMk hγ_diff.hasDerivAt)
  have hzero_within : HasDerivWithinAt (fun t ↦ F (t, γ t)) 0 (Set.Ioc 0 y) y := by
    refine (hasDerivWithinAt_const y (Set.Ioc (0 : ℝ) y) (0 : ℝ)).congr
      (fun t ht ↦ hzero_on t ht) (hzero_on y ⟨hy0, le_rfl⟩)
  have hev_nhds : Set.Ioc (0 : ℝ) y =ᶠ[𝓝 y] Set.Iic y := by
    filter_upwards [lt_mem_nhds hy0] with t ht
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
  have hd1 := hcomp_curve.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic y)
  have hd2 := (hzero_within.congr_set hev_nhds).derivWithin (uniqueDiffWithinAt_Iic y)
  have hzero : fderiv ℝ F (y, γ y) (1, deriv γ y) = 0 := hd1.symm.trans hd2
  have hlin : fderiv ℝ F (y, γ y) (1, deriv γ y) =
      fderiv ℝ F (y, γ y) (1, 0) + deriv γ y * fderiv ℝ F (y, γ y) (0, 1) := by
    have hvec : ((1 : ℝ), deriv γ y) = (1, 0) + deriv γ y • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hvec, map_add, map_smul, smul_eq_mul]
  rw [hcomp_t.deriv, hcomp_g.deriv]
  linarith

/-- Implicit differentiation identity for the `(0, y)` family (`\eqref{finexprmathcalE}`). -/
theorem deriv_FCalPos_y_eq {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    deriv (fun t ↦ FCal 1 t (GammaEccPos y L) L) y =
      -deriv (fun g ↦ FCal 1 y g L) (GammaEccPos y L) * deriv (fun t ↦ GammaEccPos t L) y := by
  have hp1 := P1_pos_of_Ioo hy.1 (GammaEccPos_mem_Ioo hL hy)
  have hγ_diff : DifferentiableAt ℝ (fun t ↦ GammaEccPos t L) y := by
    have hcd : ContDiffAt ℝ ω (fun t ↦ GammaEccPos t L) y :=
      ContDiffAt.comp (g := Function.uncurry GammaEccPos) (f := fun t ↦ (t, L)) y
        (GammaEccPos_contDiffAt_omega hL hy) (contDiffAt_id.prodMk contDiffAt_const)
    exact hcd.differentiableAt (by simp)
  exact implicit_deriv_FCal_within (γ := fun t ↦ GammaEccPos t L) hy.1 hp1 hγ_diff fun t ht ↦ by
    rw [← FCalPos_def]; exact FCalPos_GammaEccPos hL ⟨ht.1, ht.2.trans hy.2⟩

/-- Implicit differentiation identity for the `(\pi, y)` family (`\eqref{finexprmathcalE}`). -/
theorem deriv_FCalNeg_y_eq {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    deriv (fun t ↦ FCal (-1) t (GammaEccNeg y L) L) y =
      -deriv (fun g ↦ FCal (-1) y g L) (GammaEccNeg y L) * deriv (fun t ↦ GammaEccNeg t L) y := by
  have hp1 := P1_pos_of_Ioo hy.1 (GammaEccNeg_mem_Ioo hL hy)
  have hγ_diff : DifferentiableAt ℝ (fun t ↦ GammaEccNeg t L) y := by
    have hcd : ContDiffAt ℝ ω (fun t ↦ GammaEccNeg t L) y :=
      ContDiffAt.comp (g := Function.uncurry GammaEccNeg) (f := fun t ↦ (t, L)) y
        (GammaEccNeg_contDiffAt_omega hL hy) (contDiffAt_id.prodMk contDiffAt_const)
    exact hcd.differentiableAt (by simp)
  exact implicit_deriv_FCal_within (γ := fun t ↦ GammaEccNeg t L) hy.1 hp1 hγ_diff fun t ht ↦ by
    rw [← FCalNeg_def]; exact FCalNeg_GammaEccNeg hL ⟨ht.1, ht.2.trans hy.2⟩

/-- Exact `\mathcal{E}_+(y; L)` identity (`\eqref{finexprmathcalE}`, positive sign). -/
theorem ECal_pos_eq {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    ECal 1 L y =
      -deriv (fun g ↦ FCal 1 y g L) (GammaEccPos y L) * deriv (fun t ↦ GammaEccPos t L) y := by
  rw [ECal_def, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  exact deriv_FCalPos_y_eq hL hy

/-- Exact `\mathcal{E}_-(y; L)` identity (`\eqref{finexprmathcalE}`, negative sign). -/
theorem ECal_neg_eq {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ioc (0 : ℝ) (L / 2)) :
    ECal (-1) L y =
      deriv (fun g ↦ FCal (-1) y g L) (GammaEccNeg y L) * deriv (fun t ↦ GammaEccNeg t L) y := by
  rw [ECal_def, ite_eq_right_iff.mpr (by norm_num), deriv_FCalNeg_y_eq hL hy]; ring

/-! ### Section 2b: Derivative Signs of `\Gamma_{\pm}(\cdot; L)` -/

private lemma GCalNeg_eq_delta (s yHat L : ℝ) :
    GCalNeg s yHat L =
      aEcc s + 2 * delta L * (bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5) := by
  rw [GCalNeg_def, GCal_eq_delta, bEccNeg_def, cEccNeg_def]

private lemma rad_pos_of_Icc_half {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < 3 - 2 * s - s ^ 2 := by
  rw [show 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) by ring]
  exact mul_pos (by linarith [hs.2]) (by linarith [hs.1])

private lemma GCalPos_deriv_y_neg_coeff {s yHat : ℝ}
    (hs : s ∈ Set.Icc mResonance (3 / 2 * mResonance))
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) :
    3 * bEccPos s + 5 * cEccPos s * yHat ^ 2 < 0 := by
  have hs0 : (0.174774 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hs_sub : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨mResonance_pos.le.trans hs.1, hs.2.trans (by linarith [mResonance_bounds.2])⟩
  have hs_le : s ≤ 0.174774 := hs.2.trans (by linarith [mResonance_bounds.2])
  have hb_le := bEccPos_strictMonoOn.monotoneOn hs_sub hs0 hs_le
  have hc_le := cEccPos_strictMonoOn.monotoneOn hs_sub hs0 hs_le
  set r0 := Real.sqrt (3 - 2 * (0.174774 : ℝ) - 0.174774 ^ 2)
  have hr1 : 1.618611 < r0 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr2 : r0 < 1.618615 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr0 : 0 < r0 := lt_trans (by norm_num) hr1
  have hb0 : bEccPos 0.174774 < 1.7846 := by
    rw [bEccPos_def, bEcc_def, show Real.sqrt (3 - 2 * (0.174774 : ℝ) - 0.174774 ^ 2) = r0 from rfl]
    have hdiv : 20 * U2_10 * (3 + 0.174774) / (3 * r0) < 7.1585 := by
      rw [div_lt_iff₀ (by positivity)]; norm_num [U2_10_def]; linarith
    norm_num [U2_00_def]; nlinarith
  have hc0 : cEccPos 0.174774 < -78.79392 := by
    rw [cEccPos_def, cEcc_def, show Real.sqrt (3 - 2 * (0.174774 : ℝ) - 0.174774 ^ 2) = r0 from rfl]
    have hdiv : 7.15838 < 20 * U2_10 * (3 + 0.174774) / (3 * r0) := by
      rw [lt_div_iff₀ (by positivity)]; norm_num [U2_10_def]; linarith
    norm_num [U2_00_def]; nlinarith
  have hy2 : (0.11658 : ℝ) ^ 2 < yHat ^ 2 := by nlinarith [hatYMin_bounds.1, hy.1]
  nlinarith

private lemma hatGammaPos_hasDerivAt {yHat L : ℝ} (hy : yHat ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    HasDerivAt (fun y ↦ hatGammaPos y L)
      ((sPosFun yHat L * GCalDerivS 1 (sPosFun yHat L) yHat L -
        yHat * (2 * delta L * (3 * bEccPos (sPosFun yHat L) * yHat ^ 2 +
          5 * cEccPos (sPosFun yHat L) * yHat ^ 4))) /
        GCalDerivS 1 (sPosFun yHat L) yHat L) yHat := by
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hy.1, hy.2.le⟩
  have hs_cd : ContDiffAt ℝ ω (fun y ↦ sPosFun y L) yHat :=
    ContDiffAt.comp (g := Function.uncurry sPosFun) (f := fun y ↦ (y, L)) yHat
      (sPosFun_contDiffAt_omega hy_ioc hL) (contDiffAt_id.prodMk contDiffAt_const)
  have hs' := (hs_cd.differentiableAt (by simp)).hasDerivAt
  set s := sPosFun yHat L
  have hs_oo := sPosFun_mem_Ioo hy_ioc hL
  have hs_cc : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨hs_oo.1.le, hs_oo.2.le.trans (by linarith [mResonance_bounds.2])⟩
  have hrad := rad_pos_of_Icc_half hs_cc
  have hy3 := (hasDerivAt_pow 3 yHat).congr_deriv
    (show ((3 : ℕ) : ℝ) * yHat ^ 2 = 3 * yHat ^ 2 by norm_num)
  have hy5 := (hasDerivAt_pow 5 yHat).congr_deriv
    (show ((5 : ℕ) : ℝ) * yHat ^ 4 = 5 * yHat ^ 4 by norm_num)
  have hp3 := ((bEcc_hasDerivAt (sgn := 1) hrad).comp yHat hs').fun_mul hy3
  have hp5 := ((cEcc_hasDerivAt (sgn := 1) hrad).comp yHat hs').fun_mul hy5
  have hpoly_d := ((aEcc_hasDerivAt s).comp yHat hs').fun_add
    ((hp3.fun_add hp5).const_mul (2 * delta L))
  have hev : (fun y ↦ aEcc (sPosFun y L) +
      2 * delta L * (bEcc 1 (sPosFun y L) * y ^ 3 + cEcc 1 (sPosFun y L) * y ^ 5)) =ᶠ[𝓝 yHat]
      (0 : ℝ → ℝ) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun y hy_m ↦ by
      dsimp only; rw [← GCal_eq_delta, ← GCalPos_def]
      exact GCalPos_sPosFun ⟨hy_m.1, hy_m.2.le⟩ hL
  have hzero_d := hpoly_d.unique ((hasDerivAt_const yHat (0 : ℝ)).congr_of_eventuallyEq hev)
  dsimp only [Function.comp_apply] at hzero_d
  have hd_pos := GCalDerivS_pos (sgn := 1) (by norm_num) hs_cc hy.1 hL.1
  have hG_eq : aEccDeriv s * deriv (fun y ↦ sPosFun y L) yHat + 2 * delta L *
      ((bEccDeriv 1 s * deriv (fun y ↦ sPosFun y L) yHat * yHat ^ 3 + bEcc 1 s * (3 * yHat ^ 2)) +
        (cEccDeriv 1 s * deriv (fun y ↦ sPosFun y L) yHat * yHat ^ 5 + cEcc 1 s * (5 * yHat ^ 4))) =
      GCalDerivS 1 s yHat L * deriv (fun y ↦ sPosFun y L) yHat + 2 * delta L *
        (3 * bEccPos s * yHat ^ 2 + 5 * cEccPos s * yHat ^ 4) := by
    rw [GCalDerivS_def, delta_def, bEccPos_def, cEccPos_def]; ring
  have hs'_eq : deriv (fun y ↦ sPosFun y L) yHat =
      -(2 * delta L * (3 * bEccPos s * yHat ^ 2 + 5 * cEccPos s * yHat ^ 4)) /
        GCalDerivS 1 s yHat L := by rw [eq_div_iff hd_pos.ne']; linarith [hzero_d, hG_eq]
  simp_rw [hatGammaPos_def]
  refine ((hasDerivAt_id' yHat).fun_mul hs').congr_deriv ?_
  rw [hs'_eq]; field_simp [hd_pos.ne']; dsimp [s]; ring

/-- Strict positivity of `\partial_{\hat y} \hat\Gamma_+(\hat y; L)` on `[\hat y_{\min}, 1/2)`.
-/
theorem deriv_hatGammaPos_pos {L yHat : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : yHat ∈ Set.Ico hatYMin (1 / 2)) :
    0 < deriv (fun t ↦ hatGammaPos t L) yHat := by
  have hy0 : 0 < yHat := hatYMin_pos.trans_le hy.1
  have hy_oo : yHat ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hy0, hy.2⟩
  have hs_ge : mResonance ≤ sPosFun yHat L := by
    rcases eq_or_lt_of_le hy.1 with rfl | hlt
    · rw [sPosFun_hatYMin hL]
    · exact (sPosFun_mem_Ioo_of_gt ⟨hlt, hy.2.le⟩ hL).1.le
  have hs_le : sPosFun yHat L ≤ 3 / 2 * mResonance :=
    (sPosFun_mem_Ioo ⟨hy0, hy.2.le⟩ hL).2.le
  have hs_cc : sPosFun yHat L ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨mResonance_pos.le.trans hs_ge, hs_le.trans (by linarith [mResonance_bounds.2])⟩
  have hgd := GCalDerivS_pos (sgn := 1) (by norm_num) hs_cc hy0 hL.1
  have hneg := GCalPos_deriv_y_neg_coeff ⟨hs_ge, hs_le⟩ ⟨hy.1, hy.2.le⟩
  have hdel := delta_pos hL.1
  have hdy_neg : 2 * delta L * (3 * bEccPos (sPosFun yHat L) * yHat ^ 2 +
      5 * cEccPos (sPosFun yHat L) * yHat ^ 4) < 0 := by
    rw [show 3 * bEccPos (sPosFun yHat L) * yHat ^ 2 + 5 * cEccPos (sPosFun yHat L) * yHat ^ 4 =
      yHat ^ 2 * (3 * bEccPos (sPosFun yHat L) + 5 * cEccPos (sPosFun yHat L) * yHat ^ 2) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg (by positivity) hneg)
  rw [(hatGammaPos_hasDerivAt hy_oo hL).deriv]
  exact div_pos (by nlinarith [mul_pos (mResonance_pos.trans_le hs_ge) hgd]) hgd

/-- Strict positivity of `\partial_y \Gamma_+(y; L)` on `[L \hat y_{\min}, L / 2)`. -/
theorem deriv_GammaEccPos_pos {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ico (L * hatYMin) (L / 2)) :
    0 < deriv (fun t ↦ GammaEccPos t L) y := by
  have hy_ioc : y ∈ Set.Ioc (0 : ℝ) (L / 2) :=
    ⟨(mul_pos hL.1 hatYMin_pos).trans_le hy.1, hy.2.le⟩
  rw [deriv_GammaEccPos_eq hL hy_ioc]
  exact deriv_hatGammaPos_pos hL
    ⟨(le_div_iff₀ hL.1).mpr (by linarith [hy.1]), (div_lt_iff₀ hL.1).mpr (by linarith [hy.2])⟩

private lemma hatGammaNeg_hasDerivAt_of_Ioc {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc (0 : ℝ) LMax) :
    HasDerivAt (fun y ↦ hatGammaNeg y L)
      (HCal (sNegFun yHat L) yHat L / GCalDerivS (-1) (sNegFun yHat L) yHat L) yHat := by
  have hs_cd : ContDiffAt ℝ ω (fun y ↦ sNegFun y L) yHat :=
    ContDiffAt.comp (g := Function.uncurry sNegFun) (f := fun y ↦ (y, L)) yHat
      (sNegFun_contDiffAt_omega hy hL) (contDiffAt_id.prodMk contDiffAt_const)
  have hs' := (hs_cd.differentiableAt (by simp)).hasDerivAt
  set s := sNegFun yHat L
  have hs_oo := sNegFun_mem_Ioo hy hL
  have hs_cc : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
  have hrad := rad_pos_of_Icc_half hs_cc
  have hy3 := (hasDerivAt_pow 3 yHat).congr_deriv
    (show ((3 : ℕ) : ℝ) * yHat ^ 2 = 3 * yHat ^ 2 by norm_num)
  have hy5 := (hasDerivAt_pow 5 yHat).congr_deriv
    (show ((5 : ℕ) : ℝ) * yHat ^ 4 = 5 * yHat ^ 4 by norm_num)
  have hp3 := ((bEcc_hasDerivAt (sgn := -1) hrad).comp yHat hs').fun_mul hy3
  have hp5 := ((cEcc_hasDerivAt (sgn := -1) hrad).comp yHat hs').fun_mul hy5
  have hpoly_d := ((aEcc_hasDerivAt s).comp yHat hs').fun_add
    ((hp3.fun_add hp5).const_mul (2 * delta L))
  have hzero_within : HasDerivWithinAt
      (fun y ↦ aEcc (sNegFun y L) +
        2 * delta L * (bEcc (-1) (sNegFun y L) * y ^ 3 + cEcc (-1) (sNegFun y L) * y ^ 5))
      0 (Set.Ioc 0 yHat) yHat := by
    refine (hasDerivWithinAt_const yHat (Set.Ioc (0 : ℝ) yHat) (0 : ℝ)).congr ?_ ?_
    · intro y hy_m
      rw [← bEccNeg_def, ← cEccNeg_def, ← GCalNeg_eq_delta]
      exact GCalNeg_sNegFun ⟨hy_m.1, hy_m.2.trans hy.2⟩ hL
    · rw [← bEccNeg_def, ← cEccNeg_def, ← GCalNeg_eq_delta]; exact GCalNeg_sNegFun hy hL
  have hev_nhds : Set.Ioc (0 : ℝ) yHat =ᶠ[𝓝 yHat] Set.Iic yHat := by
    filter_upwards [lt_mem_nhds hy.1] with t ht
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
  have hd1 := hpoly_d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic yHat)
  have hd2 := (hzero_within.congr_set hev_nhds).derivWithin (uniqueDiffWithinAt_Iic yHat)
  have hzero_d : _ = (0 : ℝ) := hd1.symm.trans hd2
  dsimp only [Function.comp_apply] at hzero_d
  have hd_pos := GCalDerivS_pos (sgn := -1) (by norm_num) hs_cc hy.1 hL.1
  have hG_eq : aEccDeriv s * deriv (fun y ↦ sNegFun y L) yHat + 2 * delta L *
      ((bEccDeriv (-1) s * deriv (fun y ↦ sNegFun y L) yHat * yHat ^ 3 +
          bEcc (-1) s * (3 * yHat ^ 2)) +
        (cEccDeriv (-1) s * deriv (fun y ↦ sNegFun y L) yHat * yHat ^ 5 +
          cEcc (-1) s * (5 * yHat ^ 4))) =
      GCalDerivS (-1) s yHat L * deriv (fun y ↦ sNegFun y L) yHat + 2 * delta L *
        (3 * bEccNeg s * yHat ^ 2 + 5 * cEccNeg s * yHat ^ 4) := by
    rw [GCalDerivS_def, delta_def, bEccNeg_def, cEccNeg_def]; ring
  have hs'_eq : deriv (fun y ↦ sNegFun y L) yHat =
      -(2 * delta L * (3 * bEccNeg s * yHat ^ 2 + 5 * cEccNeg s * yHat ^ 4)) /
        GCalDerivS (-1) s yHat L := by rw [eq_div_iff hd_pos.ne']; linarith [hzero_d, hG_eq]
  simp_rw [hatGammaNeg_def]
  refine ((hasDerivAt_id' yHat).fun_mul hs').congr_deriv ?_
  rw [hs'_eq, HCal_def]; field_simp [hd_pos.ne']; dsimp [s]; ring

private def pNum0 (s : ℝ) : ℝ := 10 * U2_00 * (2 * s - 23 * s ^ 2 - 36 * s ^ 3 - 15 * s ^ 4)
private def pNum1 (s : ℝ) : ℝ :=
  20 * U2_10 * (3 * s ^ 2 - 52 * s ^ 3 + 2 * s ^ 4 + 56 * s ^ 5 + 15 * s ^ 6)
private def qDen0 (s : ℝ) : ℝ := 8 * U2_00 * (5 - 60 * s + 85 * s ^ 2 + 90 * s ^ 3)
private def qDen1 (s : ℝ) : ℝ :=
  20 * U2_10 * (180 - 1968 * s + 1064 * s ^ 2 + 1520 * s ^ 3 - 460 * s ^ 4 - 240 * s ^ 5)

private lemma one_sub_ne_zero_of_rad_pos {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    1 - s ≠ 0 ∧ 3 + s ≠ 0 := by
  have hfac : 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) := by ring
  exact ⟨fun h ↦ by rw [h, zero_mul] at hfac; linarith,
    fun h ↦ by rw [h, mul_zero] at hfac; linarith⟩

private lemma bBar_eq {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    bBar s = s * bEccDeriv (-1) s - 3 * bEccNeg s := by
  obtain ⟨h1s, h3s⟩ := one_sub_ne_zero_of_rad_pos hs
  have hr_ne := Real.sqrt_ne_zero'.mpr hs
  rw [bBar_def, bEccDeriv_def, bEccNeg_def, bEcc_def,
    show 3 - 2 * s - s ^ 2 = (1 - s) * (3 + s) by ring]
  field_simp [h1s, h3s, hr_ne]; ring

private lemma cBar_eq {s : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    cBar s = s * cEccDeriv (-1) s - 5 * cEccNeg s := by
  have h1s := (one_sub_ne_zero_of_rad_pos hs).1; have hr_ne := Real.sqrt_ne_zero'.mpr hs
  rw [cBar_def, cEccDeriv_def, cEccNeg_def, cEcc_def]; field_simp [h1s, hr_ne]; ring

private lemma HCal_eq_bar {s yHat L : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2) :
    HCal s yHat L = aBar s + 2 * delta L * (bBar s * yHat ^ 3 + cBar s * yHat ^ 5) := by
  rw [HCal_def, GCalDerivS_def, delta_def,
    show aBar s = s * aEccDeriv s by rw [aBar_def, aEccDeriv_def]; ring,
    bBar_eq hs, cBar_eq hs, bEccNeg_def, cEccNeg_def]; ring

private lemma HCal_eq_of_GCalNeg_zero {s yHat L : ℝ} (hs : 0 < 3 - 2 * s - s ^ 2)
    (hy0 : 0 < yHat) (hG : GCalNeg s yHat L = 0) :
    (bEccNeg s + cEccNeg s * yHat ^ 2) * HCal s yHat L = yStarDen s * yHat ^ 2 - yStarNum s := by
  rw [GCalNeg_eq_delta] at hG
  have h2del : 2 * delta L * yHat ^ 3 * (bEccNeg s + cEccNeg s * yHat ^ 2) = -aEcc s := by
    have : yHat ^ 3 ≠ 0 := pow_ne_zero 3 hy0.ne'; linear_combination hG
  rw [HCal_eq_bar hs, yStarDen_def, yStarNum_def]
  calc (bEccNeg s + cEccNeg s * yHat ^ 2) *
          (aBar s + 2 * delta L * (bBar s * yHat ^ 3 + cBar s * yHat ^ 5))
      = aBar s * (bEccNeg s + cEccNeg s * yHat ^ 2) +
          (2 * delta L * yHat ^ 3 * (bEccNeg s + cEccNeg s * yHat ^ 2)) *
            (bBar s + cBar s * yHat ^ 2) := by ring
    _ = (aBar s * cEccNeg s - aEcc s * cBar s) * yHat ^ 2 -
          (aEcc s * bBar s - aBar s * bEccNeg s) := by rw [h2del]; ring

private lemma yStar_bounds_point (s R₁ R₂ : ℝ) (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2)
    (hR₁ : R₁ ^ 2 < 3 - 2 * s - s ^ 2) (hR₂ : 3 - 2 * s - s ^ 2 < R₂ ^ 2)
    (hR₁0 : 0 < R₁) (hR₂0 : 0 < R₂) (hp1 : pNum1 s ≤ 0) (hq1 : 0 ≤ qDen1 s) :
    pNum0 s - pNum1 s / (3 * (1 - s) * R₂) ≤ yStarNum s ∧
      yStarNum s ≤ pNum0 s - pNum1 s / (3 * (1 - s) * R₁) ∧
      qDen0 s - qDen1 s / (3 * (1 - s) * R₁) ≤ yStarDen s ∧
      yStarDen s ≤ qDen0 s - qDen1 s / (3 * (1 - s) * R₂) := by
  have hrad := rad_pos_of_Icc_half ⟨hs0, hs2⟩
  have h1s := (one_sub_ne_zero_of_rad_pos hrad).1; have hr_ne := Real.sqrt_ne_zero'.mpr hrad
  have hsq₁ := Real.lt_sqrt_of_sq_lt hR₁; have hsq₂ := (Real.sqrt_lt' hR₂0).mpr hR₂
  have hd1 : 3 * (1 - s) * R₁ < 3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2) := by nlinarith
  have hd2 : 3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2) < 3 * (1 - s) * R₂ := by nlinarith
  have hdn : 0 < 3 * (1 - s) * R₁ := by linarith [mul_pos (by linarith : 0 < 1 - s) hR₁0]
  have hp_lo := div_le_div_of_nonneg_left (neg_nonneg.mpr hp1) (by linarith) hd2.le
  have hp_hi := div_le_div_of_nonneg_left (neg_nonneg.mpr hp1) hdn hd1.le
  have hq_lo := div_le_div_of_nonneg_left hq1 (by linarith) hd2.le
  have hq_hi := div_le_div_of_nonneg_left hq1 hdn hd1.le
  have hnum : yStarNum s = pNum0 s - pNum1 s / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := by
    rw [yStarNum_def, aEcc_def, aBar_def, bBar_def, bEccNeg_def, bEcc_def, pNum0, pNum1]
    field_simp [h1s, hr_ne]; ring
  have hden : yStarDen s = qDen0 s - qDen1 s / (3 * (1 - s) * Real.sqrt (3 - 2 * s - s ^ 2)) := by
    rw [yStarDen_def, aEcc_def, aBar_def, cBar_def, cEccNeg_def, cEcc_def, qDen0, qDen1]
    field_simp [h1s, hr_ne]; ring
  rw [hnum, hden]
  rw [sub_eq_add_neg (pNum0 s), sub_eq_add_neg (pNum0 s), sub_eq_add_neg (pNum0 s),
    ← neg_div, ← neg_div, ← neg_div]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma yStar_008_0097_bounds :
    (-0.03078 < yStarNum 0.08 ∧ yStarNum 0.08 < -0.03077 ∧ yStarDen 0.08 < -66.180) ∧
    (yStarNum 0.097 < -0.35 ∧ -1.2 < yStarDen 0.097 ∧ yStarDen 0.097 < 0) := by
  have h8 := yStar_bounds_point 0.08 1.683329 1.683332 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [pNum1, U2_10_def])
    (by norm_num [qDen1, U2_10_def])
  have h97 := yStar_bounds_point 0.097 1.672300 1.672303 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [pNum1, U2_10_def])
    (by norm_num [qDen1, U2_10_def])
  norm_num [pNum0, pNum1, qDen0, qDen1, U2_00_def, U2_10_def] at h8 h97
  exact ⟨⟨by linarith [h8.1], by linarith [h8.2.1], by linarith [h8.2.2.2]⟩,
    ⟨by linarith [h97.2.1], by linarith [h97.2.2.1], by linarith [h97.2.2.2]⟩⟩

private lemma bcNeg_pos_of_Icc {s : ℝ} (hs : s ∈ Set.Icc (2 / 5 * mResonance) mResonance) :
    0 < bEccNeg s ∧ 0 < cEccNeg s := by
  have hs0 : (2 / 5 * mResonance) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos], by linarith [mResonance_bounds.2]⟩
  have hs_h : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith [mResonance_pos, hs.1], by linarith [hs.2, mResonance_bounds.2]⟩
  have hrad := rad_pos_of_Icc_half hs0
  have hr : 0 < Real.sqrt (3 - 2 * (2 / 5 * mResonance) - (2 / 5 * mResonance) ^ 2) :=
    Real.sqrt_pos.mpr hrad
  have h04 : (0.0466 : ℝ) ≤ 2 / 5 * mResonance := by linarith [mResonance_bounds.1]
  have h05 : 2 / 5 * mResonance ≤ (0.0467 : ℝ) := by linarith [mResonance_bounds.2]
  have hb0 : 0 < bEccNeg (2 / 5 * mResonance) := by
    have hsq : Real.sqrt (3 - 2 * (2 / 5 * mResonance) - (2 / 5 * mResonance) ^ 2) > 1.704 :=
      Real.lt_sqrt_of_sq_lt (by nlinarith)
    rw [bEccNeg_def, bEcc_def]
    have hd : 20 * U2_10 * (3 + 2 / 5 * mResonance) /
        (3 * Real.sqrt (3 - 2 * (2 / 5 * mResonance) - (2 / 5 * mResonance) ^ 2)) < 6.6 := by
      rw [div_lt_iff₀ (by positivity)]; norm_num [U2_10_def]; nlinarith
    norm_num [U2_00_def] at hd ⊢; nlinarith
  have hc0 : 0 < cEccNeg (2 / 5 * mResonance) := by
    have hsq : Real.sqrt (3 - 2 * (2 / 5 * mResonance) - (2 / 5 * mResonance) ^ 2) < 1.705 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
    rw [cEccNeg_def, cEcc_def]
    have hd : 6.5 < 20 * U2_10 * (3 + 2 / 5 * mResonance) /
        (3 * Real.sqrt (3 - 2 * (2 / 5 * mResonance) - (2 / 5 * mResonance) ^ 2)) := by
      rw [lt_div_iff₀ (by positivity)]; norm_num [U2_10_def]; nlinarith
    norm_num [U2_00_def] at hd ⊢; nlinarith
  exact ⟨hb0.trans_le (bEccNeg_strictMonoOn.monotoneOn hs0 hs_h hs.1),
    hc0.trans_le (cEccNeg_strictMonoOn.monotoneOn hs0 hs_h hs.1)⟩

private lemma HCal_eq_zero_iff_yHatMax_of_gt {L yHat : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hy : yHat ∈ Set.Icc hatYMin (1 / 2)) :
    HCal (sNegFun yHat L) yHat L = 0 → yHat = yHatMax L := by
  intro hH
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hL_cc : L ∈ Set.Icc LMin LMax := ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
  have hy_ioc : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨hatYMin_pos.trans_le hy.1, hy.2⟩
  set s := sNegFun yHat L
  have hs_oo := sNegFun_mem_Ioo hy_ioc hL_ioc
  have hs_cc : s ∈ Set.Icc (2 / 5 * mResonance) mResonance := ⟨hs_oo.1.le, hs_oo.2.le⟩
  have hG : GCalNeg s yHat L = 0 := GCalNeg_sNegFun hy_ioc hL_ioc
  have hy0 := hatYMin_pos.trans_le hy.1
  have hrad : 0 < 3 - 2 * s - s ^ 2 := rad_pos_of_Icc_half
    ⟨by linarith [mResonance_pos, hs_oo.1], by linarith [hs_oo.2, mResonance_bounds.2]⟩
  have hmul := HCal_eq_of_GCalNeg_zero hrad hy0 hG
  rw [hH, mul_zero] at hmul
  have hs_gt_08 : (0.08 : ℝ) < s := by
    by_contra hle; push Not at hle
    have h08_cc : (0.08 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
      ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
    have hden := yStarDen_strictMonoOn.monotoneOn hs_cc h08_cc hle
    have hnum := yStarNum_strictAntiOn.antitoneOn hs_cc h08_cc hle
    have hy2 : (0.11658 : ℝ) ^ 2 < yHat ^ 2 := by nlinarith [hatYMin_bounds.1, hy.1]
    nlinarith [yStar_008_0097_bounds.1]
  have hs_lt_97 : s < (0.097 : ℝ) := by
    by_contra hge; push Not at hge
    have h97_cc : (0.097 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
      ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
    have hnum := yStarNum_strictAntiOn.antitoneOn h97_cc hs_cc hge
    have hden := yStarDen_strictMonoOn.monotoneOn h97_cc hs_cc hge
    have hy2 : yHat ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hy0.le, hy.2]
    rcases lt_or_ge (yStarDen s) 0 with hdn | hdp <;>
      nlinarith [yStar_008_0097_bounds.2, sq_nonneg yHat]
  have hs_in : s ∈ Set.Icc (0.08 : ℝ) 0.097 := ⟨hs_gt_08.le, hs_lt_97.le⟩
  have h97_cc : (0.097 : ℝ) ∈ Set.Icc (2 / 5 * mResonance) mResonance :=
    ⟨by linarith [mResonance_bounds.2], by linarith [mResonance_bounds.1]⟩
  have hdn : yStarDen s < 0 :=
    (yStarDen_strictMonoOn.monotoneOn ⟨by linarith [mResonance_bounds.2, hs_in.1],
      hs_in.2.trans h97_cc.2⟩ h97_cc hs_in.2).trans_lt yStar_008_0097_bounds.2.2.2
  have hy_sq : yHat ^ 2 = yStarNum s / yStarDen s := by rw [eq_div_iff hdn.ne]; linarith
  have hy_eq : yHat = yHatStar s := by rw [yHatStar_def, ← hy_sq, Real.sqrt_sq hy0.le]
  have ha_pos : 0 < aOfL L := by rw [aOfL_def]; exact div_pos (pow_pos hL_ioc.1 2) mu_pos
  have hG_s : aEcc s + 2 * delta L * (bEccNeg s * yHat ^ 3 + cEccNeg s * yHat ^ 5) = 0 := by
    rw [← GCalNeg_eq_delta]; exact hG
  rw [hy_eq, delta_eq_pow_five] at hG_s
  have hmu := mu_pos; have hrho := rho_pos; have haM := aM_pos
  have hys : 0 < yHatStar s := hy_eq ▸ hy0
  obtain ⟨hb, hc⟩ := bcNeg_pos_of_Icc hs_cc
  have hden_pos :
      0 < 2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5) := by
    positivity
  have ha5 : aOfL L ^ 5 = -aEcc s * aM ^ 3 /
      (2 * mu ^ 2 * rho * (bEccNeg s * yHatStar s ^ 3 + cEccNeg s * yHatStar s ^ 5)) := by
    rw [eq_div_iff hden_pos.ne']; field_simp [aM_pos.ne'] at hG_s ⊢; linarith
  have ha_eq : aOfL L = aStar s := by
    rw [aStar_def, ← ha5, ← Real.rpow_natCast (aOfL L) 5, ← Real.rpow_mul ha_pos.le]; norm_num
  have hL_eq : L = LStar s := by rw [LStar_def, ← ha_eq, LOfA_aOfL hL_ioc.1.le]
  have ha_le : aStar s ≤ aMax := ha_eq ▸ ((aOfL_mem_iff hL_ioc.1).mpr hL_cc).2
  have hs_ge : sMin ≤ s := by
    by_contra hlt; push Not at hlt
    have := aStar_strictAntiOn hs_in ⟨by linarith [sMin_bounds.1],
      by linarith [sMin_bounds.2]⟩ hlt
    linarith [sMin_spec.2]
  have hs_le : s ≤ sMax := by
    by_contra hlt; push Not at hlt
    have := yHatStar_strictMonoOn ⟨by linarith [sMax_bounds.1],
      by linarith [sMax_bounds.2]⟩ hs_in hlt
    linarith [sMax_spec.2, hy_eq ▸ hy.2]
  have hs_eq : s = sStarInv L := (sStarInv_eq_iff ⟨hs_ge, hs_le⟩ ⟨hL.1.le, hL.2⟩).mp hL_eq.symm
  rw [hy_eq, hs_eq, yHatMax_def]

private lemma deriv_hatGammaNeg_eq_div {yHat L : ℝ} (hy : yHat ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hL : L ∈ Set.Ioc 0 LMax) :
    HasDerivAt (fun t ↦ hatGammaNeg t L)
      (HCal (sNegFun yHat L) yHat L / GCalDerivS (-1) (sNegFun yHat L) yHat L) yHat ∧
      0 < GCalDerivS (-1) (sNegFun yHat L) yHat L := by
  have hs_oo := sNegFun_mem_Ioo hy hL
  exact ⟨hatGammaNeg_hasDerivAt_of_Ioc hy hL, GCalDerivS_pos (sgn := -1) (s := sNegFun yHat L)
    (by norm_num) ⟨by linarith [mResonance_pos, hs_oo.1],
      by linarith [hs_oo.2, mResonance_bounds.2]⟩ hy.1 hL.1⟩

private lemma deriv_pos_of_strictMonoOn_Ico {f : ℝ → ℝ} {a b x num den : ℝ}
    (hmono : StrictMonoOn f (Set.Icc a b)) (hd : HasDerivAt f (num / den) x)
    (hx : x ∈ Set.Ico a b) (hden : 0 < den) (hnum : num ≠ 0) : 0 < deriv f x := by
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 (num / den)) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono x fun _ ht ↦ ne_of_gt ht)
  have hnonneg : 0 ≤ num / den := ge_of_tendsto htend (Filter.eventually_of_mem
    (inter_mem_nhdsWithin (Set.Ioi x) (Iio_mem_nhds hx.2)) fun t ht ↦ by
      rw [slope_def_field]
      exact div_nonneg (sub_pos.mpr (hmono ⟨hx.1, hx.2.le⟩
        ⟨hx.1.trans ht.1.le, ht.2.le⟩ ht.1)).le (sub_pos.mpr ht.1).le)
  rw [hd.deriv]
  exact lt_of_le_of_ne hnonneg fun h ↦ hnum ((div_eq_zero_iff.mp h.symm).resolve_right hden.ne')

private lemma deriv_neg_of_strictAntiOn_Ico {f : ℝ → ℝ} {a b x num den : ℝ}
    (hanti : StrictAntiOn f (Set.Icc a b)) (hd : HasDerivAt f (num / den) x)
    (hx : x ∈ Set.Ico a b) (hden : 0 < den) (hnum : num ≠ 0) : deriv f x < 0 := by
  have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 (num / den)) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono x fun _ ht ↦ ne_of_gt ht)
  have hnonpos : num / den ≤ 0 := le_of_tendsto htend (Filter.eventually_of_mem
    (inter_mem_nhdsWithin (Set.Ioi x) (Iio_mem_nhds hx.2)) fun t ht ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonpos_of_nonneg (sub_neg.mpr (hanti ⟨hx.1, hx.2.le⟩
        ⟨hx.1.trans ht.1.le, ht.2.le⟩ ht.1)).le (sub_pos.mpr ht.1).le)
  rw [hd.deriv]
  exact lt_of_le_of_ne hnonpos fun h ↦ hnum ((div_eq_zero_iff.mp h).resolve_right hden.ne')

/-- Strict positivity of `\partial_y \Gamma_-(y; L)` on `[L \hat y_{\min}, L / 2)` when
`L \in [L_{\min}, L_*(s_{\max})]`. -/
theorem deriv_GammaEccNeg_pos_of_le {L y : ℝ} (hL : L ∈ Set.Icc LMin (LStar sMax))
    (hy : y ∈ Set.Ico (L * hatYMin) (L / 2)) :
    0 < deriv (fun t ↦ GammaEccNeg t L) y := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  have hy_ioc : y ∈ Set.Ioc 0 (L / 2) := ⟨(mul_pos hL_ioc.1 hatYMin_pos).trans_le hy.1, hy.2.le⟩
  rw [deriv_GammaEccNeg_eq hL_ioc hy_ioc]
  set yHat := y / L
  have hyh : yHat ∈ Set.Ico hatYMin (1 / 2) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hy.1]),
     (div_lt_iff₀ hL_ioc.1).mpr (by linarith [hy.2])⟩
  obtain ⟨hd, hgd⟩ := deriv_hatGammaNeg_eq_div ⟨hatYMin_pos.trans_le hyh.1, hyh.2.le⟩ hL_ioc
  exact deriv_pos_of_strictMonoOn_Ico (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.1 L hL)
    hd hyh hgd (lem_yaast.2.2.2.2.2.2.2.2.2.2 L hL yHat hyh)

/-- Strict positivity of `\partial_y \Gamma_-(y; L)` on `[L \hat y_{\min}, L \hat y_{\max}(L))`
when `L \in (L_*(s_{\max}), L_{\max}]`. -/
theorem deriv_GammaEccNeg_pos_of_gt {L y : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hy : y ∈ Set.Ico (L * hatYMin) (L * yHatMax L)) :
    0 < deriv (fun t ↦ GammaEccNeg t L) y := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  have hy_ioc : y ∈ Set.Ioc 0 (L / 2) :=
    ⟨(mul_pos hL_ioc.1 hatYMin_pos).trans_le hy.1, hy.2.le.trans (by nlinarith [hL_ioc.1, hym.2])⟩
  rw [deriv_GammaEccNeg_eq hL_ioc hy_ioc]
  set yHat := y / L
  have hyh : yHat ∈ Set.Ico hatYMin (yHatMax L) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hy.1]),
     (div_lt_iff₀ hL_ioc.1).mpr (by linarith [hy.2])⟩
  obtain ⟨hd, hgd⟩ :=
    deriv_hatGammaNeg_eq_div ⟨hatYMin_pos.trans_le hyh.1, hyh.2.le.trans hym.2.le⟩ hL_ioc
  exact deriv_pos_of_strictMonoOn_Ico (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.2 L hL).2.1
    hd hyh hgd fun h0 ↦ hyh.2.ne
      (HCal_eq_zero_iff_yHatMax_of_gt hL ⟨hyh.1, hyh.2.le.trans hym.2.le⟩ h0)

/-- Strict negativity of `\partial_y \Gamma_-(y; L)` on `(L \hat y_{\max}(L), L / 2)` when
`L \in (L_*(s_{\max}), L_{\max}]`. -/
theorem deriv_GammaEccNeg_neg_of_gt {L y : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hy : y ∈ Set.Ioo (L * yHatMax L) (L / 2)) :
    deriv (fun t ↦ GammaEccNeg t L) y < 0 := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  have hy_ioc : y ∈ Set.Ioc 0 (L / 2) :=
    ⟨(mul_pos hL_ioc.1 (hatYMin_pos.trans hym.1)).trans hy.1, hy.2.le⟩
  rw [deriv_GammaEccNeg_eq hL_ioc hy_ioc]
  set yHat := y / L
  have hyh : yHat ∈ Set.Ico (yHatMax L) (1 / 2) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hy.1]),
     (div_lt_iff₀ hL_ioc.1).mpr (by linarith [hy.2])⟩
  have hyh_gt : yHatMax L < yHat := (lt_div_iff₀ hL_ioc.1).mpr (by linarith [hy.1])
  obtain ⟨hd, hgd⟩ :=
    deriv_hatGammaNeg_eq_div ⟨hatYMin_pos.trans (hym.1.trans hyh_gt), hyh.2.le⟩ hL_ioc
  exact deriv_neg_of_strictAntiOn_Ico (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.2 L hL).2.2.1
    hd hyh hgd fun h0 ↦ hyh_gt.ne'
      (HCal_eq_zero_iff_yHatMax_of_gt hL ⟨hym.1.le.trans hyh.1, hyh.2.le⟩ h0)

/-- Vanishing of `\partial_y \Gamma_-(y; L)` at the turning point `y = L \hat y_{\max}(L)` when
`L \in (L_*(s_{\max}), L_{\max}]`. -/
theorem deriv_GammaEccNeg_yHatMax_zero {L : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax) :
    deriv (fun t ↦ GammaEccNeg t L) (L * yHatMax L) = 0 := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  have hy_ioc : L * yHatMax L ∈ Set.Ioc 0 (L / 2) :=
    ⟨mul_pos hL_ioc.1 (hatYMin_pos.trans hym.1), by nlinarith [hL_ioc.1, hym.2]⟩
  rw [deriv_GammaEccNeg_eq hL_ioc hy_ioc, mul_div_cancel_left₀ _ hL_ioc.1.ne']
  have hd := hatGammaNeg_hasDerivAt_of_Ioc ⟨hatYMin_pos.trans hym.1, hym.2.le⟩ hL_ioc
  have hmax : IsLocalMax (fun y ↦ hatGammaNeg y L) (yHatMax L) := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hym) fun y hy ↦ ?_
    dsimp only; rw [hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩]
    exact (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.2 L hL).2.2.2.1 y ⟨hy.1.le, hy.2.le⟩
  rw [hd.deriv]; exact hmax.hasDerivAt_eq_zero hd

/-- Vanishing of `\partial_y \Gamma_-(y; L_*(s_{\max}))` at the circular boundary
`y = L_*(s_{\max}) / 2`. -/
theorem deriv_GammaEccNeg_half_LStar_zero :
    deriv (fun t ↦ GammaEccNeg t (LStar sMax)) (LStar sMax / 2) = 0 := by
  have hLs_ioc : LStar sMax ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le LStar_sMax_mem_Ioo.1.le, LStar_sMax_mem_Ioo.2.le⟩
  have hy_ioc : LStar sMax / 2 ∈ Set.Ioc 0 (LStar sMax / 2) :=
    ⟨div_pos hLs_ioc.1 two_pos, le_rfl⟩
  rw [deriv_GammaEccNeg_eq hLs_ioc hy_ioc,
    show LStar sMax / 2 / LStar sMax = 1 / 2 by field_simp [hLs_ioc.1.ne']]
  have hd := hatGammaNeg_hasDerivAt_of_Ioc ⟨by norm_num, le_rfl⟩ hLs_ioc
  have hsm := sNegFun_yHatMax ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩
  have hs1 : sStarInv (LStar sMax) = sMax :=
    ((sStarInv_eq_iff ⟨sMin_lt_sMax.le, le_rfl⟩ ⟨le_rfl, LStar_sMax_mem_Ioo.2.le⟩).mp rfl).symm
  rw [yHatMax_LStar_sMax, hs1] at hsm
  have hH0 : HCal sMax (1 / 2) (LStar sMax) = 0 := by
    have hya := (lem_yaast.2.2.2.2.2.2.2.2.2.1 sMax ⟨sMin_lt_sMax.le, le_rfl⟩).2.2.2
    rwa [sMax_spec.2] at hya
  rw [hd.deriv, hsm, hH0, zero_div]

/-! ### Section 3: Repaired Section 4.8 Stability & Galileo Sign Counterexample -/

private lemma isLinearCenter_of_det_pos {sgn L y Γ : ℝ}
    (hdet : 0 < (eccJac sgn L y Γ).det) : IsLinearCenter (eccJac sgn L y Γ) := by
  refine ⟨hdet, eccJac_trace sgn L y Γ, Real.sqrt (eccJac sgn L y Γ).det, Real.sqrt_pos.mpr hdet,
    fun μ ↦ ?_⟩
  rw [eccJac_charpoly_eval_iff, ← eccJac_det]
  set ω₀ := Real.sqrt (eccJac sgn L y Γ).det
  have hsq : ((eccJac sgn L y Γ).det : ℂ) = (ω₀ : ℂ) ^ 2 := by
    exact_mod_cast (Real.sq_sqrt hdet.le).symm
  have hfac : μ ^ 2 + (ω₀ : ℂ) ^ 2 = (μ - Complex.I * (ω₀ : ℂ)) * (μ + Complex.I * (ω₀ : ℂ)) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [hsq, hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  exact or_congr_right ⟨fun h ↦ by rw [h]; ring, fun h ↦ by rw [h]; ring⟩

private lemma isLinearSaddle_of_det_neg {sgn L y Γ : ℝ}
    (hdet : (eccJac sgn L y Γ).det < 0) : IsLinearSaddle (eccJac sgn L y Γ) := by
  refine ⟨hdet, eccJac_trace sgn L y Γ, Real.sqrt (-(eccJac sgn L y Γ).det),
    Real.sqrt_pos.mpr (neg_pos.mpr hdet), fun μ ↦ ?_⟩
  rw [eccJac_charpoly_eval_iff, ← eccJac_det]
  set lam := Real.sqrt (-(eccJac sgn L y Γ).det)
  have hsq : ((eccJac sgn L y Γ).det : ℂ) = -((lam : ℂ) ^ 2) := by
    have h : (eccJac sgn L y Γ).det = -(lam ^ 2) := by
      have := Real.sq_sqrt (neg_pos.mpr hdet).le; linarith
    exact_mod_cast h
  have hfac : μ ^ 2 + -((lam : ℂ) ^ 2) = (μ - (lam : ℂ)) * (μ + (lam : ℂ)) := by ring
  rw [hsq, hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma not_lyapunov_of_eccJac_det_neg {sgn L y Γ x₀ : ℝ}
    (hsin : Real.sin x₀ = 0) (hcos : Real.cos x₀ = sgn)
    (hL : 0 < L) (hy : 0 < y) (hp1 : 0 < P1 y Γ) (hF0 : FCal sgn y Γ L = 0)
    (hdet : (eccJac sgn L y Γ).det < 0) :
    ¬ ODE.IsLyapunovStable (rHAVField L Γ) (x₀, y) := by
  have hf0 : rHAVField L Γ (x₀, y) = (0, 0) := by
    rw [rHAVField_def, Prod.mk.injEq, rHAVFieldX_eq_ecc hp1, rHAVFieldY_eq_ecc, hsin, mul_zero,
      eq_self_iff_true, and_true, hcos, mul_comm (X2Ecc L y Γ) sgn, ← FCal_eq_X1Ecc_add_X2Ecc,
      hF0, mul_zero]
  exact ODE.not_isLyapunovStable_of_contDiffAt_det_neg hf0 (contDiffAt_rHAVField hL hy hp1)
    (hasFDerivAt_rHAVField_ecc hsin hcos hL hy hp1 hF0) hdet

private lemma eccJac_pos_center {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ico (L * hatYMin) (L / 2)) :
    let Γ := GammaEccPos y L
    0 < (eccJac 1 L y Γ).det ∧ IsLinearCenter (eccJac 1 L y Γ) := by
  intro Γ
  have hy_ioc : y ∈ Set.Ioc 0 (L / 2) := ⟨(mul_pos hL.1 hatYMin_pos).trans_le hy.1, hy.2.le⟩
  have hΓ := GammaEccPos_mem_Ioo hL hy_ioc
  have hg := gEcc_pos hL.1 hy_ioc.1; have hh := hEcc_pos hL.1 ⟨hy_ioc.1, hy.2⟩ hΓ
  have hdy := deriv_GammaEccPos_pos hL hy
  have ⟨dF, hdF_neg, hdF⟩ := FCal_deriv_Gamma_neg (sgn := 1) (by norm_num) hL.1 hy_ioc.1 hΓ
  have hEC : 0 < ECal 1 L y := by
    rw [ECal_pos_eq hL hy_ioc, hdF.deriv]; exact mul_pos (neg_pos.mpr hdF_neg) hdy
  have hdet : 0 < (eccJac 1 L y Γ).det := by
    rw [eccJac_det, show (1 : ℝ) * deriv (fun t ↦ FCal 1 t Γ L) y = ECal 1 L y by
      rw [ECal_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]]; positivity
  exact ⟨hdet, isLinearCenter_of_det_pos hdet⟩

private lemma eccJac_neg_det_mul {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ico (L * hatYMin) (L / 2)) :
    let Γ := GammaEccNeg y L
    ∃ c > 0, ∃ dF < 0,
      (eccJac (-1) L y Γ).det = c * (dF * deriv (fun t ↦ GammaEccNeg t L) y) ∧
        0 < P1 y Γ ∧ FCal (-1) y Γ L = 0 := by
  intro Γ
  have hy_ioc : y ∈ Set.Ioc 0 (L / 2) := ⟨(mul_pos hL.1 hatYMin_pos).trans_le hy.1, hy.2.le⟩
  have hΓ := GammaEccNeg_mem_Ioo hL hy_ioc
  have ⟨dF, hdF_neg, hdF⟩ := FCal_deriv_Gamma_neg (sgn := -1) (by norm_num) hL.1 hy_ioc.1 hΓ
  refine ⟨gEcc L y * hEcc L y Γ,
    mul_pos (gEcc_pos hL.1 hy_ioc.1) (hEcc_pos hL.1 ⟨hy_ioc.1, hy.2⟩ hΓ),
    dF, hdF_neg, ?_, P1_pos_of_Ioo hy_ioc.1 hΓ,
    by rw [← FCalNeg_def]; exact FCalNeg_GammaEccNeg hL hy_ioc⟩
  rw [eccJac_det, show (-1 : ℝ) * deriv (fun t ↦ FCal (-1) t Γ L) y = ECal (-1) L y by
    rw [ECal_def, ite_eq_right_iff.mpr (by norm_num)], ECal_neg_eq hL hy_ioc, hdF.deriv]

private lemma eccJac_neg_saddle_of_deriv_pos {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ico (L * hatYMin) (L / 2)) (hdy : 0 < deriv (fun t ↦ GammaEccNeg t L) y) :
    let Γ := GammaEccNeg y L
    (eccJac (-1) L y Γ).det < 0 ∧ IsLinearSaddle (eccJac (-1) L y Γ) ∧
      ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, y) := by
  intro Γ
  obtain ⟨c, hc, dF, hdF, hdet_eq, hp1, hF0⟩ := eccJac_neg_det_mul hL hy
  have hdet : (eccJac (-1) L y Γ).det < 0 := by
    rw [hdet_eq]; exact mul_neg_of_pos_of_neg hc (mul_neg_of_neg_of_pos hdF hdy)
  exact ⟨hdet, isLinearSaddle_of_det_neg hdet, not_lyapunov_of_eccJac_det_neg Real.sin_pi
    Real.cos_pi hL.1 ((mul_pos hL.1 hatYMin_pos).trans_le hy.1) hp1 hF0 hdet⟩

private lemma eccJac_neg_center_of_deriv_neg {L y : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hy : y ∈ Set.Ico (L * hatYMin) (L / 2)) (hdy : deriv (fun t ↦ GammaEccNeg t L) y < 0) :
    let Γ := GammaEccNeg y L
    0 < (eccJac (-1) L y Γ).det ∧ IsLinearCenter (eccJac (-1) L y Γ) := by
  intro Γ
  obtain ⟨c, hc, dF, hdF, hdet_eq, _⟩ := eccJac_neg_det_mul hL hy
  have hdet : 0 < (eccJac (-1) L y Γ).det := by
    rw [hdet_eq]; exact mul_pos hc (mul_pos_of_neg_of_neg hdF hdy)
  exact ⟨hdet, isLinearCenter_of_det_pos hdet⟩

private lemma GammaEccPos_yPlus_eq {L Γ : ℝ} (hL : L ∈ Set.Ioc (0 : ℝ) LMax)
    (hΓ : Γ ∈ Set.Icc (L * hatGammaMinPlus) (L * hatGammaMaxPlus L)) :
    GammaEccPos (yPlus Γ L) L = Γ := by
  rw [GammaEccPos_eq_mul_hatGammaPos hL.1.ne', yPlus_def, mul_div_cancel_left₀ _ hL.1.ne',
    (yHatPlus_spec hL ⟨(le_div_iff₀ hL.1).mpr (by linarith [hΓ.1]),
      (div_le_iff₀ hL.1).mpr (by linarith [hΓ.2])⟩).2, mul_div_cancel₀ _ hL.1.ne']

private lemma GammaEccNeg_yNeg_eq {L Γ : ℝ} (hL : L ∈ Set.Icc LMin (LStar sMax))
    (hΓ : Γ ∈ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L)) :
    GammaEccNeg (yNeg Γ L) L = Γ := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
  rw [GammaEccNeg_eq_mul_hatGammaNeg hL_ioc.1.ne', yNeg_def, mul_div_cancel_left₀ _ hL_ioc.1.ne',
    (yHatNeg_spec hL ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
      (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩).2, mul_div_cancel₀ _ hL_ioc.1.ne']

private lemma GammaEccNeg_yNeg1_eq {L Γ : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hΓ : Γ ∈ Set.Icc (L * hatGammaMinNeg L) (L * hatGammaStarNeg L)) :
    GammaEccNeg (yNeg1 Γ L) L = Γ := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  rw [GammaEccNeg_eq_mul_hatGammaNeg hL_ioc.1.ne', yNeg1_def, mul_div_cancel_left₀ _ hL_ioc.1.ne',
    (yHatNeg1_spec hL ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
      (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩).2, mul_div_cancel₀ _ hL_ioc.1.ne']

private lemma GammaEccNeg_yNeg2_eq {L Γ : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hΓ : Γ ∈ Set.Icc (L * hatGammaMaxNeg L) (L * hatGammaStarNeg L)) :
    GammaEccNeg (yNeg2 Γ L) L = Γ := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  rw [GammaEccNeg_eq_mul_hatGammaNeg hL_ioc.1.ne', yNeg2_def, mul_div_cancel_left₀ _ hL_ioc.1.ne',
    (yHatNeg2_spec hL ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
      (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩).2, mul_div_cancel₀ _ hL_ioc.1.ne']

private lemma yNeg1_saddle_of_lt {L Γ : ℝ} (hL : L ∈ Set.Ioc (LStar sMax) LMax)
    (hΓ_lo : L * hatGammaMinNeg L ≤ Γ) (hΓ_lt : Γ < L * hatGammaStarNeg L) :
    yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L * yHatMax L) ∧
      IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
      ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) := by
  have hL_ioc : L ∈ Set.Ioc 0 LMax :=
    ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
  have hym := yHatMax_mem_Ioo hL
  have hG_cc : Γ / L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaStarNeg L) :=
    ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith), (div_le_iff₀ hL_ioc.1).mpr (by linarith)⟩
  obtain ⟨hy1, heq1⟩ := yHatNeg1_spec hL hG_cc
  have hlt1 : yHatNeg1 (Γ / L) L < yHatMax L := lt_of_le_of_ne hy1.2 fun h ↦ by
    rw [h, hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩] at heq1
    linarith [(div_lt_iff₀ hL_ioc.1).mpr (by linarith : Γ < hatGammaStarNeg L * L)]
  have hy1_ico : yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L * yHatMax L) :=
    ⟨by rw [yNeg1_def]; exact mul_le_mul_of_nonneg_left hy1.1 hL_ioc.1.le,
     by rw [yNeg1_def]; exact mul_lt_mul_of_pos_left hlt1 hL_ioc.1⟩
  have hy1_half : yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L / 2) :=
    ⟨hy1_ico.1, hy1_ico.2.trans (by nlinarith [hL_ioc.1, hym.2])⟩
  have hGe := GammaEccNeg_yNeg1_eq hL ⟨hΓ_lo, hΓ_lt.le⟩
  have hres :=
    eccJac_neg_saddle_of_deriv_pos hL_ioc hy1_half (deriv_GammaEccNeg_pos_of_gt hL hy1_ico)
  rw [hGe] at hres
  exact ⟨hy1_ico, hres.2.1, hres.2.2⟩

/-- Repaired linear stability classification of eccentric equilibria (`prop:fixedpointscharacter`,
Section 4.8). Corrects the omitted minus sign in `Averaged.tex` L2568: `(0, y_+)` and
`(\pi, y_-^2)` are linear centers (`det > 0`), whereas `(\pi, y_-)` and `(\pi, y_-^1)` are
Lyapunov-unstable linear saddles (`det < 0`). Also records the circular boundary `y = L / 2`
(`hEcc = 0`, `det = 0`) and parabolic turning-point cases. -/
theorem prop_fixedpointscharacter :
    (∀ L ∈ Set.Icc LMin LMax, ∀ Γ ∈ Set.Ico (L * hatGammaMinPlus) (L * hatGammaMaxPlus L),
      yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
      IsLinearCenter (eccJac 1 L (yPlus Γ L) Γ)) ∧
    (∀ L ∈ Set.Icc LMin LMax,
      let Γ := L * hatGammaMaxPlus L
      yPlus Γ L = L / 2 ∧ hEcc L (L / 2) Γ = 0 ∧ (eccJac 1 L (L / 2) Γ).det = 0) ∧
    (∀ L ∈ Set.Icc LMin (LStar sMax), ∀ Γ ∈ Set.Ico (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L),
      yNeg Γ L ∈ Set.Ico (L * hatYMin) (L / 2) ∧
      IsLinearSaddle (eccJac (-1) L (yNeg Γ L) Γ) ∧
      ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg Γ L)) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax, ∀ Γ ∈ Set.Ico (L * hatGammaMinNeg L) (L * hatGammaMaxNeg L),
      yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L * yHatMax L) ∧
      IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
      ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L)) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax, ∀ Γ ∈ Set.Ioo (L * hatGammaMaxNeg L) (L * hatGammaStarNeg L),
      yNeg1 Γ L ∈ Set.Ico (L * hatYMin) (L * yHatMax L) ∧
      yNeg2 Γ L ∈ Set.Ioo (L * yHatMax L) (L / 2) ∧
      IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
      ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) ∧
      IsLinearCenter (eccJac (-1) L (yNeg2 Γ L) Γ)) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax,
      let Γ := L * hatGammaMaxNeg L
      yNeg1 Γ L < L * yHatMax L ∧ yNeg2 Γ L = L / 2 ∧
      IsLinearSaddle (eccJac (-1) L (yNeg1 Γ L) Γ) ∧
      ¬ ODE.IsLyapunovStable (rHAVField L Γ) (Real.pi, yNeg1 Γ L) ∧
      hEcc L (L / 2) Γ = 0 ∧ (eccJac (-1) L (L / 2) Γ).det = 0) ∧
    (∀ L ∈ Set.Ioc (LStar sMax) LMax,
      IsNilpotentParabolic (eccJac (-1) L (L * yHatMax L) (L * hatGammaStarNeg L))) ∧
    (eccJac (-1) (LStar sMax) (LStar sMax / 2)
      (LStar sMax * hatGammaStarNeg (LStar sMax)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L hL Γ hΓ
    have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
    have hG_cc : Γ / L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
      ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
       (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
    obtain ⟨hy, heq⟩ := yHatPlus_spec hL_ioc hG_cc
    have hlt : yHatPlus (Γ / L) L < 1 / 2 := lt_of_le_of_ne hy.2 fun h ↦ by
      rw [h, ← hatGammaMaxPlus_def] at heq
      linarith [(div_lt_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2] : Γ < hatGammaMaxPlus L * L)]
    have hy_ico : yPlus Γ L ∈ Set.Ico (L * hatYMin) (L / 2) :=
      ⟨by rw [yPlus_def]; exact mul_le_mul_of_nonneg_left hy.1 hL_ioc.1.le,
       by rw [yPlus_def]; nlinarith [hL_ioc.1]⟩
    have hGe := GammaEccPos_yPlus_eq hL_ioc ⟨hΓ.1, hΓ.2.le⟩
    have hres := (eccJac_pos_center hL_ioc hy_ico).2; rw [hGe] at hres
    exact ⟨hy_ico, hres⟩
  · intro L hL Γ
    have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2⟩
    have hGL : Γ / L = hatGammaMaxPlus L := by dsimp [Γ]; field_simp [hL_ioc.1.ne']
    have hy_h : (1 / 2 : ℝ) ∈ Set.Icc hatYMin (1 / 2) := ⟨by linarith [hatYMin_bounds.2], le_rfl⟩
    have hG : hatGammaMaxPlus L ∈ Set.Icc hatGammaMinPlus (hatGammaMaxPlus L) :=
      ⟨by linarith [(hatGammaMaxPlus_mem_Ioo hL_ioc).1, mResonance_pos,
        hatGammaMinPlus_bounds.2, mResonance_bounds.1], le_rfl⟩
    have hy_eq : yPlus Γ L = L / 2 := by
      rw [yPlus_def, hGL, ← (yHatPlus_eq_iff hL_ioc hy_h hG).mp (hatGammaMaxPlus_def L).symm]; ring
    refine ⟨hy_eq, hEcc_circ_zero L Γ, ?_⟩
    rw [eccJac_det, hEcc_circ_zero, mul_zero, zero_mul]
  · intro L hL Γ hΓ
    have hL_ioc : L ∈ Set.Ioc 0 LMax := ⟨LMin_pos.trans_le hL.1, hL.2.trans LStar_sMax_mem_Ioo.2.le⟩
    have hG_cc : Γ / L ∈ Set.Icc (hatGammaMinNeg L) (hatGammaMaxNeg L) :=
      ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
       (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
    obtain ⟨hy, heq⟩ := yHatNeg_spec hL hG_cc
    have hlt : yHatNeg (Γ / L) L < 1 / 2 := lt_of_le_of_ne hy.2 fun h ↦ by
      rw [h, ← hatGammaMaxNeg_def] at heq
      linarith [(div_lt_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2] : Γ < hatGammaMaxNeg L * L)]
    have hy_ico : yNeg Γ L ∈ Set.Ico (L * hatYMin) (L / 2) :=
      ⟨by rw [yNeg_def]; exact mul_le_mul_of_nonneg_left hy.1 hL_ioc.1.le,
       by rw [yNeg_def]; nlinarith [hL_ioc.1]⟩
    have hGe := GammaEccNeg_yNeg_eq hL ⟨hΓ.1, hΓ.2.le⟩
    have hres :=
      eccJac_neg_saddle_of_deriv_pos hL_ioc hy_ico (deriv_GammaEccNeg_pos_of_le hL hy_ico)
    rw [hGe] at hres; exact ⟨hy_ico, hres.2.1, hres.2.2⟩
  · intro L hL Γ hΓ
    exact yNeg1_saddle_of_lt hL hΓ.1 (hΓ.2.trans (mul_lt_mul_of_pos_left
      (rmk_positionGammaast.2.1 L hL) (LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le))))
  · intro L hL Γ hΓ
    have hL_ioc : L ∈ Set.Ioc 0 LMax :=
      ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
    have hym := yHatMax_mem_Ioo hL
    have hpos := rmk_positionGammaast.2.2 L ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
    have h1 := yNeg1_saddle_of_lt hL
      ((mul_le_mul_of_nonneg_left (hpos.1.trans hpos.2.1).le hL_ioc.1.le).trans hΓ.1.le) hΓ.2
    have hG_cc : Γ / L ∈ Set.Icc (hatGammaMaxNeg L) (hatGammaStarNeg L) :=
      ⟨(le_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1]),
       (div_le_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2])⟩
    obtain ⟨hy2, heq2⟩ := yHatNeg2_spec hL hG_cc
    have hgt2 : yHatMax L < yHatNeg2 (Γ / L) L := lt_of_le_of_ne hy2.1 fun h ↦ by
      rw [← h, hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩] at heq2
      linarith [(div_lt_iff₀ hL_ioc.1).mpr (by linarith [hΓ.2] : Γ < hatGammaStarNeg L * L)]
    have hlt2 : yHatNeg2 (Γ / L) L < 1 / 2 := lt_of_le_of_ne hy2.2 fun h ↦ by
      rw [h, ← hatGammaMaxNeg_def] at heq2
      linarith [(lt_div_iff₀ hL_ioc.1).mpr (by linarith [hΓ.1] : hatGammaMaxNeg L * L < Γ)]
    have hy2_oo : yNeg2 Γ L ∈ Set.Ioo (L * yHatMax L) (L / 2) :=
      ⟨by rw [yNeg2_def]; exact mul_lt_mul_of_pos_left hgt2 hL_ioc.1,
       by rw [yNeg2_def]; nlinarith [hL_ioc.1]⟩
    have hy2_half : yNeg2 Γ L ∈ Set.Ico (L * hatYMin) (L / 2) :=
      ⟨(mul_le_mul_of_nonneg_left hym.1.le hL_ioc.1.le).trans hy2_oo.1.le, hy2_oo.2⟩
    have hGe2 := GammaEccNeg_yNeg2_eq hL ⟨hΓ.1.le, hΓ.2.le⟩
    have hres2 :=
      eccJac_neg_center_of_deriv_neg hL_ioc hy2_half (deriv_GammaEccNeg_neg_of_gt hL hy2_oo)
    rw [hGe2] at hres2; exact ⟨h1.1, hy2_oo, h1.2.1, h1.2.2, hres2.2⟩
  · intro L hL Γ
    have hL_ioc : L ∈ Set.Ioc 0 LMax :=
      ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
    have hym := yHatMax_mem_Ioo hL
    have hpos := rmk_positionGammaast.2.2 L ⟨LStar_sMax_mem_Ioo.1.le.trans hL.1.le, hL.2⟩
    have h1 := yNeg1_saddle_of_lt hL (mul_le_mul_of_nonneg_left (hpos.1.trans hpos.2.1).le
      hL_ioc.1.le) (mul_lt_mul_of_pos_left (rmk_positionGammaast.2.1 L hL) hL_ioc.1)
    have hy2_eq : yNeg2 Γ L = L / 2 := by
      have hy_h : (1 / 2 : ℝ) ∈ Set.Icc (yHatMax L) (1 / 2) := ⟨hym.2.le, le_rfl⟩
      rw [yNeg2_def, show Γ / L = hatGammaMaxNeg L by dsimp [Γ]; field_simp [hL_ioc.1.ne'],
        hatGammaMaxNeg_def, yHatNeg2_eq_iff hL hy_h]; ring
    refine ⟨h1.1.2, hy2_eq, h1.2.1, h1.2.2, hEcc_circ_zero L Γ, ?_⟩
    rw [eccJac_det, hEcc_circ_zero, mul_zero, zero_mul]
  · intro L hL
    have hL_ioc : L ∈ Set.Ioc 0 LMax :=
      ⟨LMin_pos.trans_le (LStar_sMax_mem_Ioo.1.le.trans hL.1.le), hL.2⟩
    have hym := yHatMax_mem_Ioo hL
    set y := L * yHatMax L; set Γ := L * hatGammaStarNeg L
    have hy_ioc : y ∈ Set.Ioc 0 (L / 2) :=
      ⟨mul_pos hL_ioc.1 (hatYMin_pos.trans hym.1), by nlinarith [hL_ioc.1, hym.2]⟩
    have hGe : GammaEccNeg y L = Γ := by
      rw [GammaEccNeg_eq_mul_hatGammaNeg hL_ioc.1.ne', show y / L = yHatMax L by
        dsimp [y]; field_simp [hL_ioc.1.ne'], hatGammaNeg_yHatMax ⟨hL.1.le, hL.2⟩]
    have hh := hEcc_pos hL_ioc.1 ⟨hy_ioc.1, hy_ioc.2.lt_of_ne (by nlinarith [hL_ioc.1, hym.2])⟩
      (hGe ▸ GammaEccNeg_mem_Ioo hL_ioc hy_ioc)
    have hd_zero : deriv (fun t ↦ FCal (-1) t Γ L) y = 0 := by
      rw [← hGe, deriv_FCalNeg_y_eq hL_ioc hy_ioc, hGe, deriv_GammaEccNeg_yHatMax_zero hL, mul_zero]
    have hdet : (eccJac (-1) L y Γ).det = 0 := by rw [eccJac_det, hd_zero, mul_zero, mul_zero]
    refine ⟨hdet, eccJac_trace (-1) L y Γ, eccJac_sq_of_det_zero hdet, fun h0 ↦ ?_⟩
    have h10 := congr_fun (congr_fun h0 1) 0; simp [eccJac_def] at h10; linarith [hh]
  · set L := LStar sMax; set Γ := L * hatGammaStarNeg L
    have hLs_ioc : L ∈ Set.Ioc 0 LMax :=
      ⟨LMin_pos.trans_le LStar_sMax_mem_Ioo.1.le, LStar_sMax_mem_Ioo.2.le⟩
    have hy_ioc : L / 2 ∈ Set.Ioc 0 (L / 2) := ⟨div_pos hLs_ioc.1 two_pos, le_rfl⟩
    have hGe : GammaEccNeg (L / 2) L = Γ := by
      rw [GammaEccNeg_eq_mul_hatGammaNeg hLs_ioc.1.ne',
        show L / 2 / L = 1 / 2 by field_simp [hLs_ioc.1.ne'],
        show Γ = L * hatGammaMaxNeg L by
          dsimp [Γ]; rw [hatGammaStarNeg_def, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h],
        hatGammaMaxNeg_def]
    have hd_zero : deriv (fun t ↦ FCal (-1) t Γ L) (L / 2) = 0 := by
      rw [← hGe, deriv_FCalNeg_y_eq hLs_ioc hy_ioc,
        hGe, deriv_GammaEccNeg_half_LStar_zero, mul_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [eccJac_def, hd_zero, hEcc_circ_zero]

/-- Compiling genuine-carrier counterexample on the Galileo satellite (`L = LGalileo`) refuting
the sign claim in Section 4.8 (`Averaged.tex` L2568, Proposition `\ref{prop:fixedpointscharacter}`,
Theorem `\ref{thm:AveragedHam_generalcase}`): `(0, LGalileo * 0.4)` is a linear center (`det > 0`,
not a saddle), while `(\pi, LGalileo * 0.35)` (and `(\pi, LMin * 0.35)` in the `L \le L_*`
regime) is a Lyapunov-unstable linear saddle (`det < 0`, not a center), both satisfying every
standing hypothesis `\eqref{def:DomainDelaunay}`, `\eqref{def:nbdResonance}`, and
`\eqref{remark_col}`. -/
theorem erratum_eccentric_stability_sign_galileo :
    (LGalileo ∈ Set.Icc LMin LMax ∧ LStar sMax < LGalileo) ∧
    (let y₁ := LGalileo * 0.4
     let Γ₁ := GammaEccPos y₁ LGalileo
     y₁ ∈ Set.Ioo 0 (LGalileo / 2) ∧ Γ₁ ∈ Set.Ioo 0 (y₁ / 2) ∧
       y₁ / LGalileo ∈ Set.Ico hatYCol (1 / 2) ∧
       Γ₁ ∈ Set.Ioo (LGalileo * hatGammaMinPlus) (LGalileo * hatGammaMaxPlus LGalileo) ∧
       y₁ = yPlus Γ₁ LGalileo ∧ rHAVField LGalileo Γ₁ (0, y₁) = (0, 0) ∧
       0 < (eccJac 1 LGalileo y₁ Γ₁).det ∧ IsLinearCenter (eccJac 1 LGalileo y₁ Γ₁)) ∧
    (let y₂ := LGalileo * 0.35
     let Γ₂ := GammaEccNeg y₂ LGalileo
     y₂ ∈ Set.Ioo 0 (LGalileo / 2) ∧ Γ₂ ∈ Set.Ioo 0 (y₂ / 2) ∧
       y₂ / LGalileo ∈ Set.Ico hatYCol (1 / 2) ∧
       Γ₂ ∈ Set.Ioo (LGalileo * hatGammaMinNeg LGalileo) (LGalileo * hatGammaStarNeg LGalileo) ∧
       rHAVField LGalileo Γ₂ (Real.pi, y₂) = (0, 0) ∧
       (eccJac (-1) LGalileo y₂ Γ₂).det < 0 ∧ IsLinearSaddle (eccJac (-1) LGalileo y₂ Γ₂) ∧
       ¬ ODE.IsLyapunovStable (rHAVField LGalileo Γ₂) (Real.pi, y₂)) ∧
    (let y₃ := LMin * 0.35
     let Γ₃ := GammaEccNeg y₃ LMin
     y₃ ∈ Set.Ioo 0 (LMin / 2) ∧ Γ₃ ∈ Set.Ioo 0 (y₃ / 2) ∧
       y₃ / LMin ∈ Set.Ico hatYCol (1 / 2) ∧
       Γ₃ ∈ Set.Ioo (LMin * hatGammaMinNeg LMin) (LMin * hatGammaMaxNeg LMin) ∧
       y₃ = yNeg Γ₃ LMin ∧ rHAVField LMin Γ₃ (Real.pi, y₃) = (0, 0) ∧
       (eccJac (-1) LMin y₃ Γ₃).det < 0 ∧ IsLinearSaddle (eccJac (-1) LMin y₃ Γ₃) ∧
       ¬ ODE.IsLyapunovStable (rHAVField LMin Γ₃) (Real.pi, y₃)) := by
  have hLg_ioc : LGalileo ∈ Set.Ioc 0 LMax := ⟨LGalileo_pos, LGalileo_mem.2⟩
  have hLm_ioc : LMin ∈ Set.Ioc 0 LMax := ⟨LMin_pos, LMin_lt_LMax.le⟩
  have hr0_neg : ∀ {L y : ℝ}, L ∈ Set.Ioc 0 LMax → y ∈ Set.Ioo 0 (L / 2) →
      rHAVField L (GammaEccNeg y L) (Real.pi, y) = (0, 0) := fun {L y} hL hy ↦ by
    rw [rHAVField_def, Prod.mk.injEq,
      and_iff_left (rHAVFieldY_eq_zero_at_zero_pi L y _).2, rHAVFieldX_pi_iff_FCalNeg hL.1 hy.1
        (P1_pos_of_Ioo hy.1 (GammaEccNeg_mem_Ioo hL ⟨hy.1, hy.2.le⟩))]
    exact FCalNeg_GammaEccNeg hL ⟨hy.1, hy.2.le⟩
  refine ⟨⟨LGalileo_mem, LStar_sMax_lt_LGalileo⟩, ?_, ?_, ?_⟩
  · dsimp only; set y₁ := LGalileo * 0.4; set Γ₁ := GammaEccPos y₁ LGalileo
    have hy1_oo : y₁ ∈ Set.Ioo 0 (LGalileo / 2) :=
      ⟨mul_pos LGalileo_pos (by norm_num), by dsimp [y₁]; linarith [LGalileo_pos]⟩
    have hy1_div : y₁ / LGalileo = 0.4 := mul_div_cancel_left₀ _ LGalileo_pos.ne'
    have h04_cc : (0.4 : ℝ) ∈ Set.Icc hatYMin (1 / 2) :=
      ⟨by linarith [hatYMin_bounds.2], by norm_num⟩
    have hhat_lo : hatGammaMinPlus < hatGammaPos 0.4 LGalileo := by
      rw [← hatGammaPos_hatYMin hLg_ioc]
      exact hatGammaPos_strictMonoOn hLg_ioc ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩ h04_cc
        (by linarith [hatYMin_bounds.2])
    have hhat_hi : hatGammaPos 0.4 LGalileo < hatGammaMaxPlus LGalileo := by
      rw [hatGammaMaxPlus_def]
      exact hatGammaPos_strictMonoOn hLg_ioc h04_cc ⟨by linarith [hatYMin_bounds.2], le_rfl⟩
        (by norm_num)
    have hΓ1_eq : Γ₁ = LGalileo * hatGammaPos 0.4 LGalileo := by
      dsimp only [Γ₁]; rw [GammaEccPos_eq_mul_hatGammaPos LGalileo_pos.ne', hy1_div]
    have hΓ1_oo := GammaEccPos_mem_Ioo hLg_ioc ⟨hy1_oo.1, hy1_oo.2.le⟩
    have hr0 : rHAVField LGalileo Γ₁ (0, y₁) = (0, 0) := by
      rw [rHAVField_def, Prod.mk.injEq,
        and_iff_left (rHAVFieldY_eq_zero_at_zero_pi LGalileo y₁ Γ₁).1,
        rHAVFieldX_zero_iff_FCalPos LGalileo_pos hy1_oo.1 (P1_pos_of_Ioo hy1_oo.1 hΓ1_oo)]
      exact FCalPos_GammaEccPos hLg_ioc ⟨hy1_oo.1, hy1_oo.2.le⟩
    have hst := eccJac_pos_center hLg_ioc
      ⟨mul_le_mul_of_nonneg_left (by linarith [hatYMin_bounds.2]) LGalileo_pos.le, hy1_oo.2⟩
    exact ⟨hy1_oo, hΓ1_oo, by rw [hy1_div]; exact ⟨by linarith [hatYCol_bounds.2], by norm_num⟩,
      by rw [hΓ1_eq]; exact ⟨mul_lt_mul_of_pos_left hhat_lo LGalileo_pos,
        mul_lt_mul_of_pos_left hhat_hi LGalileo_pos⟩,
      by rw [yPlus_def, hΓ1_eq, mul_div_cancel_left₀ _ LGalileo_pos.ne',
        ← (yHatPlus_eq_iff hLg_ioc h04_cc ⟨hhat_lo.le, hhat_hi.le⟩).mp rfl],
      hr0, hst.1, hst.2⟩
  · dsimp only; set y₂ := LGalileo * 0.35; set Γ₂ := GammaEccNeg y₂ LGalileo
    have hy2_oo : y₂ ∈ Set.Ioo 0 (LGalileo / 2) :=
      ⟨mul_pos LGalileo_pos (by norm_num), by dsimp [y₂]; linarith [LGalileo_pos]⟩
    have hy2_div : y₂ / LGalileo = 0.35 := mul_div_cancel_left₀ _ LGalileo_pos.ne'
    have hLg_gt : LGalileo ∈ Set.Ioc (LStar sMax) LMax := ⟨LStar_sMax_lt_LGalileo, LGalileo_mem.2⟩
    have hyMax_gt : (0.3972 : ℝ) < yHatMax LGalileo := by
      have hsMin_inv : sStarInv LMax = sMin :=
        ((sStarInv_eq_iff ⟨le_rfl, sMin_lt_sMax.le⟩ ⟨LStar_sMax_mem_Ioo.2.le, le_rfl⟩).mp
          LStar_sMin_eq).symm
      have hmax_le := yHatMax_strictAntiOn.antitoneOn ⟨LStar_sMax_lt_LGalileo.le, LGalileo_mem.2⟩
        ⟨LStar_sMax_mem_Ioo.2.le, le_rfl⟩ LGalileo_mem.2
      rw [yHatMax_def, hsMin_inv] at hmax_le; linarith [yHatStar_sMin_bounds.1]
    have hy2_ico : y₂ ∈ Set.Ico (LGalileo * hatYMin) (LGalileo * yHatMax LGalileo) :=
      ⟨mul_le_mul_of_nonneg_left (by linarith [hatYMin_bounds.2]) LGalileo_pos.le,
       mul_lt_mul_of_pos_left (by linarith) LGalileo_pos⟩
    have h035_cc : (0.35 : ℝ) ∈ Set.Icc hatYMin (yHatMax LGalileo) :=
      ⟨by linarith [hatYMin_bounds.2], by linarith⟩
    have hmono := (lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.2 LGalileo hLg_gt).2.1
    have hhat_lo : hatGammaMinNeg LGalileo < hatGammaNeg 0.35 LGalileo := by
      rw [hatGammaMinNeg_def]
      exact hmono ⟨le_rfl, by linarith [hatYMin_bounds.2, hyMax_gt]⟩ h035_cc
        (by linarith [hatYMin_bounds.2])
    have hhat_hi : hatGammaNeg 0.35 LGalileo < hatGammaStarNeg LGalileo := by
      rw [← hatGammaNeg_yHatMax ⟨LStar_sMax_lt_LGalileo.le, LGalileo_mem.2⟩]
      exact hmono h035_cc ⟨by linarith [hatYMin_bounds.2, hyMax_gt], le_rfl⟩ (by linarith)
    have hΓ2_eq : Γ₂ = LGalileo * hatGammaNeg 0.35 LGalileo := by
      dsimp only [Γ₂]; rw [GammaEccNeg_eq_mul_hatGammaNeg LGalileo_pos.ne', hy2_div]
    have hst := eccJac_neg_saddle_of_deriv_pos hLg_ioc ⟨hy2_ico.1, hy2_oo.2⟩
      (deriv_GammaEccNeg_pos_of_gt hLg_gt hy2_ico)
    exact ⟨hy2_oo, GammaEccNeg_mem_Ioo hLg_ioc ⟨hy2_oo.1, hy2_oo.2.le⟩,
      by rw [hy2_div]; exact ⟨by linarith [hatYCol_bounds.2], by norm_num⟩,
      by rw [hΓ2_eq]; exact ⟨mul_lt_mul_of_pos_left hhat_lo LGalileo_pos,
        mul_lt_mul_of_pos_left hhat_hi LGalileo_pos⟩,
      hr0_neg hLg_ioc hy2_oo, hst.1, hst.2.1, hst.2.2⟩
  · dsimp only; set y₃ := LMin * 0.35; set Γ₃ := GammaEccNeg y₃ LMin
    have hy3_oo : y₃ ∈ Set.Ioo 0 (LMin / 2) :=
      ⟨mul_pos LMin_pos (by norm_num), by dsimp [y₃]; linarith [LMin_pos]⟩
    have hy3_ico : y₃ ∈ Set.Ico (LMin * hatYMin) (LMin / 2) :=
      ⟨mul_le_mul_of_nonneg_left (by linarith [hatYMin_bounds.2]) LMin_pos.le, hy3_oo.2⟩
    have hy3_div : y₃ / LMin = 0.35 := mul_div_cancel_left₀ _ LMin_pos.ne'
    have hLm_le : LMin ∈ Set.Icc LMin (LStar sMax) := ⟨le_rfl, LStar_sMax_mem_Ioo.1.le⟩
    have hmono := lem_Gammanegincreasing.2.2.2.2.2.2.2.2.2.1 LMin hLm_le
    have h035_cc : (0.35 : ℝ) ∈ Set.Icc hatYMin (1 / 2) :=
      ⟨by linarith [hatYMin_bounds.2], by norm_num⟩
    have hhat_lo : hatGammaMinNeg LMin < hatGammaNeg 0.35 LMin := by
      rw [hatGammaMinNeg_def]
      exact hmono ⟨le_rfl, by linarith [hatYMin_bounds.2]⟩ h035_cc (by linarith [hatYMin_bounds.2])
    have hhat_hi : hatGammaNeg 0.35 LMin < hatGammaMaxNeg LMin := by
      rw [hatGammaMaxNeg_def]
      exact hmono h035_cc ⟨by linarith [hatYMin_bounds.2], le_rfl⟩ (by norm_num)
    have hΓ3_eq : Γ₃ = LMin * hatGammaNeg 0.35 LMin := by
      dsimp only [Γ₃]; rw [GammaEccNeg_eq_mul_hatGammaNeg LMin_pos.ne', hy3_div]
    have hst :=
      eccJac_neg_saddle_of_deriv_pos hLm_ioc hy3_ico (deriv_GammaEccNeg_pos_of_le hLm_le hy3_ico)
    exact ⟨hy3_oo, GammaEccNeg_mem_Ioo hLm_ioc ⟨hy3_oo.1, hy3_oo.2.le⟩,
      by rw [hy3_div]; exact ⟨by linarith [hatYCol_bounds.2], by norm_num⟩,
      by rw [hΓ3_eq]; exact ⟨mul_lt_mul_of_pos_left hhat_lo LMin_pos,
        mul_lt_mul_of_pos_left hhat_hi LMin_pos⟩,
      by rw [yNeg_def, hΓ3_eq, mul_div_cancel_left₀ _ LMin_pos.ne', yHatNeg_eq_iff hLm_le h035_cc],
      hr0_neg hLm_ioc hy3_oo, hst.1, hst.2.1, hst.2.2⟩

end Papers.arxiv_2405_14593

end

