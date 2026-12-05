module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan-Esteban Suarez Cardona, Shashank
   Reddy, Michael Hecht, "Hybrid Surrogate Models: Circumventing Gibbs Phenomenon for Partial
   Differential Equations with Finite Shock-Type Discontinuities", arXiv:2408.02497 (v1),
   https://arxiv.org/abs/2408.02497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02497/README.md.
-/

public import Papers.arxiv_2408_02497.DistributionalDerivative
public import Papers.arxiv_2408_02497.SobolevCubatures
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hybrid Surrogate Models: 1D Discontinuous Transport Equation and Discretized PDE Loss

This module formalizes the distributional 1D linear transport problem on the space-time cylinder
$\mathcal{B} = (-1, 1) \times (0, T)$, the polynomial-tested discrete PDE loss, Lemma 2's
decomposition into classical smooth and Rankine–Hugoniot shock integrals for Hybrid Surrogate
Models, Definition 2's Gauss–Legendre spectral discretization and its exactness for linear shocks
($m \le 1$), general traveling-wave weak solutions via characteristic shear invariance, a joint
non-vacuity HSM witness, and Experiment 2 from Sections 1.2, 4, and 5 of `arXiv:2408.02497v1`.

## Main declarations

* `Papers.arxiv_2408_02497.transportResidualDist`, `distTransportLoss`,
  `distTransportLoss_eq_zero_iff`, `distTransportLoss_eq_top_of_ne_zero`: distributional
  transport residual $(\partial_t + v\,\partial_x) u \in \mathcal{D}'(\mathcal{B})$ and
  $\mathbb{R}_{\ge 0}\cup\{\infty\}$-valued supremum PDE loss.
* `Papers.arxiv_2408_02497.boundaryTransportLoss`, `initialTransportLoss`,
  `discretizedBoundaryLoss`, `discretizedInitialLoss`: continuous and Gauss–Legendre discretized
  Dirichlet boundary and initial losses.
* `Papers.arxiv_2408_02497.polyTestedTransportLoss`, `smoothTransportDeriv`,
  `polyTestedTransportLoss_hsmEval`, `polyTestedTransportLoss_hsmEval_of_interior`:
  Lagrange-tested PDE loss and Lemma 2's smooth-plus-Rankine–Hugoniot decomposition.
* `Papers.arxiv_2408_02497.chebyshevVandermonde`, `discretizedTransportLoss`,
  `totalDiscretizedTransportLoss`, `discretizedTransportLoss_eq_polyTestedTransportLoss`:
  Chebyshev Vandermonde matrix, Definition 2's Gauss–Legendre discretized PDE loss, Kronecker and
  exact smooth quadrature identities, and zero-error quadrature exactness for $m \le 1$.
* `Papers.arxiv_2408_02497.transportResidualDist_travelingWave`,
  `travelingShockHSMWitness_joint_spec`, `exp2Initial`, `exp2Shock`, `exp2Solution`:
  distributional transport invariance of locally integrable traveling profiles $u_0(x - vt)$,
  non-degenerate joint HSM witness, and Experiment 2's discontinuous sine-plus-jump wave.

## Source correspondence

* `Main.tex`, lines 253–257.
* `Main.tex`, lines 336–408.
* `Main.tex`, lines 465–467.

## Formalization Notes

* In Lemma 2 (`\label{thm:dist}`, line 364), the Rankine–Hugoniot jump factor is
  $(1 - v\,\partial_x s(x))$ rather than $(1 + v\,\partial_x s(x))$, and the jump integral ranges
  over the open-cylinder shock locus $\{x \in \Omega : s(x) \in (0, T)\}$, which coincides with
  $\Omega = (-1, 1)$ whenever $s(\Omega) \subseteq (0, T)$.
* In Definition 2 (`\label{def2}`, lines 402–403), consistent Gauss–Legendre discretization of
  Lemma 2 includes the Lagrange test factor $L_\alpha(p_\gamma) = \delta_{\alpha, \gamma}$ in the
  smooth quadrature sum and uses the jump factor $(1 - v\,\partial_x s)$ in the shock sum.
* In the unnumbered display on lines 351–352, the boundary data symbol $g$ and initial data
  symbol $u_0$ are swapped relative to their roles in lines 253 and 337.
-/

public section

namespace Papers.arxiv_2408_02497

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff Matrix

/-! ### 1. Distributional 1D transport operator and continuous/discretized data losses -/

/-- Distributional 1D linear transport residual $(\partial_t + v\,\partial_x) u \in
\mathcal{D}'(\mathcal{B})$ on $\mathcal{B} = (-1, 1) \times (0, T)$. -/
noncomputable def transportResidualDist (T v : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : 𝓓'(spaceTimeBox 1 T, ℝ) :=
  Distribution.lineDerivCLM eTime1D (Distribution.ofFun (spaceTimeBox 1 T) u volume ⊤) +
    v • Distribution.lineDerivCLM eSpace1D (Distribution.ofFun (spaceTimeBox 1 T) u volume ⊤)

theorem transportResidualDist_def (T v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    transportResidualDist T v u =
      Distribution.lineDerivCLM eTime1D (Distribution.ofFun (spaceTimeBox 1 T) u volume ⊤) +
        v • Distribution.lineDerivCLM eSpace1D
          (Distribution.ofFun (spaceTimeBox 1 T) u volume ⊤) := by
  rfl

/-- The transport residual $(\partial_t + v\,\partial_x) u$ equals the single directional
distributional derivative along the characteristic direction $(v, 1)$. -/
theorem transportResidualDist_eq_lineDeriv (T v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    transportResidualDist T v u =
      Distribution.lineDerivCLM (spaceTime1D v 1)
        (Distribution.ofFun (spaceTimeBox 1 T) u volume ⊤) := by
  have hv : spaceTime1D v 1 = eTime1D + v • eSpace1D := by
    ext j
    fin_cases j <;> simp [spaceTime1D_zero, spaceTime1D_one, eTime1D_def, eSpace1D_def]
  rw [transportResidualDist_def, hv, Distribution.lineDerivCLM_add,
    Distribution.lineDerivCLM_smul]
  rfl

/-- Extended-nonnegative-real distributional transport loss
$\mathcal{L}_{\mathrm{PDE}}[u] = \sup_{\phi \in \mathcal{D}(\mathcal{B})}
((\partial_t u + v\,\partial_x u)[\phi])^2 \in [0, \infty]$. -/
noncomputable def distTransportLoss (T v : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ≥0∞ :=
  ⨆ φ : 𝓓(spaceTimeBox 1 T, ℝ), ENNReal.ofReal ((transportResidualDist T v u φ) ^ 2)

theorem distTransportLoss_def (T v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    distTransportLoss T v u =
      ⨆ φ : 𝓓(spaceTimeBox 1 T, ℝ), ENNReal.ofReal ((transportResidualDist T v u φ) ^ 2) := by
  rfl

/-- The distributional PDE loss vanishes if and only if $u$ solves
$\partial_t u + v\,\partial_x u = 0$ in $\mathcal{D}'(\mathcal{B})$. -/
theorem distTransportLoss_eq_zero_iff {T v : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    distTransportLoss T v u = 0 ↔ transportResidualDist T v u = 0 := by
  rw [distTransportLoss_def, ENNReal.iSup_eq_zero]
  refine ⟨fun h ↦ ?_, fun h φ ↦ by simp [h]⟩
  ext φ
  have hle : (transportResidualDist T v u φ) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp (h φ)
  have hsq : (transportResidualDist T v u φ) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  simpa using sq_eq_zero_iff.mp hsq

/-- By linearity and test-function rescaling, any nonzero distributional residual has infinite
unconstrained supremum loss $\mathcal{L}_{\mathrm{PDE}}[u] = \infty$. -/
theorem distTransportLoss_eq_top_of_ne_zero {T v : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h : transportResidualDist T v u ≠ 0) :
    distTransportLoss T v u = ⊤ := by
  have hex : ∃ φ : 𝓓(spaceTimeBox 1 T, ℝ), transportResidualDist T v u φ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h (ContinuousLinearMap.ext hall)
  obtain ⟨φ, hφ⟩ := hex
  refine ENNReal.eq_top_of_forall_nnreal_le fun B ↦ ?_
  let c : ℝ := ((B : ℝ) + 1) / |transportResidualDist T v u φ|
  have habs_pos : 0 < |transportResidualDist T v u φ| := abs_pos.mpr hφ
  have hval : |transportResidualDist T v u (c • φ)| = (B : ℝ) + 1 := by
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
    exact div_mul_cancel₀ ((B : ℝ) + 1) habs_pos.ne'
  have hB_le : (B : ℝ) ≤ (transportResidualDist T v u (c • φ)) ^ 2 := by
    rw [← sq_abs, hval]
    have hB0 : (0 : ℝ) ≤ B := B.coe_nonneg
    nlinarith
  calc
    (B : ℝ≥0∞) = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal ((transportResidualDist T v u (c • φ)) ^ 2) :=
      ENNReal.ofReal_le_ofReal hB_le
    _ ≤ distTransportLoss T v u := by
      rw [distTransportLoss_def]
      exact le_iSup (fun ψ : 𝓓(spaceTimeBox 1 T, ℝ) ↦
        ENNReal.ofReal ((transportResidualDist T v u ψ) ^ 2)) (c • φ)

/-- Continuous $L^2$ Dirichlet boundary loss on $\partial\Omega \times (0, T) =
\{-1, 1\} \times (0, T)$. -/
noncomputable def boundaryTransportLoss (T : ℝ) (gBdry : Bool → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∫ t in Set.Ioo 0 T, (ψ (spaceTime1D (-1) t) - gBdry false t) ^ 2) +
    ∫ t in Set.Ioo 0 T, (ψ (spaceTime1D 1 t) - gBdry true t) ^ 2

theorem boundaryTransportLoss_def (T : ℝ) (gBdry : Bool → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    boundaryTransportLoss T gBdry ψ =
      (∫ t in Set.Ioo 0 T, (ψ (spaceTime1D (-1) t) - gBdry false t) ^ 2) +
        ∫ t in Set.Ioo 0 T, (ψ (spaceTime1D 1 t) - gBdry true t) ^ 2 := by
  rfl

/-- Nonnegativity of `boundaryTransportLoss`. -/
theorem boundaryTransportLoss_nonneg (T : ℝ) (gBdry : Bool → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ boundaryTransportLoss T gBdry ψ := by
  rw [boundaryTransportLoss_def]
  exact add_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

/-- Continuous $L^2$ initial-condition loss on $\Omega = (-1, 1)$ at $t = 0$. -/
noncomputable def initialTransportLoss (uInit : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Set.Ioo (-1 : ℝ) 1, (ψ (spaceTime1D x 0) - uInit x) ^ 2

theorem initialTransportLoss_def (uInit : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    initialTransportLoss uInit ψ =
      ∫ x in Set.Ioo (-1 : ℝ) 1, (ψ (spaceTime1D x 0) - uInit x) ^ 2 := by
  rfl

/-- Nonnegativity of `initialTransportLoss`. -/
theorem initialTransportLoss_nonneg (uInit : ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ initialTransportLoss uInit ψ := by
  rw [initialTransportLoss_def]
  exact MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _

/-- Gauss–Legendre discretized 1D boundary loss $\mathcal{L}^n_\partial$ on the temporal nodes in
$(0, T)$. -/
noncomputable def discretizedBoundaryLoss (n : ℕ) (T : ℝ) (gBdry : Bool → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (∑ j : Fin (n + 1), temporalLegendreWeights n T j *
      (ψ (spaceTime1D (-1) (temporalLegendreNodes n T j)) -
        gBdry false (temporalLegendreNodes n T j)) ^ 2) +
    ∑ j : Fin (n + 1), temporalLegendreWeights n T j *
      (ψ (spaceTime1D 1 (temporalLegendreNodes n T j)) -
        gBdry true (temporalLegendreNodes n T j)) ^ 2

theorem discretizedBoundaryLoss_def (n : ℕ) (T : ℝ) (gBdry : Bool → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discretizedBoundaryLoss n T gBdry ψ =
      (∑ j : Fin (n + 1), temporalLegendreWeights n T j *
          (ψ (spaceTime1D (-1) (temporalLegendreNodes n T j)) -
            gBdry false (temporalLegendreNodes n T j)) ^ 2) +
        ∑ j : Fin (n + 1), temporalLegendreWeights n T j *
          (ψ (spaceTime1D 1 (temporalLegendreNodes n T j)) -
            gBdry true (temporalLegendreNodes n T j)) ^ 2 := by
  rfl

/-- Nonnegativity of `discretizedBoundaryLoss` for $T > 0$. -/
theorem discretizedBoundaryLoss_nonneg {n : ℕ} {T : ℝ} (hT : 0 < T) (gBdry : Bool → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ discretizedBoundaryLoss n T gBdry ψ := by
  rw [discretizedBoundaryLoss_def]
  exact add_nonneg
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (temporalLegendreWeights_pos hT j).le (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (temporalLegendreWeights_pos hT j).le (sq_nonneg _))

/-- Gauss–Legendre discretized 1D initial loss $\mathcal{L}^n_0$ on the spatial nodes in
$(-1, 1)$. -/
noncomputable def discretizedInitialLoss (n : ℕ) (uInit : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1), spatialLegendreWeights n j *
    (ψ (spaceTime1D (spatialLegendreNodes n j) 0) - uInit (spatialLegendreNodes n j)) ^ 2

theorem discretizedInitialLoss_def (n : ℕ) (uInit : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    discretizedInitialLoss n uInit ψ =
      ∑ j : Fin (n + 1), spatialLegendreWeights n j *
        (ψ (spaceTime1D (spatialLegendreNodes n j) 0) -
          uInit (spatialLegendreNodes n j)) ^ 2 := by
  rfl

/-- Nonnegativity of `discretizedInitialLoss`. -/
theorem discretizedInitialLoss_nonneg (n : ℕ) (uInit : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ discretizedInitialLoss n uInit ψ := by
  rw [discretizedInitialLoss_def]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (spatialLegendreWeights_pos n j).le (sq_nonneg _)

/-! ### 2. Polynomial-tested discrete PDE loss and HSM decomposition -/

/-- Polynomial-tested discrete transport loss obtained by pairing the BV directional derivative
$(\partial_t + v\,\partial_x) u$ against the Lagrange basis
$\{L_\alpha\}_{\alpha \in A_{n, 2}}$. -/
noncomputable def polyTestedTransportLoss (n : ℕ) (T v : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∑ α : MultiIndex n 2,
    (bvLineDerivPairing 1 T (spaceTime1D v 1) u
      (evalPoly (spaceTimeLagrangePoly n 1 T α))) ^ 2

theorem polyTestedTransportLoss_def (n : ℕ) (T v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    polyTestedTransportLoss n T v u =
      ∑ α : MultiIndex n 2,
        (bvLineDerivPairing 1 T (spaceTime1D v 1) u
          (evalPoly (spaceTimeLagrangePoly n 1 T α))) ^ 2 := by
  rfl

/-- Nonnegativity of `polyTestedTransportLoss`. -/
theorem polyTestedTransportLoss_nonneg (n : ℕ) (T v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ polyTestedTransportLoss n T v u := by
  rw [polyTestedTransportLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Classical polynomial transport derivative $(\partial_t + v\,\partial_x) Q_\xi$ of the smooth
Chebyshev surrogate $Q_\xi \in \Pi_{n, 2}$. -/
noncomputable def smoothTransportDeriv {n : ℕ} (v : ℝ) (ξ : MultiIndex n 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  evalPoly (MvPolynomial.pderiv 1 (smoothSurrogatePoly ξ) +
    v • MvPolynomial.pderiv 0 (smoothSurrogatePoly ξ)) z

theorem smoothTransportDeriv_def {n : ℕ} (v : ℝ) (ξ : MultiIndex n 2 → ℝ) :
    smoothTransportDeriv v ξ =
      evalPoly (MvPolynomial.pderiv 1 (smoothSurrogatePoly ξ) +
        v • MvPolynomial.pderiv 0 (smoothSurrogatePoly ξ)) := by
  rfl

@[simp]
theorem smoothTransportDeriv_apply {n : ℕ} (v : ℝ) (ξ : MultiIndex n 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    smoothTransportDeriv v ξ z =
      evalPoly (MvPolynomial.pderiv 1 (smoothSurrogatePoly ξ) +
        v • MvPolynomial.pderiv 0 (smoothSurrogatePoly ξ)) z := by
  rfl

/-- `smoothTransportDeriv` coincides pointwise with the directional derivative `lineDeriv` of
`smoothSurrogate ξ` along $(v, 1)$. -/
theorem smoothTransportDeriv_eq_lineDeriv {n : ℕ} (v : ℝ) (ξ : MultiIndex n 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    smoothTransportDeriv v ξ z = lineDeriv ℝ (smoothSurrogate ξ) z (spaceTime1D v 1) := by
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := evalPoly (smoothSurrogatePoly ξ)
  have hdiff : DifferentiableAt ℝ Q z :=
    ((contDiff_evalPoly (smoothSurrogatePoly ξ) (k := (⊤ : ℕ∞))).contDiffAt).differentiableAt
      (by simp)
  have hv : spaceTime1D v 1 = EuclideanSpace.single 1 1 + v • EuclideanSpace.single 0 1 := by
    ext j
    fin_cases j <;> simp [spaceTime1D_zero, spaceTime1D_one]
  rw [smoothTransportDeriv_apply, evalPoly_add, evalPoly_smul, evalPoly_pderiv_eq_lineDeriv,
    evalPoly_pderiv_eq_lineDeriv, smoothSurrogate_def]
  change lineDeriv ℝ Q z (EuclideanSpace.single 1 1) +
      v * lineDeriv ℝ Q z (EuclideanSpace.single 0 1) = lineDeriv ℝ Q z (spaceTime1D v 1)
  rw [hdiff.lineDeriv_eq_fderiv, hdiff.lineDeriv_eq_fderiv, hdiff.lineDeriv_eq_fderiv, hv,
    map_add, map_smul, smul_eq_mul]

/-- General open-cylinder decomposition of the polynomial-tested transport loss of an HSM
surrogate $\psi_\theta = Q_\xi + h\,H_s$ into a classical space-time smooth integral and a
Rankine–Hugoniot shock integral over $\{x \in (-1, 1) : s(x) \in (0, T)\}$. -/
theorem polyTestedTransportLoss_hsmEval {n m : ℕ} {T : ℝ} (hT : 0 < T) (v : ℝ)
    (θ : HSMCoefficients n m 1 1)
    (hS : MapsTo (hsmShocks θ 0) (closedCube 1) (Set.Icc 0 T)) :
    polyTestedTransportLoss n T v (hsmEval θ) =
      ∑ α : MultiIndex n 2,
        ((∫ z in spaceTimeBox 1 T,
            smoothTransportDeriv v θ.xi z *
              evalPoly (spaceTimeLagrangePoly n 1 T α) z) -
          θ.heights 0 *
            ∫ x in {x ∈ Set.Ioo (-1 : ℝ) 1 | shock1DProfile (hsmShocks θ 0) x ∈ Set.Ioo 0 T},
              (1 - v * shock1DDeriv (hsmShocks θ 0) x) *
                evalPoly (spaceTimeLagrangePoly n 1 T α)
                  (spaceTime1D x (shock1DProfile (hsmShocks θ 0) x))) ^ 2 := by
  have hsh0 : hsmShocks θ 0 = polyShock (θ.shockCoeffs 0) := funext (hsmShocks_apply θ 0)
  have hs : IsShockSurface 1 T (hsmShocks θ 0) := by
    rw [isShockSurface_iff]
    exact ⟨hsh0 ▸ (contDiff_polyShock (θ.shockCoeffs 0) (k := 1)).contDiffOn, hS⟩
  have hQ_bv : TauCeti.MemBV volume (spaceTimeBox 1 T) (smoothSurrogate θ.xi) := by
    rw [smoothSurrogate_def]
    exact evalPoly_memBV hT (smoothSurrogatePoly θ.xi)
  have hH_bv : TauCeti.MemBV volume (spaceTimeBox 1 T) (heavisideShock (hsmShocks θ 0)) :=
    heavisideShock_memBV hT hs
  have hhsm : hsmEval θ =
      smoothSurrogate θ.xi + θ.heights 0 • heavisideShock (hsmShocks θ 0) := by
    ext z
    simp [hsmEval_apply, heavisideSum_apply]
  rw [polyTestedTransportLoss_def, hhsm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let Lα : EuclideanSpace ℝ (Fin 2) → ℝ := evalPoly (spaceTimeLagrangePoly n 1 T α)
  have hL_cd : ContDiff ℝ (⊤ : ℕ∞) Lα :=
    contDiff_evalPoly (spaceTimeLagrangePoly n 1 T α)
  rw [bvLineDerivPairing_add hT (spaceTime1D v 1) hQ_bv (hH_bv.smul (θ.heights 0)) hL_cd,
    bvLineDerivPairing_contDiff hT (spaceTime1D v 1)
      (contDiff_smoothSurrogate θ.xi (k := (⊤ : ℕ∞))) hL_cd,
    bvLineDerivPairing_smul hT (spaceTime1D v 1) (θ.heights 0) hH_bv hL_cd,
    bvLineDerivPairing_heavisideShock_transport hT hs v hL_cd]
  have hsm_int : (∫ z in spaceTimeBox 1 T,
        lineDeriv ℝ (smoothSurrogate θ.xi) z (spaceTime1D v 1) * Lα z) =
      ∫ z in spaceTimeBox 1 T, smoothTransportDeriv v θ.xi z * Lα z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [smoothTransportDeriv_eq_lineDeriv]
  rw [hsm_int]
  ring

/-- Interior-shock specialization of `polyTestedTransportLoss_hsmEval`: when
$s((-1, 1)) \subseteq (0, T)$, the shock locus inside $\mathcal{B}$ projects onto $(-1, 1)$. -/
theorem polyTestedTransportLoss_hsmEval_of_interior {n m : ℕ} {T : ℝ} (hT : 0 < T) (v : ℝ)
    (θ : HSMCoefficients n m 1 1)
    (hS : MapsTo (hsmShocks θ 0) (closedCube 1) (Set.Icc 0 T))
    (hint : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, shock1DProfile (hsmShocks θ 0) x ∈ Set.Ioo 0 T) :
    polyTestedTransportLoss n T v (hsmEval θ) =
      ∑ α : MultiIndex n 2,
        ((∫ z in spaceTimeBox 1 T,
            smoothTransportDeriv v θ.xi z *
              evalPoly (spaceTimeLagrangePoly n 1 T α) z) -
          θ.heights 0 *
            ∫ x in Set.Ioo (-1 : ℝ) 1,
              (1 - v * shock1DDeriv (hsmShocks θ 0) x) *
                evalPoly (spaceTimeLagrangePoly n 1 T α)
                  (spaceTime1D x (shock1DProfile (hsmShocks θ 0) x))) ^ 2 := by
  have hset : {x ∈ Set.Ioo (-1 : ℝ) 1 | shock1DProfile (hsmShocks θ 0) x ∈ Set.Ioo 0 T} =
      Set.Ioo (-1 : ℝ) 1 := by
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hint x hx⟩⟩
  rw [polyTestedTransportLoss_hsmEval hT v θ hS, hset]

/-! ### 3. Spectral Gauss–Legendre discretization and quadrature exactness -/

/-- Full Chebyshev Vandermonde matrix $\mathbb{T}_{n, d+1} =
(T_\beta(p_\alpha))_{\alpha, \beta \in A_{n, d+1}}$ on the space-time Legendre grid. -/
noncomputable def chebyshevVandermonde (n d : ℕ) (T : ℝ) :
    Matrix (MultiIndex n (d + 1)) (MultiIndex n (d + 1)) ℝ :=
  Matrix.of fun α β ↦ evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α)

theorem chebyshevVandermonde_def (n d : ℕ) (T : ℝ) :
    chebyshevVandermonde n d T =
      Matrix.of fun α β ↦ evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α) := by
  rfl

@[simp]
theorem chebyshevVandermonde_apply (n d : ℕ) (T : ℝ) (α β : MultiIndex n (d + 1)) :
    chebyshevVandermonde n d T α β =
      evalPoly (chebyshevBasisPoly β) (spaceTimeLegendreGrid n d T α) := by
  rfl

/-- Multiplying $\mathbb{T}_{n, d+1}$ by $\xi$ evaluates the Chebyshev surrogate $Q_\xi$ at all
space-time Legendre grid nodes. -/
@[simp]
theorem chebyshevVandermonde_mulVec {n d : ℕ} (T : ℝ) (ξ : MultiIndex n (d + 1) → ℝ) :
    chebyshevVandermonde n d T *ᵥ ξ = nodalEvalVec n d T (smoothSurrogate ξ) := by
  ext α
  simp only [Matrix.mulVec, dotProduct, chebyshevVandermonde_apply, nodalEvalVec_apply,
    smoothSurrogate_apply, mul_comm]

/-- Consistent order-$0$ Gauss–Legendre discretization of the HSM transport PDE loss on
$\mathcal{B} = (-1, 1) \times (0, T)$. -/
noncomputable def discretizedTransportLoss {n m : ℕ} (T v : ℝ)
    (θ : HSMCoefficients n m 1 1) : ℝ :=
  ∑ α : MultiIndex n 2,
    ((∑ γ : MultiIndex n 2,
        (((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ θ.xi) γ +
          v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ θ.xi) γ) *
          evalPoly (spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) *
          spaceTimeLegendreWeight n 1 T γ) -
      θ.heights 0 *
        ∑ γ : MultiIndex n 1,
          (1 - v * shock1DDeriv (hsmShocks θ 0) (spatialLegendreNodes n (γ 0))) *
            evalPoly (spaceTimeLagrangePoly n 1 T α)
              (spaceTime1D (spatialLegendreNodes n (γ 0))
                (shock1DProfile (hsmShocks θ 0) (spatialLegendreNodes n (γ 0)))) *
            spatialLegendreWeights n (γ 0)) ^ 2

theorem discretizedTransportLoss_def {n m : ℕ} (T v : ℝ) (θ : HSMCoefficients n m 1 1) :
    discretizedTransportLoss T v θ =
      ∑ α : MultiIndex n 2,
        ((∑ γ : MultiIndex n 2,
            (((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ θ.xi) γ +
              v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ θ.xi) γ) *
              evalPoly (spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) *
              spaceTimeLegendreWeight n 1 T γ) -
          θ.heights 0 *
            ∑ γ : MultiIndex n 1,
              (1 - v * shock1DDeriv (hsmShocks θ 0) (spatialLegendreNodes n (γ 0))) *
                evalPoly (spaceTimeLagrangePoly n 1 T α)
                  (spaceTime1D (spatialLegendreNodes n (γ 0))
                    (shock1DProfile (hsmShocks θ 0) (spatialLegendreNodes n (γ 0)))) *
                spatialLegendreWeights n (γ 0)) ^ 2 := by
  rfl

/-- Nonnegativity of `discretizedTransportLoss`. -/
theorem discretizedTransportLoss_nonneg {n m : ℕ} (T v : ℝ) (θ : HSMCoefficients n m 1 1) :
    0 ≤ discretizedTransportLoss T v θ := by
  rw [discretizedTransportLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Total discretized 1D transport loss
$\mathcal{L}^n[\theta] = \mathcal{L}^n_{\mathrm{PDE}}[\theta] + \mathcal{L}^n_\partial[\theta] +
\mathcal{L}^n_0[\theta]$. -/
noncomputable def totalDiscretizedTransportLoss {n m : ℕ} (T v : ℝ)
    (gBdry : Bool → ℝ → ℝ) (uInit : ℝ → ℝ) (θ : HSMCoefficients n m 1 1) : ℝ :=
  discretizedTransportLoss T v θ +
    discretizedBoundaryLoss n T gBdry (hsmEval θ) +
    discretizedInitialLoss n uInit (hsmEval θ)

theorem totalDiscretizedTransportLoss_def {n m : ℕ} (T v : ℝ)
    (gBdry : Bool → ℝ → ℝ) (uInit : ℝ → ℝ) (θ : HSMCoefficients n m 1 1) :
    totalDiscretizedTransportLoss T v gBdry uInit θ =
      discretizedTransportLoss T v θ +
        discretizedBoundaryLoss n T gBdry (hsmEval θ) +
        discretizedInitialLoss n uInit (hsmEval θ) := by
  rfl

/-- Nonnegativity of `totalDiscretizedTransportLoss` for $T > 0$. -/
theorem totalDiscretizedTransportLoss_nonneg {n m : ℕ} {T : ℝ} (hT : 0 < T) (v : ℝ)
    (gBdry : Bool → ℝ → ℝ) (uInit : ℝ → ℝ) (θ : HSMCoefficients n m 1 1) :
    0 ≤ totalDiscretizedTransportLoss T v gBdry uInit θ := by
  rw [totalDiscretizedTransportLoss_def]
  exact add_nonneg
    (add_nonneg (discretizedTransportLoss_nonneg T v θ)
      (discretizedBoundaryLoss_nonneg hT gBdry (hsmEval θ)))
    (discretizedInitialLoss_nonneg n uInit (hsmEval θ))

private lemma pderiv_mem_restrictDegree_local {k n : ℕ} (i : Fin k) {P : MvPolynomial (Fin k) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin k) ℝ n) :
    MvPolynomial.pderiv i P ∈ MvPolynomial.restrictDegree (Fin k) ℝ n := by
  rw [MvPolynomial.mem_restrictDegree] at hP ⊢
  intro s hs j
  have hcoeff : (MvPolynomial.pderiv i P).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hsupp : s + Finsupp.single i 1 ∈ P.support := by
    rw [MvPolynomial.mem_support_iff]
    intro hzero
    simp [hzero] at hcoeff
  exact (Nat.le_add_right (s j) _).trans (hP _ hsupp j)

private lemma mul_mem_restrictDegree_add {k n₁ n₂ : ℕ} {P Q : MvPolynomial (Fin k) ℝ}
    (hP : P ∈ MvPolynomial.restrictDegree (Fin k) ℝ n₁)
    (hQ : Q ∈ MvPolynomial.restrictDegree (Fin k) ℝ n₂) :
    P * Q ∈ MvPolynomial.restrictDegree (Fin k) ℝ (n₁ + n₂) := by
  classical
  rw [MvPolynomial.mem_restrictDegree] at hP hQ ⊢
  intro s hs j
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul P Q hs)
  exact Nat.add_le_add (hP a ha j) (hQ b hb j)

private lemma coordDiffMatrix_mul_chebyshevVandermonde_mulVec {n d : ℕ} {T : ℝ} (hT : 0 < T)
    (i : Fin (d + 1)) (ξ : MultiIndex n (d + 1) → ℝ) :
    (coordDiffMatrix n d T i * chebyshevVandermonde n d T) *ᵥ ξ =
      nodalEvalVec n d T (evalPoly (MvPolynomial.pderiv i (smoothSurrogatePoly ξ))) := by
  rw [← Matrix.mulVec_mulVec, chebyshevVandermonde_mulVec, smoothSurrogate_def]
  have hexp := eq_sum_evalPoly_lagrangeBasisPoly (injective_spaceTimeLegendreCoordNodes hT)
    (smoothSurrogatePoly_mem_restrictDegree ξ)
  have hpderiv : MvPolynomial.pderiv i (smoothSurrogatePoly ξ) =
      ∑ γ : MultiIndex n (d + 1),
        evalPoly (smoothSurrogatePoly ξ) (spaceTimeLegendreGrid n d T γ) •
          MvPolynomial.pderiv i (spaceTimeLagrangePoly n d T γ) := by
    conv_lhs => rw [hexp]
    simp [map_sum, spaceTimeLagrangePoly_def, spaceTimeLegendreGrid_def]
  ext α
  simp only [Matrix.mulVec, dotProduct, coordDiffMatrix_apply, nodalEvalVec_apply, hpderiv,
    evalPoly_finset_sum, evalPoly_smul, mul_comm]

private lemma spectralSmoothDeriv_apply {n : ℕ} {T : ℝ} (hT : 0 < T) (v : ℝ)
    (ξ : MultiIndex n 2 → ℝ) (γ : MultiIndex n 2) :
    ((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ +
        v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ =
      smoothTransportDeriv v ξ (spaceTimeLegendreGrid n 1 T γ) := by
  rw [coordDiffMatrix_mul_chebyshevVandermonde_mulVec hT 1 ξ,
    coordDiffMatrix_mul_chebyshevVandermonde_mulVec hT 0 ξ,
    nodalEvalVec_apply, nodalEvalVec_apply, smoothTransportDeriv_apply, evalPoly_add,
    evalPoly_smul]

/-- Kronecker simplification of the smooth Gauss–Legendre quadrature sum: since
$L_\alpha(p_\gamma) = \delta_{\alpha, \gamma}$ for $T > 0$, only the $\gamma = \alpha$ term
survives. -/
theorem smoothQuadratureSum_eq_single {n : ℕ} {T : ℝ} (hT : 0 < T) (v : ℝ)
    (ξ : MultiIndex n 2 → ℝ) (α : MultiIndex n 2) :
    (∑ γ : MultiIndex n 2,
        (((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ +
          v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ) *
          evalPoly (spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) *
          spaceTimeLegendreWeight n 1 T γ) =
      smoothTransportDeriv v ξ (spaceTimeLegendreGrid n 1 T α) *
        spaceTimeLegendreWeight n 1 T α := by
  have hcongr : ∀ γ : MultiIndex n 2,
      (((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ +
          v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ) *
          evalPoly (spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) *
          spaceTimeLegendreWeight n 1 T γ =
        if α = γ then
          smoothTransportDeriv v ξ (spaceTimeLegendreGrid n 1 T γ) *
            spaceTimeLegendreWeight n 1 T γ
        else 0 := by
    intro γ
    rw [spectralSmoothDeriv_apply hT v ξ γ, evalPoly_spaceTimeLagrangePoly_grid hT α γ]
    split_ifs <;> ring
  simp [hcongr]

/-- For every polynomial degree $n \in \mathbb{N}$ and $T > 0$, the smooth Gauss–Legendre
quadrature sum equals the exact space-time integral of
$(\partial_t Q_\xi + v\,\partial_x Q_\xi)\,L_\alpha$. -/
theorem smoothQuadratureSum_eq_integral {n : ℕ} {T : ℝ} (hT : 0 < T) (v : ℝ)
    (ξ : MultiIndex n 2 → ℝ) (α : MultiIndex n 2) :
    (∑ γ : MultiIndex n 2,
        (((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ +
          v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ) *
          evalPoly (spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) *
          spaceTimeLegendreWeight n 1 T γ) =
      ∫ z in spaceTimeBox 1 T,
        smoothTransportDeriv v ξ z * evalPoly (spaceTimeLagrangePoly n 1 T α) z := by
  let Dpoly : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.pderiv 1 (smoothSurrogatePoly ξ) +
      v • MvPolynomial.pderiv 0 (smoothSurrogatePoly ξ)
  have hD_mem : Dpoly ∈ MvPolynomial.restrictDegree (Fin 2) ℝ n :=
    Submodule.add_mem _
      (pderiv_mem_restrictDegree_local 1 (smoothSurrogatePoly_mem_restrictDegree ξ))
      (Submodule.smul_mem _ v
        (pderiv_mem_restrictDegree_local 0 (smoothSurrogatePoly_mem_restrictDegree ξ)))
  have hprod_mem : Dpoly * spaceTimeLagrangePoly n 1 T α ∈
      MvPolynomial.restrictDegree (Fin 2) ℝ (2 * n + 1) := by
    have h2n := mul_mem_restrictDegree_add hD_mem (spaceTimeLagrangePoly_mem_restrictDegree hT α)
    rw [MvPolynomial.mem_restrictDegree] at h2n ⊢
    exact fun s hs j ↦ (h2n s hs j).trans (by omega)
  have hexact := spaceTimeQuadrature_exact hT hprod_mem
  have hlhs : (∑ γ : MultiIndex n 2,
        (((coordDiffMatrix n 1 T 1 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ +
          v * ((coordDiffMatrix n 1 T 0 * chebyshevVandermonde n 1 T) *ᵥ ξ) γ) *
          evalPoly (spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) *
          spaceTimeLegendreWeight n 1 T γ) =
      ∑ γ : MultiIndex n 2,
        spaceTimeLegendreWeight n 1 T γ *
          evalPoly (Dpoly * spaceTimeLagrangePoly n 1 T α) (spaceTimeLegendreGrid n 1 T γ) := by
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [spectralSmoothDeriv_apply hT v ξ γ, evalPoly_mul, smoothTransportDeriv_apply]
    ring
  have hrhs : (∫ z in spaceTimeBox 1 T,
        evalPoly (Dpoly * spaceTimeLagrangePoly n 1 T α) z) =
      ∫ z in spaceTimeBox 1 T,
        smoothTransportDeriv v ξ z * evalPoly (spaceTimeLagrangePoly n 1 T α) z := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [evalPoly_mul, smoothTransportDeriv_apply]
  rw [hlhs, hexact, hrhs]

private lemma exists_poly_shock1D_of_le_one {m : ℕ} (hm : m ≤ 1)
    (c : MultiIndex m 1 → ℝ) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 1 ∧
      (∀ x : ℝ, p.eval x = shock1DProfile (polyShock c) x) ∧
      (∀ x : ℝ, p.derivative.eval x = shock1DDeriv (polyShock c) x) := by
  let p : Polynomial ℝ :=
    ∑ β : MultiIndex m 1, Polynomial.C (c β) * Polynomial.X ^ (β 0).val
  have hp_deg : p.natDegree ≤ 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun β _ ↦ ?_
    have hβ : (β 0).val ≤ 1 := (Nat.lt_succ_iff.mp (β 0).isLt).trans hm
    exact (Polynomial.natDegree_C_mul_X_pow_le (c β) (β 0).val).trans hβ
  have hp_eval : ∀ x : ℝ, p.eval x = shock1DProfile (polyShock c) x := by
    intro x
    rw [shock1DProfile_apply, polyShock_apply, Polynomial.eval_eq_sum_range]
    have hmap : p.eval x =
        ∑ β : MultiIndex m 1,
          (Polynomial.evalRingHom x) (Polynomial.C (c β) * Polynomial.X ^ (β 0).val) :=
      map_sum (Polynomial.evalRingHom x) _ _
    rw [← Polynomial.eval_eq_sum_range, hmap]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp [point1D_apply_zero]
  refine ⟨p, hp_deg, hp_eval, fun x ↦ ?_⟩
  rw [shock1DDeriv_apply, ← funext hp_eval, Polynomial.deriv]

/-- For any interior shock of degree $m \le 1$ and any smooth polynomial degree $n$, the
Gauss–Legendre discretized PDE loss `discretizedTransportLoss` equals the exact polynomial-tested
BV transport loss `polyTestedTransportLoss` with zero quadrature error. -/
theorem discretizedTransportLoss_eq_polyTestedTransportLoss {n m : ℕ} (hm : m ≤ 1)
    {T : ℝ} (hT : 0 < T) (v : ℝ) (θ : HSMCoefficients n m 1 1)
    (hS : MapsTo (hsmShocks θ 0) (closedCube 1) (Set.Icc 0 T))
    (hint : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, shock1DProfile (hsmShocks θ 0) x ∈ Set.Ioo 0 T) :
    discretizedTransportLoss T v θ = polyTestedTransportLoss n T v (hsmEval θ) := by
  obtain ⟨ps, hps_deg, hps_eval, hps_deriv⟩ :=
    exists_poly_shock1D_of_le_one hm (θ.shockCoeffs 0)
  rw [discretizedTransportLoss_def, polyTestedTransportLoss_hsmEval_of_interior hT v θ hS hint]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smoothQuadratureSum_eq_integral hT v θ.xi α]
  congr 2
  let Lx : Polynomial ℝ := Lagrange.basis Finset.univ (spatialLegendreNodes n) (α 0)
  let Lt : Polynomial ℝ := Lagrange.basis Finset.univ (temporalLegendreNodes n T) (α 1)
  have hLx_deg : Lx.natDegree ≤ n := by
    have hdeg := Lagrange.degree_basis (injective_spatialLegendreNodes n).injOn
      (Finset.mem_univ (α 0))
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    exact Polynomial.natDegree_le_iff_degree_le.mpr (le_of_eq (by simpa using hdeg))
  have hLt_deg : Lt.natDegree ≤ n := by
    have hdeg := Lagrange.degree_basis (injective_temporalLegendreNodes hT).injOn
      (Finset.mem_univ (α 1))
    rw [Finset.card_univ, Fintype.card_fin] at hdeg
    exact Polynomial.natDegree_le_iff_degree_le.mpr (le_of_eq (by simpa using hdeg))
  let qfac : Polynomial ℝ := 1 - Polynomial.C v * ps.derivative
  have hqfac_deg : qfac.natDegree ≤ 0 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hd : ps.derivative.natDegree = 0 := by
      have h1 := Polynomial.natDegree_derivative_le ps
      omega
    simp [hd]
  let qtot : Polynomial ℝ := qfac * (Lx * Lt.comp ps)
  have hqtot_deg : qtot.natDegree ≤ 2 * n + 1 := by
    have hcomp : (Lt.comp ps).natDegree ≤ n := by
      rw [Polynomial.natDegree_comp]
      exact (Nat.mul_le_mul hLt_deg hps_deg).trans (by omega)
    have hmul1 : (Lx * Lt.comp ps).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    have hmul2 : qtot.natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans (by omega)
    omega
  have hqtot_eval : ∀ x : ℝ, qtot.eval x =
      (1 - v * shock1DDeriv (hsmShocks θ 0) x) *
        evalPoly (spaceTimeLagrangePoly n 1 T α)
          (spaceTime1D x (shock1DProfile (hsmShocks θ 0) x)) := by
    intro x
    have hsh : hsmShocks θ 0 = polyShock (θ.shockCoeffs 0) := by
      rw [hsmShocks_def]
    rw [hsh, ← hps_deriv x, ← hps_eval x, spaceTimeLagrangePoly_def, evalPoly_lagrangeBasisPoly,
      Fin.prod_univ_two]
    have hc0 : spaceTimeLegendreCoordNodes n 1 T 0 = spatialLegendreNodes n :=
      spaceTimeLegendreCoordNodes_castSucc n 1 T 0
    have hc1 : spaceTimeLegendreCoordNodes n 1 T 1 = temporalLegendreNodes n T :=
      spaceTimeLegendreCoordNodes_last n 1 T
    simp only [qtot, qfac, Lx, Lt, hc0, hc1, spaceTime1D_zero, spaceTime1D_one,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C,
      Polynomial.eval_comp]
  have hsum_idx : (∑ γ : MultiIndex n 1,
        (1 - v * shock1DDeriv (hsmShocks θ 0) (spatialLegendreNodes n (γ 0))) *
          evalPoly (spaceTimeLagrangePoly n 1 T α)
            (spaceTime1D (spatialLegendreNodes n (γ 0))
              (shock1DProfile (hsmShocks θ 0) (spatialLegendreNodes n (γ 0)))) *
          spatialLegendreWeights n (γ 0)) =
      ∑ j : Fin (n + 1), spatialLegendreWeights n j * qtot.eval (spatialLegendreNodes n j) := by
    rw [← (Equiv.funUnique (Fin 1) (Fin (n + 1))).sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    change _ = spatialLegendreWeights n (γ 0) * qtot.eval (spatialLegendreNodes n (γ 0))
    rw [hqtot_eval]
    ring
  have hint_eq : (∫ x in Set.Ioo (-1 : ℝ) 1, qtot.eval x) =
      ∫ x in Set.Ioo (-1 : ℝ) 1,
        (1 - v * shock1DDeriv (hsmShocks θ 0) x) *
          evalPoly (spaceTimeLagrangePoly n 1 T α)
            (spaceTime1D x (shock1DProfile (hsmShocks θ 0) x)) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact hqtot_eval x
  rw [hsum_idx, spatialLegendreQuadrature_exact hqtot_deg, hint_eq]

/-! ### 4. Traveling-shock Rankine–Hugoniot solutions and concrete wave profiles -/

private lemma continuous_characteristicShearTo (v : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ spaceTime1D (p.1 + v * p.2) p.2) := by
  have h1 : Continuous point1D := by
    have heq : point1D = fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext r i; fin_cases i; simp [point1D_def]
    rw [heq]
    exact continuous_id.smul continuous_const
  have hp : Continuous (fun p : ℝ × ℝ ↦ (point1D (p.1 + v * p.2), p.2)) :=
    (h1.comp (continuous_fst.add (continuous_const.mul continuous_snd))).prodMk continuous_snd
  have hfn : (fun p : ℝ × ℝ ↦ spaceTime1D (p.1 + v * p.2) p.2) =
      (fun q : EuclideanSpace ℝ (Fin 1) × ℝ ↦ spaceTimePoint q.1 q.2) ∘
        fun p : ℝ × ℝ ↦ (point1D (p.1 + v * p.2), p.2) :=
    funext fun p ↦ spaceTime1D_def _ _
  rw [hfn]
  exact continuous_spaceTimePoint.comp hp

private lemma continuous_characteristicShearInv (v : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - v * z 1, z 1)) := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact (h0.sub (continuous_const.mul h1)).prodMk h1

private noncomputable def characteristicShearEquiv (v : ℝ) :
    (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) where
  toFun p := spaceTime1D (p.1 + v * p.2) p.2
  invFun z := (z 0 - v * z 1, z 1)
  left_inv p := by
    ext <;> simp [spaceTime1D_zero, spaceTime1D_one]
  right_inv z := by
    ext j
    fin_cases j <;> simp [spaceTime1D_zero, spaceTime1D_one]
  measurable_toFun := (continuous_characteristicShearTo v).measurable
  measurable_invFun := (continuous_characteristicShearInv v).measurable

private lemma measurePreserving_characteristicShearEquiv (v : ℝ) :
    MeasurePreserving (characteristicShearEquiv v) volume volume := by
  let t : Matrix.TransvectionStruct (Fin 2) ℝ := ⟨0, 1, by decide, v⟩
  have h1 : MeasurePreserving (@MeasurableEquiv.finTwoArrow ℝ _).symm volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
  have h2 : MeasurePreserving (Matrix.toLin' t.toMatrix) volume volume :=
    Real.volume_preserving_transvectionStruct t
  have h3 : MeasurePreserving (@WithLp.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  convert (h3.comp h2).comp h1 using 1
  ext ⟨y, s⟩ j
  fin_cases j <;>
    simp [characteristicShearEquiv, t, Matrix.TransvectionStruct.toMatrix, Matrix.transvection,
      Matrix.single_mulVec, Matrix.vecHead, Matrix.vecTail, spaceTime1D_zero, spaceTime1D_one]

private lemma locallyIntegrable_travelingWave {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    (v : ℝ) :
    LocallyIntegrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ u₀ (z 0 - v * z 1)) volume := by
  have hmp := (measurePreserving_characteristicShearEquiv v).symm
  have hloc_prod : LocallyIntegrable (fun p : ℝ × ℝ ↦ u₀ p.1) volume := by
    rw [MeasureTheory.Measure.volume_eq_prod]
    refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
    have hsub : K ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
      intro p hp
      have hdist : ‖p‖ ≤ R := by simpa using hR hp
      rw [Prod.norm_def] at hdist
      have h1 : |p.1| ≤ R := (le_max_left |p.1| |p.2|).trans hdist
      have h2 : |p.2| ≤ R := (le_max_right |p.1| |p.2|).trans hdist
      exact ⟨abs_le.mp h1, abs_le.mp h2⟩
    have hi_box : IntegrableOn (fun p : ℝ × ℝ ↦ u₀ p.1) (Set.Icc (-R) R ×ˢ Set.Icc (-R) R)
        (volume.prod volume) := by
      have hi1 : IntegrableOn u₀ (Set.Icc (-R) R) volume :=
        hu₀.integrableOn_isCompact isCompact_Icc
      have hi2 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-R) R) volume :=
        integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      rw [IntegrableOn, ← Measure.prod_restrict]
      simpa using hi1.mul_prod hi2
    exact hi_box.mono_set hsub
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hK' : IsCompact ((characteristicShearEquiv v).symm '' K) :=
    hK.image (continuous_characteristicShearInv v)
  have hi' : IntegrableOn (fun p : ℝ × ℝ ↦ u₀ p.1)
      ((characteristicShearEquiv v).symm '' K) volume := hloc_prod.integrableOn_isCompact hK'
  have hpre :
      (characteristicShearEquiv v).symm ⁻¹' ((characteristicShearEquiv v).symm '' K) = K :=
    (characteristicShearEquiv v).symm.injective.preimage_image K
  rw [← hpre]
  exact (hmp.integrableOn_comp_preimage (characteristicShearEquiv v).symm.measurableEmbedding).mpr
    hi'

/-- For every locally integrable profile $u_0 \in L^1_{\mathrm{loc}}(\mathbb{R})$, time horizon
$T \in \mathbb{R}$, and velocity $v \in \mathbb{R}$, the traveling wave $u(x, t) = u_0(x - vt)$
solves $\partial_t u + v\,\partial_x u = 0$ in $\mathcal{D}'(\mathcal{B})$. -/
theorem transportResidualDist_travelingWave {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    (T v : ℝ) :
    transportResidualDist T v (fun z ↦ u₀ (z 0 - v * z 1)) = 0 := by
  rw [transportResidualDist_eq_lineDeriv]
  ext φ
  have hloc : LocallyIntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ u₀ (z 0 - v * z 1))
      (spaceTimeBox 1 T) volume :=
    (locallyIntegrable_travelingWave hu₀ v).locallyIntegrableOn _
  rw [zero_apply, Distribution.lineDerivCLM_apply, Distribution.ofFun_apply hloc]
  let ψ : 𝓓(spaceTimeBox 1 T, ℝ) := TestFunction.lineDerivCLM ℝ (spaceTime1D v 1) φ
  change -(∫ z : EuclideanSpace ℝ (Fin 2), (ψ : _ → ℝ) z • u₀ (z 0 - v * z 1)) = 0
  rw [neg_eq_zero]
  have hmp := measurePreserving_characteristicShearEquiv v
  have hpull : (∫ z : EuclideanSpace ℝ (Fin 2), (ψ : _ → ℝ) z • u₀ (z 0 - v * z 1)) =
      ∫ p : ℝ × ℝ, (ψ : _ → ℝ) (spaceTime1D (p.1 + v * p.2) p.2) * u₀ p.1 := by
    rw [← hmp.integral_comp (characteristicShearEquiv v).measurableEmbedding]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [characteristicShearEquiv, Equiv.coe_fn_mk, MeasurableEquiv.coe_mk]
    simp [spaceTime1D_zero, spaceTime1D_one]
  rw [hpull]
  have hcont_sh : Continuous (characteristicShearEquiv v) := continuous_characteristicShearTo v
  have hcont_inv : Continuous (characteristicShearEquiv v).symm :=
    continuous_characteristicShearInv v
  let K : Set (ℝ × ℝ) :=
    (characteristicShearEquiv v).symm '' (tsupport (φ : _ → ℝ) ∪ tsupport (ψ : _ → ℝ))
  have hK : IsCompact K := (φ.hasCompactSupport.union ψ.hasCompactSupport).image hcont_inv
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let M_rad : ℝ := max R 0 + 1
  have hM_nonneg : 0 ≤ M_rad := by positivity
  have hvanish : ∀ y s : ℝ, ¬ (y ∈ Set.Icc (-M_rad) M_rad ∧ s ∈ Set.Icc (-M_rad) M_rad) →
      (φ : _ → ℝ) (spaceTime1D (y + v * s) s) = 0 ∧
        (ψ : _ → ℝ) (spaceTime1D (y + v * s) s) = 0 := by
    intro y s hnot
    have hnotK : (y, s) ∉ K := by
      intro hm
      have hdist : ‖(y, s)‖ ≤ R := by simpa using hR hm
      rw [Prod.norm_def] at hdist
      have hy : |y| ≤ M_rad := ((le_max_left |y| |s|).trans hdist).trans
        ((le_max_left R 0).trans (by linarith))
      have hs : |s| ≤ M_rad := ((le_max_right |y| |s|).trans hdist).trans
        ((le_max_left R 0).trans (by linarith))
      exact hnot ⟨abs_le.mp hy, abs_le.mp hs⟩
    have hz_not : spaceTime1D (y + v * s) s ∉ tsupport (φ : _ → ℝ) ∪ tsupport (ψ : _ → ℝ) := by
      intro hmem
      apply hnotK
      refine ⟨spaceTime1D (y + v * s) s, hmem, ?_⟩
      change (characteristicShearEquiv v).symm (characteristicShearEquiv v (y, s)) = (y, s)
      exact (characteristicShearEquiv v).symm_apply_apply (y, s)
    exact ⟨image_eq_zero_of_notMem_tsupport fun h ↦ hz_not (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hz_not (Or.inr h)⟩
  obtain ⟨B, hB⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hint_prod : Integrable
      (fun p : ℝ × ℝ ↦ (ψ : _ → ℝ) (spaceTime1D (p.1 + v * p.2) p.2) * u₀ p.1)
      (volume.prod volume) := by
    have hdom : Integrable
        (fun p : ℝ × ℝ ↦
          ((Set.Icc (-M_rad) M_rad).indicator (fun y ↦ max B 0 * ‖u₀ y‖) p.1) *
            (Set.Icc (-M_rad) M_rad).indicator (fun _ ↦ (1 : ℝ)) p.2)
        (volume.prod volume) := by
      have hi1 : Integrable ((Set.Icc (-M_rad) M_rad).indicator (fun y ↦ max B 0 * ‖u₀ y‖))
          volume := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact (hu₀.integrableOn_isCompact isCompact_Icc).norm.const_mul (max B 0)
      have hi2 : Integrable
          ((Set.Icc (-M_rad) M_rad).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume := by
        rw [integrable_indicator_iff measurableSet_Icc]
        exact integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
      exact hi1.mul_prod hi2
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ (ψ : _ → ℝ) (spaceTime1D (p.1 + v * p.2) p.2) * u₀ p.1)
        (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (ψ : _ → ℝ) (spaceTime1D (p.1 + v * p.2) p.2))
          (volume.prod volume) := (ψ.continuous.comp hcont_sh).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ u₀ p.1) (volume.prod volume) :=
        hu₀.aestronglyMeasurable.comp_fst
      exact hm1.mul hm2
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ Set.Icc (-M_rad) M_rad ∧ p.2 ∈ Set.Icc (-M_rad) M_rad
    · simp only [Set.indicator_of_mem hp.1, Set.indicator_of_mem hp.2, mul_one, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hB _).trans (le_max_left B 0)) (norm_nonneg _)
    · rw [(hvanish p.1 p.2 hp).2, zero_mul, norm_zero]
      exact mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) _)
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_prod]
  have hinner_zero : ∀ y : ℝ,
      (∫ s : ℝ, (ψ : _ → ℝ) (spaceTime1D (y + v * s) s) * u₀ y) = 0 := by
    intro y
    rw [MeasureTheory.integral_mul_const]
    suffices hs0 : (∫ s : ℝ, (ψ : _ → ℝ) (spaceTime1D (y + v * s) s)) = 0 by
      rw [hs0, zero_mul]
    let curve : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ spaceTime1D (y + v * r) r
    let g : ℝ → ℝ := (φ : _ → ℝ) ∘ curve
    let g' : ℝ → ℝ := fun s ↦ (ψ : _ → ℝ) (curve s)
    have hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
      intro s
      have hcurve : HasDerivAt curve (spaceTime1D v 1) s := by
        have hlin : curve = fun r : ℝ ↦ spaceTime1D y 0 + r • spaceTime1D v 1 := by
          ext r j
          fin_cases j <;> simp [curve, spaceTime1D_zero, spaceTime1D_one, mul_comm]
        rw [hlin]
        simpa using (hasDerivAt_id s).smul_const (spaceTime1D v 1) |>.const_add (spaceTime1D y 0)
      have hφ_fd : HasFDerivAt (φ : _ → ℝ) (fderiv ℝ (φ : _ → ℝ) (curve s)) (curve s) :=
        (φ.contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      have hcomp := HasFDerivAt.comp_hasDerivAt s hφ_fd hcurve
      have hg' : g' s = fderiv ℝ (φ : _ → ℝ) (curve s) (spaceTime1D v 1) := by
        change (TestFunction.lineDerivCLM ℝ (spaceTime1D v 1) φ : 𝓓(spaceTimeBox 1 T, ℝ))
          (curve s) = _
        rw [TestFunction.lineDerivCLM_apply_of_le le_top,
          (φ.contDiff.contDiffAt.differentiableAt (by simp)).lineDeriv_eq_fderiv]
      rw [← hg'] at hcomp
      exact hcomp
    have hsupp_g' : Function.support g' ⊆ Set.Ioc (-(M_rad + 1)) (M_rad + 1) := by
      intro s hs
      rw [Function.mem_support] at hs
      have hmem : y ∈ Set.Icc (-M_rad) M_rad ∧ s ∈ Set.Icc (-M_rad) M_rad := by
        by_contra hnot
        exact hs (hvanish y s hnot).2
      exact ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩
    have hind : g' = (Set.Ioc (-(M_rad + 1)) (M_rad + 1)).indicator g' :=
      (Set.indicator_eq_self.mpr hsupp_g').symm
    have hcont_g' : Continuous g' :=
      ψ.continuous.comp (hcont_sh.comp (continuous_const.prodMk continuous_id))
    change ∫ s : ℝ, g' s = 0
    have hwhole : (∫ s : ℝ, g' s) = ∫ s in (-(M_rad + 1))..(M_rad + 1), g' s := by
      conv_lhs => rw [hind]
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        intervalIntegral.integral_of_le (by linarith)]
    rw [hwhole,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont_g'.intervalIntegrable _ _)]
    have hg_top : g (M_rad + 1) = 0 :=
      (hvanish y (M_rad + 1) fun h ↦ by linarith [h.2.2]).1
    have hg_bot : g (-(M_rad + 1)) = 0 :=
      (hvanish y (-(M_rad + 1)) fun h ↦ by linarith [h.2.1]).1
    rw [hg_top, hg_bot, sub_zero]
  simp [hinner_zero]

/-- Any locally integrable 1D traveling wave $u(x, t) = u_0(x - vt)$ achieves zero distributional
transport loss $\mathcal{L}_{\mathrm{PDE}}[u] = 0$. -/
theorem distTransportLoss_travelingWave {u₀ : ℝ → ℝ} (hu₀ : LocallyIntegrable u₀ volume)
    (T v : ℝ) :
    distTransportLoss T v (fun z ↦ u₀ (z 0 - v * z 1)) = 0 :=
  distTransportLoss_eq_zero_iff.mpr (transportResidualDist_travelingWave hu₀ T v)

/-- Explicit non-degenerate HSM parameter witness (`n = 2, m = 1, d = 1, l = 1`) on $T = 3$,
$v = 1$ with smooth quadratic surrogate $Q_\xi(x, t) = (x - t)^2$, nonzero jump height $h^* = 5$,
and linear interior shock $s^*(x) = x + 3/2$. -/
noncomputable def travelingShockHSMWitness : HSMCoefficients 2 1 1 1 where
  xi α :=
    if (α 0).val = 0 ∧ (α 1).val = 0 then 1
    else if (α 0).val = 2 ∧ (α 1).val = 0 then 1 / 2
    else if (α 0).val = 0 ∧ (α 1).val = 2 then 1 / 2
    else if (α 0).val = 1 ∧ (α 1).val = 1 then -2
    else 0
  heights _ := 5
  shockCoeffs _ β := if (β 0).val = 0 then 3 / 2 else 1

/-- Smooth Chebyshev component $Q_\xi(x, t) = (x - t)^2$ of `travelingShockHSMWitness`. -/
theorem smoothSurrogate_travelingShockHSMWitness (z : EuclideanSpace ℝ (Fin 2)) :
    smoothSurrogate travelingShockHSMWitness.xi z = (z 0 - z 1) ^ 2 := by
  rw [smoothSurrogate_apply, ← (finTwoArrowEquiv (Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, finTwoArrowEquiv_symm_apply, travelingShockHSMWitness,
    evalPoly_chebyshevBasisPoly, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one, Fin.val_two]
  simp only [and_self, ↓reduceIte, Nat.reduceAdd, Fin.isValue, Fin.prod_univ_succ,
    Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
    Polynomial.Chebyshev.T_zero, Polynomial.eval_one, Finset.univ_unique, Fin.default_eq_zero,
    Matrix.cons_val_succ, Matrix.cons_val_fin_one, Finset.prod_const_one, mul_one, one_ne_zero,
    and_false, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, zero_ne_one, and_true, Nat.one_mod,
    Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X, Finset.prod_singleton,
    Fin.succ_zero_eq_one, one_mul, zero_mul, add_zero, OfNat.ofNat_ne_zero, one_div,
    Nat.mod_succ, Nat.cast_ofNat, Polynomial.Chebyshev.T_two, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, neg_mul, zero_add,
    OfNat.ofNat_ne_one]
  ring

/-- 1D shock profile $s^*(x) = x + 3/2$ of `travelingShockHSMWitness`. -/
theorem shock1DProfile_travelingShockHSMWitness (x : ℝ) :
    shock1DProfile (hsmShocks travelingShockHSMWitness 0) x = x + 3 / 2 := by
  rw [shock1DProfile_apply, hsmShocks_apply, polyShock_apply,
    ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp only [Fin.sum_univ_two, Equiv.funUnique_symm_apply, travelingShockHSMWitness,
    Fin.prod_univ_one, point1D_apply_zero]
  norm_num
  ring

/-- Constant nonzero derivative $\partial_x s^*(x) = 1$ of `travelingShockHSMWitness`. -/
theorem shock1DDeriv_travelingShockHSMWitness (x : ℝ) :
    shock1DDeriv (hsmShocks travelingShockHSMWitness 0) x = 1 := by
  rw [shock1DDeriv_apply, show shock1DProfile (hsmShocks travelingShockHSMWitness 0) =
    fun y : ℝ ↦ y + 3 / 2 from funext shock1DProfile_travelingShockHSMWitness]
  simp

/-- Joint non-vacuity theorem verifying that `travelingShockHSMWitness` simultaneously defines a
non-constant interior $C^1$ shock with nonzero jump height and achieves zero continuous
distributional, polynomial-tested, and Gauss–Legendre discretized PDE losses. -/
theorem travelingShockHSMWitness_joint_spec :
    IsShockSurface 1 3 (hsmShocks travelingShockHSMWitness 0) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        shock1DProfile (hsmShocks travelingShockHSMWitness 0) x ∈ Set.Ioo 0 3) ∧
      shock1DDeriv (hsmShocks travelingShockHSMWitness 0) 0 = 1 ∧
      travelingShockHSMWitness.heights 0 = 5 ∧
      distTransportLoss 3 1 (hsmEval travelingShockHSMWitness) = 0 ∧
      polyTestedTransportLoss 2 3 1 (hsmEval travelingShockHSMWitness) = 0 ∧
      discretizedTransportLoss 3 1 travelingShockHSMWitness = 0 := by
  let s0 := hsmShocks travelingShockHSMWitness 0
  have hsh0 : s0 = polyShock (travelingShockHSMWitness.shockCoeffs 0) :=
    funext (hsmShocks_apply travelingShockHSMWitness 0)
  have hmaps : MapsTo s0 (closedCube 1) (Set.Icc 0 3) := by
    intro x hx
    have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := mem_closedCube_iff.mp hx 0
    have hpx : point1D (x 0) = x := by
      ext i; fin_cases i; simp [point1D_apply_zero]
    have hval : s0 x = x 0 + 3 / 2 := by
      calc
        s0 x = s0 (point1D (x 0)) := by rw [hpx]
        _ = shock1DProfile s0 (x 0) := (shock1DProfile_apply s0 (x 0)).symm
        _ = x 0 + 3 / 2 := shock1DProfile_travelingShockHSMWitness (x 0)
    rw [hval]
    exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  have hs : IsShockSurface 1 3 s0 := by
    rw [isShockSurface_iff]
    exact ⟨hsh0 ▸ (contDiff_polyShock (travelingShockHSMWitness.shockCoeffs 0)
      (k := 1)).contDiffOn, hmaps⟩
  have hint : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, shock1DProfile s0 x ∈ Set.Ioo 0 3 := by
    intro x hx
    rw [shock1DProfile_travelingShockHSMWitness]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let uProf : ℝ → ℝ := fun y ↦ y ^ 2 + (if -3 / 2 ≤ y then 5 else 0)
  have hwave : hsmEval travelingShockHSMWitness =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ uProf (z 0 - 1 * z 1) := by
    ext z
    rw [hsmEval_apply, smoothSurrogate_travelingShockHSMWitness, heavisideSum_apply,
      Fin.sum_univ_one, heavisideShock_apply, timeProj_apply, Fin.last]
    have hsz : s0 (spaceProj 1 z) = z 0 + 3 / 2 := by
      have hp : spaceProj 1 z = point1D (z 0) := by
        ext i; fin_cases i; simp [spaceProj_apply, point1D_apply_zero]
      rw [hp, ← shock1DProfile_apply s0, shock1DProfile_travelingShockHSMWitness]
    change (z 0 - z 1) ^ 2 + 5 * (if z 1 ≤ s0 (spaceProj 1 z) then 1 else 0) =
      (z 0 - 1 * z 1) ^ 2 + (if -3 / 2 ≤ z 0 - 1 * z 1 then 5 else 0)
    rw [hsz]
    by_cases hle : z 1 ≤ z 0 + 3 / 2
    · have hle' : -3 / 2 ≤ z 0 - z 1 := by linarith
      simp [hle, hle']
    · have hle' : ¬ (-3 / 2 ≤ z 0 - z 1) := by linarith
      simp [hle, hle']
  have hdist : distTransportLoss 3 1 (hsmEval travelingShockHSMWitness) = 0 := by
    rw [hwave]
    refine distTransportLoss_travelingWave ?_ 3 1
    have h1 : LocallyIntegrable (fun y : ℝ ↦ y ^ 2) volume :=
      (continuous_pow 2).locallyIntegrable
    have h2 : LocallyIntegrable (fun y : ℝ ↦ if -3 / 2 ≤ y then (5 : ℝ) else 0) volume := by
      have heq : (fun y : ℝ ↦ if -3 / 2 ≤ y then (5 : ℝ) else 0) =
          (Set.Ici (-3 / 2 : ℝ)).indicator (fun _ ↦ (5 : ℝ)) := by
        ext y
        by_cases hy : -3 / 2 ≤ y <;> simp [Set.mem_Ici, hy]
      rw [heq]
      refine MemLp.locallyIntegrable (p := ⊤) ?_ le_top
      refine memLp_top_of_bound
        ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable) 5
        (Filter.Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Set.Ici (-3 / 2 : ℝ) <;> simp [hy]
    exact h1.add h2
  have hpoly : polyTestedTransportLoss 2 3 1 (hsmEval travelingShockHSMWitness) = 0 := by
    rw [polyTestedTransportLoss_hsmEval_of_interior (by norm_num) 1 travelingShockHSMWitness
      hmaps hint]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hsm0 : ∀ z : EuclideanSpace ℝ (Fin 2),
        smoothTransportDeriv 1 travelingShockHSMWitness.xi z = 0 := by
      intro z
      rw [smoothTransportDeriv_eq_lineDeriv,
        funext smoothSurrogate_travelingShockHSMWitness]
      have hconst : (fun r : ℝ ↦
            ((z + r • spaceTime1D 1 1) 0 - (z + r • spaceTime1D 1 1) 1) ^ 2) =
          fun _ : ℝ ↦ (z 0 - z 1) ^ 2 := by
        ext r
        simp [spaceTime1D_zero, spaceTime1D_one]
      rw [lineDeriv, hconst, deriv_const]
    simp_rw [hsm0, shock1DDeriv_travelingShockHSMWitness]
    simp
  have hdisc : discretizedTransportLoss 3 1 travelingShockHSMWitness = 0 := by
    rw [discretizedTransportLoss_eq_polyTestedTransportLoss le_rfl (by norm_num) 1
      travelingShockHSMWitness hmaps hint, hpoly]
  exact ⟨hs, hint, shock1DDeriv_travelingShockHSMWitness 0, rfl, hdist, hpoly, hdisc⟩

/-- Discontinuous initial profile $u_0(x) = \sin(5x) + 5\,\mathbf{1}_{[-3/10, \infty)}(x)$ with
smooth sinusoidal wave and jump height $5$ at $x_0 = -3/10$. -/
noncomputable def exp2Initial (x : ℝ) : ℝ :=
  Real.sin (5 * x) + if -3 / 10 ≤ x then 5 else 0

theorem exp2Initial_def :
    exp2Initial = fun x : ℝ ↦ Real.sin (5 * x) + if -3 / 10 ≤ x then 5 else 0 := by
  rfl

@[simp]
theorem exp2Initial_apply (x : ℝ) :
    exp2Initial x = Real.sin (5 * x) + if -3 / 10 ≤ x then 5 else 0 := by
  rfl

/-- Linear characteristic shock parametrization $s^*(x) = x + 3/10$ for velocity $v = 1$ starting
at $x_0 = -3/10$. -/
noncomputable def exp2Shock (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 + 3 / 10

theorem exp2Shock_def : exp2Shock = fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 + 3 / 10 := by
  rfl

@[simp]
theorem exp2Shock_apply (x : EuclideanSpace ℝ (Fin 1)) : exp2Shock x = x 0 + 3 / 10 := by
  rfl

/-- Exact analytical traveling-shock solution $u(x, t) = u_0(x - t)$ with velocity $v = 1$ and
initial profile `exp2Initial`. -/
noncomputable def exp2Solution (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  exp2Initial (z 0 - z 1)

theorem exp2Solution_def :
    exp2Solution = fun z : EuclideanSpace ℝ (Fin 2) ↦ exp2Initial (z 0 - z 1) := by
  rfl

@[simp]
theorem exp2Solution_apply (z : EuclideanSpace ℝ (Fin 2)) :
    exp2Solution z = exp2Initial (z 0 - z 1) := by
  rfl

/-- Decomposition of `exp2Solution` into its smooth wave $\sin(5(x - t))$ and Heaviside jump
$5\,H_{s^*}(x, t)$. -/
theorem exp2Solution_eq_heavisideShock (z : EuclideanSpace ℝ (Fin 2)) :
    exp2Solution z = Real.sin (5 * (z 0 - z 1)) + 5 * heavisideShock exp2Shock z := by
  rw [exp2Solution_apply, exp2Initial_apply, heavisideShock_apply, timeProj_apply,
    exp2Shock_apply, spaceProj_apply]
  change Real.sin (5 * (z 0 - z 1)) + (if -3 / 10 ≤ z 0 - z 1 then 5 else 0) =
    Real.sin (5 * (z 0 - z 1)) + 5 * (if z 1 ≤ z 0 + 3 / 10 then 1 else 0)
  by_cases h : -3 / 10 ≤ z 0 - z 1
  · have h' : z 1 ≤ z 0 + 3 / 10 := by linarith
    simp [h, h']
  · have h' : ¬ (z 1 ≤ z 0 + 3 / 10) := by linarith
    simp [h, h']

/-- Applying the stitching operator $\Phi$ with shock `exp2Shock` and jump height $5$ recovers the
smooth wave $\Phi(u)(x, t) = \sin(5(x - t))$. -/
theorem stitchMap_exp2Solution :
    stitchMap (fun _ : Fin 1 ↦ exp2Shock) (fun _ : Fin 1 ↦ (5 : ℝ)) exp2Solution =
      fun z ↦ Real.sin (5 * (z 0 - z 1)) := by
  ext z
  rw [stitchMap_apply, heavisideSum_single, exp2Solution_eq_heavisideShock]
  ring

/-- `exp2Solution` satisfies the initial condition $u(x, 0) = u_0(x)$ across $\mathbb{R}$. -/
theorem exp2Solution_initial (x : ℝ) :
    exp2Solution (spaceTime1D x 0) = exp2Initial x := by
  simp [spaceTime1D_zero, spaceTime1D_one]

private lemma locallyIntegrable_exp2Initial : LocallyIntegrable exp2Initial volume := by
  have h1 : LocallyIntegrable (fun x : ℝ ↦ Real.sin (5 * x)) volume :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).locallyIntegrable
  have h2 : LocallyIntegrable (fun x : ℝ ↦ if -3 / 10 ≤ x then (5 : ℝ) else 0) volume := by
    have heq : (fun x : ℝ ↦ if -3 / 10 ≤ x then (5 : ℝ) else 0) =
        (Set.Ici (-3 / 10 : ℝ)).indicator (fun _ ↦ (5 : ℝ)) := by
      ext x
      by_cases hx : -3 / 10 ≤ x <;> simp [Set.mem_Ici, hx]
    rw [heq]
    refine MemLp.locallyIntegrable (p := ⊤) ?_ le_top
    refine memLp_top_of_bound
      ((measurable_const.indicator measurableSet_Ici).aestronglyMeasurable) 5
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ici (-3 / 10 : ℝ) <;> simp [hx]
  exact h1.add h2

/-- `exp2Solution` solves the 1D transport equation $\partial_t u + \partial_x u = 0$ in
$\mathcal{D}'((-1, 1) \times (0, T))$ for every $T \in \mathbb{R}$. -/
theorem transportResidualDist_exp2Solution (T : ℝ) :
    transportResidualDist T 1 exp2Solution = 0 := by
  have heq : exp2Solution = fun z : EuclideanSpace ℝ (Fin 2) ↦ exp2Initial (z 0 - 1 * z 1) := by
    ext z; simp [exp2Solution_apply]
  rw [heq]
  exact transportResidualDist_travelingWave locallyIntegrable_exp2Initial T 1

/-- `exp2Solution` achieves zero distributional transport loss $\mathcal{L}_{\mathrm{PDE}}[u] = 0$
for every $T \in \mathbb{R}$. -/
theorem distTransportLoss_exp2Solution (T : ℝ) :
    distTransportLoss T 1 exp2Solution = 0 :=
  distTransportLoss_eq_zero_iff.mpr (transportResidualDist_exp2Solution T)

end Papers.arxiv_2408_02497

end
