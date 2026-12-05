module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Papers.arxiv_2401_17973.AdaptiveIntervals
public import TauCeti.Analysis.MvPolynomial.Jacobian
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Connected
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Maximal Regular Zero Curve of a Parameterized Polynomial System

Formalizes Section 5.1 (`\label{sec:setting}`, `path-continuation.tex:888-920`) of
*Validated numerics for algebraic path tracking* (`arXiv:2401.17973v1`) for a polynomial system
$p : \mathrm{Fin}\, n \to \mathbb{C}[t, z_1, \dots, z_n]$ evaluated at $(t, z) \in
\mathbb{R} \times \mathbb{C}^n$.

## Main declarations

- `Papers.arxiv_2401_17973.polyMap`, `Papers.arxiv_2401_17973.polyJac`,
  `Papers.arxiv_2401_17973.polyDot`: evaluation map $F_t(z)$, $z$-Jacobian $\mathrm{d}F_t(z)$,
  and $t$-partial derivative $\dot{F}_t(z)$.
- `Papers.arxiv_2401_17973.hasStrictFDerivAt_polyMap`: strict Fréchet differentiability of
  $(t, z) \mapsto F_t(z)$ on $\mathbb{R} \times \mathbb{C}^n$.
- `Papers.arxiv_2401_17973.exists_local_regular_zero_branch`: local implicit-function branch
  satisfying $\frac{\mathrm{d}}{\mathrm{d}t} Z_t = -\mathrm{d}F_t(Z_t)^{-1} \dot{F}_t(Z_t)$.
- `Papers.arxiv_2401_17973.eqOn_of_isPreconnected_regular`: connectedness uniqueness on any
  preconnected subset of $\mathbb{R}$.
- `Papers.arxiv_2401_17973.maximalInterval`, `Papers.arxiv_2401_17973.maximalCurve`:
  unique maximal open interval $I \ni 0$ and regular zero branch $Z : I \to \mathbb{C}^n$.
- `Papers.arxiv_2401_17973.hasDerivAt_maximalCurve`: ODE eq (1) along $I$.
- `Papers.arxiv_2401_17973.maximalCurve_boundary_dichotomy`,
  `Papers.arxiv_2401_17973.maximalCurve_boundary_dichotomy_norm`: boundary blow-up or
  criticality dichotomy at every $b \in \overline{I} \setminus I$, proved via Bolzano--Weierstrass
  and semialgebraic geometry (`TauCeti.IsSemialgebraic`).
- `Papers.arxiv_2401_17973.unique_maximal_curve`,
  `Papers.arxiv_2401_17973.unique_maximal_curve_norm`: uniqueness of $(I, Z)$.

## Source correspondence

- `\label{sec:setting}` (`path-continuation.tex:888-920`): `maximalInterval`, `maximalCurve`,
  `hasDerivAt_maximalCurve`, `maximalCurve_boundary_dichotomy`, `unique_maximal_curve`.

## Formalization Notes

None.
-/

public section

open Filter Metric MvPolynomial Set Topology
open scoped Matrix

namespace Papers.arxiv_2401_17973

noncomputable section

section PolynomialSystem

/-- Evaluation of a polynomial system `p : Fin n → MvPolynomial (Fin (n + 1)) ℂ` at
`(t : ℝ, z : Fin n → ℂ)`, with variable `0` as `t` and `Fin.succ j` as `z j`. -/
@[expose] def polyMap {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ)
    (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ MvPolynomial.eval (Fin.cons (t : ℂ) z) (p i)

/-- Definitional expansion of `polyMap`. -/
theorem polyMap_def {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    polyMap p = fun (t : ℝ) z i ↦ MvPolynomial.eval (Fin.cons (t : ℂ) z) (p i) := rfl

/-- Coordinatewise evaluation of `polyMap`. -/
@[simp]
theorem polyMap_apply {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ)
    (z : Fin n → ℂ) (i : Fin n) :
    polyMap p t z i = MvPolynomial.eval (Fin.cons (t : ℂ) z) (p i) := rfl

/-- Complex Jacobian matrix of `p` with respect to `z`, built from `TauCeti.jacobiMatrixAt`. -/
@[expose] def polyJac {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ)
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (TauCeti.jacobiMatrixAt p (Fin.cons (t : ℂ) z)).submatrix id Fin.succ

/-- Definitional expansion of `polyJac`. -/
theorem polyJac_def {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    polyJac p = fun (t : ℝ) z ↦
      (TauCeti.jacobiMatrixAt p (Fin.cons (t : ℂ) z)).submatrix id Fin.succ := rfl

/-- Entrywise evaluation of `polyJac`. -/
@[simp]
theorem polyJac_apply {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ)
    (z : Fin n → ℂ) (i j : Fin n) :
    polyJac p t z i j =
      MvPolynomial.eval (Fin.cons (t : ℂ) z) (MvPolynomial.pderiv (Fin.succ j) (p i)) := by
  simp [polyJac, TauCeti.jacobiMatrixAt_apply]

/-- Partial derivative of `p` with respect to parameter `0`, from `TauCeti.jacobiMatrixAt`. -/
@[expose] def polyDot {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ)
    (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ TauCeti.jacobiMatrixAt p (Fin.cons (t : ℂ) z) i 0

/-- Definitional expansion of `polyDot`. -/
theorem polyDot_def {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    polyDot p = fun (t : ℝ) z i ↦ TauCeti.jacobiMatrixAt p (Fin.cons (t : ℂ) z) i 0 := rfl

/-- Coordinatewise evaluation of `polyDot`. -/
@[simp]
theorem polyDot_apply {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t : ℝ)
    (z : Fin n → ℂ) (i : Fin n) :
    polyDot p t z i = MvPolynomial.eval (Fin.cons (t : ℂ) z) (MvPolynomial.pderiv 0 (p i)) := by
  simp [polyDot, TauCeti.jacobiMatrixAt_apply]

/-- Real-linear embedding `(t, z) ↦ Fin.cons (t : ℂ) z`. -/
private def realCoordEmb (n : ℕ) : ℝ × (Fin n → ℂ) →L[ℝ] (Fin (n + 1) → ℂ) where
  toFun u := Fin.cons (u.1 : ℂ) u.2
  map_add' u v := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
  map_smul' r u := by ext j; refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [Complex.real_smul]
  cont := by
    rw [continuous_pi_iff]
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · exact Complex.continuous_ofReal.comp continuous_fst
    · exact (continuous_apply i).comp continuous_snd

@[simp]
private theorem realCoordEmb_apply (n : ℕ) (t : ℝ) (z : Fin n → ℂ) :
    realCoordEmb n (t, z) = Fin.cons (t : ℂ) z := rfl

/-- Continuity of `polyMap` on `ℝ × (Fin n → ℂ)`. -/
theorem continuous_polyMap {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun u : ℝ × (Fin n → ℂ) ↦ polyMap p u.1 u.2) :=
  continuous_pi_iff.mpr fun i ↦
    (MvPolynomial.continuous_eval (p i)).comp (realCoordEmb n).continuous

/-- Continuity of `polyJac` on `ℝ × (Fin n → ℂ)`. -/
theorem continuous_polyJac {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun u : ℝ × (Fin n → ℂ) ↦ polyJac p u.1 u.2) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [polyJac_apply]
  exact (MvPolynomial.continuous_eval (MvPolynomial.pderiv (Fin.succ j) (p i))).comp
    (realCoordEmb n).continuous

/-- Continuity of `(polyJac p u.1 u.2).det` on `ℝ × (Fin n → ℂ)`. -/
theorem continuous_det_polyJac {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun u : ℝ × (Fin n → ℂ) ↦ (polyJac p u.1 u.2).det) :=
  (continuous_polyJac p).matrix_det

/-- Continuity of `polyDot` on `ℝ × (Fin n → ℂ)`. -/
theorem continuous_polyDot {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    Continuous (fun u : ℝ × (Fin n → ℂ) ↦ polyDot p u.1 u.2) := by
  refine continuous_pi_iff.mpr fun i ↦ ?_
  simp only [polyDot_apply]
  exact (MvPolynomial.continuous_eval (MvPolynomial.pderiv 0 (p i))).comp
    (realCoordEmb n).continuous

/-- Real Fréchet derivative of `(t, z) ↦ polyMap p t z` at `(t₀, z₀)`. -/
def polyMapDeriv {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t₀ : ℝ)
    (z₀ : Fin n → ℂ) : (ℝ × (Fin n → ℂ)) →L[ℝ] (Fin n → ℂ) :=
  ((ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin (n + 1),
      MvPolynomial.eval (Fin.cons (t₀ : ℂ) z₀) (MvPolynomial.pderiv j (p i)) •
        (ContinuousLinearMap.proj (R := ℂ) j : (Fin (n + 1) → ℂ) →L[ℂ] ℂ)).restrictScalars
    ℝ).comp (realCoordEmb n)

/-- Pointwise evaluation of `polyMapDeriv`. -/
@[simp]
theorem polyMapDeriv_apply {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t₀ : ℝ)
    (z₀ : Fin n → ℂ) (s : ℝ) (w : Fin n → ℂ) :
    polyMapDeriv p t₀ z₀ (s, w) = s • polyDot p t₀ z₀ + polyJac p t₀ z₀ *ᵥ w := by
  ext i
  simp [polyMapDeriv, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, Complex.real_smul, mul_comm]

/-- Strict Fréchet differentiability of `(t, z) ↦ polyMap p t z` at `(t₀, z₀)`. -/
theorem hasStrictFDerivAt_polyMap {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) (t₀ : ℝ)
    (z₀ : Fin n → ℂ) :
    HasStrictFDerivAt (fun u : ℝ × (Fin n → ℂ) ↦ polyMap p u.1 u.2)
      (polyMapDeriv p t₀ z₀) (t₀, z₀) := by
  let evalFam : (Fin (n + 1) → ℂ) → (Fin n → ℂ) := fun y i ↦ MvPolynomial.eval y (p i)
  let x₀ : Fin (n + 1) → ℂ := Fin.cons (t₀ : ℂ) z₀
  have hStrictC : HasStrictFDerivAt evalFam (fderiv ℂ evalFam x₀) x₀ :=
    (TauCeti.analyticOnNhd_eval_family p x₀ (mem_univ x₀)).hasStrictFDerivAt
  rw [(TauCeti.hasFDerivAt_eval_family p x₀).fderiv] at hStrictC
  exact (hStrictC.restrictScalars ℝ).comp (t₀, z₀) (realCoordEmb n).hasStrictFDerivAt

end PolynomialSystem

section ImplicitBranchAndUniqueness

private def matrixMulVecCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
  (Matrix.toLin' A).toContinuousLinearMap.restrictScalars ℝ

@[simp]
private theorem matrixMulVecCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    matrixMulVecCLM A w = A *ᵥ w := by
  simp [matrixMulVecCLM, Matrix.toLin'_apply']

private theorem polyMapDeriv_comp_inr {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (t₀ : ℝ) (z₀ : Fin n → ℂ) :
    polyMapDeriv p t₀ z₀ ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℂ) =
      matrixMulVecCLM (polyJac p t₀ z₀) := by
  ext w i; simp [polyMapDeriv_apply]

private theorem polyMapDeriv_comp_inr_isInvertible {n : ℕ}
    (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) {t₀ : ℝ} {z₀ : Fin n → ℂ}
    (hdet : IsUnit (polyJac p t₀ z₀).det) :
    (polyMapDeriv p t₀ z₀ ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℂ)).IsInvertible := by
  rw [polyMapDeriv_comp_inr]
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := matrixMulVecCLM (polyJac p t₀ z₀)⁻¹)
    (by ext w; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet])
    (by ext w; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet])

private theorem polyMapDeriv_comp_inr_inverse {n : ℕ}
    (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) {t₀ : ℝ} {z₀ : Fin n → ℂ}
    (hdet : IsUnit (polyJac p t₀ z₀).det) :
    (polyMapDeriv p t₀ z₀ ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℂ)).inverse =
      matrixMulVecCLM (polyJac p t₀ z₀)⁻¹ := by
  rw [polyMapDeriv_comp_inr]
  refine ContinuousLinearMap.inverse_eq
    (by ext w; simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet])
    (by ext w; simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet])

/-- Any curve `γ` that is continuous at `t₀`, solves `polyMap p t (γ t) = 0` near `t₀`, and
has nonsingular Jacobian at `(t₀, γ t₀)` satisfies the path-tracking ODE at `t₀`. -/
theorem hasDerivAt_of_continuousAt_polyMap_eq_zero {n : ℕ}
    (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) {γ : ℝ → Fin n → ℂ} {t₀ : ℝ}
    (hcont : ContinuousAt γ t₀) (hzero : ∀ᶠ t in 𝓝 t₀, polyMap p t (γ t) = 0)
    (hdet : IsUnit (polyJac p t₀ (γ t₀)).det) :
    HasDerivAt γ (-(polyJac p t₀ (γ t₀))⁻¹ *ᵥ polyDot p t₀ (γ t₀)) t₀ := by
  have dfu := hasStrictFDerivAt_polyMap p t₀ (γ t₀)
  have if₂u := polyMapDeriv_comp_inr_isInvertible p hdet
  let ψ := dfu.implicitFunctionOfProdDomain if₂u
  have hiff := dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u
  have htend : Tendsto (fun t ↦ (t, γ t)) (𝓝 t₀) (𝓝 (t₀, γ t₀)) :=
    continuousAt_id.prodMk hcont
  have hzero0 : polyMap p t₀ (γ t₀) = 0 := hzero.self_of_nhds
  have heq : γ =ᶠ[𝓝 t₀] ψ := by
    filter_upwards [hzero, htend.eventually hiff] with t ht hiff_t
    exact (hiff_t.mp (ht.trans hzero0.symm)).symm
  have hderiv_ψ : HasStrictDerivAt ψ
      ((-(polyMapDeriv p t₀ (γ t₀) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℂ)).inverse ∘L
        (polyMapDeriv p t₀ (γ t₀) ∘L ContinuousLinearMap.inl ℝ ℝ (Fin n → ℂ))) 1) t₀ :=
    hasStrictFDerivAt_iff_hasStrictDerivAt.mp
      (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u)
  have hderiv_val : (-(polyMapDeriv p t₀ (γ t₀) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℂ)).inverse
      ∘L (polyMapDeriv p t₀ (γ t₀) ∘L ContinuousLinearMap.inl ℝ ℝ (Fin n → ℂ))) (1 : ℝ) =
      -(polyJac p t₀ (γ t₀))⁻¹ *ᵥ polyDot p t₀ (γ t₀) := by
    simp [polyMapDeriv_comp_inr_inverse p hdet, Matrix.neg_mulVec]
  rw [hderiv_val] at hderiv_ψ
  exact hderiv_ψ.hasDerivAt.congr_of_eventuallyEq heq

/-- Implicit function theorem local regular zero branch around `(t₀, z₀)`. -/
theorem exists_local_regular_zero_branch {n : ℕ}
    (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) {t₀ : ℝ} {z₀ : Fin n → ℂ}
    (hzero : polyMap p t₀ z₀ = 0) (hdet : IsUnit (polyJac p t₀ z₀).det) :
    ∃ δ > 0, ∃ ψ : ℝ → Fin n → ℂ,
      ψ t₀ = z₀ ∧
      ContinuousOn ψ (Metric.ball t₀ δ) ∧
      (∀ t ∈ Metric.ball t₀ δ, polyMap p t (ψ t) = 0 ∧ IsUnit (polyJac p t (ψ t)).det) ∧
      (∀ᶠ (u : ℝ × (Fin n → ℂ)) in 𝓝 (t₀, z₀), polyMap p u.1 u.2 = 0 ↔ ψ u.1 = u.2) ∧
      (∀ t ∈ Metric.ball t₀ δ,
        HasDerivAt ψ (-(polyJac p t (ψ t))⁻¹ *ᵥ polyDot p t (ψ t)) t) := by
  have dfu := hasStrictFDerivAt_polyMap p t₀ z₀
  have if₂u := polyMapDeriv_comp_inr_isInvertible p hdet
  let φ := dfu.implicitFunctionDataOfProdDomain if₂u
  let ψ := dfu.implicitFunctionOfProdDomain if₂u
  let e := φ.hasStrictFDerivAt.toOpenPartialHomeomorph _
  have hψ_eq : ∀ t, ψ t = (e.symm ((0 : Fin n → ℂ), t)).2 := by
    intro t
    have h1 := congrFun (dfu.implicitFunctionOfProdDomain_def (if₂u := if₂u)) t
    have h2 : φ.implicitFunction (polyMap p t₀ z₀) t = e.symm (polyMap p t₀ z₀, t) := by
      rw [ImplicitFunctionData.implicitFunction_def]; rfl
    rw [h2, hzero] at h1
    exact h1
  have htarget : ((0 : Fin n → ℂ), t₀) ∈ e.target := by
    have ht := φ.hasStrictFDerivAt.image_mem_toOpenPartialHomeomorph_target
    have hprod : φ.prodFun φ.pt = ((0 : Fin n → ℂ), t₀) := by
      rw [φ.prodFun_apply, dfu.leftFun_implicitFunctionDataOfProdDomain if₂u,
        dfu.rightFun_implicitFunctionDataOfProdDomain if₂u,
        dfu.pt_implicitFunctionDataOfProdDomain if₂u]
      simp [hzero]
    rwa [← hprod]
  have hcont_at_t0 : ContinuousAt ψ t₀ :=
    (dfu.hasStrictFDerivAt_implicitFunctionOfProdDomain if₂u).continuousAt
  have hev_zero : ∀ᶠ t in 𝓝 t₀, polyMap p t (ψ t) = 0 := by
    simpa [hzero] using dfu.eventually_apply_implicitFunctionOfProdDomain if₂u
  have hψ0 : ψ t₀ = z₀ :=
    (dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u).self_of_nhds.mp rfl
  have hcont_det : ContinuousAt (fun t ↦ (polyJac p t (ψ t)).det) t₀ :=
    (continuous_det_polyJac p).continuousAt.comp (continuousAt_id.prodMk hcont_at_t0)
  have hev_det : ∀ᶠ t in 𝓝 t₀, IsUnit (polyJac p t (ψ t)).det :=
    (hcont_det.eventually_ne (by simpa [hψ0] using hdet.ne_zero)).mono
      fun _ ht ↦ isUnit_iff_ne_zero.mpr ht
  have hev_target : ∀ᶠ t in 𝓝 t₀, ((0 : Fin n → ℂ), t) ∈ e.target :=
    (e.open_target.preimage (continuous_const.prodMk continuous_id)).mem_nhds htarget
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hev_target.and (hev_zero.and hev_det))
  have hcont_on : ContinuousOn ψ (Metric.ball t₀ δ) := by
    have hsymm : ContinuousOn (fun t ↦ (e.symm ((0 : Fin n → ℂ), t)).2) (Metric.ball t₀ δ) :=
      continuous_snd.comp_continuousOn
        (e.continuousOn_symm.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ ht ↦ (hball ht).1)
    exact hsymm.congr fun t _ ↦ hψ_eq t
  refine ⟨δ, hδ_pos, ψ, hψ0, hcont_on, fun t ht ↦ (hball ht).2, ?_, fun t ht ↦ ?_⟩
  · simpa [hzero] using dfu.eventually_apply_eq_iff_implicitFunctionOfProdDomain if₂u
  · have hmem : Metric.ball t₀ δ ∈ 𝓝 t := Metric.isOpen_ball.mem_nhds ht
    exact hasDerivAt_of_continuousAt_polyMap_eq_zero p (hcont_on.continuousAt hmem)
      (Filter.eventually_of_mem hmem fun s hs ↦ (hball hs).2.1) (hball ht).2.2

/-- Connectedness uniqueness: on any preconnected subset `S ⊆ ℝ` containing `t₀`, a continuous
regular solution `γ₁` and a continuous solution `γ₂` agreeing at `t₀` coincide on `S`. -/
theorem eqOn_of_isPreconnected_regular {n : ℕ}
    (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) {S : Set ℝ} {t₀ : ℝ}
    {γ₁ γ₂ : ℝ → Fin n → ℂ} (hS : IsPreconnected S) (ht₀ : t₀ ∈ S)
    (hcont₁ : ContinuousOn γ₁ S) (hcont₂ : ContinuousOn γ₂ S) (heq₀ : γ₁ t₀ = γ₂ t₀)
    (hreg₁ : ∀ t ∈ S, polyMap p t (γ₁ t) = 0 ∧ IsUnit (polyJac p t (γ₁ t)).det)
    (hzero₂ : ∀ t ∈ S, polyMap p t (γ₂ t) = 0) :
    Set.EqOn γ₁ γ₂ S := by
  have hps : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let B : Set S := {t : S | γ₁ t.1 = γ₂ t.1}
  have hB_closed : IsClosed B := isClosed_eq hcont₁.domRestrict hcont₂.domRestrict
  have hB_open : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hregt := hreg₁ t.1 t.2
    obtain ⟨δ, -, ψ, -, -, -, hiff, -⟩ := exists_local_regular_zero_branch p hregt.1 hregt.2
    have h1 : Tendsto (fun s : S ↦ (s.1, γ₁ s.1)) (𝓝 t) (𝓝 (t.1, γ₁ t.1)) :=
      (continuousAt_subtype_val.prodMk hcont₁.domRestrict.continuousAt).tendsto
    have h2 : Tendsto (fun s : S ↦ (s.1, γ₂ s.1)) (𝓝 t) (𝓝 (t.1, γ₁ t.1)) := by
      have h2' : Tendsto (fun s : S ↦ (s.1, γ₂ s.1)) (𝓝 t) (𝓝 (t.1, γ₂ t.1)) :=
        (continuousAt_subtype_val.prodMk hcont₂.domRestrict.continuousAt).tendsto
      simpa [show γ₂ t.1 = γ₁ t.1 from ht.symm] using h2'
    filter_upwards [h1.eventually hiff, h2.eventually hiff] with s hs1 hs2
    exact (hs1.mp (hreg₁ s.1 s.2).1).symm.trans (hs2.mp (hzero₂ s.1 s.2))
  have hB_univ : B = Set.univ :=
    IsClopen.eq_univ ⟨hB_closed, hB_open⟩ ⟨⟨t₀, ht₀⟩, heq₀⟩
  intro t ht
  have hm : (⟨t, ht⟩ : S) ∈ B := hB_univ ▸ Set.mem_univ _
  exact hm

end ImplicitBranchAndUniqueness

section MaximalBranch

/-- Predicate asserting that `(I, γ)` is an open connected regular zero branch of `p`
passing through `(0, ζ)`. -/
@[expose]
def IsRegularZeroBranch {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) (I : Set ℝ) (γ : ℝ → Fin n → ℂ) : Prop :=
  IsOpen I ∧ IsPreconnected I ∧ (0 : ℝ) ∈ I ∧ ContinuousOn γ I ∧ γ 0 = ζ ∧
    ∀ t ∈ I, polyMap p t (γ t) = 0 ∧ IsUnit (polyJac p t (γ t)).det

/-- Definitional expansion of `IsRegularZeroBranch`. -/
theorem isRegularZeroBranch_iff {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) (I : Set ℝ) (γ : ℝ → Fin n → ℂ) :
    IsRegularZeroBranch p ζ I γ ↔
      IsOpen I ∧ IsPreconnected I ∧ (0 : ℝ) ∈ I ∧ ContinuousOn γ I ∧ γ 0 = ζ ∧
        ∀ t ∈ I, polyMap p t (γ t) = 0 ∧ IsUnit (polyJac p t (γ t)).det :=
  Iff.rfl

/-- Maximal open interval around `0` supporting a continuous regular zero branch of `p`
through `(0, ζ)`. -/
@[expose]
def maximalInterval {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) : Set ℝ :=
  ⋃₀ {I : Set ℝ | ∃ γ : ℝ → Fin n → ℂ, IsRegularZeroBranch p ζ I γ}

/-- Definitional expansion of `maximalInterval`. -/
theorem maximalInterval_def {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) :
    maximalInterval p ζ = ⋃₀ {I : Set ℝ | ∃ γ : ℝ → Fin n → ℂ, IsRegularZeroBranch p ζ I γ} :=
  rfl

/-- Maximal continuous regular zero branch defined on `maximalInterval p ζ`. -/
def maximalCurve {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) (t : ℝ) : Fin n → ℂ := by
  classical
  exact if h : ∃ I γ, IsRegularZeroBranch p ζ I γ ∧ t ∈ I then h.choose_spec.choose t else 0

/-- The maximal interval `maximalInterval p ζ` is open. -/
theorem isOpen_maximalInterval {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) : IsOpen (maximalInterval p ζ) :=
  isOpen_sUnion fun _ ⟨_, h⟩ ↦ h.1

/-- The maximal interval `maximalInterval p ζ` is preconnected (an open interval in `ℝ`). -/
theorem isPreconnected_maximalInterval {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) : IsPreconnected (maximalInterval p ζ) :=
  isPreconnected_sUnion (0 : ℝ) _ (fun _ ⟨_, h⟩ ↦ h.2.2.1) (fun _ ⟨_, h⟩ ↦ h.2.1)

/-- If `(0, ζ)` is a regular zero of `p`, then `0 ∈ maximalInterval p ζ`. -/
theorem zero_mem_maximalInterval {n : ℕ} {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ}
    {ζ : Fin n → ℂ} (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) :
    (0 : ℝ) ∈ maximalInterval p ζ := by
  obtain ⟨δ, hδ_pos, ψ, hψ0, hcont, hreg, -⟩ := exists_local_regular_zero_branch p h0 hdet
  exact ⟨Metric.ball 0 δ, ⟨ψ, Metric.isOpen_ball, (convex_ball (0 : ℝ) δ).isPreconnected,
    Metric.mem_ball_self hδ_pos, hcont, hψ0, hreg⟩, Metric.mem_ball_self hδ_pos⟩

/-- Any regular zero branch `(I, γ)` satisfies `I ⊆ maximalInterval p ζ`. -/
theorem subset_maximalInterval_of_isRegularZeroBranch {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ} {I : Set ℝ}
    {γ : ℝ → Fin n → ℂ} (hbranch : IsRegularZeroBranch p ζ I γ) :
    I ⊆ maximalInterval p ζ :=
  Set.subset_sUnion_of_mem ⟨γ, hbranch⟩

/-- `maximalCurve p ζ` coincides with any regular zero branch `γ` on its interval `I`. -/
theorem maximalCurve_eqOn_of_isRegularZeroBranch {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ} {I : Set ℝ}
    {γ : ℝ → Fin n → ℂ} (hbranch : IsRegularZeroBranch p ζ I γ) :
    Set.EqOn (maximalCurve p ζ) γ I := by
  classical
  intro t ht
  have hex : ∃ I' γ', IsRegularZeroBranch p ζ I' γ' ∧ t ∈ I' := ⟨I, γ, hbranch, ht⟩
  have hval : maximalCurve p ζ t = hex.choose_spec.choose t := by
    change (if h : ∃ I' γ', IsRegularZeroBranch p ζ I' γ' ∧ t ∈ I' then
      h.choose_spec.choose t else 0) = _
    split_ifs; rfl
  rw [hval]
  let I' := hex.choose
  let γ' := hex.choose_spec.choose
  have hbranch' := hex.choose_spec.choose_spec.1
  have hinter : IsPreconnected (I' ∩ I) :=
    isPreconnected_iff_ordConnected.mpr
      ((isPreconnected_iff_ordConnected.mp hbranch'.2.1).inter
        (isPreconnected_iff_ordConnected.mp hbranch.2.1))
  exact eqOn_of_isPreconnected_regular p hinter ⟨hbranch'.2.2.1, hbranch.2.2.1⟩
    (hbranch'.2.2.2.1.mono inter_subset_left) (hbranch.2.2.2.1.mono inter_subset_right)
    (hbranch'.2.2.2.2.1.trans hbranch.2.2.2.2.1.symm)
    (fun s hs ↦ hbranch'.2.2.2.2.2 s hs.1) (fun s hs ↦ (hbranch.2.2.2.2.2 s hs.2).1)
    ⟨hex.choose_spec.choose_spec.2, ht⟩

/-- `maximalCurve p ζ 0 = ζ` whenever `(0, ζ)` is a regular zero of `p`. -/
theorem maximalCurve_zero {n : ℕ} {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ}
    {ζ : Fin n → ℂ} (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) :
    maximalCurve p ζ 0 = ζ := by
  obtain ⟨δ, hδ_pos, ψ, hψ0, hcont, hreg, -⟩ := exists_local_regular_zero_branch p h0 hdet
  have hbranch : IsRegularZeroBranch p ζ (Metric.ball 0 δ) ψ :=
    ⟨Metric.isOpen_ball, (convex_ball (0 : ℝ) δ).isPreconnected,
      Metric.mem_ball_self hδ_pos, hcont, hψ0, hreg⟩
  rw [maximalCurve_eqOn_of_isRegularZeroBranch hbranch (Metric.mem_ball_self hδ_pos), hψ0]

/-- For every `t ∈ maximalInterval p ζ`, `maximalCurve p ζ t` is a regular zero of `polyMap p t`. -/
theorem maximalCurve_regular {n : ℕ} {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ}
    {ζ : Fin n → ℂ} {t : ℝ} (ht : t ∈ maximalInterval p ζ) :
    polyMap p t (maximalCurve p ζ t) = 0 ∧ IsUnit (polyJac p t (maximalCurve p ζ t)).det := by
  obtain ⟨I, ⟨γ, hbranch⟩, htI⟩ := ht
  rw [maximalCurve_eqOn_of_isRegularZeroBranch hbranch htI]
  exact hbranch.2.2.2.2.2 t htI

/-- `maximalCurve p ζ` is continuous on `maximalInterval p ζ`. -/
theorem continuousOn_maximalCurve {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) :
    ContinuousOn (maximalCurve p ζ) (maximalInterval p ζ) := by
  intro t ht
  obtain ⟨I, ⟨γ, hbranch⟩, htI⟩ := ht
  have heq : maximalCurve p ζ =ᶠ[𝓝 t] γ :=
    Filter.eventually_of_mem (hbranch.1.mem_nhds htI) fun _ hs ↦
      maximalCurve_eqOn_of_isRegularZeroBranch hbranch hs
  exact ((hbranch.2.2.2.1.continuousAt (hbranch.1.mem_nhds htI)).congr_of_eventuallyEq
    heq).continuousWithinAt

/-- `(maximalInterval p ζ, maximalCurve p ζ)` is itself a regular zero branch when `(0, ζ)` is a
regular zero. -/
theorem isRegularZeroBranch_maximalCurve {n : ℕ} {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ}
    {ζ : Fin n → ℂ} (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) :
    IsRegularZeroBranch p ζ (maximalInterval p ζ) (maximalCurve p ζ) :=
  ⟨isOpen_maximalInterval p ζ, isPreconnected_maximalInterval p ζ,
    zero_mem_maximalInterval h0 hdet, continuousOn_maximalCurve p ζ,
    maximalCurve_zero h0 hdet, fun _ ht ↦ maximalCurve_regular ht⟩

/-- Along `maximalInterval p ζ`, `maximalCurve p ζ` satisfies the path-tracking ODE
`d/dt (Z t) = -(polyJac p t (Z t))⁻¹ *ᵥ polyDot p t (Z t)`. -/
theorem hasDerivAt_maximalCurve {n : ℕ} {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ}
    {ζ : Fin n → ℂ} {t : ℝ} (ht : t ∈ maximalInterval p ζ) :
    HasDerivAt (maximalCurve p ζ)
      (-(polyJac p t (maximalCurve p ζ t))⁻¹ *ᵥ polyDot p t (maximalCurve p ζ t)) t := by
  have hmem : maximalInterval p ζ ∈ 𝓝 t := (isOpen_maximalInterval p ζ).mem_nhds ht
  exact hasDerivAt_of_continuousAt_polyMap_eq_zero p
    ((continuousOn_maximalCurve p ζ).continuousAt hmem)
    (Filter.eventually_of_mem hmem fun _ hs ↦ (maximalCurve_regular hs).1)
    (maximalCurve_regular ht).2

end MaximalBranch

section NormComparison

/-- The real infinity norm `realInfNorm z` is bounded above by the product norm `‖z‖`. -/
theorem realInfNorm_le_norm {n : ℕ} (z : Fin n → ℂ) : realInfNorm z ≤ ‖z‖ := by
  rw [realInfNorm_le_iff (norm_nonneg z)]
  intro i
  exact ⟨(Complex.abs_re_le_norm (z i)).trans (norm_le_pi_norm z i),
    (Complex.abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)⟩

/-- The product norm `‖z‖` is bounded above by `2 * realInfNorm z`. -/
theorem norm_le_two_mul_realInfNorm {n : ℕ} (z : Fin n → ℂ) : ‖z‖ ≤ 2 * realInfNorm z := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg zero_le_two (realInfNorm_nonneg z))]
  intro i
  calc
    ‖z i‖ ≤ |(z i).re| + |(z i).im| := Complex.norm_le_abs_re_add_abs_im (z i)
    _ ≤ realInfNorm z + realInfNorm z :=
      add_le_add (abs_re_le_realInfNorm z i) (abs_im_le_realInfNorm z i)
    _ = 2 * realInfNorm z := by ring

/-- Blow-up of `realInfNorm (Z t)` along a filter is equivalent to blow-up of `‖Z t‖`. -/
theorem tendsto_realInfNorm_atTop_iff_tendsto_norm_atTop {α : Type*} {l : Filter α} {n : ℕ}
    (Z : α → Fin n → ℂ) :
    Tendsto (fun t ↦ realInfNorm (Z t)) l atTop ↔ Tendsto (fun t ↦ ‖Z t‖) l atTop := by
  constructor
  · exact tendsto_atTop_mono fun t ↦ realInfNorm_le_norm (Z t)
  · intro h
    rw [Filter.tendsto_atTop] at h ⊢
    intro M
    filter_upwards [h (2 * M)] with t ht
    have h2 : 2 * M ≤ 2 * realInfNorm (Z t) := ht.trans (norm_le_two_mul_realInfNorm (Z t))
    linarith

private theorem continuous_realInfNorm (n : ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ realInfNorm z) := by
  have h1 : Continuous (fun z : Fin n → ℂ ↦ ‖TauCeti.complexToRealPi (Fin n) z‖) :=
    continuous_norm.comp (TauCeti.complexToRealPi (Fin n)).continuous
  simpa [realInfNorm_def] using h1

end NormComparison

section BoundaryDichotomy

private theorem not_seq_bounded_nondegenerate_at_boundary {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ} {b : ℝ}
    (hb_not : b ∉ maximalInterval p ζ) {t : ℕ → ℝ}
    (ht_mem : ∀ k, t k ∈ maximalInterval p ζ) (ht_lim : Tendsto t atTop (𝓝 b))
    {M ε : ℝ} (hε : 0 < ε)
    (hM : ∀ k, realInfNorm (maximalCurve p ζ (t k)) ≤ M)
    (hdet_lb : ∀ k, ε ≤ ‖(polyJac p (t k) (maximalCurve p ζ (t k))).det‖) :
    False := by
  classical
  obtain ⟨_, ⟨_, hbranch₀⟩, -⟩ := ht_mem 0
  have hI_open : IsOpen (maximalInterval p ζ) := isOpen_maximalInterval p ζ
  have hI_pre : IsPreconnected (maximalInterval p ζ) := isPreconnected_maximalInterval p ζ
  have h0I : (0 : ℝ) ∈ maximalInterval p ζ :=
    subset_maximalInterval_of_isRegularZeroBranch hbranch₀ hbranch₀.2.2.1
  have hZ0 : maximalCurve p ζ 0 = ζ :=
    (maximalCurve_eqOn_of_isRegularZeroBranch hbranch₀ hbranch₀.2.2.1).trans hbranch₀.2.2.2.2.1
  have hZ_cont : ContinuousOn (maximalCurve p ζ) (maximalInterval p ζ) :=
    continuousOn_maximalCurve p ζ
  have hZ_reg : ∀ s ∈ maximalInterval p ζ,
      polyMap p s (maximalCurve p ζ s) = 0 ∧ IsUnit (polyJac p s (maximalCurve p ζ s)).det :=
    fun _ hs ↦ maximalCurve_regular hs
  have hF_cont : Continuous (fun u : ℝ × (Fin n → ℂ) ↦ polyMap p u.1 u.2) :=
    continuous_polyMap p
  have hJ_cont : Continuous (fun u : ℝ × (Fin n → ℂ) ↦ (polyJac p u.1 u.2).det) :=
    continuous_det_polyJac p
  have h_loc : ∀ {s : ℝ} {w : Fin n → ℂ},
      polyMap p s w = 0 → IsUnit (polyJac p s w).det →
      ∃ δ > 0, ∃ ψ : ℝ → Fin n → ℂ, ContinuousOn ψ (Metric.ball s δ) ∧
        (∀ s' ∈ Metric.ball s δ, polyMap p s' (ψ s') = 0 ∧ IsUnit (polyJac p s' (ψ s')).det) ∧
        ∀ᶠ u : ℝ × (Fin n → ℂ) in 𝓝 (s, w), polyMap p u.1 u.2 = 0 ↔ ψ u.1 = u.2 := by
    intro s w hsw hdet
    obtain ⟨δ, hδ, ψ, -, hψ_cont, hψ_reg, hψ_iff, -⟩ :=
      exists_local_regular_zero_branch p hsw hdet
    exact ⟨δ, hδ, ψ, hψ_cont, hψ_reg, hψ_iff⟩
  have h_uniq : ∀ {K : Set ℝ} {Z₁ Z₂ : ℝ → Fin n → ℂ},
      IsPreconnected K → ∀ {t₀ : ℝ}, t₀ ∈ K → ContinuousOn Z₁ K → ContinuousOn Z₂ K →
      Z₁ t₀ = Z₂ t₀ →
      (∀ s ∈ K, polyMap p s (Z₁ s) = 0 ∧ IsUnit (polyJac p s (Z₁ s)).det) →
      (∀ s ∈ K, polyMap p s (Z₂ s) = 0) → Set.EqOn Z₁ Z₂ K :=
    fun {_ _ _} hK {_} hmem h1 h2 h0 hr1 hr2 ↦
      eqOn_of_isPreconnected_regular p hK hmem h1 h2 h0 hr1 hr2
  have h_ext : ∀ {K : Set ℝ} {Z' : ℝ → Fin n → ℂ},
      IsOpen K → IsPreconnected K → (0 : ℝ) ∈ K → ContinuousOn Z' K → Z' 0 = ζ →
      (∀ s ∈ K, polyMap p s (Z' s) = 0 ∧ IsUnit (polyJac p s (Z' s)).det) →
      K ⊆ maximalInterval p ζ :=
    fun ho hp h0 hc hz hr ↦ subset_maximalInterval_of_isRegularZeroBranch ⟨ho, hp, h0, hc, hz, hr⟩
  generalize maximalInterval p ζ = I at hb_not ht_mem hI_open hI_pre h0I hZ_cont hZ_reg h_ext
  generalize maximalCurve p ζ = Z at hM hdet_lb hZ0 hZ_cont hZ_reg
  set F : ℝ → (Fin n → ℂ) → Fin n → ℂ := polyMap p
  set J : ℝ → (Fin n → ℂ) → ℂ := fun s w ↦ (polyJac p s w).det
  change ∀ s ∈ I, F s (Z s) = 0 ∧ IsUnit (J s (Z s)) at hZ_reg
  change ∀ k, ε ≤ ‖J (t k) (Z (t k))‖ at hdet_lb
  change Continuous (fun u : ℝ × (Fin n → ℂ) ↦ F u.1 u.2) at hF_cont
  change Continuous (fun u : ℝ × (Fin n → ℂ) ↦ J u.1 u.2) at hJ_cont
  change ∀ {s : ℝ} {w : Fin n → ℂ}, F s w = 0 → IsUnit (J s w) →
    ∃ δ > 0, ∃ ψ : ℝ → Fin n → ℂ, ContinuousOn ψ (Metric.ball s δ) ∧
      (∀ s' ∈ Metric.ball s δ, F s' (ψ s') = 0 ∧ IsUnit (J s' (ψ s'))) ∧
      ∀ᶠ u : ℝ × (Fin n → ℂ) in 𝓝 (s, w), F u.1 u.2 = 0 ↔ ψ u.1 = u.2 at h_loc
  change ∀ {K : Set ℝ} {Z₁ Z₂ : ℝ → Fin n → ℂ},
    IsPreconnected K → ∀ {t₀ : ℝ}, t₀ ∈ K → ContinuousOn Z₁ K → ContinuousOn Z₂ K →
    Z₁ t₀ = Z₂ t₀ → (∀ s ∈ K, F s (Z₁ s) = 0 ∧ IsUnit (J s (Z₁ s))) →
    (∀ s ∈ K, F s (Z₂ s) = 0) → Set.EqOn Z₁ Z₂ K at h_uniq
  change ∀ {K : Set ℝ} {Z' : ℝ → Fin n → ℂ},
    IsOpen K → IsPreconnected K → (0 : ℝ) ∈ K → ContinuousOn Z' K → Z' 0 = ζ →
    (∀ s ∈ K, F s (Z' s) = 0 ∧ IsUnit (J s (Z' s))) → K ⊆ I at h_ext
  clear_value F J
  have hnorm_le : ∀ k, Z (t k) ∈ Metric.closedBall (0 : Fin n → ℂ) (2 * M) := by
    intro k
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_two_mul_realInfNorm _).trans (mul_le_mul_of_nonneg_left (hM k) zero_le_two)
  obtain ⟨z_b, -, φ, hφ_mono, hz_lim⟩ :=
    (isCompact_closedBall (0 : Fin n → ℂ) (2 * M)).tendsto_subseq hnorm_le
  have htφ_lim : Tendsto (t ∘ φ) atTop (𝓝 b) := ht_lim.comp hφ_mono.tendsto_atTop
  have hpair_lim : Tendsto (fun k ↦ (t (φ k), Z (t (φ k)))) atTop (𝓝 (b, z_b)) := by
    rw [nhds_prod_eq]
    exact htφ_lim.prodMk hz_lim
  have hpoly_zero : Tendsto (fun k ↦ F (t (φ k)) (Z (t (φ k)))) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : Fin n → ℂ))).congr'
      (Eventually.of_forall fun k ↦ (hZ_reg (t (φ k)) (ht_mem (φ k))).1.symm)
  have hzb_zero : F b z_b = 0 :=
    tendsto_nhds_unique (hF_cont.continuousAt.tendsto.comp hpair_lim) hpoly_zero
  have hdet_lim : Tendsto (fun k ↦ ‖J (t (φ k)) (Z (t (φ k)))‖) atTop (𝓝 ‖J b z_b‖) :=
    continuous_norm.continuousAt.tendsto.comp (hJ_cont.continuousAt.tendsto.comp hpair_lim)
  have hzb_det : IsUnit (J b z_b) :=
    isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (hε.trans_le
      (ge_of_tendsto hdet_lim (Eventually.of_forall fun k ↦ hdet_lb (φ k)))))
  obtain ⟨δ, hδ_pos, ψ, hcont_ψ, hreg_ψ, hiff_ψ⟩ := h_loc hzb_zero hzb_det
  rw [nhds_prod_eq] at hiff_ψ
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp hiff_ψ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU₁
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos)))
  obtain ⟨k₀, hk₀_t, hk₀_z⟩ := ((htφ_lim.eventually (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self hr_pos))).and (hz_lim.eventually hU₂)).exists
  let t₀ := t (φ k₀)
  have ht₀_I : t₀ ∈ I := ht_mem (φ k₀)
  have hψ_t₀ : ψ t₀ = Z t₀ :=
    (hU_sub (Set.mk_mem_prod (hr_sub hk₀_t).1 hk₀_z)).mp (hZ_reg t₀ ht₀_I).1
  have hinter_pre : IsPreconnected (I ∩ Metric.ball b r) :=
    isPreconnected_iff_ordConnected.mpr
      ((isPreconnected_iff_ordConnected.mp hI_pre).inter
        (isPreconnected_iff_ordConnected.mp (convex_ball b r).isPreconnected))
  have hcont_ball : ContinuousOn ψ (Metric.ball b r) := hcont_ψ.mono fun _ hs ↦ (hr_sub hs).2
  have hreg_ball : ∀ s ∈ Metric.ball b r, F s (ψ s) = 0 ∧ IsUnit (J s (ψ s)) :=
    fun s hs ↦ hreg_ψ s (hr_sub hs).2
  have heq_on : Set.EqOn Z ψ (I ∩ Metric.ball b r) :=
    h_uniq hinter_pre ⟨ht₀_I, hk₀_t⟩
      (hZ_cont.mono inter_subset_left) (hcont_ball.mono inter_subset_right) hψ_t₀.symm
      (fun _ hs ↦ hZ_reg _ hs.1) (fun s hs ↦ (hreg_ball s hs.2).1)
  let Z' : ℝ → Fin n → ℂ := fun s ↦ if s ∈ I then Z s else ψ s
  have hZ'_I : Set.EqOn Z' Z I := fun _ hs ↦ by
    dsimp only [Z']; split_ifs; rfl
  have hZ'_B : Set.EqOn Z' ψ (Metric.ball b r) := fun _ hs ↦ by
    dsimp only [Z']; split_ifs with hI
    · exact heq_on ⟨hI, hs⟩
    · rfl
  have hcont_Z' : ContinuousOn Z' (I ∪ Metric.ball b r) := by
    intro s hs
    rcases hs with hsI | hsB
    · have hm := hI_open.mem_nhds hsI
      exact (((hZ_cont.continuousAt hm).congr_of_eventuallyEq
        (Filter.eventually_of_mem hm hZ'_I)).continuousWithinAt)
    · have hm := Metric.isOpen_ball.mem_nhds hsB
      exact ((hcont_ball.continuousAt hm).congr_of_eventuallyEq
        (Filter.eventually_of_mem hm hZ'_B)).continuousWithinAt
  refine hb_not (h_ext (hI_open.union Metric.isOpen_ball)
    (hI_pre.union' ⟨t₀, ht₀_I, hk₀_t⟩ (convex_ball b r).isPreconnected)
    (Or.inl h0I) hcont_Z' ((hZ'_I h0I).trans hZ0) (fun s hs ↦ ?_)
    (Or.inr (Metric.mem_ball_self hr_pos)))
  rcases hs with hsI | hsB
  · rw [hZ'_I hsI]; exact hZ_reg s hsI
  · rw [hZ'_B hsB]; exact hreg_ball s hsB

private theorem eventually_not_bounded_and_det_ge {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ} {b : ℝ}
    (hb_not : b ∉ maximalInterval p ζ) {M ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[maximalInterval p ζ] b,
      ¬ (realInfNorm (maximalCurve p ζ t) ≤ M ∧
          ε ≤ ‖(polyJac p t (maximalCurve p ζ t)).det‖) := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hseq : ∀ k : ℕ, ∃ t ∈ maximalInterval p ζ ∩ Metric.ball b (1 / (k + 1 : ℝ)),
      realInfNorm (maximalCurve p ζ t) ≤ M ∧
        ε ≤ ‖(polyJac p t (maximalCurve p ζ t)).det‖ := by
    intro k
    have hk : (1 : ℝ) / (k + 1 : ℝ) > 0 := by positivity
    have hmem : maximalInterval p ζ ∩ Metric.ball b (1 / (k + 1 : ℝ)) ∈
        𝓝[maximalInterval p ζ] b :=
      Filter.inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hk)))
    obtain ⟨t, ht_cond, ht_mem⟩ := (hnot.and_eventually hmem).exists
    exact ⟨t, ht_mem, by simpa using ht_cond⟩
  let tseq : ℕ → ℝ := fun k ↦ Classical.choose (hseq k)
  have ht_spec : ∀ k : ℕ, tseq k ∈ maximalInterval p ζ ∩ Metric.ball b (1 / (k + 1 : ℝ)) ∧
      realInfNorm (maximalCurve p ζ (tseq k)) ≤ M ∧
        ε ≤ ‖(polyJac p (tseq k) (maximalCurve p ζ (tseq k))).det‖ :=
    fun k ↦ Classical.choose_spec (hseq k)
  have ht_lim : Tendsto tseq atTop (𝓝 b) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ (Metric.mem_ball.mp (ht_spec k).1.2).trans ((one_div_le_one_div_of_le
      (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hN)⟩
  exact not_seq_bounded_nondegenerate_at_boundary hb_not (fun k ↦ (ht_spec k).1.1) ht_lim hε
    (fun k ↦ (ht_spec k).2.1) (fun k ↦ (ht_spec k).2.2)

/-- Real coordinate equivalence `ℝ × (Fin n → ℂ) ≃L[ℝ] (Unit ⊕ (Fin n ⊕ Fin n) → ℝ)`. -/
def realPairEquiv (n : ℕ) :
    (ℝ × (Fin n → ℂ)) ≃L[ℝ] (Unit ⊕ (Fin n ⊕ Fin n) → ℝ) where
  toFun u := Sum.elim (fun _ ↦ u.1) (TauCeti.complexToRealPi (Fin n) u.2)
  invFun x := (x (Sum.inl ()), (TauCeti.complexToRealPi (Fin n)).symm (x ∘ Sum.inr))
  map_add' u v := by
    ext k
    rcases k with ⟨⟩ | k
    · rfl
    · simp [(TauCeti.complexToRealPi (Fin n)).map_add]
  map_smul' r u := by
    ext k
    rcases k with ⟨⟩ | k
    · rfl
    · simp [(TauCeti.complexToRealPi (Fin n)).map_smul]
  left_inv u := by
    ext
    · rfl
    · simp
  right_inv x := by
    ext k
    rcases k with ⟨⟩ | k
    · rfl
    · simp
  continuous_toFun := by
    refine continuous_pi_iff.mpr fun k ↦ ?_
    rcases k with ⟨⟩ | k
    · exact continuous_fst
    · exact (continuous_apply k).comp ((TauCeti.complexToRealPi (Fin n)).continuous.comp
        continuous_snd)
  continuous_invFun :=
    (continuous_apply (Sum.inl ())).prodMk
      ((TauCeti.complexToRealPi (Fin n)).symm.continuous.comp
        (continuous_pi fun k ↦ continuous_apply (Sum.inr k)))

@[simp]
private theorem realPairEquiv_apply_inl (n : ℕ) (u : ℝ × (Fin n → ℂ)) (a : Unit) :
    realPairEquiv n u (Sum.inl a) = u.1 := rfl

@[simp]
private theorem realPairEquiv_apply_inr (n : ℕ) (u : ℝ × (Fin n → ℂ)) (k : Fin n ⊕ Fin n) :
    realPairEquiv n u (Sum.inr k) = TauCeti.complexToRealPi (Fin n) u.2 k := rfl

@[simp]
private theorem realPairEquiv_symm_fst (n : ℕ) (x : Unit ⊕ (Fin n ⊕ Fin n) → ℝ) :
    ((realPairEquiv n).symm x).1 = x (Sum.inl ()) := rfl

@[simp]
private theorem realPairEquiv_symm_snd (n : ℕ) (x : Unit ⊕ (Fin n ⊕ Fin n) → ℝ) (i : Fin n) :
    ((realPairEquiv n).symm x).2 i =
      (x (Sum.inr (Sum.inl i)) : ℂ) + (x (Sum.inr (Sum.inr i)) : ℂ) * Complex.I :=
  TauCeti.complexToRealPi_symm_apply (Fin n) (x ∘ Sum.inr) i

private def realCoordSubst (n : ℕ) :
    Fin (n + 1) → MvPolynomial (Unit ⊕ (Fin n ⊕ Fin n)) ℂ :=
  Fin.cons (MvPolynomial.X (Sum.inl ())) fun j ↦
    MvPolynomial.X (Sum.inr (Sum.inl j)) +
      MvPolynomial.X (Sum.inr (Sum.inr j)) * MvPolynomial.C Complex.I

private theorem eval_bind₁_realCoordSubst {n : ℕ} (q : MvPolynomial (Fin (n + 1)) ℂ)
    (x : Unit ⊕ (Fin n ⊕ Fin n) → ℝ) :
    MvPolynomial.eval (fun s ↦ (x s : ℂ)) (MvPolynomial.bind₁ (realCoordSubst n) q) =
      MvPolynomial.eval
        (Fin.cons (((realPairEquiv n).symm x).1 : ℂ) ((realPairEquiv n).symm x).2) q := by
  have hL : (fun j ↦ MvPolynomial.eval (fun s ↦ (x s : ℂ)) (realCoordSubst n j)) =
      Fin.cons (((realPairEquiv n).symm x).1 : ℂ) ((realPairEquiv n).symm x).2 := by
    funext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [realCoordSubst]
    · simp [realCoordSubst, realPairEquiv_symm_snd]
  rw [← hL]
  simp only [← MvPolynomial.coe_aeval_eq_eval]
  exact MvPolynomial.aeval_bind₁ (fun s ↦ (x s : ℂ)) (realCoordSubst n) q

private def jacPolyMat {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1)) ℂ) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (Fin.succ j) (p i)

private theorem eval_jacPolyMat_det {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (t : ℝ) (z : Fin n → ℂ) :
    MvPolynomial.eval (Fin.cons (t : ℂ) z) (jacPolyMat p).det = (polyJac p t z).det := by
  have hmap : polyJac p t z = (jacPolyMat p).map (MvPolynomial.eval (Fin.cons (t : ℂ) z)) := by
    ext i j; simp [jacPolyMat]
  rw [hmap]
  exact (MvPolynomial.eval (Fin.cons (t : ℂ) z)).map_det (jacPolyMat p)

private def realPartPoly {σ : Type*} (r : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ r.support, MvPolynomial.monomial d (r.coeff d).re

private def imagPartPoly {σ : Type*} (r : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ d ∈ r.support, MvPolynomial.monomial d (r.coeff d).im

private theorem re_im_eval_ofReal {σ : Type*} (r : MvPolynomial σ ℂ) (x : σ → ℝ) :
    (MvPolynomial.eval (fun s ↦ (x s : ℂ)) r).re = MvPolynomial.eval x (realPartPoly r) ∧
    (MvPolynomial.eval (fun s ↦ (x s : ℂ)) r).im = MvPolynomial.eval x (imagPartPoly r) := by
  have hmon (d : σ →₀ ℕ) :
      ∏ s ∈ d.support, (x s : ℂ) ^ d s = ((∏ s ∈ d.support, x s ^ d s : ℝ) : ℂ) := by
    push_cast; rfl
  rw [MvPolynomial.eval_eq]
  constructor <;> simp only [realPartPoly, imagPartPoly, hmon, Complex.re_sum, Complex.im_sum,
    Complex.re_mul_ofReal, Complex.im_mul_ofReal, map_sum, MvPolynomial.eval_monomial,
    Finsupp.prod]

/-- Ambient regular zero locus of `p` in `ℝ × (Fin n → ℂ)`. -/
@[expose]
def regularZeroSet {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ) :
    Set (ℝ × (Fin n → ℂ)) :=
  {u | polyMap p u.1 u.2 = 0 ∧ (polyJac p u.1 u.2).det ≠ 0}

/-- Graph of the maximal curve `maximalCurve p ζ` over `maximalInterval p ζ`. -/
@[expose]
def maximalCurveGraph {n : ℕ} (p : Fin n → MvPolynomial (Fin (n + 1)) ℂ)
    (ζ : Fin n → ℂ) : Set (ℝ × (Fin n → ℂ)) :=
  {u | u.1 ∈ maximalInterval p ζ ∧ u.2 = maximalCurve p ζ u.1}

/-- The graph of `maximalCurve p ζ` equals the connected component of `(0, ζ)` inside
`regularZeroSet p`. -/
theorem maximalCurveGraph_eq_connectedComponentIn {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) :
    maximalCurveGraph p ζ = _root_.connectedComponentIn (regularZeroSet p) (0, ζ) := by
  have h0I : (0 : ℝ) ∈ maximalInterval p ζ := zero_mem_maximalInterval h0 hdet
  have hZ0 : maximalCurve p ζ 0 = ζ := maximalCurve_zero h0 hdet
  have hG_sub : maximalCurveGraph p ζ ⊆ _root_.connectedComponentIn (regularZeroSet p) (0, ζ) := by
    have himg : maximalCurveGraph p ζ =
        (fun t ↦ (t, maximalCurve p ζ t)) '' maximalInterval p ζ := by
      ext ⟨t, z⟩
      simp only [maximalCurveGraph, mem_ofPred_eq, mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨ht, hz⟩ ↦ ⟨t, ht, rfl, hz.symm⟩, fun ⟨s, hs, ht, hz⟩ ↦ ⟨ht ▸ hs, ht ▸ hz.symm⟩⟩
    rw [himg]
    refine ((isPreconnected_maximalInterval p ζ).image (fun t ↦ (t, maximalCurve p ζ t))
      (continuousOn_id.prodMk (continuousOn_maximalCurve p ζ))).subset_connectedComponentIn
      ⟨0, h0I, by simp [hZ0]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(maximalCurve_regular ht).1, (maximalCurve_regular ht).2.ne_zero⟩
  refine Subset.antisymm hG_sub ?_
  let C := _root_.connectedComponentIn (regularZeroSet p) (0, ζ)
  have hC_sub : C ⊆ regularZeroSet p := connectedComponentIn_subset (regularZeroSet p) (0, ζ)
  have hps : PreconnectedSpace C :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponentIn
  let A : Set C := {u : C | u.1 ∈ maximalCurveGraph p ζ}
  have hA_ne : A.Nonempty := ⟨⟨(0, ζ), mem_connectedComponentIn ⟨h0, hdet.ne_zero⟩⟩, h0I, hZ0.symm⟩
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨⟨t₀, z₀⟩, huC⟩ ⟨ht₀_I, hz₀_eq⟩
    have hz₀_eq' : z₀ = maximalCurve p ζ t₀ := hz₀_eq
    subst hz₀_eq'
    have hreg := maximalCurve_regular ht₀_I
    obtain ⟨δ, hδ_pos, ψ, hψt0, hcont_ψ, hreg_ψ, hiff_ψ, -⟩ :=
      exists_local_regular_zero_branch p hreg.1 hreg.2
    rw [nhds_prod_eq] at hiff_ψ
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp hiff_ψ
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem hU₁ (Filter.inter_mem
        ((isOpen_maximalInterval p ζ).mem_nhds ht₀_I)
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_pos))))
    have heq_on : Set.EqOn (maximalCurve p ζ) ψ (Metric.ball t₀ r) :=
      eqOn_of_isPreconnected_regular p (convex_ball t₀ r).isPreconnected
        (Metric.mem_ball_self hr_pos)
        ((continuousOn_maximalCurve p ζ).mono fun _ hs ↦ (hr_sub hs).2.1)
        (hcont_ψ.mono fun _ hs ↦ (hr_sub hs).2.2) hψt0.symm
        (fun _ hs ↦ maximalCurve_regular (hr_sub hs).2.1)
        (fun s hs ↦ (hreg_ψ s (hr_sub hs).2.2).1)
    have hnhds_sub : (Subtype.val ⁻¹' (Metric.ball t₀ r ×ˢ interior U₂) : Set C) ∈
        𝓝 (⟨(t₀, maximalCurve p ζ t₀), huC⟩ : C) :=
      ((Metric.isOpen_ball.prod isOpen_interior).preimage continuous_subtype_val).mem_nhds
        ⟨Metric.mem_ball_self hr_pos, mem_interior_iff_mem_nhds.mpr hU₂⟩
    refine Filter.mem_of_superset hnhds_sub ?_
    rintro ⟨⟨s, z⟩, hvC⟩ ⟨hs_ball, hz_int⟩
    have hψs : ψ s = z :=
      (hU_sub (Set.mk_mem_prod (hr_sub hs_ball).1 (interior_subset hz_int))).mp (hC_sub hvC).1
    exact ⟨(hr_sub hs_ball).2.1, hψs.symm.trans (heq_on hs_ball).symm⟩
  have hA_closed : IsClosed A := by
    rw [← closure_subset_iff_isClosed]
    rintro ⟨⟨b, z_b⟩, huC⟩ hu_cl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hu_cl
    have hlim_pair : Tendsto (fun k ↦ (seq k).1) atTop (𝓝 (b, z_b)) :=
      continuous_subtype_val.continuousAt.tendsto.comp hseq_lim
    have hlim_t : Tendsto (fun k ↦ (seq k).1.1) atTop (𝓝 b) :=
      continuous_fst.continuousAt.tendsto.comp hlim_pair
    have hlim_Z : Tendsto (fun k ↦ maximalCurve p ζ (seq k).1.1) atTop (𝓝 z_b) := by
      have hz := continuous_snd.continuousAt.tendsto.comp hlim_pair
      exact hz.congr fun k ↦ (hseq_mem k).2
    have hdet_pos : 0 < ‖(polyJac p b z_b).det‖ := norm_pos_iff.mpr (hC_sub huC).2
    have hb_I : b ∈ maximalInterval p ζ := by
      by_contra hb_not
      let ε := ‖(polyJac p b z_b).det‖ / 2
      have hε : 0 < ε := half_pos hdet_pos
      have hlim_rn : Tendsto (fun k ↦ realInfNorm (maximalCurve p ζ (seq k).1.1)) atTop
          (𝓝 (realInfNorm z_b)) :=
        (continuous_realInfNorm n).continuousAt.tendsto.comp hlim_Z
      have hev_norm : ∀ᶠ k in atTop,
          realInfNorm (maximalCurve p ζ (seq k).1.1) ≤ realInfNorm z_b + 1 :=
        (hlim_rn.eventually (Iio_mem_nhds (lt_add_one _))).mono fun _ h ↦ h.le
      have hpair' : Tendsto (fun k ↦ ((seq k).1.1, maximalCurve p ζ (seq k).1.1)) atTop
          (𝓝 (b, z_b)) := by
        rw [nhds_prod_eq]; exact hlim_t.prodMk hlim_Z
      have hlim_det : Tendsto
          (fun k ↦ ‖(polyJac p (seq k).1.1 (maximalCurve p ζ (seq k).1.1)).det‖) atTop
          (𝓝 ‖(polyJac p b z_b).det‖) :=
        continuous_norm.continuousAt.tendsto.comp
          ((continuous_det_polyJac p).continuousAt.tendsto.comp hpair')
      have hev_det : ∀ᶠ k in atTop,
          ε ≤ ‖(polyJac p (seq k).1.1 (maximalCurve p ζ (seq k).1.1)).det‖ :=
        (hlim_det.eventually (Ioi_mem_nhds (half_lt_self hdet_pos))).mono fun _ h ↦ h.le
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hev_norm.and hev_det)
      exact not_seq_bounded_nondegenerate_at_boundary hb_not (fun k ↦ (hseq_mem (k + K)).1)
        (hlim_t.comp (tendsto_add_atTop_nat K)) hε (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).1)
        (fun k ↦ (hK (k + K) (Nat.le_add_left K k)).2)
    have hlim_Z_at_b : Tendsto (fun k ↦ maximalCurve p ζ (seq k).1.1) atTop
        (𝓝 (maximalCurve p ζ b)) :=
      ((continuousOn_maximalCurve p ζ).continuousAt
        ((isOpen_maximalInterval p ζ).mem_nhds hb_I)).tendsto.comp hlim_t
    exact ⟨hb_I, tendsto_nhds_unique hlim_Z hlim_Z_at_b⟩
  have hA_univ : A = Set.univ := IsClopen.eq_univ ⟨hA_closed, hA_open⟩ hA_ne
  intro u hu
  have hm : (⟨u, hu⟩ : C) ∈ A := hA_univ ▸ Set.mem_univ _
  exact hm

/-- The real-coordinate graph of `maximalCurve p ζ` is semialgebraic. -/
theorem isSemialgebraic_realGraph {n : ℕ} {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ}
    {ζ : Fin n → ℂ} (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) :
    TauCeti.IsSemialgebraic ((realPairEquiv n).symm ⁻¹' maximalCurveGraph p ζ) := by
  let S_real : Set (Unit ⊕ (Fin n ⊕ Fin n) → ℝ) := (realPairEquiv n).symm ⁻¹' regularZeroSet p
  have hS_sa : TauCeti.IsSemialgebraic S_real := by
    have h_eq : S_real = (⋂ i : Fin n, {x | MvPolynomial.eval (fun s ↦ (x s : ℂ))
        (MvPolynomial.bind₁ (realCoordSubst n) (p i)) = 0}) ∩
        {x | MvPolynomial.eval (fun s ↦ (x s : ℂ))
          (MvPolynomial.bind₁ (realCoordSubst n) (jacPolyMat p).det) = 0}ᶜ := by
      ext x
      simp only [S_real, mem_preimage, regularZeroSet, mem_ofPred_eq, mem_inter_iff, mem_iInter,
        mem_compl_iff, eval_bind₁_realCoordSubst, eval_jacPolyMat_det]
      exact ⟨fun ⟨hz, hd⟩ ↦ ⟨fun i ↦ congrFun hz i, hd⟩, fun ⟨hz, hd⟩ ↦ ⟨funext hz, hd⟩⟩
    rw [h_eq]
    exact (TauCeti.IsSemialgebraic.iInter fun _ ↦
      TauCeti.isSemialgebraic_setOf_eval_ofReal_eq_zero _).inter
      (TauCeti.isSemialgebraic_setOf_eval_ofReal_eq_zero _).compl
  have hgraph_eq : (realPairEquiv n).symm ⁻¹' maximalCurveGraph p ζ =
      _root_.connectedComponentIn S_real (realPairEquiv n (0, ζ)) := by
    rw [maximalCurveGraph_eq_connectedComponentIn h0 hdet]
    refine Subset.antisymm ?_ ?_
    · have himg : (realPairEquiv n).symm ⁻¹' _root_.connectedComponentIn (regularZeroSet p) (0, ζ) =
          (realPairEquiv n) '' _root_.connectedComponentIn (regularZeroSet p) (0, ζ) := by
        ext x
        exact ⟨fun hx ↦ ⟨(realPairEquiv n).symm x, hx, (realPairEquiv n).apply_symm_apply x⟩,
          fun ⟨u, hu, he⟩ ↦ by simpa [← he] using hu⟩
      rw [himg]
      refine (isPreconnected_connectedComponentIn.image (realPairEquiv n)
        (realPairEquiv n).continuous.continuousOn).subset_connectedComponentIn
        ⟨(0, ζ), mem_connectedComponentIn ⟨h0, hdet.ne_zero⟩, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      simpa [S_real] using connectedComponentIn_subset (regularZeroSet p) (0, ζ) hu
    · have hsub : (realPairEquiv n).symm '' _root_.connectedComponentIn S_real
          (realPairEquiv n (0, ζ)) ⊆ _root_.connectedComponentIn (regularZeroSet p) (0, ζ) := by
        refine (isPreconnected_connectedComponentIn.image (realPairEquiv n).symm
          (realPairEquiv n).symm.continuous.continuousOn).subset_connectedComponentIn
          ⟨realPairEquiv n (0, ζ), mem_connectedComponentIn
            (by simpa [S_real, regularZeroSet] using And.intro h0 hdet.ne_zero), by simp⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        exact connectedComponentIn_subset S_real _ hx
      exact fun x hx ↦ hsub ⟨x, hx, rfl⟩
  rw [hgraph_eq]
  exact hS_sa.connectedComponentIn _

private theorem isPreconnected_zero_one_nhdsLT {C : Set ℝ} (hC : IsPreconnected C) (b : ℝ) :
    (∀ᶠ t in 𝓝[<] b, t ∈ C) ∨ (∀ᶠ t in 𝓝[<] b, t ∉ C) := by
  by_cases hfreq : ∀ᶠ t in 𝓝[<] b, t ∉ C
  · exact Or.inr hfreq
  · left
    rw [Filter.not_eventually] at hfreq
    simp only [not_not] at hfreq
    obtain ⟨y, hyC, -, hy_lt⟩ :=
      (hfreq.and_eventually (Ioo_mem_nhdsLT (sub_one_lt b))).exists
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT hy_lt) fun t ht ↦ ?_
    obtain ⟨z, hzC, hz_gt, -⟩ := (hfreq.and_eventually (Ioo_mem_nhdsLT ht.2)).exists
    exact (isPreconnected_iff_ordConnected.mp hC).out hyC hzC ⟨ht.1.le, hz_gt.le⟩

private theorem isPreconnected_zero_one_nhdsGT {C : Set ℝ} (hC : IsPreconnected C) (b : ℝ) :
    (∀ᶠ t in 𝓝[>] b, t ∈ C) ∨ (∀ᶠ t in 𝓝[>] b, t ∉ C) := by
  by_cases hfreq : ∀ᶠ t in 𝓝[>] b, t ∉ C
  · exact Or.inr hfreq
  · left
    rw [Filter.not_eventually] at hfreq
    simp only [not_not] at hfreq
    obtain ⟨y, hyC, hy_gt, -⟩ :=
      (hfreq.and_eventually (Ioo_mem_nhdsGT (lt_add_one b))).exists
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hy_gt) fun t ht ↦ ?_
    obtain ⟨z, hzC, -, hz_lt⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT ht.1)).exists
    exact (isPreconnected_iff_ordConnected.mp hC).out hzC hyC ⟨hz_lt.le, ht.2.le⟩

private theorem finite_union_zero_one {l : Filter ℝ} {𝒞 : Set (Set (Unit → ℝ))}
    (h𝒞_fin : 𝒞.Finite) {K : Set ℝ}
    (hK_eq : K = ⋃ C ∈ 𝒞, (fun u : Unit → ℝ ↦ u ()) '' C)
    (hstep : ∀ C ∈ 𝒞, (∀ᶠ t in l, t ∈ (fun u : Unit → ℝ ↦ u ()) '' C) ∨
      (∀ᶠ t in l, t ∉ (fun u : Unit → ℝ ↦ u ()) '' C)) :
    (∀ᶠ t in l, t ∈ K) ∨ (∀ᶠ t in l, t ∉ K) := by
  by_cases hex : ∃ C ∈ 𝒞, ∀ᶠ t in l, t ∈ (fun u : Unit → ℝ ↦ u ()) '' C
  · obtain ⟨C, hC, hev⟩ := hex
    exact Or.inl (hev.mono fun _ ht ↦ hK_eq ▸ mem_iUnion₂.mpr ⟨C, hC, ht⟩)
  · right
    push Not at hex
    have hnot : ∀ C ∈ 𝒞, ∀ᶠ t in l, t ∉ (fun u : Unit → ℝ ↦ u ()) '' C := fun C hC ↦
      (hstep C hC).elim (fun h ↦ ((hex C hC) (h.mono fun _ hx hnx ↦ hnx hx)).elim) id
    filter_upwards [(Filter.eventually_all_finite h𝒞_fin).mpr hnot] with t ht
    rw [hK_eq]
    simpa using ht

private theorem isPreconnected_subset_Iio_or_Ioi {I : Set ℝ} (hI : IsPreconnected I)
    {b : ℝ} (hb : b ∉ I) : I ⊆ Set.Iio b ∨ I ⊆ Set.Ioi b := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_subset] at h
  obtain ⟨⟨x, hxI, hx_ge⟩, ⟨y, hyI, hy_le⟩⟩ := h
  exact hb ((isPreconnected_iff_ordConnected.mp hI).out hyI hxI ⟨not_lt.mp hy_le, not_lt.mp hx_ge⟩)

private theorem semialgebraic_zero_one_nhdsWithin {I K : Set ℝ}
    (hI : IsPreconnected I) {b : ℝ} (hb : b ∉ I)
    (hK : TauCeti.IsSemialgebraic {u : Unit → ℝ | u () ∈ K}) :
    (∀ᶠ t in 𝓝[I] b, t ∈ K) ∨ (∀ᶠ t in 𝓝[I] b, t ∉ K) := by
  obtain ⟨𝒞, h𝒞_fin, -, h𝒞_conn, h𝒞_union⟩ := hK.exists_finite_isConnected_partition
  let φ : (Unit → ℝ) → ℝ := fun u ↦ u ()
  have hK_eq : K = ⋃ C ∈ 𝒞, φ '' C := by
    ext t
    have ht : t ∈ K ↔ (fun _ : Unit ↦ t) ∈ ⋃₀ 𝒞 := by
      change (fun _ : Unit ↦ t) ∈ {u : Unit → ℝ | u () ∈ K} ↔ _
      rw [h𝒞_union]
    rw [ht, mem_sUnion, mem_iUnion₂]
    exact ⟨fun ⟨C, hC, hu⟩ ↦ ⟨C, hC, (fun _ ↦ t), hu, rfl⟩,
      fun ⟨C, hC, u, hu, h⟩ ↦ ⟨C, hC, by
        have hfun : (fun _ : Unit ↦ t) = u := funext fun ⟨⟩ ↦ h.symm
        rwa [hfun]⟩⟩
  rcases isPreconnected_subset_Iio_or_Ioi hI hb with hlt | hgt
  · have h01 := finite_union_zero_one h𝒞_fin hK_eq fun C hC ↦
      isPreconnected_zero_one_nhdsLT ((h𝒞_conn C hC).1.isPreconnected.image φ
        (continuous_apply ()).continuousOn) b
    exact h01.elim (fun h ↦ Or.inl (h.filter_mono (nhdsWithin_mono b hlt)))
      (fun h ↦ Or.inr (h.filter_mono (nhdsWithin_mono b hlt)))
  · have h01 := finite_union_zero_one h𝒞_fin hK_eq fun C hC ↦
      isPreconnected_zero_one_nhdsGT ((h𝒞_conn C hC).1.isPreconnected.image φ
        (continuous_apply ()).continuousOn) b
    exact h01.elim (fun h ↦ Or.inl (h.filter_mono (nhdsWithin_mono b hgt)))
      (fun h ↦ Or.inr (h.filter_mono (nhdsWithin_mono b hgt)))

private theorem isSemialgebraic_proj_realInfNorm_le {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) (M : ℝ) :
    TauCeti.IsSemialgebraic {u : Unit → ℝ |
      u () ∈ maximalInterval p ζ ∧ realInfNorm (maximalCurve p ζ (u ())) ≤ M} := by
  let A : Set (Unit ⊕ (Fin n ⊕ Fin n) → ℝ) :=
    ((realPairEquiv n).symm ⁻¹' maximalCurveGraph p ζ) ∩
      {x | MvPolynomial.eval x (MvPolynomial.C 0) ≤ MvPolynomial.eval x (MvPolynomial.C M)} ∩
      (⋂ i : Fin n,
        {x | MvPolynomial.eval x (MvPolynomial.X (Sum.inr (Sum.inl i))) ≤
            MvPolynomial.eval x (MvPolynomial.C M)} ∩
        {x | MvPolynomial.eval x (MvPolynomial.C (-M)) ≤
            MvPolynomial.eval x (MvPolynomial.X (Sum.inr (Sum.inl i)))} ∩
        {x | MvPolynomial.eval x (MvPolynomial.X (Sum.inr (Sum.inr i))) ≤
            MvPolynomial.eval x (MvPolynomial.C M)} ∩
        {x | MvPolynomial.eval x (MvPolynomial.C (-M)) ≤
            MvPolynomial.eval x (MvPolynomial.X (Sum.inr (Sum.inr i)))})
  have hA_sa : TauCeti.IsSemialgebraic A :=
    ((isSemialgebraic_realGraph h0 hdet).inter (TauCeti.isSemialgebraic_eval_le _ _)).inter
      (TauCeti.IsSemialgebraic.iInter fun _ ↦ (((TauCeti.isSemialgebraic_eval_le _ _).inter
        (TauCeti.isSemialgebraic_eval_le _ _)).inter (TauCeti.isSemialgebraic_eval_le _ _)).inter
        (TauCeti.isSemialgebraic_eval_le _ _))
  have heq : ((fun x : Unit ⊕ (Fin n ⊕ Fin n) → ℝ ↦ x ∘ Sum.inl) '' A) =
      {u : Unit → ℝ | u () ∈ maximalInterval p ζ ∧ realInfNorm (maximalCurve p ζ (u ())) ≤ M} := by
    ext u
    simp only [mem_image, A, mem_inter_iff, mem_preimage, maximalCurveGraph, mem_ofPred_eq,
      mem_iInter, MvPolynomial.eval_X, MvPolynomial.eval_C, realPairEquiv_symm_fst]
    constructor
    · rintro ⟨x, ⟨⟨⟨hxI, hxZ⟩, hM0⟩, hcoord⟩, rfl⟩
      refine ⟨hxI, (realInfNorm_le_iff hM0).mpr fun i ↦ ?_⟩
      have hi := congrFun hxZ i
      dsimp only [Function.comp_apply]
      rw [← hi, realPairEquiv_symm_snd]
      simp [abs_le, (hcoord i).1.1.2, (hcoord i).1.1.1, (hcoord i).2, (hcoord i).1.2]
    · rintro ⟨huI, huM⟩
      have hM0 : 0 ≤ M := (realInfNorm_nonneg _).trans huM
      have hle := (realInfNorm_le_iff hM0).mp huM
      refine ⟨realPairEquiv n (u (), maximalCurve p ζ (u ())), ⟨⟨⟨huI, ?_⟩, hM0⟩, ?_⟩, ?_⟩
      · simp
      · intro i
        have hre := abs_le.mp (hle i).1
        have him := abs_le.mp (hle i).2
        simp [TauCeti.complexToRealPi_apply, hre.1, hre.2, him.1, him.2]
      · ext ⟨⟩; rfl
  rw [← heq]
  exact hA_sa.image_comp_inl

private theorem isSemialgebraic_proj_det_norm_ge {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.IsSemialgebraic {u : Unit → ℝ |
      u () ∈ maximalInterval p ζ ∧ ε ≤ ‖(polyJac p (u ()) (maximalCurve p ζ (u ()))).det‖} := by
  let detBind := MvPolynomial.bind₁ (realCoordSubst n) (jacPolyMat p).det
  let normSqPoly : MvPolynomial (Unit ⊕ (Fin n ⊕ Fin n)) ℝ :=
    realPartPoly detBind ^ 2 + imagPartPoly detBind ^ 2
  let B : Set (Unit ⊕ (Fin n ⊕ Fin n) → ℝ) :=
    ((realPairEquiv n).symm ⁻¹' maximalCurveGraph p ζ) ∩
      {x | MvPolynomial.eval x (MvPolynomial.C (ε ^ 2)) ≤ MvPolynomial.eval x normSqPoly}
  have hB_sa : TauCeti.IsSemialgebraic B :=
    (isSemialgebraic_realGraph h0 hdet).inter (TauCeti.isSemialgebraic_eval_le _ _)
  have hnormSq : ∀ x : Unit ⊕ (Fin n ⊕ Fin n) → ℝ,
      MvPolynomial.eval x normSqPoly =
        ‖(polyJac p (((realPairEquiv n).symm x).1) ((realPairEquiv n).symm x).2).det‖ ^ 2 := by
    intro x
    have hri := re_im_eval_ofReal detBind x
    rw [eval_bind₁_realCoordSubst, eval_jacPolyMat_det] at hri
    simp only [normSqPoly, map_add, map_pow, ← hri.1, ← hri.2]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have heq : ((fun x : Unit ⊕ (Fin n ⊕ Fin n) → ℝ ↦ x ∘ Sum.inl) '' B) =
      {u : Unit → ℝ | u () ∈ maximalInterval p ζ ∧
        ε ≤ ‖(polyJac p (u ()) (maximalCurve p ζ (u ()))).det‖} := by
    ext u
    simp only [mem_image, B, mem_inter_iff, mem_preimage, maximalCurveGraph, mem_ofPred_eq,
      MvPolynomial.eval_C, hnormSq, realPairEquiv_symm_fst]
    constructor
    · rintro ⟨x, ⟨⟨hxI, hxZ⟩, hsq⟩, rfl⟩
      refine ⟨hxI, (sq_le_sq₀ hε.le (norm_nonneg _)).mp ?_⟩
      simpa [← hxZ] using hsq
    · rintro ⟨huI, hge⟩
      refine ⟨realPairEquiv n (u (), maximalCurve p ζ (u ())), ⟨⟨huI, ?_⟩, ?_⟩, ?_⟩
      · simp
      · simpa using (sq_le_sq₀ hε.le (norm_nonneg _)).mpr hge
      · ext ⟨⟩; rfl
  rw [← heq]
  exact hB_sa.image_comp_inl

/-- Boundary dichotomy in `realInfNorm`: at every boundary point
`b ∈ closure (maximalInterval p ζ) \ maximalInterval p ζ`, either
`realInfNorm (maximalCurve p ζ t) → ∞` or `(polyJac p t (maximalCurve p ζ t)).det → 0`
along `𝓝[maximalInterval p ζ] b`. -/
theorem maximalCurve_boundary_dichotomy {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det)
    {b : ℝ} (hb : b ∈ closure (maximalInterval p ζ) \ maximalInterval p ζ) :
    Tendsto (fun t ↦ realInfNorm (maximalCurve p ζ t)) (𝓝[maximalInterval p ζ] b) atTop ∨
      Tendsto (fun t ↦ (polyJac p t (maximalCurve p ζ t)).det)
        (𝓝[maximalInterval p ζ] b) (𝓝 0) := by
  by_contra hnot
  rw [not_or, Filter.tendsto_atTop, Metric.tendsto_nhds] at hnot
  obtain ⟨hnot_top, hnot_det⟩ := hnot
  push Not at hnot_top hnot_det
  obtain ⟨M, hfreq_M⟩ := hnot_top
  obtain ⟨ε, hε, hfreq_ε⟩ := hnot_det
  have h01_M := semialgebraic_zero_one_nhdsWithin (isPreconnected_maximalInterval p ζ) hb.2
    (K := {t | t ∈ maximalInterval p ζ ∧ realInfNorm (maximalCurve p ζ t) ≤ M})
    (isSemialgebraic_proj_realInfNorm_le h0 hdet M)
  have hev_M : ∀ᶠ t in 𝓝[maximalInterval p ζ] b, realInfNorm (maximalCurve p ζ t) ≤ M := by
    rcases h01_M with h_in | h_out
    · exact h_in.mono fun _ ht ↦ ht.2
    · exact ((hfreq_M.and_eventually self_mem_nhdsWithin).mono
        (fun _ h ↦ ⟨h.2, h.1.le⟩) h_out).elim
  have h01_ε := semialgebraic_zero_one_nhdsWithin (isPreconnected_maximalInterval p ζ) hb.2
    (K := {t | t ∈ maximalInterval p ζ ∧ ε ≤ ‖(polyJac p t (maximalCurve p ζ t)).det‖})
    (isSemialgebraic_proj_det_norm_ge h0 hdet hε)
  have hev_ε : ∀ᶠ t in 𝓝[maximalInterval p ζ] b,
      ε ≤ ‖(polyJac p t (maximalCurve p ζ t)).det‖ := by
    rcases h01_ε with h_in | h_out
    · exact h_in.mono fun _ ht ↦ ht.2
    · exact ((hfreq_ε.and_eventually self_mem_nhdsWithin).mono
        (fun _ h ↦ ⟨h.2, by simpa [dist_zero_right] using h.1⟩) h_out).elim
  have hne : (𝓝[maximalInterval p ζ] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb.1
  exact ((hev_M.and hev_ε).and (eventually_not_bounded_and_det_ge hb.2 hε (M := M))).exists.elim
    fun _ h ↦ h.2 h.1

/-- Boundary dichotomy in the standard product norm `‖·‖`. -/
theorem maximalCurve_boundary_dichotomy_norm {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    (h0 : polyMap p 0 ζ = 0) (hdet : IsUnit (polyJac p 0 ζ).det)
    {b : ℝ} (hb : b ∈ closure (maximalInterval p ζ) \ maximalInterval p ζ) :
    Tendsto (fun t ↦ ‖maximalCurve p ζ t‖) (𝓝[maximalInterval p ζ] b) atTop ∨
      Tendsto (fun t ↦ (polyJac p t (maximalCurve p ζ t)).det)
        (𝓝[maximalInterval p ζ] b) (𝓝 0) :=
  (maximalCurve_boundary_dichotomy h0 hdet hb).imp
    (fun h ↦ (tendsto_realInfNorm_atTop_iff_tendsto_norm_atTop (maximalCurve p ζ)).mp h) id

end BoundaryDichotomy

section Uniqueness

/-- Uniqueness of the maximal interval and regular zero curve (`unique_maximal_curve`): any other
open preconnected regular zero branch `(I', Z')` from `(0, ζ)` satisfying the boundary dichotomy at
every `b ∈ closure I' \ I'` equals `(maximalInterval p ζ, maximalCurve p ζ)`. -/
theorem unique_maximal_curve {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    {I' : Set ℝ} {Z' : ℝ → Fin n → ℂ}
    (hopen' : IsOpen I') (hpre' : IsPreconnected I') (h0' : (0 : ℝ) ∈ I')
    (hcont' : ContinuousOn Z' I') (hZ0' : Z' 0 = ζ)
    (hreg' : ∀ t ∈ I', polyMap p t (Z' t) = 0 ∧ IsUnit (polyJac p t (Z' t)).det)
    (hbdy' : ∀ b ∈ closure I' \ I',
      Tendsto (fun t ↦ realInfNorm (Z' t)) (𝓝[I'] b) atTop ∨
        Tendsto (fun t ↦ (polyJac p t (Z' t)).det) (𝓝[I'] b) (𝓝 0)) :
    I' = maximalInterval p ζ ∧ Set.EqOn Z' (maximalCurve p ζ) I' := by
  have hbranch' : IsRegularZeroBranch p ζ I' Z' := ⟨hopen', hpre', h0', hcont', hZ0', hreg'⟩
  have hsub : I' ⊆ maximalInterval p ζ := subset_maximalInterval_of_isRegularZeroBranch hbranch'
  have heqOn : Set.EqOn Z' (maximalCurve p ζ) I' :=
    (maximalCurve_eqOn_of_isRegularZeroBranch hbranch').symm
  refine ⟨Subset.antisymm hsub ?_, heqOn⟩
  by_contra hnot_sub
  have hps : PreconnectedSpace (maximalInterval p ζ) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_maximalInterval p ζ)
  let U : Set (maximalInterval p ζ) := {t : maximalInterval p ζ | t.1 ∈ I'}
  have hU_open : IsOpen U := hopen'.preimage continuous_subtype_val
  have hU_ne : U.Nonempty := ⟨⟨0, hsub h0'⟩, h0'⟩
  have hU_not_closed : ¬ IsClosed U := by
    intro hclosed
    have hU_eq := IsClopen.eq_univ ⟨hclosed, hU_open⟩ hU_ne
    refine hnot_sub fun t htI ↦ ?_
    have hm : (⟨t, htI⟩ : maximalInterval p ζ) ∈ U := hU_eq ▸ Set.mem_univ _
    exact hm
  rw [← closure_subset_iff_isClosed, Set.not_subset] at hU_not_closed
  obtain ⟨⟨b, hbI⟩, hb_clU, hb_notU⟩ := hU_not_closed
  have hb_clI' : b ∈ closure I' := by
    rw [mem_closure_iff_nhds] at hb_clU ⊢
    intro V hV
    obtain ⟨⟨t, _⟩, htV, htU⟩ := hb_clU (Subtype.val ⁻¹' V) (continuous_subtype_val.continuousAt hV)
    exact ⟨t, htV, htU⟩
  have hne_nhds : (𝓝[I'] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hb_clI'
  have hZ_cont_b : ContinuousAt (maximalCurve p ζ) b :=
    (continuousOn_maximalCurve p ζ).continuousAt ((isOpen_maximalInterval p ζ).mem_nhds hbI)
  have hZ'_tendsto : Tendsto Z' (𝓝[I'] b) (𝓝 (maximalCurve p ζ b)) :=
    (hZ_cont_b.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ ht ↦ (heqOn ht).symm)
  rcases hbdy' b ⟨hb_clI', hb_notU⟩ with h_blow | h_crit
  · have hfin : Tendsto (fun t ↦ realInfNorm (Z' t)) (𝓝[I'] b)
        (𝓝 (realInfNorm (maximalCurve p ζ b))) :=
      (continuous_realInfNorm n).continuousAt.tendsto.comp hZ'_tendsto
    have hlt := hfin.eventually (Iio_mem_nhds (lt_add_one _))
    have hgt := (Filter.tendsto_atTop.mp h_blow) (realInfNorm (maximalCurve p ζ b) + 1)
    obtain ⟨_, ht1, ht2⟩ := (hlt.and hgt).exists
    linarith
  · have hpair : Tendsto (fun t ↦ (t, Z' t)) (𝓝[I'] b) (𝓝 (b, maximalCurve p ζ b)) := by
      rw [nhds_prod_eq]
      exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).prodMk hZ'_tendsto
    have hdet_tendsto := (continuous_det_polyJac p).continuousAt.tendsto.comp hpair
    exact (maximalCurve_regular hbI).2.ne_zero (tendsto_nhds_unique hdet_tendsto h_crit)

/-- Uniqueness of the maximal interval and regular zero curve (`unique_maximal_curve`) stated
with the standard product norm `‖·‖` in the boundary dichotomy hypothesis. -/
theorem unique_maximal_curve_norm {n : ℕ}
    {p : Fin n → MvPolynomial (Fin (n + 1)) ℂ} {ζ : Fin n → ℂ}
    {I' : Set ℝ} {Z' : ℝ → Fin n → ℂ}
    (hopen' : IsOpen I') (hpre' : IsPreconnected I') (h0' : (0 : ℝ) ∈ I')
    (hcont' : ContinuousOn Z' I') (hZ0' : Z' 0 = ζ)
    (hreg' : ∀ t ∈ I', polyMap p t (Z' t) = 0 ∧ IsUnit (polyJac p t (Z' t)).det)
    (hbdy' : ∀ b ∈ closure I' \ I',
      Tendsto (fun t ↦ ‖Z' t‖) (𝓝[I'] b) atTop ∨
        Tendsto (fun t ↦ (polyJac p t (Z' t)).det) (𝓝[I'] b) (𝓝 0)) :
    I' = maximalInterval p ζ ∧ Set.EqOn Z' (maximalCurve p ζ) I' :=
  unique_maximal_curve hopen' hpre' h0' hcont' hZ0' hreg' fun b hb ↦
    (hbdy' b hb).imp (fun h ↦ (tendsto_realInfNorm_atTop_iff_tendsto_norm_atTop Z').mpr h) id

end Uniqueness

end

end Papers.arxiv_2401_17973
