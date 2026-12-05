module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.DualActivation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

/-!
# Core Definitions for Gaussian Multi-Index Gradient Flow

Shared carrier definitions, dual-activation correlation loss, spherical gradient flow and
low-dimensional projected ODE predicates, information exponent, and standing assumptions from
Sections 1.1–1.2 and Appendix A of Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v1`).

## Main declarations

* `projVec`, `indexMatrix`: dot-product projection vector $u = V^T w$ and column matrix
  $V = [v_1, \dots, v_k]$ of index vectors, paired with Mathlib's Gram matrix `Matrix.gram ℝ v`.
* `corrCoeff`, `HasInformationExponent`, `informationExponent`: product Hermite coefficients
  $c_p = a_p b_p$ and the target information exponent $p^*$.
* `singleNeuronLoss`, `multiNeuronLoss`, `dualLoss`, `dualSphereLoss`, `dualLossTrunc`:
  population correlation loss (`prob:multi-neuron`, `prob:single-neuron`) and dual-activation
  reparameterization (`eq:corr-loss`).
* `sphereProj`, `IsSphericalGradientFlow`, `IsProjectedLossODE`, `IsProjectedCorrODE`:
  spherical gradient flow (`prob:single-neuron`) and projected low-dimensional ODEs
  (`lem:projection`, `eq:ODE`).
* `AssumpInfExp`, `AssumpHermiteCoeff`, `AssumpSeriesConvergence`, `AssumpIndexVectors`,
  `IsEquiangularFrame`, `AssumpPosInitCoeff`: standing assumptions (`ass:inf-exp` through
  `ass:equi-frame` and leading-mode positivity), plus joint non-vacuity witness.

## Source correspondence

`aistats.tex` (`arXiv:2411.08798v1`): Section 1.1–1.2
(`\label{prob:multi-neuron}`,
`\label{ass:inf-exp}`–`\label{ass:equi-frame}`), Appendix A, and Eq. `\label{eq:ODE}`.

## Formalization Notes

None for these definitions; see `README.md#formalization-notes` for downstream statement
notes.
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Index Vectors, Column Matrix, and Gram Matrix -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Vector of dot products $u = V^T w \in \mathbb{R}^k$ with components $\langle v_j, w \rangle$.
-/
@[expose]
def projVec {k : ℕ} (v : Fin k → E) (w : E) : Fin k → ℝ :=
  fun j ↦ ⟪v j, w⟫_ℝ

/-- Definitional expansion of `projVec`. -/
theorem projVec_def {k : ℕ} (v : Fin k → E) (w : E) :
    projVec v w = fun j ↦ ⟪v j, w⟫_ℝ :=
  rfl

/-- Coordinate evaluation of `projVec`. -/
@[simp, grind =]
theorem projVec_apply {k : ℕ} (v : Fin k → E) (w : E) (j : Fin k) :
    projVec v w j = ⟪v j, w⟫_ℝ :=
  rfl

/-- Column matrix $V = [v_1, \dots, v_k] \in \mathbb{R}^{d \times k}$ for index vectors in
$\mathbb{R}^d$. -/
@[expose]
def indexMatrix {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin k) ℝ :=
  Matrix.of fun i j ↦ v j i

/-- Definitional expansion of `indexMatrix`. -/
theorem indexMatrix_def {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    indexMatrix v = Matrix.of fun i j ↦ v j i :=
  rfl

/-- Entrywise evaluation of `indexMatrix`. -/
@[simp, grind =]
theorem indexMatrix_apply {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin d)
    (j : Fin k) : indexMatrix v i j = v j i :=
  rfl

/-- $V^T V = \mathrm{gram}\; \mathbb{R}\; v$ for the column matrix $V$ and Mathlib Gram matrix. -/
theorem indexMatrix_transpose_mul_self {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) :
    (indexMatrix v)ᵀ * indexMatrix v = Matrix.gram ℝ v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, indexMatrix_apply, Matrix.gram_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- $V^T w$ in `EuclideanSpace ℝ (Fin d)` equals `projVec v w`. -/
theorem indexMatrix_transpose_mulVec {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    (indexMatrix v)ᵀ *ᵥ w.ofLp = projVec v w := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, indexMatrix_apply, projVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- $V a = \sum_j a_j v_j$ for $a : \mathrm{Fin}\; k \to \mathbb{R}$. -/
theorem indexMatrix_mulVec {d k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin d)) (a : Fin k → ℝ) :
    WithLp.toLp 2 ((indexMatrix v) *ᵥ a) = ∑ j : Fin k, a j • v j := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

end Geometry

/-! ### Hermite Product Coefficients and Information Exponent -/

section Hermite

/-- Product of the $p$-th normalized Hermite coefficients $c_p = a_p(\sigma) b_p(\sigma^*)$. -/
@[expose]
noncomputable def corrCoeff (σ σ_star : ℝ → ℝ) (p : ℕ) : ℝ :=
  normHermiteCoeff σ p * normHermiteCoeff σ_star p

/-- Definitional expansion of `corrCoeff`. -/
theorem corrCoeff_def (σ σ_star : ℝ → ℝ) :
    corrCoeff σ σ_star = fun p ↦ normHermiteCoeff σ p * normHermiteCoeff σ_star p :=
  rfl

/-- Pointwise evaluation of `corrCoeff`. -/
@[simp, grind =]
theorem corrCoeff_apply (σ σ_star : ℝ → ℝ) (p : ℕ) :
    corrCoeff σ σ_star p = normHermiteCoeff σ p * normHermiteCoeff σ_star p :=
  rfl

/-- Predicate stating that `p_star` is the information exponent of `σ_star`:
$p^* = \arg\min_{p \ge 1} (b_p \neq 0)$. -/
@[expose]
def HasInformationExponent (σ_star : ℝ → ℝ) (p_star : ℕ) : Prop :=
  1 ≤ p_star ∧ (∀ p, 1 ≤ p → p < p_star → normHermiteCoeff σ_star p = 0) ∧
    normHermiteCoeff σ_star p_star ≠ 0

/-- Logical characterization of `HasInformationExponent`. -/
@[simp, grind =]
theorem hasInformationExponent_iff (σ_star : ℝ → ℝ) (p_star : ℕ) :
    HasInformationExponent σ_star p_star ↔
      1 ≤ p_star ∧ (∀ p, 1 ≤ p → p < p_star → normHermiteCoeff σ_star p = 0) ∧
        normHermiteCoeff σ_star p_star ≠ 0 :=
  Iff.rfl

/-- Uniqueness of the information exponent. -/
theorem HasInformationExponent.unique {σ_star : ℝ → ℝ} {p₁ p₂ : ℕ}
    (h₁ : HasInformationExponent σ_star p₁) (h₂ : HasInformationExponent σ_star p₂) :
    p₁ = p₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exact absurd (h₂.2.1 p₁ h₁.1 hlt) h₁.2.2
  · rfl
  · exact absurd (h₁.2.1 p₂ h₂.1 hgt) h₂.2.2

/-- The $p$-th normalized Hermite polynomial `normHermite p` has information exponent `p` for
`1 ≤ p`. -/
theorem hasInformationExponent_normHermite {p : ℕ} (hp : 1 ≤ p) :
    HasInformationExponent (normHermite p) p := by
  refine ⟨hp, fun q _ hqp ↦ ?_, ?_⟩
  · simp [hqp.ne']
  · simp

/-- The information exponent $p^* = \arg\min_{p \ge 1} (b_p \neq 0)$ (totalized to `0` if no
mode $p \ge 1$ is nonzero). -/
@[expose]
noncomputable def informationExponent (σ_star : ℝ → ℝ) : ℕ := by
  classical
  exact if h : ∃ p, 1 ≤ p ∧ normHermiteCoeff σ_star p ≠ 0 then Nat.find h else 0

/-- Characterization of `informationExponent` when at least one mode $p \ge 1$ is nonzero. -/
theorem hasInformationExponent_informationExponent {σ_star : ℝ → ℝ}
    (h : ∃ p, 1 ≤ p ∧ normHermiteCoeff σ_star p ≠ 0) :
    HasInformationExponent σ_star (informationExponent σ_star) := by
  classical
  dsimp only [informationExponent]
  split_ifs
  have hspec := Nat.find_spec h
  refine ⟨hspec.1, fun q hq1 hqlt ↦ ?_, hspec.2⟩
  by_contra hne
  exact Nat.find_min h hqlt ⟨hq1, hne⟩

/-- When `HasInformationExponent σ_star p_star`, `informationExponent σ_star = p_star`. -/
theorem HasInformationExponent.eq_informationExponent {σ_star : ℝ → ℝ} {p_star : ℕ}
    (hp : HasInformationExponent σ_star p_star) :
    informationExponent σ_star = p_star :=
  (hasInformationExponent_informationExponent ⟨p_star, hp.1, hp.2.2⟩).unique hp

end Hermite

/-! ### Correlation Loss and Reparameterized Loss -/

section Losses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section GaussianLosses

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Single-neuron population correlation loss (`prob:single-neuron`):
$L(w) = C - \mathbb{E}_{x \sim \mathcal{N}(0, I_E)}[\sigma(\langle w, x \rangle)
\sum_{j=1}^k \sigma^*(\langle v_j, x \rangle)]$. -/
@[expose]
noncomputable def singleNeuronLoss {k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ)
    (w : E) : ℝ :=
  C - ∫ x, σ ⟪w, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E)

/-- Definitional expansion of `singleNeuronLoss`. -/
theorem singleNeuronLoss_def {k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ) :
    singleNeuronLoss σ σ_star v C =
      fun w ↦ C - ∫ x, σ ⟪w, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E) :=
  rfl

/-- Pointwise evaluation of `singleNeuronLoss`. -/
@[grind =]
theorem singleNeuronLoss_apply {k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ) (w : E) :
    singleNeuronLoss σ σ_star v C w =
      C - ∫ x, σ ⟪w, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E) :=
  rfl

/-- Multi-neuron population correlation loss (`prob:multi-neuron`):
$C - \mathbb{E}_{x \sim \mathcal{N}(0, I_E)}[\sum_{i=1}^n \sigma(\langle w_i, x \rangle)
\sum_{j=1}^k \sigma^*(\langle v_j, x \rangle)]$. -/
@[expose]
noncomputable def multiNeuronLoss {n k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ)
    (W : Fin n → E) : ℝ :=
  C - ∫ x, (∑ i : Fin n, σ ⟪W i, x⟫_ℝ) * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E)

/-- Pointwise evaluation of `multiNeuronLoss`. -/
@[grind =]
theorem multiNeuronLoss_apply {n k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ)
    (W : Fin n → E) :
    multiNeuronLoss σ σ_star v C W =
      C - ∫ x, (∑ i : Fin n, σ ⟪W i, x⟫_ℝ) * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E) :=
  rfl

end GaussianLosses

/-- Reparameterized dual-activation loss $L_0(u) = C - \sum_{j=1}^k g_{\sigma,\sigma^*}(u_j)$
on $\mathbb{R}^k$ (`eq:corr-loss`). -/
@[expose]
noncomputable def dualLoss (σ σ_star : ℝ → ℝ) (k : ℕ) (C : ℝ) (u : Fin k → ℝ) : ℝ :=
  C - ∑ j : Fin k, dualActivation σ σ_star (u j)

/-- Definitional expansion of `dualLoss`. -/
theorem dualLoss_def (σ σ_star : ℝ → ℝ) (k : ℕ) (C : ℝ) :
    dualLoss σ σ_star k C = fun u ↦ C - ∑ j : Fin k, dualActivation σ σ_star (u j) :=
  rfl

/-- Pointwise evaluation of `dualLoss`. -/
@[simp, grind =]
theorem dualLoss_apply (σ σ_star : ℝ → ℝ) (k : ℕ) (C : ℝ) (u : Fin k → ℝ) :
    dualLoss σ σ_star k C u = C - ∑ j : Fin k, dualActivation σ σ_star (u j) :=
  rfl

/-- Truncated polynomial correlation loss
$C - \sum_{p = p^*}^P c_p \sum_{j=1}^k u_j^p$ (used in Section 3 / Appendix C). -/
@[expose]
noncomputable def dualLossTrunc (c : ℕ → ℝ) (p_star P k : ℕ) (C : ℝ) (u : Fin k → ℝ) : ℝ :=
  C - ∑ p ∈ Finset.Icc p_star P, c p * ∑ j : Fin k, u j ^ p

/-- Pointwise evaluation of `dualLossTrunc`. -/
@[simp, grind =]
theorem dualLossTrunc_apply (c : ℕ → ℝ) (p_star P k : ℕ) (C : ℝ) (u : Fin k → ℝ) :
    dualLossTrunc c p_star P k C u =
      C - ∑ p ∈ Finset.Icc p_star P, c p * ∑ j : Fin k, u j ^ p :=
  rfl

/-- Smooth ambient extension $L_{\mathrm{dual}}(w) = L_0(V^T w)$ of the correlation loss to $E$,
agreeing with `singleNeuronLoss` on the unit sphere $\|w\| = 1$. -/
@[expose]
noncomputable def dualSphereLoss {k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ)
    (w : E) : ℝ :=
  dualLoss σ σ_star k C (projVec v w)

/-- Pointwise evaluation of `dualSphereLoss`. -/
@[simp, grind =]
theorem dualSphereLoss_apply {k : ℕ} (σ σ_star : ℝ → ℝ) (v : Fin k → E) (C : ℝ) (w : E) :
    dualSphereLoss σ σ_star v C w = C - ∑ j : Fin k, dualActivation σ σ_star ⟪v j, w⟫_ℝ :=
  rfl

/-- Decoupling of `multiNeuronLoss` into `singleNeuronLoss` contributions across neurons
(Section 1.1). -/
theorem multiNeuronLoss_eq_sum_singleNeuronLoss [FiniteDimensional ℝ E] [MeasurableSpace E]
    {n k : ℕ} {σ σ_star : ℝ → ℝ} {v : Fin k → E} (C : ℝ) {W : Fin n → E}
    (hint : ∀ i : Fin n,
      Integrable (fun x ↦ σ ⟪W i, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ) (stdGaussian E)) :
    multiNeuronLoss σ σ_star v C W =
      C - ∑ i : Fin n, (C - singleNeuronLoss σ σ_star v C (W i)) := by
  rw [multiNeuronLoss_apply]
  have hsum : (fun x : E ↦ (∑ i : Fin n, σ ⟪W i, x⟫_ℝ) * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ) =
      fun x : E ↦ ∑ i : Fin n, (σ ⟪W i, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ) := by
    ext x
    rw [Finset.sum_mul]
  have hint_sum : ∀ s : Finset (Fin n),
      Integrable (fun x ↦ ∑ i ∈ s, (σ ⟪W i, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ))
        (stdGaussian E) ∧
      (∫ x, ∑ i ∈ s, (σ ⟪W i, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ) ∂(stdGaussian E)) =
        ∑ i ∈ s, ∫ x, σ ⟪W i, x⟫_ℝ * ∑ j : Fin k, σ_star ⟪v j, x⟫_ℝ ∂(stdGaussian E) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [hsum, (hint_sum Finset.univ).2]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singleNeuronLoss_apply]
  ring

end Losses

/-! ### Spherical Gradient Flow and Projected Low-Dimensional ODEs -/

section Dynamics

/-- Projection onto the tangent space of the unit sphere at `w`:
$(I - w w^T) g = g - \langle w, g \rangle w$. -/
@[expose]
def sphereProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w g : E) : E :=
  g - ⟪w, g⟫_ℝ • w

/-- Pointwise evaluation of `sphereProj`. -/
@[simp, grind =]
theorem sphereProj_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w g : E) :
    sphereProj w g = g - ⟪w, g⟫_ℝ • w :=
  rfl

/-- Orthogonal to `w` whenever `‖w‖ = 1`. -/
theorem inner_self_sphereProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : ‖w‖ = 1) (g : E) : ⟪w, sphereProj w g⟫_ℝ = 0 := by
  rw [sphereProj_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw,
    one_pow, mul_one, sub_self]

/-- Spherical gradient flow ODE (`prob:single-neuron`):
$w(0) = w_0$ and $\frac{d}{dt} w(t) = -(I - w(t) w(t)^T) \nabla L(w(t))$ for $t \ge 0$. -/
@[expose]
def IsSphericalGradientFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (w₀ : E) (w : ℝ → E) : Prop :=
  w 0 = w₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt w (-(sphereProj (w t) (gradient L (w t))))
    (Set.Ici 0) t

/-- Logical characterization of `IsSphericalGradientFlow`. -/
@[simp, grind =]
theorem isSphericalGradientFlow_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : E → ℝ} {w₀ : E} {w : ℝ → E} :
    IsSphericalGradientFlow L w₀ w ↔
      w 0 = w₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt w (-(sphereProj (w t) (gradient L (w t))))
        (Set.Ici 0) t :=
  Iff.rfl

/-- Fixed point of the spherical gradient flow of $L$ at $w \in E$:
$\|w\| = 1$ and $(I - w w^T) \nabla L(w) = 0$. -/
@[expose]
def IsSphericalFixedPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (L : E → ℝ) (w : E) : Prop :=
  ‖w‖ = 1 ∧ sphereProj w (gradient L w) = 0

/-- Logical characterization of `IsSphericalFixedPoint`. -/
@[simp, grind =]
theorem isSphericalFixedPoint_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {L : E → ℝ} {w : E} :
    IsSphericalFixedPoint L w ↔ ‖w‖ = 1 ∧ sphereProj w (gradient L w) = 0 :=
  Iff.rfl

/-- Coordinatewise projected loss ODE (`lem:projection`):
$\frac{d}{dt} u = -(A - u u^T) \nabla L_0(u)$ for $t \ge 0$, where $L_0$ is a function on
`EuclideanSpace ℝ (Fin k)`. -/
@[expose]
def IsProjectedLossODE {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (L₀ : EuclideanSpace ℝ (Fin k) → ℝ) (u₀ : Fin k → ℝ) (u : ℝ → Fin k → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt u
    (-(A *ᵥ (gradient L₀ (WithLp.toLp 2 (u t))).ofLp -
      (dotProduct (u t) (gradient L₀ (WithLp.toLp 2 (u t))).ofLp) • u t))
    (Set.Ici 0) t

/-- Logical characterization of `IsProjectedLossODE`. -/
@[simp, grind =]
theorem isProjectedLossODE_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ}
    {L₀ : EuclideanSpace ℝ (Fin k) → ℝ} {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} :
    IsProjectedLossODE A L₀ u₀ u ↔
      u 0 = u₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt u
        (-(A *ᵥ (gradient L₀ (WithLp.toLp 2 (u t))).ofLp -
          (dotProduct (u t) (gradient L₀ (WithLp.toLp 2 (u t))).ofLp) • u t))
        (Set.Ici 0) t :=
  Iff.rfl

/-- Single-mode power-series force vector for coordinate `j`:
$F_j(u) = \sum_{r=0}^{\infty} c_{r+p^*} (r+p^*) (u_j^{r+p^*-1} +
\sum_{j' \neq j} A_{jj'} u_{j'}^{r+p^*-1} - u_j \sum_{j'} u_{j'}^{r+p^*})$. -/
@[expose]
noncomputable def corrForce {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ) (p_star : ℕ)
    (u : Fin k → ℝ) (j : Fin k) : ℝ :=
  ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
    (u j ^ (r + p_star - 1) +
      (∑ j' ∈ Finset.univ.erase j, A j j' * u j' ^ (r + p_star - 1)) -
      u j * ∑ j' : Fin k, u j' ^ (r + p_star))

/-- Pointwise evaluation of `corrForce`. -/
@[grind =]
theorem corrForce_apply {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ) (p_star : ℕ)
    (u : Fin k → ℝ) (j : Fin k) :
    corrForce A c p_star u j =
      ∑' r : ℕ, c (r + p_star) * ((r + p_star : ℕ) : ℝ) *
        (u j ^ (r + p_star - 1) +
          (∑ j' ∈ Finset.univ.erase j, A j j' * u j' ^ (r + p_star - 1)) -
          u j * ∑ j' : Fin k, u j' ^ (r + p_star)) :=
  rfl

/-- Projected low-dimensional ODE in Hermite-series form (`eq:ODE`):
$\frac{d}{dt} u_j = F_j(u)$ for $t \ge 0$. -/
@[expose]
def IsProjectedCorrODE {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℕ → ℝ) (p_star : ℕ)
    (u₀ : Fin k → ℝ) (u : ℝ → Fin k → ℝ) : Prop :=
  u 0 = u₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (corrForce A c p_star (u t)) (Set.Ici 0) t

/-- Logical characterization of `IsProjectedCorrODE`. -/
@[simp, grind =]
theorem isProjectedCorrODE_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {c : ℕ → ℝ} {p_star : ℕ}
    {u₀ : Fin k → ℝ} {u : ℝ → Fin k → ℝ} :
    IsProjectedCorrODE A c p_star u₀ u ↔
      u 0 = u₀ ∧ ∀ t ≥ (0 : ℝ), HasDerivWithinAt u (corrForce A c p_star (u t)) (Set.Ici 0) t :=
  Iff.rfl

end Dynamics

/-! ### Standing Assumptions and Ellipsoidal Domain -/

section Assumptions

/-- Ellipsoidal domain $D = \{ u \in \mathbb{R}^k : u^T A^{-1} u \le 1 \}$
(`eq:corr-loss` domain). -/
@[expose]
noncomputable def ellipsoidDomain {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Set (Fin k → ℝ) :=
  {u | dotProduct u (A⁻¹ *ᵥ u) ≤ 1}

/-- Membership characterization for `ellipsoidDomain`. -/
@[simp, grind =]
theorem mem_ellipsoidDomain_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) ℝ} {u : Fin k → ℝ} :
    u ∈ ellipsoidDomain A ↔ dotProduct u (A⁻¹ *ᵥ u) ≤ 1 :=
  Iff.rfl

/-- Assumption (`ass:inf-exp`): $p^* \ge 3$, or $p^* \ge 2$ and there is a higher-order component
$c_p \neq 0$ for some $p \ge 3$. -/
@[expose]
def AssumpInfExp (σ σ_star : ℝ → ℝ) (p_star : ℕ) : Prop :=
  HasInformationExponent σ_star p_star ∧
    (3 ≤ p_star ∨ (2 ≤ p_star ∧ ∃ p ≥ 3, corrCoeff σ σ_star p ≠ 0))

/-- Logical characterization of `AssumpInfExp`. -/
@[simp, grind =]
theorem assumpInfExp_iff (σ σ_star : ℝ → ℝ) (p_star : ℕ) :
    AssumpInfExp σ σ_star p_star ↔
      HasInformationExponent σ_star p_star ∧
        (3 ≤ p_star ∨ (2 ≤ p_star ∧ ∃ p ≥ 3, corrCoeff σ σ_star p ≠ 0)) :=
  Iff.rfl

/-- Positivity of the leading-mode correlation coefficient $c_{p^*} = a_{p^*} b_{p^*} > 0$
(Section 1.2). -/
@[expose]
def AssumpPosInitCoeff (σ σ_star : ℝ → ℝ) (p_star : ℕ) : Prop :=
  0 < corrCoeff σ σ_star p_star

/-- Logical characterization of `AssumpPosInitCoeff`. -/
@[simp, grind =]
theorem assumpPosInitCoeff_iff (σ σ_star : ℝ → ℝ) (p_star : ℕ) :
    AssumpPosInitCoeff σ σ_star p_star ↔ 0 < corrCoeff σ σ_star p_star :=
  Iff.rfl

/-- Assumption (`ass:hermite-coeff`): same-sign Hermite coefficients $c_p = a_p b_p \ge 0$ for all
$p \ge p^*$. -/
@[expose]
def AssumpHermiteCoeff (σ σ_star : ℝ → ℝ) (p_star : ℕ) : Prop :=
  ∀ p ≥ p_star, 0 ≤ corrCoeff σ σ_star p

/-- Logical characterization of `AssumpHermiteCoeff`. -/
@[simp, grind =]
theorem assumpHermiteCoeff_iff (σ σ_star : ℝ → ℝ) (p_star : ℕ) :
    AssumpHermiteCoeff σ σ_star p_star ↔ ∀ p ≥ p_star, 0 ≤ corrCoeff σ σ_star p :=
  Iff.rfl

/-- Assumption (`ass:series-convergence`): absolute convergence of
$\sum_{p \ge p^*} a_p b_p p \lambda_{\max}(A)^{p/2}$. -/
@[expose]
def AssumpSeriesConvergence (σ σ_star : ℝ → ℝ) (p_star : ℕ) (lam_max : ℝ) : Prop :=
  Summable fun r : ℕ ↦
    |corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ)| * lam_max ^ ((r + p_star : ℝ) / 2)

/-- Logical characterization of `AssumpSeriesConvergence`. -/
@[simp, grind =]
theorem assumpSeriesConvergence_iff (σ σ_star : ℝ → ℝ) (p_star : ℕ) (lam_max : ℝ) :
    AssumpSeriesConvergence σ σ_star p_star lam_max ↔
      Summable fun r : ℕ ↦
        |corrCoeff σ σ_star (r + p_star) * ((r + p_star : ℕ) : ℝ)| *
          lam_max ^ ((r + p_star : ℝ) / 2) :=
  Iff.rfl

/-- Assumption (`ass:index-vectors`): non-negative pairwise dot products
$\langle v_j, v_{j'} \rangle \ge 0$ for all $j, j' \in [k]$. -/
@[expose]
def AssumpIndexVectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (v : Fin k → E) : Prop :=
  ∀ j j' : Fin k, 0 ≤ ⟪v j, v j'⟫_ℝ

/-- Logical characterization of `AssumpIndexVectors`. -/
@[simp, grind =]
theorem assumpIndexVectors_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → E) :
    AssumpIndexVectors v ↔ ∀ j j' : Fin k, 0 ≤ ⟪v j, v j'⟫_ℝ :=
  Iff.rfl

/-- Assumption (`ass:equi-frame`): unit index vectors forming an equiangular frame with common
off-diagonal dot product $\beta \in [0, 1]$. -/
@[expose]
def IsEquiangularFrame {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ}
    (v : Fin k → E) (β : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ 1 ∧ (∀ j : Fin k, ‖v j‖ = 1) ∧ ∀ j j' : Fin k, j ≠ j' → ⟪v j, v j'⟫_ℝ = β

/-- Logical characterization of `IsEquiangularFrame`. -/
@[simp, grind =]
theorem isEquiangularFrame_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (v : Fin k → E) (β : ℝ) :
    IsEquiangularFrame v β ↔
      0 ≤ β ∧ β ≤ 1 ∧ (∀ j : Fin k, ‖v j‖ = 1) ∧ ∀ j j' : Fin k, j ≠ j' → ⟪v j, v j'⟫_ℝ = β :=
  Iff.rfl

/-- Non-vacuity witness: the normalized third Hermite activation $\sigma = \sigma^* = h_3$ with
standard basis index vectors in $\mathbb{R}^3$ jointly satisfies all standing assumptions
(`ass:inf-exp`, `AssumpPosInitCoeff`, `ass:hermite-coeff`, `ass:series-convergence`,
`ass:index-vectors`, and `ass:equi-frame` at $\beta = 0$). -/
theorem exists_joint_assumptions_witness :
    ∃ (σ σ_star : ℝ → ℝ) (p_star : ℕ) (v : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      AssumpInfExp σ σ_star p_star ∧
      AssumpPosInitCoeff σ σ_star p_star ∧
      AssumpHermiteCoeff σ σ_star p_star ∧
      AssumpSeriesConvergence σ σ_star p_star 1 ∧
      AssumpIndexVectors v ∧
      IsEquiangularFrame v 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  refine ⟨normHermite 3, normHermite 3, 3, fun j ↦ b j.castSucc, ?_⟩
  have hc : ∀ p, corrCoeff (normHermite 3) (normHermite 3) p = if p = 3 then 1 else 0 := fun p ↦ by
    rw [corrCoeff_apply]
    by_cases hp : p = 3 <;> simp [hp, Ne.symm]
  have hon := b.orthonormal
  refine ⟨⟨hasInformationExponent_normHermite (by omega), Or.inl (by omega)⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro p hp
    rw [hc p]
    split_ifs <;> norm_num
  · rw [assumpSeriesConvergence_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_
    have hr0 : r ≠ 0 := Finset.notMem_singleton.mp hr
    simp [hr0]
  · intro j j'
    by_cases hjj' : j = j'
    · subst hjj'; simp [hon.1]
    · have hne : j.castSucc ≠ j'.castSucc := fun h ↦
        hjj' (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hon.2 hne]
  · refine ⟨le_rfl, zero_le_one, fun j ↦ hon.1 _, fun j j' hjj' ↦ ?_⟩
    have hne : j.castSucc ≠ j'.castSucc := fun h ↦
      hjj' (Fin.ext (by simpa using congrArg Fin.val h))
    exact hon.2 hne

end Assumptions

end Papers.arxiv_2411_08798
