module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basil M. Idrees, Shivangi Dubey Sharma,
   Ketan Rajawat, "Analysis of Decentralized Stochastic Successive Convex Approximation for
   composite non-convex problems", arXiv:2405.07100 (v2), https://arxiv.org/abs/2405.07100.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07100.Network
public import Papers.arxiv_2405_07100.StochasticOracle
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Analysis.Convex.Strong

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# D-MSSCA Surrogates, Algorithm Trajectory, Stationary Gap, and Sequence Lemma

Surrogate assumptions `A5`–`A6`, strongly convex subproblem existence, uniqueness, and
measurability, the recursive D-MSSCA iterate trajectory, optimality subgradients, error
sequences `(θ^t, δ^t, φ^t, υ^t, ε^t, Δ^T)`, mean-squared stationary gap, uniform random
output, and Lemma 5 (`seq_bnd_zero`, `seq_bnd_one`, `seq_bnd_range`) for *Analysis of
Decentralized Stochastic Successive Convex Approximation for composite non-convex problems*
(`arXiv:2405.07100v2`).

## Main declarations

* `IsSurrogateDiff`, `IsTangentMatching`, `IsStronglyConvexSurrogate`, `IsSmoothSurrogate`,
  `IsSurrogateMeasurable`, `proxLinearSurrogate`: surrogate assumptions `A5`–`A6` and canonical
  prox-linear surrogate.
* `surrogateTilde`, `initBatchSurrogate`, `argminOn`, `measurable_argminOn`: modified surrogate
  objectives and strongly convex constrained subproblem minimizer.
* `DMsscaMethod`, `DMsscaIterate`, `dmsscaTraj`, `xIter`, `xHatIter`, `zIter`, `yIter`,
  `dmsscaTraj_measurable`, `dmsscaTraj_memLp`: Algorithm 1 trajectory, feasibility,
  `ℋ_k`-measurability, and `L²(P)` square-integrability under `A1`–`A7`.
* `wHatIter`, `wHatIter_mem_subdifferential`, `thetaSeq`, `deltaVec`, `phiSeq`, `upsilonSeq`,
  `epsilonSeq`, `avgIterateProgress`, `meanSquaredStationaryGap`, `uniformIndexMeasure`,
  `uniformOutput`: error sequences and stationary gap `(opt)`.
* `seq_bnd_zero`, `seq_bnd_one`, `seq_bnd_range`: Lemma 5 geometric recurrence bounds.

## Source correspondence

* Algorithm 1: `surrogateTilde`, `initBatchSurrogate`, `dmsscaTraj`, `xIter`, `xHatIter`,
  `zIter`, `yIter`, `wHatIter`, `uniformOutput`.
* Standing assumptions `A5`–`A6`: `IsTangentMatching`, `IsStronglyConvexSurrogate`.
* Mean-squared stationary gap `(opt)` and Lemma 5: `meanSquaredStationaryGap`,
  `seq_bnd_zero`, `seq_bnd_one`, `seq_bnd_range`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_07100

/-! ### 5. Surrogate Assumptions `A5`–`A6` and Subproblem Well-Posedness -/

section SurrogatesAndArgmin

/-- Fréchet differentiability of each local surrogate `y ↦ \hat{f}_i(y, x, ξ)`. -/
def IsSurrogateDiff {Ξ : Type*} {n d : ℕ}
    (fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ)
    (gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d) : Prop :=
  ∀ i x ξ y, HasFDerivAt (fun z ↦ fHat i z x ξ) (innerSL ℝ (gradFHat i y x ξ)) y

/-- Assumption `A5` (`assm:tangent`): tangent matching
`\nabla \hat{f}_i(x, x, ξ) = \nabla f_i(x, ξ)`. -/
def IsTangentMatching {Ξ : Type*} {n d : ℕ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d)
    (gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d) : Prop :=
  ∀ i x ξ, gradFHat i x x ξ = gradF i x ξ

/-- Assumption `A6` (`assm:muconvex`): `μ`-strong convexity (`μ > 0`) of each surrogate
`y ↦ \hat{f}_i(y, x, ξ)` on `ℝ^d`. -/
def IsStronglyConvexSurrogate {Ξ : Type*} {n d : ℕ} (μ : ℝ)
    (fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ) : Prop :=
  0 < μ ∧ ∀ i x ξ, StrongConvexOn Set.univ μ (fun y ↦ fHat i y x ξ)

/-- Lipschitz smoothness of surrogate gradients in the optimization variable `y`. -/
def IsSmoothSurrogate {Ξ : Type*} {n d : ℕ} (LHat : ℝ)
    (gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d) : Prop :=
  0 ≤ LHat ∧ ∀ i x ξ y₁ y₂, ‖gradFHat i y₁ x ξ - gradFHat i y₂ x ξ‖ ≤ LHat * ‖y₁ - y₂‖

/-- Joint measurability of surrogate functions and gradients. -/
def IsSurrogateMeasurable {Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ}
    (fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ)
    (gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d) : Prop :=
  (∀ i y, Measurable fun p : StateSpace d × Ξ ↦ fHat i y p.1 p.2) ∧
    ∀ i, Measurable fun p : (StateSpace d × StateSpace d) × Ξ ↦ gradFHat i p.1.1 p.1.2 p.2

/-- Canonical prox-linear surrogate
`\hat{f}_i(y, x, ξ) = f_i(x, ξ) + ⟪\nabla f_i(x, ξ), y - x⟫ + (\mu/2)‖y - x‖^2`. -/
def proxLinearSurrogate {Ξ : Type*} {n d : ℕ} (f : Fin n → StateSpace d → Ξ → ℝ)
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d) (μ : ℝ) (i : Fin n)
    (y x : StateSpace d) (ξ : Ξ) : ℝ :=
  f i x ξ + ⟪gradF i x ξ, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2

/-- Gradient of `proxLinearSurrogate` in the optimization variable `y`. -/
def proxLinearSurrogateGrad {Ξ : Type*} {n d : ℕ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d) (μ : ℝ) (i : Fin n)
    (y x : StateSpace d) (ξ : Ξ) : StateSpace d :=
  gradF i x ξ + μ • (y - x)

private lemma hasFDerivAt_inner_sub {d : ℕ} (v x y : StateSpace d) :
    HasFDerivAt (fun z : StateSpace d ↦ ⟪v, z - x⟫_ℝ) (innerSL ℝ v) y := by
  have h : HasFDerivAt (fun z : StateSpace d ↦ ⟪v, z⟫_ℝ - ⟪v, x⟫_ℝ) (innerSL ℝ v) y :=
    ((innerSL ℝ v).hasFDerivAt).sub_const ⟪v, x⟫_ℝ
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [inner_sub_right])

private lemma hasFDerivAt_norm_sq_sub {d : ℕ} (x y : StateSpace d) :
    HasFDerivAt (fun z : StateSpace d ↦ ‖z - x‖ ^ 2) ((2 : ℝ) • innerSL ℝ (y - x)) y := by
  have hsub : HasFDerivAt (fun z : StateSpace d ↦ z - x) (ContinuousLinearMap.id ℝ _) y :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := StateSpace d) y).sub_const x
  refine ((hasStrictFDerivAt_norm_sq (y - x)).hasFDerivAt.comp y hsub).congr_fderiv ?_
  ext v; simp

theorem isSurrogateDiff_proxLinearSurrogate {Ξ : Type*} {n d : ℕ}
    (f : Fin n → StateSpace d → Ξ → ℝ) (gradF : Fin n → StateSpace d → Ξ → StateSpace d)
    (μ : ℝ) :
    IsSurrogateDiff (proxLinearSurrogate f gradF μ) (proxLinearSurrogateGrad gradF μ) := by
  intro i x ξ y
  have h1 : HasFDerivAt (fun _ : StateSpace d ↦ f i x ξ) 0 y := hasFDerivAt_const (𝕜 := ℝ) _ _
  have h2 := hasFDerivAt_inner_sub (gradF i x ξ) x y
  have h3 : HasFDerivAt (fun z : StateSpace d ↦ μ / 2 * ‖z - x‖ ^ 2)
      (innerSL ℝ (μ • (y - x))) y :=
    ((hasFDerivAt_norm_sq_sub x y).const_mul (μ / 2)).congr_fderiv (by ext v; simp; ring)
  exact ((h1.add h2).add h3).congr_fderiv (by ext v; simp [proxLinearSurrogateGrad])

theorem isTangentMatching_proxLinearSurrogate {Ξ : Type*} {n d : ℕ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d) (μ : ℝ) :
    IsTangentMatching gradF (proxLinearSurrogateGrad gradF μ) := fun _ _ _ ↦ by
  simp [proxLinearSurrogateGrad]

theorem isStronglyConvexSurrogate_proxLinearSurrogate {Ξ : Type*} {n d : ℕ}
    (f : Fin n → StateSpace d → Ξ → ℝ) (gradF : Fin n → StateSpace d → Ξ → StateSpace d)
    {μ : ℝ} (hμ : 0 < μ) :
    IsStronglyConvexSurrogate μ (proxLinearSurrogate f gradF μ) := by
  refine ⟨hμ, fun i x ξ ↦ ?_⟩
  rw [strongConvexOn_iff_convex]
  have haff : (fun y : StateSpace d ↦ proxLinearSurrogate f gradF μ i y x ξ - μ / 2 * ‖y‖ ^ 2) =
      fun y ↦ (f i x ξ - ⟪gradF i x ξ, x⟫_ℝ + μ / 2 * ‖x‖ ^ 2) +
        ⟪gradF i x ξ - μ • x, y⟫_ℝ := by
    ext y
    simp only [proxLinearSurrogate, norm_sub_sq_real, inner_sub_right, inner_sub_left,
      real_inner_smul_left, real_inner_comm x y]; ring
  rw [haff]
  exact (convexOn_const _ convex_univ).add
    ((innerSL ℝ (gradF i x ξ - μ • x)).toLinearMap.convexOn convex_univ)

theorem isSmoothSurrogate_proxLinearSurrogate {Ξ : Type*} {n d : ℕ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsSmoothSurrogate μ (proxLinearSurrogateGrad gradF μ) := ⟨hμ, fun i x ξ y₁ y₂ ↦ by
  simp [proxLinearSurrogateGrad, ← smul_sub, norm_smul, Real.norm_of_nonneg hμ]⟩

theorem isSurrogateMeasurable_proxLinearSurrogate {Ξ : Type*} [MeasurableSpace Ξ] {n d : ℕ}
    {f : Fin n → StateSpace d → Ξ → ℝ} {gradF : Fin n → StateSpace d → Ξ → StateSpace d}
    {μ : ℝ} (hMeas : IsStochasticOracleMeasurable f gradF) :
    IsSurrogateMeasurable (proxLinearSurrogate f gradF μ) (proxLinearSurrogateGrad gradF μ) :=
  ⟨fun i _ ↦ ((hMeas.1 i).add (continuous_inner.measurable2 (hMeas.2 i)
      (measurable_const.sub measurable_fst))).add
      (((measurable_const.sub measurable_fst).norm.pow_const 2).const_mul (μ / 2)),
   fun i ↦ ((hMeas.2 i).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
      (((measurable_fst.comp measurable_fst).sub
        (measurable_snd.comp measurable_fst)).const_smul μ)⟩

/-- Modified SCA surrogate
`\tilde{f}_i(y, x, ξ) = \hat{f}_i(y, x, ξ) + (1 - β)⟪zPrev - ∇f_i(xPrev, ξ), y - x⟫`. -/
def surrogateTilde {Ξ : Type*} {n d : ℕ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d)
    (fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ)
    (β : ℝ) (i : Fin n) (y x xPrev zPrev : StateSpace d) (ξ : Ξ) : ℝ :=
  fHat i y x ξ + (1 - β) * ⟪zPrev - gradF i xPrev ξ, y - x⟫_ℝ

/-- Gradient of `surrogateTilde` in the optimization variable `y`. -/
def surrogateTildeGrad {Ξ : Type*} {n d : ℕ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d)
    (gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d)
    (β : ℝ) (i : Fin n) (y x xPrev zPrev : StateSpace d) (ξ : Ξ) : StateSpace d :=
  gradFHat i y x ξ + (1 - β) • (zPrev - gradF i xPrev ξ)

theorem hasFDerivAt_surrogateTilde {Ξ : Type*} {n d : ℕ}
    {gradF : Fin n → StateSpace d → Ξ → StateSpace d}
    {fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ}
    {gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d}
    (hDiff : IsSurrogateDiff fHat gradFHat) (β : ℝ) (i : Fin n)
    (x xPrev zPrev : StateSpace d) (ξ : Ξ) (y : StateSpace d) :
    HasFDerivAt (fun z ↦ surrogateTilde gradF fHat β i z x xPrev zPrev ξ)
      (innerSL ℝ (surrogateTildeGrad gradF gradFHat β i y x xPrev zPrev ξ)) y := by
  have hlin : HasFDerivAt (fun z : StateSpace d ↦ (1 - β) * ⟪zPrev - gradF i xPrev ξ, z - x⟫_ℝ)
      (innerSL ℝ ((1 - β) • (zPrev - gradF i xPrev ξ))) y :=
    ((hasFDerivAt_inner_sub (zPrev - gradF i xPrev ξ) x y).const_mul (1 - β)).congr_fderiv
      (by ext v; simp)
  exact ((hDiff i x ξ y).add hlin).congr_fderiv (by ext v; simp [surrogateTildeGrad])

theorem surrogateTildeGrad_self {Ξ : Type*} {n d : ℕ}
    {gradF : Fin n → StateSpace d → Ξ → StateSpace d}
    {gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d}
    (hTan : IsTangentMatching gradF gradFHat) (β : ℝ) (i : Fin n)
    (x xPrev zPrev : StateSpace d) (ξ : Ξ) :
    surrogateTildeGrad gradF gradFHat β i x x xPrev zPrev ξ =
      gradF i x ξ + (1 - β) • (zPrev - gradF i xPrev ξ) := by
  rw [surrogateTildeGrad, hTan i x ξ]

private lemma convexOn_inner_sub {d : ℕ} (v x : StateSpace d) :
    ConvexOn ℝ Set.univ fun y ↦ ⟪v, y - x⟫_ℝ := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  have hsub : (a • y₁ + b • y₂) - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc (a • y₁ + b • y₂) - x = (a • y₁ + b • y₂) - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by module
  dsimp only; rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]; rfl

theorem strongConvexOn_add_convexOn {d : ℕ} {s : Set (StateSpace d)} {μ : ℝ}
    {φ ψ : StateSpace d → ℝ} (hφ : StrongConvexOn s μ φ) (hψ : ConvexOn ℝ s ψ) :
    StrongConvexOn s μ (fun y ↦ φ y + ψ y) := by
  refine ⟨hφ.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 := hφ.2 hx hy ha hb hab; have h2 := hψ.2 hx hy ha hb hab
  dsimp only at h1 h2 ⊢; simp only [smul_eq_mul] at h1 h2 ⊢; linarith

theorem strongConvexOn_surrogateTilde {Ξ : Type*} {n d : ℕ} {μ : ℝ}
    (gradF : Fin n → StateSpace d → Ξ → StateSpace d)
    {fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ}
    (hSC : IsStronglyConvexSurrogate μ fHat) (β : ℝ) (i : Fin n)
    (x xPrev zPrev : StateSpace d) (ξ : Ξ) :
    StrongConvexOn Set.univ μ (fun y ↦ surrogateTilde gradF fHat β i y x xPrev zPrev ξ) :=
  strongConvexOn_add_convexOn (hSC.2 i x ξ) (by
    simpa [real_inner_smul_left] using convexOn_inner_sub ((1 - β) • (zPrev - gradF i xPrev ξ)) x)

/-- Initial minibatch surrogate averaged over the `b₀` initial draws `ξ_i^{1,r}`. -/
def initBatchSurrogate {Ξ : Type*} {n d b₀ : ℕ}
    (fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ)
    (i : Fin n) (y xInit : StateSpace d) (ξBatch : Fin b₀ → Ξ) : ℝ :=
  (b₀ : ℝ)⁻¹ * ∑ r : Fin b₀, fHat i y xInit (ξBatch r)

/-- Gradient of `initBatchSurrogate` in the optimization variable `y`. -/
def initBatchSurrogateGrad {Ξ : Type*} {n d b₀ : ℕ}
    (gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d)
    (i : Fin n) (y xInit : StateSpace d) (ξBatch : Fin b₀ → Ξ) : StateSpace d :=
  (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, gradFHat i y xInit (ξBatch r)

theorem hasFDerivAt_initBatchSurrogate {Ξ : Type*} {n d b₀ : ℕ}
    {fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ}
    {gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d}
    (hDiff : IsSurrogateDiff fHat gradFHat) (i : Fin n) (xInit : StateSpace d)
    (ξBatch : Fin b₀ → Ξ) (y : StateSpace d) :
    HasFDerivAt (fun z ↦ initBatchSurrogate fHat i z xInit ξBatch)
      (innerSL ℝ (initBatchSurrogateGrad gradFHat i y xInit ξBatch)) y := by
  have hsum : HasFDerivAt (fun z ↦ ∑ r ∈ Finset.univ, fHat i z xInit (ξBatch r))
      (∑ r ∈ Finset.univ, innerSL ℝ (gradFHat i y xInit (ξBatch r))) y :=
    HasFDerivAt.fun_sum fun r _ ↦ hDiff i xInit (ξBatch r) y
  exact (hsum.const_mul (b₀ : ℝ)⁻¹).congr_fderiv (by ext v; simp [initBatchSurrogateGrad])

theorem initBatchSurrogateGrad_self {Ξ : Type*} {n d b₀ : ℕ}
    {gradF : Fin n → StateSpace d → Ξ → StateSpace d}
    {gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d}
    (hTan : IsTangentMatching gradF gradFHat) (i : Fin n) (xInit : StateSpace d)
    (ξBatch : Fin b₀ → Ξ) :
    initBatchSurrogateGrad gradFHat i xInit xInit ξBatch =
      (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, gradF i xInit (ξBatch r) := by
  simp [initBatchSurrogateGrad, hTan i xInit]

theorem strongConvexOn_initBatchSurrogate {Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀] {μ : ℝ}
    {fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ}
    (hSC : IsStronglyConvexSurrogate μ fHat) (i : Fin n) (xInit : StateSpace d)
    (ξBatch : Fin b₀ → Ξ) :
    StrongConvexOn Set.univ μ (fun y ↦ initBatchSurrogate fHat i y xInit ξBatch) := by
  have hb0 : (b₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b₀)
  rw [strongConvexOn_iff_convex]
  have hEq : (fun y : StateSpace d ↦ initBatchSurrogate fHat i y xInit ξBatch - μ / 2 * ‖y‖ ^ 2) =
      fun y ↦ (b₀ : ℝ)⁻¹ * ∑ r : Fin b₀, (fHat i y xInit (ξBatch r) - μ / 2 * ‖y‖ ^ 2) := by
    ext y; simp only [initBatchSurrogate, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rw [hEq]
  refine ConvexOn.smul (by positivity) ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  simpa [smul_eq_mul] using (strongConvexOn_iff_convex.mp (hSC.2 i xInit (ξBatch r))).2
    (mem_univ x) (mem_univ y) ha hb hab

/-- Canonical minimizer of `Φ` over a set `X ⊆ ℝ^d` (defaults to `0` when no minimizer exists). -/
def argminOn {d : ℕ} (Φ : StateSpace d → ℝ) (X : Set (StateSpace d)) : StateSpace d := by
  classical exact if h : ∃ x₀ ∈ X, IsMinOn Φ X x₀ then Classical.choose h else 0

theorem argminOn_mem {d : ℕ} {Φ : StateSpace d → ℝ} {X : Set (StateSpace d)}
    (hex : ∃ x₀ ∈ X, IsMinOn Φ X x₀) : argminOn Φ X ∈ X := by
  classical simpa [argminOn, hex] using (Classical.choose_spec hex).1

theorem argminOn_isMinOn {d : ℕ} {Φ : StateSpace d → ℝ} {X : Set (StateSpace d)}
    (hex : ∃ x₀ ∈ X, IsMinOn Φ X x₀) : IsMinOn Φ X (argminOn Φ X) := by
  classical simpa [argminOn, hex] using (Classical.choose_spec hex).2

private lemma unit_secant_mem_closedBall {d : ℕ} {x₀ y : StateSpace d} (hy : 1 < ‖y - x₀‖) :
    let t := ‖y - x₀‖⁻¹
    0 < t ∧ t < 1 ∧ (1 - t) • x₀ + t • y ∈ closedBall x₀ 1 := by
  have hnpos : 0 < ‖y - x₀‖ := lt_trans zero_lt_one hy
  refine ⟨inv_pos.mpr hnpos, inv_lt_one_of_one_lt₀ hy, ?_⟩
  have hzx : ((1 - ‖y - x₀‖⁻¹) • x₀ + ‖y - x₀‖⁻¹ • y) - x₀ = ‖y - x₀‖⁻¹ • (y - x₀) := by module
  rw [mem_closedBall_iff_norm, hzx, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le),
    inv_mul_cancel₀ hnpos.ne']

theorem continuous_linear_minorant_of_convexOn {d : ℕ} {h : StateSpace d → ℝ}
    (hh : ConvexOn ℝ Set.univ h) (x₀ : StateSpace d) :
    ∃ C ≥ 0, ∀ y : StateSpace d, -C * (1 + ‖y - x₀‖) ≤ h y - h x₀ := by
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_closedBall x₀ 1).exists_isMinOn
    ⟨x₀, mem_closedBall_self zero_le_one⟩ (continuous_of_convexOn_univ hh).continuousOn
  let C : ℝ := max 0 (h x₀ - h z₀)
  refine ⟨C, le_max_left _ _, fun y ↦ ?_⟩
  have hCz : h x₀ - h z₀ ≤ C := le_max_right _ _; have hC0 : 0 ≤ C := le_max_left _ _
  by_cases hy : ‖y - x₀‖ ≤ 1
  · have hyb : h z₀ ≤ h y := hz₀ (mem_closedBall_iff_norm.mpr hy); nlinarith [norm_nonneg (y - x₀)]
  · push Not at hy
    have hnpos : 0 < ‖y - x₀‖ := lt_trans zero_lt_one hy
    obtain ⟨ht0, ht1, hzb⟩ := unit_secant_mem_closedBall hy
    have hconv := hh.2 (mem_univ x₀) (mem_univ y) (sub_nonneg.mpr ht1.le) ht0.le
      (sub_add_cancel 1 ‖y - x₀‖⁻¹)
    have hbz : h z₀ ≤ h ((1 - ‖y - x₀‖⁻¹) • x₀ + ‖y - x₀‖⁻¹ • y) := hz₀ hzb
    have hprod : -C ≤ ‖y - x₀‖⁻¹ * (h y - h x₀) := by simp only [smul_eq_mul] at hconv; linarith
    have hmul := mul_le_mul_of_nonneg_left hprod hnpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul] at hmul
    nlinarith [mul_nonneg hC0 (show (0 : ℝ) ≤ 1 by norm_num)]

theorem strongConvexOn_sub_le_of_isMinOn {d : ℕ} {X : Set (StateSpace d)}
    {Φ : StateSpace d → ℝ} {μ : ℝ} {xStar y : StateSpace d} (hXconv : Convex ℝ X)
    (hSC : StrongConvexOn X μ Φ) (hx : xStar ∈ X) (hmin : IsMinOn Φ X xStar) (hy : y ∈ X) :
    Φ xStar + μ / 2 * ‖y - xStar‖ ^ 2 ≤ Φ y := by
  have hIoo : ∀ t ∈ Ioo (0 : ℝ) 1, Φ xStar + μ / 2 * (1 - t) * ‖y - xStar‖ ^ 2 ≤ Φ y := by
    intro t ht
    have hminz : Φ xStar ≤ Φ ((1 - t) • xStar + t • y) :=
      hmin (hXconv hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t))
    have hsc := hSC.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [norm_sub_rev xStar y] at hsc; simp only [smul_eq_mul] at hsc
    exact le_of_mul_le_mul_left (by linarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ Φ xStar + μ / 2 * (1 - t) * ‖y - xStar‖ ^ 2) (𝓝[>] 0)
      (𝓝 (Φ xStar + μ / 2 * (1 - 0) * ‖y - xStar‖ ^ 2)) :=
    (by fun_prop : Continuous _).continuousWithinAt
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hIoo)

theorem existsUnique_isMinOn_of_strongConvexOn {d : ℕ} {X : Set (StateSpace d)}
    {Φ : StateSpace d → ℝ} {μ : ℝ} (hXne : X.Nonempty) (hXc : IsClosed X)
    (hXconv : Convex ℝ X) (hcont : Continuous Φ) (hμ : 0 < μ)
    (hSC : StrongConvexOn X μ Φ) : ∃! xStar ∈ X, IsMinOn Φ X xStar := by
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨z₀, _, hz₀⟩ := ((isCompact_closedBall x₀ 1).inter_left hXc).exists_isMinOn
    ⟨x₀, hx₀, mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  let R : ℝ := max 1 (1 + 2 * max 0 (Φ x₀ - Φ z₀) / μ)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR2 : 1 + 2 * max 0 (Φ x₀ - Φ z₀) / μ ≤ R := le_max_right _ _
  obtain ⟨xStar, hxStarK, hxStarMin⟩ := ((isCompact_closedBall x₀ R).inter_left hXc).exists_isMinOn
    ⟨x₀, hx₀, mem_closedBall_self (zero_le_one.trans hR1)⟩ hcont.continuousOn
  have hxMin : IsMinOn Φ X xStar := fun x hx ↦ by
    by_cases hxR : x ∈ closedBall x₀ R
    · exact hxStarMin ⟨hx, hxR⟩
    · rw [mem_closedBall_iff_norm, not_le] at hxR
      have hgt1 : 1 < ‖x - x₀‖ := lt_of_le_of_lt hR1 hxR
      have hnpos : 0 < ‖x - x₀‖ := lt_trans zero_lt_one hgt1
      let t : ℝ := ‖x - x₀‖⁻¹
      obtain ⟨ht0, ht1, hzb⟩ := unit_secant_mem_closedBall hgt1
      have hbz : Φ z₀ ≤ Φ ((1 - t) • x₀ + t • x) :=
        hz₀ ⟨hXconv hx₀ hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t), hzb⟩
      have hsc := hSC.2 hx₀ hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      rw [norm_sub_rev x₀ x] at hsc; simp only [smul_eq_mul] at hsc
      have hmul : ‖x - x₀‖ * Φ z₀ ≤ ‖x - x₀‖ * ((1 - t) * Φ x₀ + t * Φ x -
          (1 - t) * t * (μ / 2 * ‖x - x₀‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbz.trans hsc) hnpos.le
      have hnt : ‖x - x₀‖ * t = 1 := mul_inv_cancel₀ hnpos.ne'
      have hc1 : ‖x - x₀‖ * ((1 - t) * Φ x₀) = (‖x - x₀‖ - 1) * Φ x₀ :=
        calc _ = (‖x - x₀‖ - ‖x - x₀‖ * t) * Φ x₀ := by ring
          _ = (‖x - x₀‖ - 1) * Φ x₀ := by rw [hnt]
      have hc2 : ‖x - x₀‖ * (t * Φ x) = Φ x :=
        calc _ = (‖x - x₀‖ * t) * Φ x := by ring
          _ = Φ x := by rw [hnt, one_mul]
      have hc3 : ‖x - x₀‖ * ((1 - t) * t * (μ / 2 * ‖x - x₀‖ ^ 2)) =
          ‖x - x₀‖ * (μ / 2 * (‖x - x₀‖ - 1)) :=
        calc _ = (‖x - x₀‖ * t) * (‖x - x₀‖ - ‖x - x₀‖ * t) * (μ / 2 * ‖x - x₀‖) := by ring
          _ = ‖x - x₀‖ * (μ / 2 * (‖x - x₀‖ - 1)) := by rw [hnt, one_mul]; ring
      have hlin : ‖x - x₀‖ * (μ / 2 * (‖x - x₀‖ - 1) - (Φ x₀ - Φ z₀)) ≤ Φ x - Φ x₀ := by
        rw [mul_sub, mul_add, hc1, hc2, hc3] at hmul; linarith
      have h1 : 2 * max 0 (Φ x₀ - Φ z₀) ≤ μ * (R - 1) := by
        have hle := mul_le_mul_of_nonneg_left
          (show 2 * max 0 (Φ x₀ - Φ z₀) / μ ≤ R - 1 by linarith) hμ.le
        rwa [mul_div_cancel₀ _ hμ.ne'] at hle
      have hpos : 0 ≤ μ / 2 * (‖x - x₀‖ - 1) - (Φ x₀ - Φ z₀) := by
        nlinarith [le_max_right (0 : ℝ) (Φ x₀ - Φ z₀)]
      exact (hxStarMin ⟨hx₀, mem_closedBall_self (zero_le_one.trans hR1)⟩).trans
        (by nlinarith [mul_nonneg hnpos.le hpos])
  refine ⟨xStar, ⟨hxStarK.1, hxMin⟩, fun y ⟨hyX, hyMin⟩ ↦ ?_⟩
  have h1 := strongConvexOn_sub_le_of_isMinOn hXconv hSC hxStarK.1 hxMin hyX
  have h2 : Φ y ≤ Φ xStar := hyMin hxStarK.1
  have hle0 : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))))

theorem argminOn_eq_of_isMinOn {d : ℕ} {X : Set (StateSpace d)} {Φ : StateSpace d → ℝ} {μ : ℝ}
    (hXc : IsClosed X) (hXconv : Convex ℝ X) (hcont : Continuous Φ) (hμ : 0 < μ)
    (hSC : StrongConvexOn X μ Φ) {y : StateSpace d} (hyX : y ∈ X) (hyMin : IsMinOn Φ X y) :
    argminOn Φ X = y := by
  obtain ⟨xStar, _, hxUniq⟩ :=
    existsUnique_isMinOn_of_strongConvexOn ⟨y, hyX⟩ hXc hXconv hcont hμ hSC
  have hex : ∃ x₀ ∈ X, IsMinOn Φ X x₀ := ⟨y, hyX, hyMin⟩
  exact (hxUniq _ ⟨argminOn_mem hex, argminOn_isMinOn hex⟩).trans (hxUniq _ ⟨hyX, hyMin⟩).symm

private def minIdxFin (f : ℕ → ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => let k := minIdxFin f n; if f (n + 1) < f k then n + 1 else k

private lemma minIdxFin_le (f : ℕ → ℝ) (n : ℕ) : f (minIdxFin f n) ≤ f n ∧
    ∀ j ≤ n, f (minIdxFin f n) ≤ f j := by
  induction n with
  | zero => exact ⟨le_rfl, fun j hj ↦ by rw [Nat.le_zero.mp hj]; rfl⟩
  | succ n ih =>
    dsimp [minIdxFin]; split_ifs with h
    · refine ⟨le_rfl, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj' | rfl
      · exact h.le.trans (ih.2 j (Nat.lt_succ_iff.mp hj'))
      · exact le_rfl
    · refine ⟨not_lt.mp h, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj' | rfl
      · exact ih.2 j (Nat.lt_succ_iff.mp hj')
      · exact not_lt.mp h

private lemma measurable_minIdxFin {Ω : Type*} [MeasurableSpace Ω] {g : Ω → ℕ → ℝ}
    (hg : ∀ j : ℕ, Measurable fun ω ↦ g ω j) (N : ℕ) : Measurable fun ω ↦ minIdxFin (g ω) N := by
  induction N with
  | zero => exact measurable_const
  | succ N ih =>
    have hcomp : Measurable fun ω ↦ g ω (minIdxFin (g ω) N) := fun s hs ↦ by
      have hset : (fun ω ↦ g ω (minIdxFin (g ω) N)) ⁻¹' s =
          ⋃ k : ℕ, ((fun ω ↦ minIdxFin (g ω) N) ⁻¹' {k} ∩ (fun ω ↦ g ω k) ⁻¹' s) := by ext ω; simp
      rw [hset]; exact MeasurableSet.iUnion fun k ↦ (ih (measurableSet_singleton k)).inter (hg k hs)
    exact Measurable.ite (measurableSet_lt (hg (N + 1)) hcomp) measurable_const ih

private lemma continuous_at_ball_sq_bound {d : ℕ} {X : Set (StateSpace d)}
    {Φ : StateSpace d → ℝ} {μ : ℝ} (hXconv : Convex ℝ X)
    (hΦ_sc : StrongConvexOn X μ Φ) (hμ : 0 < μ) {xStar y z : StateSpace d}
    (hxStar : xStar ∈ X) (hxMin : IsMinOn Φ X xStar) (hz : z ∈ X)
    {ε δ : ℝ} (hε : 0 < ε) (hle : Φ z ≤ Φ y)
    (hδ : dist y xStar < δ) (hΦδ : ∀ ⦃w⦄, dist w xStar < δ → dist (Φ w) (Φ xStar) < μ / 2 * ε ^ 2) :
    dist z xStar < ε := by
  have hmin_le := strongConvexOn_sub_le_of_isMinOn hXconv hΦ_sc hxStar hxMin hz
  have hlt_eps : Φ y - Φ xStar < μ / 2 * ε ^ 2 := by
    have h1 := hΦδ hδ; rw [Real.dist_eq] at h1; exact lt_of_le_of_lt (le_abs_self _) h1
  have hmul : μ / 2 * ‖z - xStar‖ ^ 2 < μ / 2 * ε ^ 2 := by linarith
  have hsq_lt : ‖z - xStar‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hmul (by positivity)
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq_lt

theorem measurable_argminOn {Ω : Type*} {d : ℕ} {m : MeasurableSpace Ω}
    {X : Set (StateSpace d)} {Φ : Ω → StateSpace d → ℝ} {μ : ℝ} (hXne : X.Nonempty)
    (hXc : IsClosed X) (hXconv : Convex ℝ X) (hμ : 0 < μ)
    (hΦ_cont : ∀ ω, Continuous (Φ ω)) (hΦ_sc : ∀ ω, StrongConvexOn X μ (Φ ω))
    (hΦ_meas : ∀ x ∈ X, Measurable[m] fun ω ↦ Φ ω x) :
    Measurable[m] fun ω ↦ argminOn (Φ ω) X := by
  obtain ⟨D, hDcount, hDX, hDdense⟩ := TopologicalSpace.exists_countable_dense_subset X
  obtain ⟨x₀, hx₀⟩ := hXne
  have hDne : D.Nonempty := by
    by_contra hDe; rw [Set.not_nonempty_iff_eq_empty] at hDe
    have hmt : x₀ ∈ closure (∅ : Set (StateSpace d)) := hDe ▸ hDdense hx₀; simp at hmt
  obtain ⟨e, he⟩ := hDcount.exists_eq_range hDne
  have heX : ∀ j : ℕ, e j ∈ X := fun j ↦ hDX (he ▸ Set.mem_range_self j)
  let xApprox : ℕ → Ω → StateSpace d := fun N ω ↦ e (minIdxFin (fun j ↦ Φ ω (e j)) N)
  have hxApprox_meas : ∀ N : ℕ, Measurable[m] (xApprox N) := fun N ↦
    @Measurable.comp Ω ℕ (StateSpace d) m ⊤ _ e _ measurable_from_top
      (@measurable_minIdxFin Ω m (fun ω j ↦ Φ ω (e j)) (fun j ↦ hΦ_meas (e j) (heX j)) N)
  have hlim : Tendsto xApprox atTop (𝓝 fun ω ↦ argminOn (Φ ω) X) := by
    rw [tendsto_pi_nhds]; intro ω
    have hex := (existsUnique_isMinOn_of_strongConvexOn ⟨x₀, hx₀⟩ hXc hXconv (hΦ_cont ω) hμ
      (hΦ_sc ω)).exists
    let xStar := argminOn (Φ ω) X
    have hxStarX : xStar ∈ X := argminOn_mem hex
    have hxStarMin : IsMinOn (Φ ω) X xStar := argminOn_isMinOn hex
    rw [Metric.tendsto_atTop]; intro ε hε
    have hxCl : xStar ∈ closure (Set.range e) := by simpa [he] using hDdense hxStarX
    obtain ⟨δ, hδ, hΦδ⟩ := (Metric.continuousAt_iff.mp (hΦ_cont ω).continuousAt)
      (μ / 2 * ε ^ 2) (by positivity)
    obtain ⟨y, ⟨j₀, rfl⟩, hyDist⟩ := Metric.mem_closure_iff.mp hxCl δ hδ
    refine ⟨j₀, fun N hN ↦ continuous_at_ball_sq_bound hXconv (hΦ_sc ω) hμ
      hxStarX hxStarMin (heX _) hε ((minIdxFin_le (fun j ↦ Φ ω (e j)) N).2 j₀ hN)
      (by simpa [dist_comm] using hyDist) hΦδ⟩
  let _ : MeasurableSpace Ω := m
  exact measurable_of_tendsto_metrizable hxApprox_meas hlim

end SurrogatesAndArgmin

/-! ### 6. D-MSSCA Algorithm Recursion, Feasibility, Measurability, and `L²` Bounds -/

section AlgorithmTrajectory

/-- Problem and oracle operators specifying the D-MSSCA method (`Algorithm 1`). -/
@[ext]
structure DMsscaMethod (Ω Ξ : Type*) (n d b₀ : ℕ) where
  /-- Doubly stochastic symmetric communication mixing matrix `W`. -/
  W : Matrix (Fin n) (Fin n) ℝ
  /-- Primal iterate update stepsize `α`. -/
  α : ℝ
  /-- Momentum gradient-tracking mixing parameter `β`. -/
  β : ℝ
  /-- Common initial feasible point `x_i^1 = \bar{x}^1` across all nodes. -/
  xInit : StateSpace d
  /-- Local stochastic gradient oracle `∇f_i(x, ξ)`. -/
  gradF : Fin n → StateSpace d → Ξ → StateSpace d
  /-- Local strongly convex surrogate `\hat{f}_i(y, x, ξ)`. -/
  fHat : Fin n → StateSpace d → StateSpace d → Ξ → ℝ
  /-- Gradient of `\hat{f}_i(y, x, ξ)` with respect to `y`. -/
  gradFHat : Fin n → StateSpace d → StateSpace d → Ξ → StateSpace d
  /-- Public convex regularizer `h(x)`. -/
  h : StateSpace d → ℝ
  /-- Public convex constraint function `g(x) ≤ 0`. -/
  g : StateSpace d → ℝ
  /-- Initial minibatch sample draws `ξ_i^{1,r}` (`r ∈ Fin b₀`). -/
  ξInit : Fin n → Fin b₀ → Ω → Ξ
  /-- Per-iteration stochastic sample draws `ξ_i^{k+2}`. -/
  ξStep : ℕ → Fin n → Ω → Ξ

/-- Per-iteration stacked network iterate `(x^t, \hat{x}^t, z^t, y^t)` (`t = k + 1`). -/
@[ext]
structure DMsscaIterate (n d : ℕ) where
  /-- Stacked local primal iterates `x^t ∈ ℝ^{nd}`. -/
  x : NetworkSpace n d
  /-- Stacked local surrogate minimizers `\hat{x}^t ∈ ℝ^{nd}`. -/
  xHat : NetworkSpace n d
  /-- Stacked local recursive gradient estimators `z^t ∈ ℝ^{nd}`. -/
  z : NetworkSpace n d
  /-- Stacked local gradient-tracking estimates `y^t ∈ ℝ^{nd}`. -/
  y : NetworkSpace n d

/-- Initial-step constrained subproblem objective at node `i` (`k = 0`, `t = 1`). -/
def subproblemObj0 {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (i : Fin n) (ω : Ω) (y : StateSpace d) : ℝ :=
  initBatchSurrogate cfg.fHat i y cfg.xInit (fun r ↦ cfg.ξInit i r ω) + cfg.h y

/-- Step `k + 1` (`t = k + 2`) constrained subproblem objective at node `i`. -/
def subproblemObjStep {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (xPrev xCurr zPrev yCurr : NetworkSpace n d) (i : Fin n) (ξ : Ξ) (y : StateSpace d) : ℝ :=
  surrogateTilde cfg.gradF cfg.fHat cfg.β i y (xCurr i) (xPrev i) (zPrev i) ξ +
    ⟪yCurr i - (cfg.gradF i (xCurr i) ξ + (1 - cfg.β) • (zPrev i - cfg.gradF i (xPrev i) ξ)),
      y - xCurr i⟫_ℝ + cfg.h y

/-- Mutual recursion producing the D-MSSCA state `dmsscaTraj cfg ω k` at step `k` (`t = k + 1`). -/
def dmsscaTraj {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (ω : Ω) :
    ℕ → DMsscaIterate n d
  | 0 =>
    let x0 : NetworkSpace n d := consensusLift cfg.xInit
    let z0 : NetworkSpace n d :=
      WithLp.toLp 2 fun i ↦ (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, cfg.gradF i cfg.xInit (cfg.ξInit i r ω)
    let xHat0 : NetworkSpace n d :=
      WithLp.toLp 2 fun i ↦ argminOn (subproblemObj0 cfg i ω) (feasibleSet cfg.g)
    ⟨x0, xHat0, z0, z0⟩
  | k + 1 =>
    let prev := dmsscaTraj cfg ω k
    let xNext := Matrix.kronIdMap cfg.W (prev.x + cfg.α • (prev.xHat - prev.x))
    let zNext := WithLp.toLp 2 fun i ↦ cfg.gradF i (xNext i) (cfg.ξStep k i ω) +
      (1 - cfg.β) • (prev.z i - cfg.gradF i (prev.x i) (cfg.ξStep k i ω))
    let yNext := Matrix.kronIdMap cfg.W (prev.y + zNext - prev.z)
    let xHatNext := WithLp.toLp 2 fun i ↦ argminOn
      (subproblemObjStep cfg prev.x xNext prev.z yNext i (cfg.ξStep k i ω)) (feasibleSet cfg.g)
    ⟨xNext, xHatNext, zNext, yNext⟩

/-- Stacked primal iterate `x^t` at step `k` (`t = k + 1`). -/
def xIter {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) :
    NetworkSpace n d := (dmsscaTraj cfg ω k).x

/-- Stacked local surrogate minimizer `\hat{x}^t` at step `k` (`t = k + 1`). -/
def xHatIter {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) :
    NetworkSpace n d := (dmsscaTraj cfg ω k).xHat

/-- Stacked local recursive momentum gradient estimate `z^t` at step `k` (`t = k + 1`). -/
def zIter {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) :
    NetworkSpace n d := (dmsscaTraj cfg ω k).z

/-- Stacked local global-gradient tracking estimate `y^t` at step `k` (`t = k + 1`). -/
def yIter {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) :
    NetworkSpace n d := (dmsscaTraj cfg ω k).y

/-- Surrogate linear correction vector `π^t = y^t - z^t` at step `k` (`t = k + 1`). -/
def piIter {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) :
    NetworkSpace n d := yIter cfg k ω - zIter cfg k ω

@[simp] theorem xIter_zero {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (ω : Ω) :
    xIter cfg 0 ω = consensusLift cfg.xInit := rfl
@[simp] theorem zIter_zero {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (ω : Ω) :
    zIter cfg 0 ω = WithLp.toLp 2 fun i ↦
      (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, cfg.gradF i cfg.xInit (cfg.ξInit i r ω) := rfl
@[simp] theorem yIter_zero {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (ω : Ω) :
    yIter cfg 0 ω = zIter cfg 0 ω := rfl
@[simp] theorem xHatIter_zero {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (ω : Ω) : xHatIter cfg 0 ω =
      WithLp.toLp 2 fun i ↦ argminOn (subproblemObj0 cfg i ω) (feasibleSet cfg.g) := rfl
@[simp] theorem xIter_succ {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (k : ℕ) (ω : Ω) : xIter cfg (k + 1) ω =
      Matrix.kronIdMap cfg.W (xIter cfg k ω + cfg.α • (xHatIter cfg k ω - xIter cfg k ω)) := rfl
@[simp] theorem zIter_succ {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (k : ℕ) (ω : Ω) (i : Fin n) :
    zIter cfg (k + 1) ω i = cfg.gradF i (xIter cfg (k + 1) ω i) (cfg.ξStep k i ω) +
      (1 - cfg.β) • (zIter cfg k ω i - cfg.gradF i (xIter cfg k ω i) (cfg.ξStep k i ω)) := rfl
@[simp] theorem yIter_succ {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (k : ℕ) (ω : Ω) : yIter cfg (k + 1) ω =
      Matrix.kronIdMap cfg.W (yIter cfg k ω + zIter cfg (k + 1) ω - zIter cfg k ω) := rfl
@[simp] theorem xHatIter_succ {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (k : ℕ) (ω : Ω) (i : Fin n) :
    xHatIter cfg (k + 1) ω i = argminOn (subproblemObjStep cfg (xIter cfg k ω)
      (xIter cfg (k + 1) ω) (zIter cfg k ω) (yIter cfg (k + 1) ω) i (cfg.ξStep k i ω))
      (feasibleSet cfg.g) := rfl

private lemma continuous_subproblemObj0 {Ω Ξ : Type*} {n d b₀ : ℕ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hh : ConvexOn ℝ Set.univ cfg.h) (i : Fin n) (ω : Ω) : Continuous (subproblemObj0 cfg i ω) :=
  (continuous_iff_continuousAt.mpr fun y ↦
    (hasFDerivAt_initBatchSurrogate hDiff i cfg.xInit _ y).continuousAt).add
    (continuous_of_convexOn_univ hh)

private lemma strongConvexOn_subproblemObj0 {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ} (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h) (i : Fin n) (ω : Ω) :
    StrongConvexOn (feasibleSet cfg.g) μ (subproblemObj0 cfg i ω) :=
  ⟨convex_feasibleSet hg, fun _ _ _ _ _a _b ha hb hab ↦ (strongConvexOn_add_convexOn
    (strongConvexOn_initBatchSurrogate hSC i cfg.xInit (fun r ↦ cfg.ξInit i r ω)) hh).2
    (mem_univ _) (mem_univ _) ha hb hab⟩

private lemma continuous_subproblemObjStep {Ω Ξ : Type*} {n d b₀ : ℕ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hh : ConvexOn ℝ Set.univ cfg.h) (xP xC zP yC : NetworkSpace n d) (i : Fin n) (ξ : Ξ) :
    Continuous (subproblemObjStep cfg xP xC zP yC i ξ) :=
  ((continuous_iff_continuousAt.mpr fun y ↦
    (hasFDerivAt_surrogateTilde hDiff cfg.β i (xC i) (xP i) (zP i) ξ y).continuousAt).add
    (continuous_const.inner (continuous_id.sub continuous_const))).add
    (continuous_of_convexOn_univ hh)

private lemma strongConvexOn_subproblemObjStep {Ω Ξ : Type*} {n d b₀ : ℕ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ} (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (xP xC zP yC : NetworkSpace n d) (i : Fin n) (ξ : Ξ) :
    StrongConvexOn (feasibleSet cfg.g) μ (subproblemObjStep cfg xP xC zP yC i ξ) :=
  ⟨convex_feasibleSet hg, fun _ _ _ _ _a _b ha hb hab ↦ (strongConvexOn_add_convexOn
    (strongConvexOn_add_convexOn
      (strongConvexOn_surrogateTilde cfg.gradF hSC cfg.β i (xC i) (xP i) (zP i) ξ)
      (convexOn_inner_sub (yC i - (cfg.gradF i (xC i) ξ + (1 - cfg.β) •
        (zP i - cfg.gradF i (xP i) ξ))) (xC i))) hh).2 (mem_univ _) (mem_univ _) ha hb hab⟩

theorem xHatIter_mem_feasibleSet {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (k : ℕ) (ω : Ω) (i : Fin n) :
    xHatIter cfg k ω i ∈ feasibleSet cfg.g := by
  have hXne : (feasibleSet cfg.g).Nonempty := ⟨cfg.xInit, hxInit⟩
  have hXc := isClosed_feasibleSet_of_convexOn hg; have hXconv := convex_feasibleSet hg
  cases k with
  | zero => exact argminOn_mem (existsUnique_isMinOn_of_strongConvexOn hXne hXc hXconv
      (continuous_subproblemObj0 hDiff hh i ω) hSC.1
      (strongConvexOn_subproblemObj0 hSC hg hh i ω)).exists
  | succ k => exact argminOn_mem (existsUnique_isMinOn_of_strongConvexOn hXne hXc hXconv
      (continuous_subproblemObjStep hDiff hh _ _ _ _ i _) hSC.1
      (strongConvexOn_subproblemObjStep hSC hg hh _ _ _ _ i _)).exists

theorem xHatIter_isMinOn {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (k : ℕ) (ω : Ω) (i : Fin n) :
    match k with
    | 0 => IsMinOn (subproblemObj0 cfg i ω) (feasibleSet cfg.g) (xHatIter cfg 0 ω i)
    | m + 1 => IsMinOn (subproblemObjStep cfg (xIter cfg m ω) (xIter cfg (m + 1) ω)
        (zIter cfg m ω) (yIter cfg (m + 1) ω) i (cfg.ξStep m i ω))
        (feasibleSet cfg.g) (xHatIter cfg (m + 1) ω i) := by
  have hXne : (feasibleSet cfg.g).Nonempty := ⟨cfg.xInit, hxInit⟩
  have hXc := isClosed_feasibleSet_of_convexOn hg; have hXconv := convex_feasibleSet hg
  cases k with
  | zero => exact argminOn_isMinOn (existsUnique_isMinOn_of_strongConvexOn hXne hXc hXconv
      (continuous_subproblemObj0 hDiff hh i ω) hSC.1
      (strongConvexOn_subproblemObj0 hSC hg hh i ω)).exists
  | succ m => exact argminOn_isMinOn (existsUnique_isMinOn_of_strongConvexOn hXne hXc hXconv
      (continuous_subproblemObjStep hDiff hh _ _ _ _ i _) hSC.1
      (strongConvexOn_subproblemObjStep hSC hg hh _ _ _ _ i _)).exists

theorem xIter_mem_feasibleSet {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (hW : cfg.W ∈ doublyStochastic ℝ (Fin n))
    (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) (k : ℕ) (ω : Ω) (i : Fin n) :
    xIter cfg k ω i ∈ feasibleSet cfg.g := by
  induction k generalizing i with
  | zero => simpa [xIter_zero] using hxInit
  | succ k ih =>
    rw [xIter_succ, Matrix.kronIdMap_apply]
    refine (convex_feasibleSet hg).sum_mem (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
      (sum_row_of_mem_doublyStochastic hW i) fun j _ ↦ ?_
    have hcomb : (xIter cfg k ω + cfg.α • (xHatIter cfg k ω - xIter cfg k ω)) j =
        (1 - cfg.α) • xIter cfg k ω j + cfg.α • xHatIter cfg k ω j := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
    rw [hcomb]; exact convex_feasibleSet hg (ih j)
      (xHatIter_mem_feasibleSet hDiff hSC hg hh hxInit k ω j)
      (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 cfg.α)

private lemma measurable_piLp_of_coord {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {F : Ω → Fin n → StateSpace d} (hF : ∀ i, Measurable fun ω ↦ F ω i) :
    Measurable fun ω ↦ WithLp.toLp 2 (F ω) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr hF)

private lemma measurable_eval_piLp {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {F : Ω → NetworkSpace n d} (hF : Measurable F) (i : Fin n) : Measurable fun ω ↦ F ω i :=
  (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp hF)

private lemma measurable_kronIdMap {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) {F : Ω → NetworkSpace n d} (hF : Measurable F) :
    Measurable fun ω ↦ Matrix.kronIdMap W (F ω) := by
  simp_rw [← Matrix.kronIdCLM_apply]; exact (Matrix.kronIdCLM W).continuous.measurable.comp hF

private lemma measurable_xNext_aux {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) {x xHat : Ω → NetworkSpace n d}
    (hx : Measurable x) (hxHat : Measurable xHat) :
    Measurable fun ω ↦ Matrix.kronIdMap W (x ω + α • (xHat ω - x ω)) :=
  measurable_kronIdMap W (hx.add ((hxHat.sub hx).const_smul α))

private lemma measurable_yNext_aux {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (W : Matrix (Fin n) (Fin n) ℝ) {yP zC zP : Ω → NetworkSpace n d}
    (hyP : Measurable yP) (hzC : Measurable zC) (hzP : Measurable zP) :
    Measurable fun ω ↦ Matrix.kronIdMap W (yP ω + zC ω - zP ω) :=
  measurable_kronIdMap W ((hyP.add hzC).sub hzP)

private lemma measurable_neg_fun {Ω E : Type*} [MeasurableSpace Ω] [AddCommGroup E]
    [TopologicalSpace E] [MeasurableSpace E] [ContinuousNeg E] [BorelSpace E]
    {f : Ω → E} (hf : Measurable f) : Measurable fun ω ↦ -f ω := hf.neg

private lemma measurable_const_smul_fun {Ω R E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [SMul R E] [MeasurableConstSMul R E] (c : R) {f : Ω → E}
    (hf : Measurable f) : Measurable fun ω ↦ c • f ω := hf.const_smul c

private lemma measurable_zIter0 {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hξ : ∀ i r, Measurable (cfg.ξInit i r)) :
    Measurable fun ω ↦ WithLp.toLp 2 fun i ↦
      (b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, cfg.gradF i cfg.xInit (cfg.ξInit i r ω) :=
  measurable_piLp_of_coord fun i ↦ measurable_const_smul_fun _
    (Finset.measurable_fun_sum Finset.univ fun r _ ↦
      (hGradMeas i).comp (measurable_const.prodMk (hξ i r)))

private lemma measurable_zIterStep_aux {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    {xP xC zP : Ω → NetworkSpace n d} {ξ : Fin n → Ω → Ξ}
    (hxP : Measurable xP) (hxC : Measurable xC) (hzP : Measurable zP)
    (hξ : ∀ i, Measurable (ξ i)) :
    Measurable fun ω ↦ WithLp.toLp 2 fun i ↦ cfg.gradF i (xC ω i) (ξ i ω) +
      (1 - cfg.β) • (zP ω i - cfg.gradF i (xP ω i) (ξ i ω)) :=
  measurable_piLp_of_coord fun i ↦
    ((hGradMeas i).comp ((measurable_eval_piLp hxC i).prodMk (hξ i))).add
      (measurable_const_smul_fun (1 - cfg.β) ((measurable_eval_piLp hzP i).sub
        ((hGradMeas i).comp ((measurable_eval_piLp hxP i).prodMk (hξ i)))))

private lemma measurable_subproblemObj0_aux {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hξ : ∀ i r, Measurable (cfg.ξInit i r)) (i : Fin n) (y : StateSpace d) :
    Measurable fun ω ↦ subproblemObj0 cfg i ω y :=
  ((Finset.measurable_fun_sum Finset.univ fun r _ ↦
    (hSurrMeas.1 i y).comp (measurable_const.prodMk (hξ i r))).const_mul (b₀ : ℝ)⁻¹).add
    measurable_const

private lemma measurable_subproblemObjStep_aux {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    {xP xC zP yC : Ω → NetworkSpace n d} {ξ : Ω → Ξ}
    (hxP : Measurable xP) (hxC : Measurable xC) (hzP : Measurable zP) (hyC : Measurable yC)
    (hξ : Measurable ξ) (i : Fin n) (y : StateSpace d) :
    Measurable fun ω ↦ subproblemObjStep cfg (xP ω) (xC ω) (zP ω) (yC ω) i (ξ ω) y := by
  have h1 := (hSurrMeas.1 i y).comp ((measurable_eval_piLp hxC i).prodMk hξ)
  have hgP := (hGradMeas i).comp ((measurable_eval_piLp hxP i).prodMk hξ)
  have hgC := (hGradMeas i).comp ((measurable_eval_piLp hxC i).prodMk hξ)
  have hdx : Measurable fun ω ↦ y - xC ω i :=
    (measurable_const : Measurable fun _ : Ω ↦ y).sub (measurable_eval_piLp hxC i)
  have h2 := ((continuous_inner (𝕜 := ℝ) (E := StateSpace d)).measurable2
    ((measurable_eval_piLp hzP i).sub hgP) hdx).const_mul (1 - cfg.β)
  have h3 := (continuous_inner (𝕜 := ℝ) (E := StateSpace d)).measurable2
    ((measurable_eval_piLp hyC i).sub (hgC.add (measurable_const_smul_fun (1 - cfg.β)
      ((measurable_eval_piLp hzP i).sub hgP)))) hdx
  exact ((h1.add h2).add h3).add measurable_const

theorem dmsscaTraj_measurable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hInit : ∀ i r, Measurable (cfg.ξInit i r)) (hStep : ∀ k i, Measurable (cfg.ξStep k i))
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) :
    ∀ k : ℕ,
      Measurable[histFiltration cfg.ξInit cfg.ξStep hInit hStep k] (xIter cfg k) ∧
      Measurable[histFiltration cfg.ξInit cfg.ξStep hInit hStep k] (zIter cfg k) ∧
      Measurable[histFiltration cfg.ξInit cfg.ξStep hInit hStep k] (yIter cfg k) ∧
      Measurable[histFiltration cfg.ξInit cfg.ξStep hInit hStep k] (xHatIter cfg k) := by
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hInit hStep
  have hXne : (feasibleSet cfg.g).Nonempty := ⟨cfg.xInit, hxInit⟩
  have hXc := isClosed_feasibleSet_of_convexOn hg; have hXconv := convex_feasibleSet hg
  intro k; induction k with
  | zero =>
    have hx0 : Measurable[ℋ 0] (xIter cfg 0) := measurable_const
    have hz0 : Measurable[ℋ 0] (zIter cfg 0) := @measurable_zIter0 Ω Ξ (ℋ 0) _ n d b₀ cfg
      hGradMeas (fun i r ↦ measurable_ξInit_histFiltration _ _ _ _ i r 0)
    have hxHat0 : Measurable[ℋ 0] (xHatIter cfg 0) := by
      refine @measurable_piLp_of_coord Ω (ℋ 0) n d _ fun i ↦ ?_
      rcases eq_or_ne b₀ 0 with rfl | hb0
      · have h0 : (fun ω ↦ argminOn (subproblemObj0 cfg i ω) (feasibleSet cfg.g)) =
            fun _ ↦ argminOn cfg.h (feasibleSet cfg.g) := funext fun ω ↦
          congrArg (fun f ↦ argminOn f _) (funext fun y ↦ by
            simp [subproblemObj0, initBatchSurrogate])
        exact h0 ▸ measurable_const
      · have : NeZero b₀ := ⟨hb0⟩
        exact measurable_argminOn hXne hXc hXconv hSC.1 (continuous_subproblemObj0 hDiff hh i)
          (strongConvexOn_subproblemObj0 hSC hg hh i) fun y _ ↦
          @measurable_subproblemObj0_aux Ω Ξ (ℋ 0) _ n d b₀ cfg hSurrMeas
            (fun i' r' ↦ measurable_ξInit_histFiltration _ _ _ _ i' r' 0) i y
    exact ⟨hx0, hz0, hz0, hxHat0⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hzk, hyk, hxHatk⟩
    have hx_next := (@measurable_xNext_aux Ω (ℋ k) n d cfg.W cfg.α _ _ hxk hxHatk).mono
      (ℋ.mono (Nat.le_succ k)) le_rfl
    have hxk1 := hxk.mono (ℋ.mono (Nat.le_succ k)) le_rfl
    have hzk1 := hzk.mono (ℋ.mono (Nat.le_succ k)) le_rfl
    have hyk1 := hyk.mono (ℋ.mono (Nat.le_succ k)) le_rfl
    have hξk : ∀ i, Measurable[ℋ (k + 1)] (cfg.ξStep k i) :=
      fun i ↦ measurable_ξStep_histFiltration _ _ _ _ k i
    have hz_next := @measurable_zIterStep_aux Ω Ξ (ℋ (k + 1)) _ n d b₀ cfg hGradMeas
      (xIter cfg k) (xIter cfg (k + 1)) (zIter cfg k) (cfg.ξStep k) hxk1 hx_next hzk1 hξk
    have hy_next := @measurable_yNext_aux Ω (ℋ (k + 1)) n d cfg.W _ _ _ hyk1 hz_next hzk1
    have hxHat_next : Measurable[ℋ (k + 1)] (xHatIter cfg (k + 1)) :=
      @measurable_piLp_of_coord Ω (ℋ (k + 1)) n d _ fun i ↦ measurable_argminOn hXne hXc hXconv
        hSC.1 (fun ω ↦ continuous_subproblemObjStep hDiff hh _ _ _ _ i _)
        (fun ω ↦ strongConvexOn_subproblemObjStep hSC hg hh _ _ _ _ i _)
        fun y _ ↦ @measurable_subproblemObjStep_aux Ω Ξ (ℋ (k + 1)) _ n d b₀ cfg
          hGradMeas hSurrMeas (xIter cfg k) (xIter cfg (k + 1)) (zIter cfg k)
          (yIter cfg (k + 1)) (cfg.ξStep k i) hxk1 hx_next hzk1 hy_next (hξk i) i y
    exact ⟨hx_next, hz_next, hy_next, hxHat_next⟩

theorem measurable_xIter_succ {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hInit : ∀ i r, Measurable (cfg.ξInit i r)) (hStep : ∀ k i, Measurable (cfg.ξStep k i))
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (k : ℕ) :
    Measurable[histFiltration cfg.ξInit cfg.ξStep hInit hStep k] (xIter cfg (k + 1)) :=
  let h := dmsscaTraj_measurable hInit hStep hGradMeas hSurrMeas hDiff hSC hg hh hxInit k
  @measurable_xNext_aux Ω (histFiltration cfg.ξInit cfg.ξStep hInit hStep k) n d cfg.W cfg.α
    _ _ h.1 h.2.2.2

private lemma subproblem_opt_bound {d : ℕ} {X : Set (StateSpace d)}
    {ψ h : StateSpace d → ℝ} {μ : ℝ} {xC xStar yC : StateSpace d}
    (hXc : Convex ℝ X) (hSC : StrongConvexOn Set.univ μ ψ) (hh : ConvexOn ℝ Set.univ h)
    (hμ : 0 < μ) (hxC : xC ∈ X) (hxStar : xStar ∈ X)
    (hmin : IsMinOn (fun y ↦ ψ y + h y) X xStar)
    (hderiv : HasFDerivAt ψ (innerSL ℝ yC) xC) :
    h xStar + μ / 2 * ‖xStar - xC‖ ^ 2 ≤ h xC + 1 / (2 * μ) * ‖yC‖ ^ 2 := by
  have hsumSC : StrongConvexOn X μ (fun y ↦ ψ y + h y) := ⟨hXc, fun _ _ _ _ _a _b ha hb hab ↦
    (strongConvexOn_add_convexOn hSC hh).2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have h1 := strongConvexOn_sub_le_of_isMinOn hXc hsumSC hxStar hmin hxC
  rw [norm_sub_rev] at h1
  have h2 : ψ xC + ⟪yC, xStar - xC⟫_ℝ + μ / 2 * ‖xStar - xC‖ ^ 2 ≤ ψ xStar :=
    hSC.add_add_le_of_hasFDerivWithinAt (mem_univ xC) (mem_univ xStar) hderiv.hasFDerivWithinAt
  have hinner : -⟪yC, xStar - xC⟫_ℝ ≤ ‖yC‖ * ‖xStar - xC‖ :=
    (neg_le_abs _).trans (by simpa using abs_real_inner_le_norm yC (xStar - xC))
  have h2mu : 2 * μ * (‖yC‖ * ‖xStar - xC‖) ≤ μ ^ 2 * ‖xStar - xC‖ ^ 2 + ‖yC‖ ^ 2 := by
    nlinarith [sq_nonneg (μ * ‖xStar - xC‖ - ‖yC‖)]
  have hdiv : 2 * μ * (μ / 2 * ‖xStar - xC‖ ^ 2 + 1 / (2 * μ) * ‖yC‖ ^ 2) =
      μ ^ 2 * ‖xStar - xC‖ ^ 2 + ‖yC‖ ^ 2 := by field_simp [hμ.ne']
  have hyoung : ‖yC‖ * ‖xStar - xC‖ ≤ μ / 2 * ‖xStar - xC‖ ^ 2 + 1 / (2 * μ) * ‖yC‖ ^ 2 :=
    le_of_mul_le_mul_left (h2mu.trans_eq hdiv.symm) (by positivity)
  linarith

private lemma integrable_h_of_upper {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {h : StateSpace d → ℝ} {xInit : StateSpace d}
    {C : ℝ} (hh : ConvexOn ℝ Set.univ h)
    (hlin : ∀ y : StateSpace d, -C * (1 + ‖y - xInit‖) ≤ h y - h xInit)
    {x : Ω → StateSpace d} {u : Ω → ℝ} (hx_meas : Measurable x) (hx_Lp : MemLp x 2 P)
    (hu_int : Integrable u P) (hu_bd : ∀ ω, h (x ω) - h xInit ≤ u ω) :
    Integrable (fun ω ↦ h (x ω)) P := by
  have hshift : Integrable (fun ω ↦ C * (1 + ‖x ω - xInit‖)) P :=
    ((integrable_const 1).add
      ((hx_Lp.sub (memLp_const xInit)).norm.integrable one_le_two)).const_mul C
  have hpos : Integrable (fun ω ↦ (h (x ω) - h xInit) + C * (1 + ‖x ω - xInit‖)) P := by
    refine (hu_int.add hshift).mono' ((((continuous_of_convexOn_univ hh).measurable.comp
      hx_meas).sub measurable_const).add ((measurable_const.add
        (hx_meas.sub measurable_const).norm).const_mul C)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by linarith [hlin (x ω)])]
    exact add_le_add (hu_bd ω) le_rfl
  exact (show (fun ω ↦ ((h (x ω) - h xInit) + C * (1 + ‖x ω - xInit‖)) -
      C * (1 + ‖x ω - xInit‖) + h xInit) = fun ω ↦ h (x ω) from funext fun _ ↦ by ring) ▸
    ((hpos.sub hshift).add (integrable_const (h xInit)))

private lemma memLp_kronIdMap {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} (W : Matrix (Fin n) (Fin n) ℝ) {F : Ω → NetworkSpace n d}
    (hF : MemLp F 2 P) : MemLp (fun ω ↦ Matrix.kronIdMap W (F ω)) 2 P := by
  simp_rw [← Matrix.kronIdCLM_apply]; exact (Matrix.kronIdCLM W).comp_memLp' hF

private lemma memLp_xHat_and_integrable_h {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {h : StateSpace d → ℝ} {xInit : StateSpace d}
    {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ) (hh : ConvexOn ℝ Set.univ h)
    (hlin : ∀ y : StateSpace d, -C * (1 + ‖y - xInit‖) ≤ h y - h xInit)
    {xC xStar yC : Ω → StateSpace d}
    (hxC_meas : Measurable xC) (hxStar_meas : Measurable xStar)
    (hxC_Lp : MemLp xC 2 P) (hyC_Lp : MemLp yC 2 P)
    (hhC : Integrable (fun ω ↦ h (xC ω)) P)
    (hbound : ∀ ω, h (xStar ω) + μ / 2 * ‖xStar ω - xC ω‖ ^ 2 ≤
      h (xC ω) + 1 / (2 * μ) * ‖yC ω‖ ^ 2) :
    MemLp xStar 2 P ∧ Integrable (fun ω ↦ h (xStar ω)) P := by
  have hrhs1_int : Integrable (fun ω ↦ (h (xC ω) - h xInit) + C * (1 + ‖xC ω - xInit‖) +
      C ^ 2 / μ + 1 / (2 * μ) * ‖yC ω‖ ^ 2) P :=
    ((((hhC.sub (integrable_const (h xInit))).add (((integrable_const 1).add
      ((hxC_Lp.sub (memLp_const xInit)).norm.integrable one_le_two)).const_mul C)).add
      (integrable_const _)).add (hyC_Lp.norm.integrable_sq.const_mul (1 / (2 * μ))))
  have hdiff_meas : Measurable fun ω ↦ xStar ω - xC ω := hxStar_meas.sub hxC_meas
  have hsq_int : Integrable (fun ω ↦ μ / 4 * ‖xStar ω - xC ω‖ ^ 2) P := by
    refine hrhs1_int.mono' ((hdiff_meas.norm.pow_const 2).const_mul (μ / 4)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have htri : ‖xStar ω - xInit‖ ≤ ‖xStar ω - xC ω‖ + ‖xC ω - xInit‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (xStar ω - xC ω) (xC ω - xInit)
    have hy1 : C * ‖xStar ω - xC ω‖ ≤ μ / 4 * ‖xStar ω - xC ω‖ ^ 2 + C ^ 2 / μ := by
      have hsq : 0 ≤ (μ / 2 * ‖xStar ω - xC ω‖ - C) ^ 2 := sq_nonneg _
      have hdiv : μ * (C ^ 2 / μ) = C ^ 2 := mul_div_cancel₀ _ hμ.ne'
      exact le_of_mul_le_mul_left (by nlinarith) hμ
    have hmin := hlin (xStar ω); have hb := hbound ω
    nlinarith [mul_nonneg hC (norm_nonneg (xC ω - xInit))]
  have hdiff_Lp : MemLp (fun ω ↦ xStar ω - xC ω) 2 P := by
    rw [memLp_two_iff_integrable_sq_norm hdiff_meas.aestronglyMeasurable]
    exact (funext fun ω ↦ by field_simp [hμ.ne'] :
      (fun ω ↦ 4 / μ * (μ / 4 * ‖xStar ω - xC ω‖ ^ 2)) = fun ω ↦ ‖xStar ω - xC ω‖ ^ 2) ▸
      (hsq_int.const_mul (4 / μ))
  have hxStar_Lp : MemLp xStar 2 P :=
    (show (fun ω ↦ (xStar ω - xC ω) + xC ω) = xStar from funext fun _ ↦ sub_add_cancel _ _) ▸
      (hdiff_Lp.add hxC_Lp)
  have hu2 : Integrable (fun ω ↦ (h (xC ω) - h xInit) + 1 / (2 * μ) * ‖yC ω‖ ^ 2) P :=
    (hhC.sub (integrable_const (h xInit))).add (hyC_Lp.norm.integrable_sq.const_mul (1 / (2 * μ)))
  exact ⟨hxStar_Lp, integrable_h_of_upper hh hlin hxStar_meas hxStar_Lp hu2 fun ω ↦ by
    have hnn : 0 ≤ μ / 2 * ‖xStar ω - xC ω‖ ^ 2 := by positivity
    calc h (xStar ω) - h xInit
        ≤ (h (xC ω) + 1 / (2 * μ) * ‖yC ω‖ ^ 2) - h xInit :=
          sub_le_sub_right (le_trans (le_add_of_nonneg_right hnn) (hbound ω)) _
      _ = (h (xC ω) - h xInit) + 1 / (2 * μ) * ‖yC ω‖ ^ 2 := by ring⟩

private lemma memLp_finset_sum_fun {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} (s : Finset ι) (f : ι → Ω → E) (hf : ∀ a ∈ s, MemLp (f a) 2 P) :
    MemLp (fun ω ↦ ∑ a ∈ s, f a ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => exact (show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = (fun ω ↦ f a ω) +
      fun ω ↦ ∑ b ∈ s, f b ω from funext fun _ ↦ Finset.sum_insert ha) ▸
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ a ∈ s, Integrable (f a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, f a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => exact (show (fun ω ↦ ∑ b ∈ insert a s, f b ω) = (fun ω ↦ f a ω) +
      fun ω ↦ ∑ b ∈ s, f b ω from funext fun _ ↦ Finset.sum_insert ha) ▸
      (hf a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

theorem dmsscaTraj_memLp {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} {L μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1) :
    ∀ k : ℕ, MemLp (xIter cfg k) 2 P ∧ MemLp (zIter cfg k) 2 P ∧ MemLp (yIter cfg k) 2 P ∧
      MemLp (xHatIter cfg k) 2 P ∧ (∀ i, Integrable (fun ω ↦ cfg.h (xIter cfg k ω i)) P) ∧
      (∀ i, Integrable (fun ω ↦ cfg.h (xHatIter cfg k ω i)) P) := by
  have := hOra.isProbabilityMeasure_marginal
  obtain ⟨C, hC0, hlin⟩ := continuous_linear_minorant_of_convexOn hh cfg.xInit
  have hXconv := convex_feasibleSet hg
  have hmeas := dmsscaTraj_measurable hOra.measurable_init hOra.measurable_step
    hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hOra.measurable_init hOra.measurable_step
  have hstep_xHat : ∀ k : ℕ, MemLp (xIter cfg k) 2 P → MemLp (yIter cfg k) 2 P →
      (∀ i, Integrable (fun ω ↦ cfg.h (xIter cfg k ω i)) P) →
      MemLp (xHatIter cfg k) 2 P ∧ (∀ i, Integrable (fun ω ↦ cfg.h (xHatIter cfg k ω i)) P) := by
    intro k hxLp hyLp hhx
    have hcoord : ∀ i : Fin n, MemLp (fun ω ↦ xHatIter cfg k ω i) 2 P ∧
        Integrable (fun ω ↦ cfg.h (xHatIter cfg k ω i)) P := fun i ↦ by
      refine memLp_xHat_and_integrable_h hC0 hSC.1 hh hlin
        (measurable_eval_piLp ((hmeas k).1.mono (ℋ.le k) le_rfl) i)
        (measurable_eval_piLp ((hmeas k).2.2.2.mono (ℋ.le k) le_rfl) i)
        (memLp_piLp_iff.mp hxLp i) (memLp_piLp_iff.mp hyLp i) (hhx i) fun ω ↦ ?_
      have hxFeas := xIter_mem_feasibleSet hDiff hSC hg hh hxInit hW hα0 hα1 k ω i
      have hxHatFeas := xHatIter_mem_feasibleSet hDiff hSC hg hh hxInit k ω i
      have hxMin := xHatIter_isMinOn hDiff hSC hg hh hxInit k ω i
      cases k with
      | zero => exact subproblem_opt_bound hXconv (strongConvexOn_initBatchSurrogate hSC i cfg.xInit
          (fun r ↦ cfg.ξInit i r ω)) hh hSC.1 hxFeas hxHatFeas hxMin (by
            have hd := hasFDerivAt_initBatchSurrogate hDiff i cfg.xInit (fun r ↦ cfg.ξInit i r ω)
              (xIter cfg 0 ω i)
            have heq : initBatchSurrogateGrad cfg.gradFHat i cfg.xInit cfg.xInit
                (fun r ↦ cfg.ξInit i r ω) = yIter cfg 0 ω i := by
              rw [initBatchSurrogateGrad_self hTan]; simp
            simpa [xIter_zero, consensusLift_apply, heq] using hd)
      | succ m =>
        let xP := xIter cfg m ω i; let xC := xIter cfg (m + 1) ω i
        let zP := zIter cfg m ω i; let yC := yIter cfg (m + 1) ω i
        let zC := zIter cfg (m + 1) ω i; let ξ := cfg.ξStep m i ω
        let ψ : StateSpace d → ℝ := fun y ↦
          surrogateTilde cfg.gradF cfg.fHat cfg.β i y xC xP zP ξ + ⟪yC - zC, y - xC⟫_ℝ
        have hψ_sc : StrongConvexOn Set.univ μ ψ := strongConvexOn_add_convexOn
          (strongConvexOn_surrogateTilde cfg.gradF hSC cfg.β i xC xP zP ξ)
          (convexOn_inner_sub (yC - zC) xC)
        have hψ_deriv : HasFDerivAt ψ (innerSL ℝ yC) xC := by
          have hd1 := hasFDerivAt_surrogateTilde (gradF := cfg.gradF) hDiff cfg.β i xC xP zP ξ xC
          refine (hd1.add (hasFDerivAt_inner_sub (yC - zC) xC xC)).congr_fderiv ?_
          ext v; simp [surrogateTildeGrad_self hTan, zC, xC, xP, zP, ξ]
        exact subproblem_opt_bound hXconv hψ_sc hh hSC.1 hxFeas hxHatFeas hxMin hψ_deriv
    exact ⟨memLp_piLp_iff.mpr fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩
  intro k; induction k with
  | zero =>
    have hx0 : MemLp (xIter cfg 0) 2 P := memLp_const _
    have hz0 : MemLp (zIter cfg 0) 2 P := by
      rw [memLp_piLp_iff]; intro i
      exact (memLp_finset_sum_fun Finset.univ (fun r ω ↦ cfg.gradF i cfg.xInit (cfg.ξInit i r ω))
        fun r _ ↦ (hMSS.2.1 i cfg.xInit).comp_measurePreserving
          ⟨hOra.measurable_init i r, hOra.map_init i r⟩).const_smul (b₀ : ℝ)⁻¹
    have hhx0 : ∀ i, Integrable (fun ω ↦ cfg.h (xIter cfg 0 ω i)) P := fun i ↦
      (show (fun ω ↦ cfg.h (xIter cfg 0 ω i)) = fun _ ↦ cfg.h cfg.xInit from funext fun _ ↦ by
        simp [xIter_zero]) ▸ integrable_const (cfg.h cfg.xInit)
    obtain ⟨hxHat0, hhHat0⟩ := hstep_xHat 0 hx0 hz0 hhx0
    exact ⟨hx0, hz0, hz0, hxHat0, hhx0, hhHat0⟩
  | succ k ih =>
    rcases ih with ⟨hxk, hzk, hyk, hxHatk, hhxk, hhHatk⟩
    have hx_next : MemLp (xIter cfg (k + 1)) 2 P :=
      memLp_kronIdMap cfg.W (hxk.add ((hxHatk.sub hxk).const_smul cfg.α))
    have hh_next : ∀ i, Integrable (fun ω ↦ cfg.h (xIter cfg (k + 1) ω i)) P := fun i ↦ by
      have hsum_int := integrable_finset_sum_fun Finset.univ (fun j ω ↦ cfg.W i j *
        ((1 - cfg.α) * cfg.h (xIter cfg k ω j) + cfg.α * cfg.h (xHatIter cfg k ω j))) fun j _ ↦
        (((hhxk j).const_mul _).add ((hhHatk j).const_mul _)).const_mul _
      refine integrable_h_of_upper hh hlin
        (measurable_eval_piLp ((hmeas (k + 1)).1.mono (ℋ.le (k + 1)) le_rfl) i)
        (memLp_piLp_iff.mp hx_next i) (hsum_int.sub (integrable_const (cfg.h cfg.xInit)))
        fun ω ↦ sub_le_sub_right ?_ (cfg.h cfg.xInit)
      rw [xIter_succ, Matrix.kronIdMap_apply]
      refine (hh.map_sum_le (fun _ _ ↦ nonneg_of_mem_doublyStochastic hW)
        (sum_row_of_mem_doublyStochastic hW i)
        (p := fun j ↦ (xIter cfg k ω + cfg.α • (xHatIter cfg k ω - xIter cfg k ω)) j)
        fun _ _ ↦ mem_univ _).trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
          (nonneg_of_mem_doublyStochastic hW))
      have hpt : (xIter cfg k ω + cfg.α • (xHatIter cfg k ω - xIter cfg k ω)) j =
          (1 - cfg.α) • xIter cfg k ω j + cfg.α • xHatIter cfg k ω j := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]; module
      rw [hpt]; exact hh.2 (mem_univ _) (mem_univ _)
        (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 cfg.α)
    have hz_next : MemLp (zIter cfg (k + 1)) 2 P := by
      rw [memLp_piLp_iff]; intro i
      have hx_next_m := measurable_xIter_succ hOra.measurable_init hOra.measurable_step
        hGradMeas hSurrMeas hDiff hSC hg hh hxInit k
      have hg1 := memLp_two_gradF_comp_of_indep hOra hGradMeas hMSS (i := i)
        (@measurable_eval_piLp Ω (ℋ k) n d _ hx_next_m i) (memLp_piLp_iff.mp hx_next i)
      have hg0 := memLp_two_gradF_comp_of_indep hOra hGradMeas hMSS (i := i)
        (@measurable_eval_piLp Ω (ℋ k) n d _ (hmeas k).1 i) (memLp_piLp_iff.mp hxk i)
      exact hg1.add (((memLp_piLp_iff.mp hzk i).sub hg0).const_smul (1 - cfg.β))
    have hy_next : MemLp (yIter cfg (k + 1)) 2 P :=
      memLp_kronIdMap cfg.W ((hyk.add hz_next).sub hzk)
    obtain ⟨hxHat_next, hhHat_next⟩ := hstep_xHat (k + 1) hx_next hy_next hh_next
    exact ⟨hx_next, hz_next, hy_next, hxHat_next, hh_next, hhHat_next⟩

end AlgorithmTrajectory

/-! ### 7. Error Sequences, Optimality Subgradient, Stationary Gap, and Lemma 5 -/

section ErrorsAndSequenceLemma

/-- Stacked local gradient vector `ν(x) = (∇u_1(x_1), ..., ∇u_n(x_n)) ∈ ℝ^{nd}`. -/
def stackedGrad {n d : ℕ} (gradU : Fin n → StateSpace d → StateSpace d)
    (x : NetworkSpace n d) : NetworkSpace n d := WithLp.toLp 2 fun i ↦ gradU i (x i)
@[simp] theorem stackedGrad_apply {n d : ℕ} (gradU : Fin n → StateSpace d → StateSpace d)
    (x : NetworkSpace n d) (i : Fin n) : stackedGrad gradU x i = gradU i (x i) := rfl
theorem networkAvg_stackedGrad {n d : ℕ} (gradU : Fin n → StateSpace d → StateSpace d)
    (x : NetworkSpace n d) :
    networkAvg (stackedGrad gradU x) = (n : ℝ)⁻¹ • ∑ i : Fin n, gradU i (x i) := rfl
/-- Consensus error `θ(x) = ‖x - (1/n)(1_n ⊗ I_d) \bar{x}‖`. -/
def consensusError {n d : ℕ} (x : NetworkSpace n d) : ℝ := ‖x - consensusLift (networkAvg x)‖
/-- Per-iteration consensus error `θ^t` (`t = k + 1`). -/
def thetaSeq {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) : ℝ :=
  consensusError (xIter cfg k ω)
/-- Iterate progress vector `δ^t = \hat{x}^t - x^t` (`t = k + 1`). -/
def deltaVec {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (k : ℕ) (ω : Ω) :
    NetworkSpace n d := xHatIter cfg k ω - xIter cfg k ω
/-- Global gradient variance `φ^t = E[‖\bar{z}^t - \bar{ν}(x^t)‖^2]` (`t = k + 1`). -/
def phiSeq {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (gradU : Fin n → StateSpace d → StateSpace d) (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, ‖networkAvg (zIter cfg k ω) - networkAvg (stackedGrad gradU (xIter cfg k ω))‖ ^ 2 ∂P
/-- Network gradient variance `υ^t = E[‖z^t - ν(x^t)‖^2]` (`t = k + 1`). -/
def upsilonSeq {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (gradU : Fin n → StateSpace d → StateSpace d) (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, ‖zIter cfg k ω - stackedGrad gradU (xIter cfg k ω)‖ ^ 2 ∂P
/-- Gradient tracking error `ε^t = E[‖y^t - (1_n ⊗ I_d) \bar{y}^t‖^2]` (`t = k + 1`). -/
def epsilonSeq {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀)
    (P : Measure Ω) (k : ℕ) : ℝ :=
  ∫ ω, ‖yIter cfg k ω - consensusLift (networkAvg (yIter cfg k ω))‖ ^ 2 ∂P
/-- Average iterate progress `Δ^T = (1/T) ∑_{t=1}^T E[‖δ^t‖^2]`. -/
def avgIterateProgress {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ}
    (cfg : DMsscaMethod Ω Ξ n d b₀) (P : Measure Ω) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ∫ ω, ‖deltaVec cfg k ω‖ ^ 2 ∂P
/-- Optimality subgradient `\hat{w}_i^t ∈ ∂(h + 1_X)(\hat{x}_i^t)` (`t = k + 1`). -/
def wHatIter {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) :
    ℕ → Ω → Fin n → StateSpace d
  | 0, ω, i => -(initBatchSurrogateGrad cfg.gradFHat i (xHatIter cfg 0 ω i) cfg.xInit
      (fun r ↦ cfg.ξInit i r ω))
  | k + 1, ω, i => -(surrogateTildeGrad cfg.gradF cfg.gradFHat cfg.β i
      (xHatIter cfg (k + 1) ω i) (xIter cfg (k + 1) ω i) (xIter cfg k ω i) (zIter cfg k ω i)
      (cfg.ξStep k i ω) + (yIter cfg (k + 1) ω i - zIter cfg (k + 1) ω i))

theorem wHatIter_mem_subdifferential {Ω Ξ : Type*} {n d b₀ : ℕ} [NeZero b₀]
    {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (k : ℕ) (ω : Ω) (i : Fin n) :
    wHatIter cfg k ω i ∈ TauCeti.subdifferential (innerₗ (StateSpace d))
      (regIndicator cfg.h (feasibleSet cfg.g)) (xHatIter cfg k ω i) := by
  have hxHatFeas := xHatIter_mem_feasibleSet hDiff hSC hg hh hxInit k ω i
  have hxMin := xHatIter_isMinOn hDiff hSC hg hh hxInit k ω i
  have hhX : ConvexOn ℝ (feasibleSet cfg.g) cfg.h := ⟨convex_feasibleSet hg,
    fun _ _ _ _ _a _b ha hb hab ↦ hh.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  cases k with
  | zero =>
    exact neg_grad_mem_subdifferential_regIndicator_of_isMinOn (convex_feasibleSet hg) hhX
      hxHatFeas (hasFDerivAt_initBatchSurrogate hDiff i cfg.xInit (fun r ↦ cfg.ξInit i r ω) _)
      hxMin
  | succ m =>
    let xC := xIter cfg (m + 1) ω i; let yC := yIter cfg (m + 1) ω i
    let zC := zIter cfg (m + 1) ω i
    refine neg_grad_mem_subdifferential_regIndicator_of_isMinOn (convex_feasibleSet hg)
      hhX hxHatFeas ?_ hxMin
    have hd1 := hasFDerivAt_surrogateTilde (gradF := cfg.gradF) hDiff cfg.β i xC
      (xIter cfg m ω i) (zIter cfg m ω i) (cfg.ξStep m i ω) (xHatIter cfg (m + 1) ω i)
    refine (hd1.add (hasFDerivAt_inner_sub (yC - zC) xC (xHatIter cfg (m + 1) ω i))).congr_fderiv
      ?_
    ext v; simp [xC, yC, zC]

theorem wHatIter_add_yIter_eq {Ω Ξ : Type*} {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat) (k : ℕ) (ω : Ω) (i : Fin n) :
    match k with
    | 0 => wHatIter cfg 0 ω i + yIter cfg 0 ω i =
        -(initBatchSurrogateGrad cfg.gradFHat i (xHatIter cfg 0 ω i) cfg.xInit
            (fun r ↦ cfg.ξInit i r ω) -
          initBatchSurrogateGrad cfg.gradFHat i cfg.xInit cfg.xInit (fun r ↦ cfg.ξInit i r ω))
    | m + 1 => wHatIter cfg (m + 1) ω i + yIter cfg (m + 1) ω i =
        -(cfg.gradFHat i (xHatIter cfg (m + 1) ω i) (xIter cfg (m + 1) ω i) (cfg.ξStep m i ω) -
          cfg.gradFHat i (xIter cfg (m + 1) ω i) (xIter cfg (m + 1) ω i) (cfg.ξStep m i ω)) := by
  cases k with
  | zero => dsimp only; rw [wHatIter, initBatchSurrogateGrad_self hTan]; simp; abel
  | succ m =>
    dsimp only [wHatIter, surrogateTildeGrad]
    rw [hTan i (xIter cfg (m + 1) ω i) (cfg.ξStep m i ω), zIter_succ]; abel

theorem norm_wHatIter_add_yIter_le {Ω Ξ : Type*} {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    {LHat : ℝ} (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSm : IsSmoothSurrogate LHat cfg.gradFHat) (k : ℕ) (ω : Ω) (i : Fin n) :
    ‖wHatIter cfg k ω i + yIter cfg k ω i‖ ≤ LHat * ‖xHatIter cfg k ω i - xIter cfg k ω i‖ := by
  have hEq := wHatIter_add_yIter_eq hTan k ω i
  cases k with
  | zero =>
    rw [hEq, norm_neg, initBatchSurrogateGrad, initBatchSurrogateGrad, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne b₀ 0 with rfl | hb0
    · simp only [CharP.cast_eq_zero, inv_zero, zero_mul, xHatIter_zero, xIter_zero,
        consensusLift_apply]
      exact mul_nonneg hSm.1 (norm_nonneg _)
    · have hbpos : (0 : ℝ) < b₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb0)
      calc (b₀ : ℝ)⁻¹ * ‖∑ r : Fin b₀, (cfg.gradFHat i (xHatIter cfg 0 ω i) cfg.xInit
              (cfg.ξInit i r ω) - cfg.gradFHat i cfg.xInit cfg.xInit (cfg.ξInit i r ω))‖
          ≤ (b₀ : ℝ)⁻¹ * ∑ r : Fin b₀, ‖cfg.gradFHat i (xHatIter cfg 0 ω i) cfg.xInit
              (cfg.ξInit i r ω) - cfg.gradFHat i cfg.xInit cfg.xInit (cfg.ξInit i r ω)‖ := by
              gcongr; exact norm_sum_le _ _
        _ ≤ (b₀ : ℝ)⁻¹ * ∑ _ : Fin b₀, (LHat * ‖xHatIter cfg 0 ω i - xIter cfg 0 ω i‖) := by
              gcongr with r; exact hSm.2 i cfg.xInit (cfg.ξInit i r ω) _ _
        _ = LHat * ‖xHatIter cfg 0 ω i - xIter cfg 0 ω i‖ := by
              simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hbpos.ne']
  | succ m => rw [hEq, norm_neg]; exact hSm.2 i (xIter cfg (m + 1) ω i) (cfg.ξStep m i ω) _ _

private lemma measurable_wHatIter0_aux {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    {xHat0 : Ω → StateSpace d} {ξ : Fin b₀ → Ω → Ξ}
    (hxHat0 : Measurable xHat0) (hξ : ∀ r, Measurable (ξ r)) (i : Fin n) :
    Measurable fun ω ↦
      -((b₀ : ℝ)⁻¹ • ∑ r : Fin b₀, cfg.gradFHat i (xHat0 ω) cfg.xInit (ξ r ω)) :=
  measurable_neg_fun (measurable_const_smul_fun (b₀ : ℝ)⁻¹ (Finset.measurable_fun_sum Finset.univ
    fun r _ ↦ (hSurrMeas.2 i).comp ((hxHat0.prodMk measurable_const).prodMk (hξ r))))

private lemma measurable_wHatIterStep_aux {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀}
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    {xHat1 x1 y1 z1 x0 z0 : Ω → StateSpace d} {ξ : Ω → Ξ}
    (hxHat1 : Measurable xHat1) (hx1 : Measurable x1) (hy1 : Measurable y1) (hz1 : Measurable z1)
    (hx0 : Measurable x0) (hz0 : Measurable z0) (hξ : Measurable ξ) (i : Fin n) :
    Measurable fun ω ↦ -(cfg.gradFHat i (xHat1 ω) (x1 ω) (ξ ω) +
      (1 - cfg.β) • (z0 ω - cfg.gradF i (x0 ω) (ξ ω)) + (y1 ω - z1 ω)) :=
  measurable_neg_fun ((((hSurrMeas.2 i).comp ((hxHat1.prodMk hx1).prodMk hξ)).add
    (measurable_const_smul_fun (1 - cfg.β)
      (hz0.sub ((hGradMeas i).comp (hx0.prodMk hξ))))).add (hy1.sub hz1))

theorem measurable_wHatIter {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} {cfg : DMsscaMethod Ω Ξ n d b₀} {μ : ℝ}
    (hInit : ∀ i r, Measurable (cfg.ξInit i r)) (hStep : ∀ k i, Measurable (cfg.ξStep k i))
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat) (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g) (k : ℕ) (i : Fin n) :
    Measurable[histFiltration cfg.ξInit cfg.ξStep hInit hStep k] fun ω ↦ wHatIter cfg k ω i := by
  let ℋ := histFiltration cfg.ξInit cfg.ξStep hInit hStep
  have hmeas := dmsscaTraj_measurable hInit hStep hGradMeas hSurrMeas hDiff hSC hg hh hxInit
  cases k with
  | zero =>
    exact @measurable_wHatIter0_aux Ω Ξ (ℋ 0) _ n d b₀ cfg hSurrMeas
      (fun ω ↦ xHatIter cfg 0 ω i) (fun r ↦ cfg.ξInit i r)
      (@measurable_eval_piLp Ω (ℋ 0) n d _ (hmeas 0).2.2.2 i)
      (fun r ↦ measurable_ξInit_histFiltration _ _ _ _ i r 0) i
  | succ m =>
    have hm1 := hmeas (m + 1); have hm0 := hmeas m
    exact @measurable_wHatIterStep_aux Ω Ξ (ℋ (m + 1)) _ n d b₀ cfg hGradMeas hSurrMeas
      (fun ω ↦ xHatIter cfg (m + 1) ω i) (fun ω ↦ xIter cfg (m + 1) ω i)
      (fun ω ↦ yIter cfg (m + 1) ω i) (fun ω ↦ zIter cfg (m + 1) ω i)
      (fun ω ↦ xIter cfg m ω i) (fun ω ↦ zIter cfg m ω i) (cfg.ξStep m i)
      (@measurable_eval_piLp Ω (ℋ (m + 1)) n d _ hm1.2.2.2 i)
      (@measurable_eval_piLp Ω (ℋ (m + 1)) n d _ hm1.1 i)
      (@measurable_eval_piLp Ω (ℋ (m + 1)) n d _ hm1.2.2.1 i)
      (@measurable_eval_piLp Ω (ℋ (m + 1)) n d _ hm1.2.1 i)
      (@measurable_eval_piLp Ω (ℋ (m + 1)) n d _ (hm0.1.mono (ℋ.mono (Nat.le_succ m)) le_rfl) i)
      (@measurable_eval_piLp Ω (ℋ (m + 1)) n d _
        (hm0.2.1.mono (ℋ.mono (Nat.le_succ m)) le_rfl) i)
      (measurable_ξStep_histFiltration cfg.ξInit cfg.ξStep hInit hStep m i) i

theorem memLp_two_wHatIter {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d b₀ : ℕ} [NeZero b₀] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Fin n → Measure Ξ}
    {cfg : DMsscaMethod Ω Ξ n d b₀} {L LHat μ : ℝ}
    (hOra : IsIndependentSampleOracle P ν cfg.ξInit cfg.ξStep)
    (hGradMeas : ∀ i, Measurable (Function.uncurry (cfg.gradF i)))
    (hMSS : IsMeanSquaredSmooth L cfg.gradF ν)
    (hSurrMeas : IsSurrogateMeasurable cfg.fHat cfg.gradFHat)
    (hDiff : IsSurrogateDiff cfg.fHat cfg.gradFHat)
    (hTan : IsTangentMatching cfg.gradF cfg.gradFHat)
    (hSC : IsStronglyConvexSurrogate μ cfg.fHat)
    (hSm : IsSmoothSurrogate LHat cfg.gradFHat)
    (hg : ConvexOn ℝ Set.univ cfg.g) (hh : ConvexOn ℝ Set.univ cfg.h)
    (hxInit : cfg.xInit ∈ feasibleSet cfg.g)
    (hW : cfg.W ∈ doublyStochastic ℝ (Fin n)) (hα0 : 0 ≤ cfg.α) (hα1 : cfg.α ≤ 1)
    (k : ℕ) (i : Fin n) : MemLp (fun ω ↦ wHatIter cfg k ω i) 2 P := by
  have hLp := dmsscaTraj_memLp hOra hGradMeas hMSS hSurrMeas hDiff hTan hSC hg hh hxInit
    hW hα0 hα1 k
  have hwm := (measurable_wHatIter hOra.measurable_init hOra.measurable_step hGradMeas hSurrMeas
    hDiff hSC hg hh hxInit k i).mono ((histFiltration _ _ _ _).le k) le_rfl
  have hym := measurable_eval_piLp ((dmsscaTraj_measurable hOra.measurable_init
    hOra.measurable_step hGradMeas hSurrMeas hDiff hSC hg hh hxInit k).2.2.1.mono
    ((histFiltration _ _ _ _).le k) le_rfl) i
  have hadd_Lp : MemLp (fun ω ↦ wHatIter cfg k ω i + yIter cfg k ω i) 2 P :=
    (((memLp_piLp_iff.mp hLp.2.2.2.1 i).sub (memLp_piLp_iff.mp hLp.1 i)).norm.const_mul
      LHat).mono' (hwm.add hym).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        simpa using norm_wHatIter_add_yIter_le hTan hSm k ω i)
  exact (show (fun ω ↦ (wHatIter cfg k ω i + yIter cfg k ω i) - yIter cfg k ω i) =
    fun ω ↦ wHatIter cfg k ω i from funext fun _ ↦ add_sub_cancel_right _ _) ▸
    (hadd_Lp.sub (memLp_piLp_iff.mp hLp.2.2.1 i))

/-- Mean-squared stationary gap `(opt)`. -/
def meanSquaredStationaryGap {Ω Ξ : Type*} [MeasurableSpace Ω] {n d b₀ : ℕ}
    (cfg : DMsscaMethod Ω Ξ n d b₀) (gradU : Fin n → StateSpace d → StateSpace d)
    (P : Measure Ω) (T : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T,
    ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P
/-- Uniform probability measure over `(i, t) ∈ Fin n × Fin T`. -/
def uniformIndexMeasure (n T : ℕ) : Measure (Fin n × Fin T) :=
  Measure.uniformOfFinset Finset.univ
/-- Uniformly selected output iterate `\tilde{x}_T`. -/
def uniformOutput {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (T : ℕ)
    (ω : Ω) (ik : Fin n × Fin T) : StateSpace d := xHatIter cfg ik.2.1 ω ik.1
/-- Optimality subgradient `\hat{w}_{\tilde{x}_T}` paired with `uniformOutput`. -/
def uniformOutputSubgrad {Ω Ξ : Type*} {n d b₀ : ℕ} (cfg : DMsscaMethod Ω Ξ n d b₀) (T : ℕ)
    (ω : Ω) (ik : Fin n × Fin T) : StateSpace d := wHatIter cfg ik.2.1 ω ik.1

theorem integral_uniformOutput_stationaryGap_eq {Ω Ξ : Type*} [MeasurableSpace Ω]
    {n d b₀ T : ℕ} [NeZero n] [NeZero T] {cfg : DMsscaMethod Ω Ξ n d b₀}
    {gradU : Fin n → StateSpace d → StateSpace d} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInt : ∀ (i : Fin n) (k : Fin T), Integrable (fun ω ↦
      ‖globalSmoothGrad gradU (xHatIter cfg k.1 ω i) + wHatIter cfg k.1 ω i‖ ^ 2) P) :
    ∫ p : Ω × (Fin n × Fin T),
      ‖globalSmoothGrad gradU (uniformOutput cfg T p.1 p.2) +
        uniformOutputSubgrad cfg T p.1 p.2‖ ^ 2 ∂(P.prod (uniformIndexMeasure n T)) =
      meanSquaredStationaryGap cfg gradU P T := by
  let μ := uniformIndexMeasure n T
  have : IsFiniteMeasure μ := ⟨by
    dsimp only [μ, uniformIndexMeasure]; rw [Measure.uniformOfFinset_apply]
    exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _)
      (by simp [Finset.card_univ, Fintype.card_prod, NeZero.ne n, NeZero.ne T])⟩
  let f : Ω × (Fin n × Fin T) → ℝ := fun p ↦
    ‖globalSmoothGrad gradU (uniformOutput cfg T p.1 p.2) +
      uniformOutputSubgrad cfg T p.1 p.2‖ ^ 2
  have hfa : AEStronglyMeasurable f (P.prod μ) := by
    have hsum : f = fun p ↦ ∑ a : Fin n × Fin T, (Prod.snd ⁻¹' {a}).indicator
        (fun z ↦ ‖globalSmoothGrad gradU (xHatIter cfg a.2.1 z.1 a.1) +
          wHatIter cfg a.2.1 z.1 a.1‖ ^ 2) p := by
      ext p
      rw [Finset.sum_eq_single p.2 (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
      simp [f, uniformOutput, uniformOutputSubgrad]
    rw [hsum]; exact Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦
      (hInt a.1 a.2).aestronglyMeasurable.comp_fst.indicator
        (measurable_snd (measurableSet_singleton a))
  rw [integral_prod_symm f ((integrable_prod_iff' hfa).mpr
    ⟨Eventually.of_forall fun ik ↦ hInt ik.1 ik.2, Integrable.of_finite⟩),
    integral_fintype (Integrable.of_finite)]
  have hwt : ∀ ik : Fin n × Fin T, μ.real {ik} = (n : ℝ)⁻¹ * (T : ℝ)⁻¹ := fun ik ↦ by
    simp only [μ, uniformIndexMeasure, measureReal_def,
      Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ ik),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_inv,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [hwt, smul_eq_mul, Fintype.sum_prod_type]
  rw [meanSquaredStationaryGap, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [f, uniformOutput, uniformOutputSubgrad]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n : ℝ)⁻¹ * (T : ℝ)⁻¹ *
    ∫ ω, ‖globalSmoothGrad gradU (xHatIter cfg k ω i) + wHatIter cfg k ω i‖ ^ 2 ∂P)]
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Lemma 5 (`lem:seq_bnd`, part 1, 0-based): if `V t ≤ q V (t-1) + Q (t-1) + C` for `t ≥ 1`. -/
theorem seq_bnd_zero {V Q : ℕ → ℝ} {C q : ℝ} (_hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV : ∀ t, 0 ≤ V t) (_hQ : ∀ t, 0 ≤ Q t)
    (hrec : ∀ t ≥ 1, V t ≤ q * V (t - 1) + Q (t - 1) + C) :
    ∀ T ≥ 1, ∑ t ∈ Finset.range (T + 1), V t ≤
      V 0 / (1 - q) + (∑ t ∈ Finset.range T, Q t) / (1 - q) + C * (T : ℝ) / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1; intro T hT
  have hsum : ∑ t ∈ Finset.Ico 1 (T + 1), V t ≤
      q * (∑ t ∈ Finset.range T, V t) + (∑ t ∈ Finset.range T, Q t) + C * (T : ℝ) := by
    have h1 := Finset.sum_le_sum fun t (ht : t ∈ Finset.Ico 1 (T + 1)) ↦
      hrec t (Finset.mem_Ico.mp ht).1
    have hshift : ∀ f : ℕ → ℝ, ∑ t ∈ Finset.Ico 1 (T + 1), f (t - 1) =
        ∑ t ∈ Finset.range T, f t := fun f ↦ by rw [Finset.sum_Ico_eq_sum_range]; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift V, hshift Q] at h1
    simpa [Nat.card_Ico, Finset.sum_const, nsmul_eq_mul, mul_comm C] using h1
  have hsplit : ∑ t ∈ Finset.range (T + 1), V t = V 0 + ∑ t ∈ Finset.Ico 1 (T + 1), V t := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos T)]
  have hqV : q * ∑ t ∈ Finset.range T, V t ≤ q * ∑ t ∈ Finset.range (T + 1), V t :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ T)) fun _ _ _ ↦ hV _) hq0
  have hmul : (∑ t ∈ Finset.range (T + 1), V t) * (1 - q) ≤
      V 0 + (∑ t ∈ Finset.range T, Q t) + C * (T : ℝ) := by linarith
  exact ((le_div_iff₀ h1q).mpr hmul).trans_eq (by ring)

/-- Lemma 5 (`lem:seq_bnd`, part 2, 1-based): if `V t ≤ q V (t-1) + Q (t-1) + C` for `t ≥ 2`. -/
theorem seq_bnd_one {V Q : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV : ∀ t ≥ 1, 0 ≤ V t) (hQ : ∀ t ≥ 1, 0 ≤ Q t)
    (hrec : ∀ t ≥ 2, V t ≤ q * V (t - 1) + Q (t - 1) + C) :
    ∀ T ≥ 2, ∑ t ∈ Finset.Icc 1 T, V t ≤
      V 1 / (1 - q) + (∑ t ∈ Finset.Icc 2 T, Q (t - 1)) / (1 - q) + C * (T : ℝ) / (1 - q) := by
  intro T hT
  have h0 := seq_bnd_zero (V := fun k ↦ V (k + 1)) (Q := fun k ↦ Q (k + 1)) hC hq0 hq1
    (fun k ↦ hV (k + 1) (by omega)) (fun k ↦ hQ (k + 1) (by omega)) (fun k hk ↦ by
      simpa [Nat.add_sub_cancel, Nat.sub_add_cancel hk] using hrec (k + 1) (by omega))
    (T - 1) (by omega)
  have hVsum : ∑ t ∈ Finset.Icc 1 T, V t = ∑ k ∈ Finset.range (T - 1 + 1), V (k + 1) := by
    rw [show T - 1 + 1 = T by omega, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]; simp [add_comm]
  have hQsum : ∑ t ∈ Finset.Icc 2 T, Q (t - 1) = ∑ k ∈ Finset.range (T - 1), Q (k + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [add_comm]
  rw [hVsum, hQsum]; have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hC_le : C * ((T - 1 : ℕ) : ℝ) / (1 - q) ≤ C * (T : ℝ) / (1 - q) := by
    gcongr; exact Nat.cast_le.mpr (Nat.sub_le T 1)
  exact h0.trans (by linarith)

/-- Zero-based variant of Lemma 5 for sums `∑_{k=0}^{T-1} V k`. -/
theorem seq_bnd_range {V Q : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hV : ∀ k, 0 ≤ V k) (hQ : ∀ k, 0 ≤ Q k)
    (hrec : ∀ k, V (k + 1) ≤ q * V k + Q k + C) :
    ∀ T ≥ 1, ∑ k ∈ Finset.range T, V k ≤
      V 0 / (1 - q) + (∑ k ∈ Finset.range (T - 1), Q k) / (1 - q) + C * (T : ℝ) / (1 - q) := by
  intro T hT; rcases eq_or_ne (T - 1) 0 with h0 | hne
  · have hT1 : T = 1 := by omega
    subst hT1; have h1q : 0 < 1 - q := sub_pos.mpr hq1
    simpa using add_le_add ((le_div_iff₀ h1q).mpr (by nlinarith [hV 0])) (div_nonneg hC h1q.le)
  · have h0 := seq_bnd_zero hC hq0 hq1 hV hQ (fun t ht ↦ by
      have := hrec (t - 1); rwa [Nat.sub_add_cancel ht] at this) (T - 1) (Nat.pos_of_ne_zero hne)
    rw [show T - 1 + 1 = T by omega] at h0; have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hC_le : C * ((T - 1 : ℕ) : ℝ) / (1 - q) ≤ C * (T : ℝ) / (1 - q) := by
      gcongr; exact Nat.cast_le.mpr (Nat.sub_le T 1)
    exact h0.trans (by linarith)

end ErrorsAndSequenceLemma

end Papers.arxiv_2405_07100
