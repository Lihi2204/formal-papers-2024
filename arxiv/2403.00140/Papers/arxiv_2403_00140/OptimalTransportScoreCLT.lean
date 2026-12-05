module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Arsenteva, Mohamed Amine Benadjaoud,
   Hervé Cardot, "Bootstrap inference for linear regression between variables that are never
   jointly observed: application in in vivo experiments", arXiv:2403.00140 (v1),
   https://arxiv.org/abs/2403.00140. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00140.AppendixTheorems
public import Papers.arxiv_2403_00140.OptimalTransportConsistency
public import Papers.arxiv_2403_00140.OptimalTransportHessian

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Optimal-Transport Score Smoothness, Covariance, and Score CLT

This module develops the stacked moment feature representation, joint $C^2$ smoothness of the
optimal-transport estimating score, the asymptotic score covariance $\Sigma_{\mathrm{score}}$,
the sandwich matrix $\boldsymbol{\Gamma}_W$, and the root-`n` multivariate Gaussian CLT for the
score vector $\sqrt{n + 1} \nabla \varphi_n(\boldsymbol{\theta}_0)$ in Polina Arsenteva,
Mohamed Amine Benadjaoud, and Hervé Cardot, *"Bootstrap inference for linear regression between
variables that are never jointly observed: application in in vivo experiments"*,
`arXiv:2403.00140v1`, under standard Lean axioms.

## Main declarations

- Fourth-moment equivalence and stacked feature moments:
  `Papers.arxiv_2403_00140.memLp_Y_four_iff_memLp_eps_four`,
  `Papers.arxiv_2403_00140.memLp_X_cond_four`,
  `Papers.arxiv_2403_00140.memLp_Y_cond_four`,
  `Papers.arxiv_2403_00140.OtXIdx`, `Papers.arxiv_2403_00140.OtYIdx`,
  `Papers.arxiv_2403_00140.OtMomentIdx`,
  `Papers.arxiv_2403_00140.otXFeat`, `Papers.arxiv_2403_00140.otYFeat`,
  `Papers.arxiv_2403_00140.otStackMeanX`, `Papers.arxiv_2403_00140.otStackMeanY`,
  `Papers.arxiv_2403_00140.otStackVarY`, `Papers.arxiv_2403_00140.otStackStdY`,
  `Papers.arxiv_2403_00140.otStackCovX`, `Papers.arxiv_2403_00140.popOtMoments`,
  `Papers.arxiv_2403_00140.empOtMoments`.
- Score map, joint $C^2$ smoothness, and score CLT:
  `Papers.arxiv_2403_00140.otGradJoint`, `Papers.arxiv_2403_00140.otScoreMap`,
  `Papers.arxiv_2403_00140.otGradJointDomain`,
  `Papers.arxiv_2403_00140.isOpen_otGradJointDomain`,
  `Papers.arxiv_2403_00140.otScoreMap_emp_eq_gradient`,
  `Papers.arxiv_2403_00140.otScoreMap_pop_eq_zero`,
  `Papers.arxiv_2403_00140.contDiffOn_otGradJoint`,
  `Papers.arxiv_2403_00140.contDiffAt_otGradJoint`,
  `Papers.arxiv_2403_00140.contDiffAt_otScoreMap`,
  `Papers.arxiv_2403_00140.otMomentInputCov`,
  `Papers.arxiv_2403_00140.posSemidef_otMomentInputCov`,
  `Papers.arxiv_2403_00140.otScoreJacobian`,
  `Papers.arxiv_2403_00140.hasFDerivAt_otScoreMap`,
  `Papers.arxiv_2403_00140.otScoreCov`,
  `Papers.arxiv_2403_00140.posSemidef_otScoreCov`,
  `Papers.arxiv_2403_00140.otAsympCov`,
  `Papers.arxiv_2403_00140.posSemidef_otAsympCov`,
  `Papers.arxiv_2403_00140.tendstoInDistribution_otScore_emp`.

## Source correspondence

Source: `Vivo_LR_11-24.tex` (`arXiv:2403.00140v1`).

- `\label{prop:ot_asympt_norm}` (`Vivo_LR_11-24.tex:272-282, 660-762`): `otGradJoint`, `otScoreMap`,
  `otAsympCov`, `tendstoInDistribution_otScore_emp`.

## Formalization Notes

- In `\label{prop:ot_asympt_norm}` (`Vivo_LR_11-24.tex:272-281, 662`), finite fourth moments of the
  covariate $\mathbf{X}$ alone together with $\mathbb{E}(Y^2) < \infty$ do not guarantee finite
  fourth moments of $Y$ (equivalently of $\epsilon$); asymptotic normality requires
  `MemLp Y 4 P` (`MemLp ε 4 P`), interiority `joinParam β (Var[ε; P]) ∈ interior Θ` on
  $\Theta \subseteq \{\boldsymbol{\theta} \mid \sigma^2 \ge 0\}$ (implying $\sigma_\epsilon^2 > 0$),
  and handles general positive weights $\pi_k > 0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_00140

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section FourthMomentAndScoreMap

/-- Under a grouped linear regression model with `MemLp X 4 P`, `Y` has finite fourth moment if
and only if the residual `ε` has finite fourth moment. -/
theorem memLp_Y_four_iff_memLp_eps_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) :
    MemLp Y 4 P ↔ MemLp ε 4 P := by
  have hY_model := (isGroupedLinearModel_iff.mp h).2.2.2.2.2.2.2.2
  have hlin : MemLp (fun ω ↦ ⟪slopeVec β, X ω⟫_ℝ) 4 P :=
    (innerSL ℝ (slopeVec β)).comp_memLp' hX4
  have haff : MemLp (fun ω ↦ β 0 + ⟪slopeVec β, X ω⟫_ℝ) 4 P :=
    (memLp_const (β 0)).add hlin
  constructor
  · intro hY4
    have heq : ε = fun ω ↦ Y ω - (β 0 + ⟪slopeVec β, X ω⟫_ℝ) := funext fun ω ↦ by
      linarith [hY_model ω]
    rw [heq]
    exact hY4.sub haff
  · intro hε4
    have heq : Y = fun ω ↦ (β 0 + ⟪slopeVec β, X ω⟫_ℝ) + ε ω := funext hY_model
    rw [heq]
    exact haff.add hε4

/-- Fourth-moment integrability of `X` under `P` passes to each conditional group measure
`P[|G ⁻¹' {k}]`. -/
theorem memLp_X_cond_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (k : Fin K) :
    MemLp X 4 (P[|G ⁻¹' {k}]) := by
  have hG_pos := (isGroupedLinearModel_iff.mp h).2.2.2.2.2.2.2.1 k
  exact (hX4.restrict (G ⁻¹' {k})).smul_measure (ENNReal.inv_ne_top.mpr hG_pos)

/-- Fourth-moment integrability of `Y` under `P` passes to each conditional group measure
`P[|G ⁻¹' {k}]`. -/
theorem memLp_Y_cond_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hY4 : MemLp Y 4 P) (k : Fin K) :
    MemLp Y 4 (P[|G ⁻¹' {k}]) := by
  have hG_pos := (isGroupedLinearModel_iff.mp h).2.2.2.2.2.2.2.1 k
  exact (hY4.restrict (G ⁻¹' {k})).smul_measure (ENNReal.inv_ne_top.mpr hG_pos)

/-- Stacked within-group covariate feature index `Fin d ⊕ (Fin d × Fin d)` collecting first
moments and uncentered second cross-moments. -/
abbrev OtXIdx (d : ℕ) := Fin d ⊕ (Fin d × Fin d)

/-- Stacked within-group response feature index `Fin 2` collecting `(Y, Y ^ 2)`. -/
abbrev OtYIdx := Fin 2

/-- Combined stacked moment index across all `K` covariate groups and all `K` response groups. -/
abbrev OtMomentIdx (d K : ℕ) := (Σ _ : Fin K, OtXIdx d) ⊕ (Σ _ : Fin K, OtYIdx)

/-- Stacked covariate feature map `x ↦ (x, x ⊗ x)` into `EuclideanSpace ℝ (OtXIdx d)`. -/
noncomputable def otXFeat {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (OtXIdx d) :=
  WithLp.toLp 2 (Sum.elim (fun r : Fin d ↦ x r) (fun p : Fin d × Fin d ↦ x p.1 * x p.2))

lemma otXFeat_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    otXFeat x =
      WithLp.toLp 2 (Sum.elim (fun r : Fin d ↦ x r) (fun p : Fin d × Fin d ↦ x p.1 * x p.2)) := by
  rfl

@[simp]
lemma otXFeat_inl {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    otXFeat x (Sum.inl r) = x r := by rfl

@[simp]
lemma otXFeat_inr {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (p : Fin d × Fin d) :
    otXFeat x (Sum.inr p) = x p.1 * x p.2 := by rfl

/-- Stacked response feature map `y ↦ (y, y ^ 2)` into `EuclideanSpace ℝ OtYIdx`. -/
noncomputable def otYFeat (y : ℝ) : EuclideanSpace ℝ OtYIdx :=
  WithLp.toLp 2 ![y, y ^ 2]

lemma otYFeat_def (y : ℝ) : otYFeat y = WithLp.toLp 2 ![y, y ^ 2] := by rfl

@[simp]
lemma otYFeat_zero (y : ℝ) : otYFeat y 0 = y := by rfl

@[simp]
lemma otYFeat_one (y : ℝ) : otYFeat y 1 = y ^ 2 := by rfl

/-- Continuity and measurability of `otXFeat`. -/
theorem measurable_otXFeat {d : ℕ} : Measurable (otXFeat (d := d)) := by
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ ?_)).measurable
  rcases s with r | p
  · exact (EuclideanSpace.proj (𝕜 := ℝ) r).continuous
  · exact (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous

/-- Continuity and measurability of `otYFeat`. -/
theorem measurable_otYFeat : Measurable otYFeat := by
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)).measurable
  fin_cases i
  · exact continuous_id
  · exact continuous_pow 2

private lemma holderTriple_four_four_two : ENNReal.HolderTriple (4 : ENNReal) 4 2 := by
  refine ⟨?_⟩
  rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inr (by norm_num))
    (Or.inr (by norm_num)), ← two_mul, mul_comm (2 : ℝ≥0∞) _, mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]

private lemma memLp_euclid_iff_coord {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] {f : Ω → EuclideanSpace ℝ ι} {p : ℝ≥0∞} (_hp : 1 ≤ p)
    (hf_coord : ∀ s : ι, MemLp (fun ω ↦ f ω s) p μ) :
    MemLp f p μ := by
  classical
  let emb (s : ι) : ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single s (1 : ℝ))
  have heq : f = fun ω ↦ ∑ s : ι, (emb s ∘ fun ω' ↦ f ω' s) ω := by
    ext ω t
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [emb, EuclideanSpace.single]
  rw [heq]
  exact memLp_finsetSum Finset.univ fun s _ ↦ (emb s).comp_memLp' (hf_coord s)

/-- Conditional square-integrability of `otXFeat ∘ X` given `G = k` under `MemLp X 4 P`. -/
theorem memLp_otXFeat_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (k : Fin K) :
    MemLp (fun ω ↦ otXFeat (X ω)) 2 (P[|G ⁻¹' {k}]) := by
  have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
  have hXk4 : MemLp X 4 (P[|G ⁻¹' {k}]) := memLp_X_cond_four h hX4 k
  have hcoord4 (r : Fin d) : MemLp (fun ω ↦ X ω r) 4 (P[|G ⁻¹' {k}]) := hXk4.eval_piLp r
  refine memLp_euclid_iff_coord one_le_two fun s ↦ ?_
  rcases s with r | ⟨r, c⟩
  · simpa only [otXFeat_inl] using (hcoord4 r).mono_exponent (by norm_num)
  · have := holderTriple_four_four_two
    have hm : MemLp ((fun ω ↦ X ω r) * (fun ω ↦ X ω c)) 2 (P[|G ⁻¹' {k}]) :=
      (hcoord4 r).mul (hcoord4 c)
    rw [Pi.mul_def] at hm
    simpa only [otXFeat_inr] using hm

/-- Conditional square-integrability of `otYFeat ∘ Y` given `G = k` under `MemLp Y 4 P`. -/
theorem memLp_otYFeat_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hY4 : MemLp Y 4 P) (k : Fin K) :
    MemLp (fun ω ↦ otYFeat (Y ω)) 2 (P[|G ⁻¹' {k}]) := by
  have hprob : IsProbabilityMeasure (P[|G ⁻¹' {k}]) := isProbabilityMeasure_cond_group h k
  have hYk4 : MemLp Y 4 (P[|G ⁻¹' {k}]) := memLp_Y_cond_four h hY4 k
  refine memLp_euclid_iff_coord one_le_two fun i ↦ ?_
  fin_cases i
  · simpa only [Fin.zero_eta, Fin.isValue, otYFeat_zero] using hYk4.mono_exponent (by norm_num)
  · have := holderTriple_four_four_two
    have hm : MemLp (Y * Y) 2 (P[|G ⁻¹' {k}]) := hYk4.mul hYk4
    rw [Pi.mul_def] at hm
    simpa only [Fin.mk_one, Fin.isValue, otYFeat_one, sq] using hm

/-- Unpacks the group-`k` covariate mean vector from a stacked moment vector `z`. -/
noncomputable def otStackMeanX {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d ↦ z (Sum.inl ⟨k, Sum.inl r⟩)

lemma otStackMeanX_def {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackMeanX z k = WithLp.toLp 2 fun r : Fin d ↦ z (Sum.inl ⟨k, Sum.inl r⟩) := by rfl

@[simp]
lemma otStackMeanX_apply {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K)
    (r : Fin d) :
    otStackMeanX z k r = z (Sum.inl ⟨k, Sum.inl r⟩) := by rfl

/-- Unpacks the group-`k` response mean from a stacked moment vector `z`. -/
noncomputable def otStackMeanY {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    ℝ :=
  z (Sum.inr ⟨k, 0⟩)

lemma otStackMeanY_def {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackMeanY z k = z (Sum.inr ⟨k, 0⟩) := by rfl

@[simp]
lemma otStackMeanY_apply {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackMeanY z k = z (Sum.inr ⟨k, 0⟩) := by rfl

/-- Unpacks the group-`k` response variance from a stacked moment vector `z`. -/
noncomputable def otStackVarY {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    ℝ :=
  z (Sum.inr ⟨k, 1⟩) - (otStackMeanY z k) ^ 2

lemma otStackVarY_def {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackVarY z k = z (Sum.inr ⟨k, 1⟩) - (otStackMeanY z k) ^ 2 := by rfl

@[simp]
lemma otStackVarY_apply {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackVarY z k = z (Sum.inr ⟨k, 1⟩) - (otStackMeanY z k) ^ 2 := by rfl

/-- Unpacks the group-`k` response standard deviation from a stacked moment vector `z`. -/
noncomputable def otStackStdY {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) : ℝ :=
  √(otStackVarY z k)

lemma otStackStdY_def {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackStdY z k = √(otStackVarY z k) := by rfl

@[simp]
lemma otStackStdY_apply {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackStdY z k = √(otStackVarY z k) := by rfl

/-- Unpacks the group-`k` covariate covariance matrix from a stacked moment vector `z`. -/
noncomputable def otStackCovX {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ z (Sum.inl ⟨k, Sum.inr (r, c)⟩) - otStackMeanX z k r * otStackMeanX z k c

lemma otStackCovX_def {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K) :
    otStackCovX z k = Matrix.of fun r c ↦
      z (Sum.inl ⟨k, Sum.inr (r, c)⟩) - otStackMeanX z k r * otStackMeanX z k c := by rfl

@[simp]
lemma otStackCovX_apply {d K : ℕ} (z : EuclideanSpace ℝ (OtMomentIdx d K)) (k : Fin K)
    (r c : Fin d) :
    otStackCovX z k r c =
      z (Sum.inl ⟨k, Sum.inr (r, c)⟩) - otStackMeanX z k r * otStackMeanX z k c := by rfl

/-- Joint score map `(θ, z) ↦ otGrad π (otStackMeanX z) (otStackMeanY z) (otStackStdY z)
(otStackCovX z) θ` as a function of both parameter `θ` and stacked moments `z`. -/
noncomputable def otGradJoint {d K : ℕ} (π : Fin K → ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K)) :
    EuclideanSpace ℝ (Fin (d + 2)) :=
  otGrad π (otStackMeanX p.2) (otStackMeanY p.2) (otStackStdY p.2) (otStackCovX p.2) p.1

lemma otGradJoint_def {d K : ℕ} (π : Fin K → ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K)) :
    otGradJoint π p =
      otGrad π (otStackMeanX p.2) (otStackMeanY p.2) (otStackStdY p.2) (otStackCovX p.2) p.1 := by
  rfl

/-- Curried score map `z ↦ otGradJoint π (θ, z)` used for delta-method differentiation at fixed
parameter `θ`. -/
noncomputable def otScoreMap {d K : ℕ} (π : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2)))
    (z : EuclideanSpace ℝ (OtMomentIdx d K)) : EuclideanSpace ℝ (Fin (d + 2)) :=
  otGradJoint π (θ, z)

lemma otScoreMap_def {d K : ℕ} (π : Fin K → ℝ) (θ : EuclideanSpace ℝ (Fin (d + 2)))
    (z : EuclideanSpace ℝ (OtMomentIdx d K)) :
    otScoreMap π θ z = otGradJoint π (θ, z) := by rfl

/-- Stacked population moments `(E[otXFeat X | G = k], E[otYFeat Y | G = k])_k` in
`EuclideanSpace ℝ (OtMomentIdx d K)`. -/
noncomputable def popOtMoments {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) :
    EuclideanSpace ℝ (OtMomentIdx d K) :=
  WithLp.toLp 2 (Sum.elim
    (fun p : Σ _ : Fin K, OtXIdx d ↦ (∫ ω, otXFeat (X ω) ∂(P[|G ⁻¹' {p.1}])) p.2)
    (fun q : Σ _ : Fin K, OtYIdx ↦ (∫ ω, otYFeat (Y ω) ∂(P[|G ⁻¹' {q.1}])) q.2))

lemma popOtMoments_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) :
    popOtMoments P X Y G = WithLp.toLp 2 (Sum.elim
      (fun p : Σ _ : Fin K, OtXIdx d ↦ (∫ ω, otXFeat (X ω) ∂(P[|G ⁻¹' {p.1}])) p.2)
      (fun q : Σ _ : Fin K, OtYIdx ↦ (∫ ω, otYFeat (Y ω) ∂(P[|G ⁻¹' {q.1}])) q.2)) := by rfl

/-- Unpacking `otStackMeanX` on `popOtMoments` recovers `condMeanX`. -/
theorem otStackMeanX_popOtMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (k : Fin K) :
    otStackMeanX (popOtMoments P X Y G) k = condMeanX P X G k := by
  have hprob := isProbabilityMeasure_cond_group h k
  have hXk_int : Integrable (fun ω ↦ otXFeat (X ω)) (P[|G ⁻¹' {k}]) :=
    (memLp_otXFeat_cond h hX4 k).integrable one_le_two
  have hX_int : Integrable X (P[|G ⁻¹' {k}]) :=
    ((memLp_X_cond_four h hX4 k).mono_exponent (by norm_num)).integrable one_le_two
  ext r
  rw [otStackMeanX_apply, popOtMoments_def, WithLp.ofLp_toLp, Sum.elim_inl, condMeanX_apply,
    eval_integral_piLp (fun s ↦ hXk_int.eval_piLp s) (Sum.inl r),
    eval_integral_piLp (fun a ↦ hX_int.eval_piLp a) r]
  simp only [otXFeat_inl]

/-- Unpacking `otStackMeanY` on `popOtMoments` recovers `condMeanY`. -/
theorem otStackMeanY_popOtMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hY4 : MemLp Y 4 P) (k : Fin K) :
    otStackMeanY (popOtMoments P X Y G) k = condMeanY P Y G k := by
  have hprob := isProbabilityMeasure_cond_group h k
  have hYk_int : Integrable (fun ω ↦ otYFeat (Y ω)) (P[|G ⁻¹' {k}]) :=
    (memLp_otYFeat_cond h hY4 k).integrable one_le_two
  rw [otStackMeanY_apply, popOtMoments_def, WithLp.ofLp_toLp, Sum.elim_inr, condMeanY_apply,
    eval_integral_piLp (fun i ↦ hYk_int.eval_piLp i) 0]
  simp only [otYFeat_zero]

/-- Unpacking `otStackVarY` on `popOtMoments` recovers `condVarY`. -/
theorem otStackVarY_popOtMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hY4 : MemLp Y 4 P) (k : Fin K) :
    otStackVarY (popOtMoments P X Y G) k = condVarY P Y G k := by
  have hprob := isProbabilityMeasure_cond_group h k
  have hYk2 : MemLp Y 2 (P[|G ⁻¹' {k}]) := (memLp_Y_cond_four h hY4 k).mono_exponent (by norm_num)
  have hYk_int : Integrable (fun ω ↦ otYFeat (Y ω)) (P[|G ⁻¹' {k}]) :=
    (memLp_otYFeat_cond h hY4 k).integrable one_le_two
  have h1 : (∫ ω, otYFeat (Y ω) ∂(P[|G ⁻¹' {k}])) 1 = ∫ ω, Y ω ^ 2 ∂(P[|G ⁻¹' {k}]) := by
    rw [eval_integral_piLp (fun i ↦ hYk_int.eval_piLp i) 1]
    simp only [otYFeat_one]
  rw [otStackVarY_apply, otStackMeanY_popOtMoments h hY4 k, popOtMoments_def, WithLp.ofLp_toLp,
    Sum.elim_inr, h1, condVarY_apply, condMeanY_apply, variance_eq_sub hYk2]
  rfl

/-- Unpacking `otStackStdY` on `popOtMoments` recovers `condStdY`. -/
theorem otStackStdY_popOtMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hY4 : MemLp Y 4 P) (k : Fin K) :
    otStackStdY (popOtMoments P X Y G) k = condStdY P Y G k := by
  rw [otStackStdY_apply, otStackVarY_popOtMoments h hY4 k, condStdY_apply]

/-- Unpacking `otStackCovX` on `popOtMoments` recovers `condCovX`. -/
theorem otStackCovX_popOtMoments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (k : Fin K) :
    otStackCovX (popOtMoments P X Y G) k = condCovX P X G k := by
  have hprob := isProbabilityMeasure_cond_group h k
  have hXk2 : MemLp X 2 (P[|G ⁻¹' {k}]) := (memLp_X_cond_four h hX4 k).mono_exponent (by norm_num)
  have hXk_int : Integrable (fun ω ↦ otXFeat (X ω)) (P[|G ⁻¹' {k}]) :=
    (memLp_otXFeat_cond h hX4 k).integrable one_le_two
  have hX_int : Integrable X (P[|G ⁻¹' {k}]) := hXk2.integrable one_le_two
  ext r c
  rw [otStackCovX_apply, otStackMeanX_popOtMoments h hX4 k, popOtMoments_def, WithLp.ofLp_toLp,
    Sum.elim_inl, condCovX_apply, covMatrix_map_apply hXk2 r c,
    covariance_eq_sub (hXk2.eval_piLp r) (hXk2.eval_piLp c),
    eval_integral_piLp (fun s ↦ hXk_int.eval_piLp s) (Sum.inr (r, c)),
    condMeanX_apply, eval_integral_piLp (fun a ↦ hX_int.eval_piLp a) r,
    eval_integral_piLp (fun a ↦ hX_int.eval_piLp a) c]
  simp only [otXFeat_inr]
  rfl

/-- Stacked empirical moments `(TauCeti.finiteMean ℝ (otXFeat ∘ xSample k),
TauCeti.finiteMean ℝ (otYFeat ∘ ySample k))_k` in `EuclideanSpace ℝ (OtMomentIdx d K)`. -/
noncomputable def empOtMoments {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) : EuclideanSpace ℝ (OtMomentIdx d K) :=
  WithLp.toLp 2 (Sum.elim
    (fun p : Σ _ : Fin K, OtXIdx d ↦
      TauCeti.finiteMean ℝ (fun i : Fin (nx p.1) ↦ otXFeat (xSample p.1 i)) p.2)
    (fun q : Σ _ : Fin K, OtYIdx ↦
      TauCeti.finiteMean ℝ (fun i : Fin (ny q.1) ↦ otYFeat (ySample q.1 i)) q.2))

lemma empOtMoments_def {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) :
    empOtMoments xSample ySample = WithLp.toLp 2 (Sum.elim
      (fun p : Σ _ : Fin K, OtXIdx d ↦
        TauCeti.finiteMean ℝ (fun i : Fin (nx p.1) ↦ otXFeat (xSample p.1 i)) p.2)
      (fun q : Σ _ : Fin K, OtYIdx ↦
        TauCeti.finiteMean ℝ (fun i : Fin (ny q.1) ↦ otYFeat (ySample q.1 i)) q.2)) := by rfl

/-- Unpacking `otStackMeanX` on `empOtMoments` recovers `sampleGroupMeanX`. -/
@[simp]
theorem otStackMeanX_empOtMoments {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    otStackMeanX (empOtMoments xSample ySample) k = sampleGroupMeanX xSample k := by
  ext r
  rw [otStackMeanX_apply, empOtMoments_def, WithLp.ofLp_toLp, Sum.elim_inl,
    finiteMean_apply, Fintype.card_fin, sampleGroupMeanX_eq_finiteMean, finiteMean_apply,
    Fintype.card_fin]
  simp only [otXFeat_inl]

/-- Unpacking `otStackMeanY` on `empOtMoments` recovers `sampleGroupMeanY`. -/
theorem otStackMeanY_empOtMoments {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    otStackMeanY (empOtMoments xSample ySample) k = sampleGroupMeanY ySample k := by
  rw [otStackMeanY_apply, empOtMoments_def, WithLp.ofLp_toLp, Sum.elim_inr,
    finiteMean_apply, Fintype.card_fin, sampleGroupMeanY_eq_finiteMean,
    TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul]
  simp only [otYFeat_zero]

/-- Unpacking `otStackVarY` on `empOtMoments` recovers `sampleGroupVarY`. -/
theorem otStackVarY_empOtMoments {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    otStackVarY (empOtMoments xSample ySample) k = sampleGroupVarY ySample k := by
  rw [otStackVarY_apply, otStackMeanY_empOtMoments, empOtMoments_def, WithLp.ofLp_toLp,
    Sum.elim_inr, finiteMean_apply, Fintype.card_fin, sampleGroupVarY_apply]
  simp only [otYFeat_one]

/-- Unpacking `otStackStdY` on `empOtMoments` recovers `sampleGroupStdY`. -/
theorem otStackStdY_empOtMoments {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    otStackStdY (empOtMoments xSample ySample) k = sampleGroupStdY ySample k := by
  rw [otStackStdY_apply, otStackVarY_empOtMoments, sampleGroupStdY_apply]

/-- Unpacking `otStackCovX` on `empOtMoments` recovers `sampleGroupCovX`. -/
@[simp]
theorem otStackCovX_empOtMoments {d K : ℕ} {nx ny : Fin K → ℕ}
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (k : Fin K) :
    otStackCovX (empOtMoments xSample ySample) k = sampleGroupCovX xSample k := by
  ext r c
  rw [otStackCovX_apply, otStackMeanX_empOtMoments, empOtMoments_def, WithLp.ofLp_toLp,
    Sum.elim_inl, finiteMean_apply, Fintype.card_fin, sampleGroupCovX_apply]
  simp only [otXFeat_inr]

/-- On `Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)` for `0 < σ₀Sq`, evaluating `otScoreMap`
at the stacked empirical moments recovers the empirical Euclidean gradient
`gradient (otEmpiricalLoss π xSample ySample) θ`. -/
theorem otScoreMap_emp_eq_gradient {d K : ℕ} {nx ny : Fin K → ℕ} (π : Fin K → ℝ)
    (xSample : (k : Fin K) → Fin (nx k) → EuclideanSpace ℝ (Fin d))
    (ySample : (k : Fin K) → Fin (ny k) → ℝ) (β₀ : EuclideanSpace ℝ (Fin (d + 1)))
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) {θ : EuclideanSpace ℝ (Fin (d + 2))}
    (hθ : θ ∈ Metric.closedBall (joinParam β₀ σ₀Sq) (σ₀Sq / 2)) :
    otScoreMap π θ (empOtMoments xSample ySample) =
      gradient (otEmpiricalLoss π xSample ySample) θ := by
  rw [otScoreMap_def, otGradJoint_def]
  have h1 : otStackMeanX (empOtMoments xSample ySample) = sampleGroupMeanX xSample :=
    funext (otStackMeanX_empOtMoments xSample ySample)
  have h2 : otStackMeanY (empOtMoments xSample ySample) = sampleGroupMeanY ySample :=
    funext (otStackMeanY_empOtMoments xSample ySample)
  have h3 : otStackStdY (empOtMoments xSample ySample) = sampleGroupStdY ySample :=
    funext (otStackStdY_empOtMoments xSample ySample)
  have h4 : otStackCovX (empOtMoments xSample ySample) = sampleGroupCovX xSample :=
    funext (otStackCovX_empOtMoments xSample ySample)
  rw [h1, h2, h3, h4, gradient_otEmpiricalLoss_eq π xSample ySample β₀ hσ hθ]

/-- At the true parameter `joinParam β (Var[ε; P])` and population moments `popOtMoments`,
`otScoreMap` vanishes whenever `0 < Var[ε; P]`. -/
theorem otScoreMap_pop_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) :
    otScoreMap π (joinParam β (Var[ε; P])) (popOtMoments P X Y G) = 0 := by
  rw [otScoreMap_def, otGradJoint_def]
  have h1 : otStackMeanX (popOtMoments P X Y G) = condMeanX P X G :=
    funext (otStackMeanX_popOtMoments h hX4)
  have h2 : otStackMeanY (popOtMoments P X Y G) = condMeanY P Y G :=
    funext (otStackMeanY_popOtMoments h hY4)
  have h3 : otStackStdY (popOtMoments P X Y G) = condStdY P Y G :=
    funext (otStackStdY_popOtMoments h hY4)
  have h4 : otStackCovX (popOtMoments P X Y G) = condCovX P X G :=
    funext (otStackCovX_popOtMoments h hX4)
  rw [h1, h2, h3, h4]
  exact otGrad_true_eq_zero h (hX4.mono_exponent (by norm_num)) hVar π

end FourthMomentAndScoreMap

section ScoreSmoothnessAndCLT

/-- Joint smooth locus `{(θ, z)}` on which every within-group response variance `otStackVarY z k`
and every optimal-transport radical `quadFormSymm (otStackCovX z k) (slopeVec (paramBeta θ)) +
paramSigmaSq θ` is strictly positive. -/
def otGradJointDomain (d K : ℕ) :
    Set (EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K)) :=
  {p | ∀ k : Fin K, 0 < otStackVarY p.2 k ∧
    0 < quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1}

lemma otGradJointDomain_def (d K : ℕ) :
    otGradJointDomain d K =
      {p | ∀ k : Fin K, 0 < otStackVarY p.2 k ∧
        0 < quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1} := by
  rfl

private lemma continuous_otStackMeanX {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanX z k :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inl r⟩ : OtMomentIdx d K)).continuous)

private lemma continuous_otStackMeanY {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackMeanY z k :=
  (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (0 : OtYIdx)⟩ : OtMomentIdx d K)).continuous

private lemma continuous_otStackVarY {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackVarY z k := by
  simp_rw [otStackVarY_apply, otStackMeanY_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (1 : OtYIdx)⟩ : OtMomentIdx d K)).continuous.sub
    ((continuous_otStackMeanY k).pow 2)

private lemma continuous_otStackStdY {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackStdY z k :=
  (continuous_otStackVarY k).sqrt

private lemma continuous_otStackCovX {d K : ℕ} (k : Fin K) :
    Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦ otStackCovX z k := by
  refine continuous_matrix fun r c ↦ ?_
  simp_rw [otStackCovX_apply]
  exact (EuclideanSpace.proj (𝕜 := ℝ)
    (Sum.inl ⟨k, Sum.inr (r, c)⟩ : OtMomentIdx d K)).continuous.sub
    (((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.comp (continuous_otStackMeanX k)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp (continuous_otStackMeanX k)))

lemma continuous_slopeVec_paramBeta {d : ℕ} :
    Continuous fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦ slopeVec (paramBeta θ) := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦ slopeVec (paramBeta θ)) =
      fun θ ↦ WithLp.toLp 2 fun j : Fin d ↦ θ j.succ.castSucc := by
    ext θ j; simp [slopeVec_apply, paramBeta_apply]
  rw [heq]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j.succ.castSucc).continuous)

lemma continuous_paramSigmaSq {d : ℕ} :
    Continuous fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦ paramSigmaSq θ := by
  have heq : (fun θ : EuclideanSpace ℝ (Fin (d + 2)) ↦ paramSigmaSq θ) =
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (d + 1)) := by
    ext θ; simp [paramSigmaSq_apply]
  rw [heq]
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (d + 1))).continuous

/-- The joint score domain `otGradJointDomain d K` is open. -/
theorem isOpen_otGradJointDomain (d K : ℕ) : IsOpen (otGradJointDomain d K) := by
  have hset : otGradJointDomain d K =
      ⋂ k : Fin K,
        ((fun p : EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K) ↦
            otStackVarY p.2 k) ⁻¹' Set.Ioi 0) ∩
        ((fun p : EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K) ↦
            quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1) ⁻¹'
          Set.Ioi 0) := by
    ext p
    simp [otGradJointDomain_def]
  rw [hset]
  refine isOpen_iInter_of_finite fun k ↦ IsOpen.inter ?_ ?_
  · exact isOpen_Ioi.preimage ((continuous_otStackVarY k).comp continuous_snd)
  · refine isOpen_Ioi.preimage ?_
    have hcov : Continuous fun p :
        EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K) ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) :=
      (Matrix.continuous_toEuclideanCLM.comp
        ((continuous_otStackCovX k).comp continuous_snd)).clm_apply
        (continuous_slopeVec_paramBeta.comp continuous_fst)
    have hq : Continuous fun p :
        EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K) ↦
        quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) := by
      simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact (continuous_slopeVec_paramBeta.comp continuous_fst).inner hcov
    exact hq.add (continuous_paramSigmaSq.comp continuous_fst)

theorem quadFormSymm_nonneg_of_posSemidef_matrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadFormSymm A v := by
  rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), PiLp.inner_apply]
  have hdot : (∑ r : Fin d, ⟪v r, (Matrix.toEuclideanCLM (𝕜 := ℝ) A v) r⟫_ℝ) =
      star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply, star_trivial,
      dotProduct]
    exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  rw [hdot]
  exact hA.dotProduct_mulVec_nonneg v.ofLp

theorem posSemidef_condCovX_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX : MemLp X 2 P) (k : Fin K) :
    (condCovX P X G k).PosSemidef := by
  have hX_m := (isGroupedLinearModel_iff.mp h).1
  have := isProbabilityMeasure_cond_group h k
  rw [condCovX_apply]
  exact TauCeti.posSemidef_covMatrix _
    ((memLp_map_measure_iff aestronglyMeasurable_id hX_m.aemeasurable).mpr (memLp_X_cond h hX k))

private lemma mem_otGradJointDomain_pop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) :
    (joinParam β (Var[ε; P]), popOtMoments P X Y G) ∈ otGradJointDomain d K := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  intro k
  have hq_nn : 0 ≤ quadFormSymm (condCovX P X G k) (slopeVec β) :=
    quadFormSymm_nonneg_of_posSemidef_matrix (posSemidef_condCovX_of_memLp h hX2 k) _
  have hvar_k : condVarY P Y G k = Var[ε; P] + quadFormSymm (condCovX P X G k) (slopeVec β) :=
    condVarY_eq h hX2 k
  refine ⟨?_, ?_⟩
  · rw [otStackVarY_popOtMoments h hY4 k, hvar_k]
    linarith
  · rw [otStackCovX_popOtMoments h hX4 k, paramBeta_joinParam, paramSigmaSq_joinParam]
    linarith

/-- Smoothness (`ContDiffOn ℝ n`) of the joint optimal-transport score map `otGradJoint π` on
`otGradJointDomain d K`. -/
theorem contDiffOn_otGradJoint {d K : ℕ} (n : WithTop ℕ∞) (π : Fin K → ℝ) :
    ContDiffOn ℝ n (otGradJoint π) (otGradJointDomain d K) := by
  let E := EuclideanSpace ℝ (Fin (d + 2)) × EuclideanSpace ℝ (OtMomentIdx d K)
  let U : Set E := otGradJointDomain d K
  have hdecomp : otGradJoint π =
      fun p : E ↦ ∑ i : Fin (d + 2), (otGradJoint π p i) • EuclideanSpace.single i (1 : ℝ) := by
    ext p t
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdecomp]
  refine ContDiffOn.sum fun i _ ↦ ?_
  refine ((?_ : ContDiffOn ℝ n (fun p : E ↦ otGradJoint π p i) U).smul contDiffOn_const)
  let pθ (a : Fin (d + 2)) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).comp (ContinuousLinearMap.fst ℝ _ _)
  let px (k : Fin K) (r : Fin d) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inl r⟩ : OtMomentIdx d K)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let pxx (k : Fin K) (r c : Fin d) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl ⟨k, Sum.inr (r, c)⟩ : OtMomentIdx d K)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let py (k : Fin K) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (0 : OtYIdx)⟩ : OtMomentIdx d K)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let pyy (k : Fin K) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr ⟨k, (1 : OtYIdx)⟩ : OtMomentIdx d K)).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hvarY (k : Fin K) : ContDiff ℝ n fun p : E ↦ otStackVarY p.2 k := by
    have heq : (fun p : E ↦ otStackVarY p.2 k) = fun p : E ↦ pyy k p - (py k p) ^ 2 := by
      ext p; rfl
    rw [heq]
    exact (pyy k).contDiff.sub ((py k).contDiff.pow 2)
  have hstdY (k : Fin K) : ContDiffOn ℝ n (fun p : E ↦ otStackStdY p.2 k) U := by
    simp_rw [otStackStdY_apply]
    exact (hvarY k).contDiffOn.sqrt fun p hp ↦ (hp k).1.ne'
  have hcovX (k : Fin K) (r c : Fin d) : ContDiff ℝ n fun p : E ↦ otStackCovX p.2 k r c := by
    have heq : (fun p : E ↦ otStackCovX p.2 k r c) =
        fun p : E ↦ pxx k r c p - px k r p * px k c p := by
      ext p; rfl
    rw [heq]
    exact (pxx k r c).contDiff.sub ((px k r).contDiff.mul (px k c).contDiff)
  have hquad (k : Fin K) : ContDiff ℝ n fun p : E ↦
      quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1 := by
    have heq : (fun p : E ↦
        quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1) =
        fun p : E ↦ (∑ r : Fin d, ∑ c : Fin d,
          pθ r.succ.castSucc p * (otStackCovX p.2 k r c * pθ c.succ.castSucc p)) +
          pθ (Fin.last (d + 1)) p := by
      ext p
      have hpθ (a : Fin (d + 2)) : pθ a p = p.1 a := rfl
      rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanCLM_apply_apply,
        slopeVec_apply, paramBeta_apply, paramSigmaSq_apply, hpθ]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ by ring
    rw [heq]
    refine (ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦ ?_).add
      (pθ (Fin.last (d + 1))).contDiff
    exact (pθ r.succ.castSucc).contDiff.mul ((hcovX k r c).mul (pθ c.succ.castSucc).contDiff)
  have hrad (k : Fin K) : ContDiffOn ℝ n (fun p : E ↦
      √(quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1)) U :=
    (hquad k).contDiffOn.sqrt fun p hp ↦ (hp k).2.ne'
  have hratio (k : Fin K) : ContDiffOn ℝ n (fun p : E ↦
      1 - otStackStdY p.2 k /
        √(quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1)) U :=
    contDiffOn_const.sub ((hstdY k).div (hrad k) fun p hp ↦ (Real.sqrt_pos.mpr (hp k).2).ne')
  have hres (k : Fin K) : ContDiff ℝ n fun p : E ↦
      otStackMeanY p.2 k - (paramBeta p.1) 0 -
        ⟪slopeVec (paramBeta p.1), otStackMeanX p.2 k⟫_ℝ := by
    have heq : (fun p : E ↦
        otStackMeanY p.2 k - (paramBeta p.1) 0 -
          ⟪slopeVec (paramBeta p.1), otStackMeanX p.2 k⟫_ℝ) =
        fun p : E ↦ py k p - pθ (0 : Fin (d + 1)).castSucc p -
          ∑ r : Fin d, px k r p * pθ r.succ.castSucc p := by
      ext p
      have hpθ (a : Fin (d + 2)) : pθ a p = p.1 a := rfl
      have hpx (r : Fin d) : px k r p = otStackMeanX p.2 k r := rfl
      have hpy : py k p = otStackMeanY p.2 k := rfl
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, paramBeta_apply, slopeVec_apply,
        Fin.castSucc_zero, Fin.castSucc_succ, hpθ, hpx, hpy]
    rw [heq]
    exact ((py k).contDiff.sub (pθ (0 : Fin (d + 1)).castSucc).contDiff).sub
      (ContDiff.sum fun r _ ↦ (px k r).contDiff.mul (pθ r.succ.castSucc).contDiff)
  refine Fin.lastCases ?_ (fun r ↦ Fin.cases ?_ (fun j ↦ ?_) r) i
  · simp_rw [otGradJoint_def, otGrad_apply_last]
    exact ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hratio k)
  · simp_rw [Fin.castSucc_zero, otGradJoint_def, otGrad_apply_zero]
    exact contDiffOn_const.mul (ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul (hres k).contDiffOn)
  · simp_rw [otGradJoint_def, otGrad_apply_succ_castSucc]
    refine ContDiffOn.sum fun k _ ↦ contDiffOn_const.mul ?_
    have h1 : ContDiffOn ℝ n (fun p : E ↦
        -2 * (otStackMeanY p.2 k - (paramBeta p.1) 0 -
            ⟪slopeVec (paramBeta p.1), otStackMeanX p.2 k⟫_ℝ) * otStackMeanX p.2 k j) U :=
      ((contDiffOn_const.mul (hres k).contDiffOn).mul (px k j).contDiff.contDiffOn)
    have hmulv : ContDiff ℝ n fun p : E ↦
        (otStackCovX p.2 k *ᵥ (slopeVec (paramBeta p.1)).ofLp) j := by
      have heq : (fun p : E ↦ (otStackCovX p.2 k *ᵥ (slopeVec (paramBeta p.1)).ofLp) j) =
          fun p : E ↦ ∑ c : Fin d, otStackCovX p.2 k j c * pθ c.succ.castSucc p := by
        ext p
        have hpθ (a : Fin (d + 2)) : pθ a p = p.1 a := rfl
        simp [Matrix.mulVec, dotProduct, slopeVec_apply, paramBeta_apply, hpθ]
      rw [heq]
      exact ContDiff.sum fun c _ ↦ (hcovX k j c).mul (pθ c.succ.castSucc).contDiff
    have h2 : ContDiffOn ℝ n (fun p : E ↦
        2 * (1 - otStackStdY p.2 k /
            √(quadFormSymm (otStackCovX p.2 k) (slopeVec (paramBeta p.1)) + paramSigmaSq p.1)) *
          (otStackCovX p.2 k *ᵥ (slopeVec (paramBeta p.1)).ofLp) j) U :=
      (contDiffOn_const.mul (hratio k)).mul hmulv.contDiffOn
    exact h1.add h2

/-- `otGradJoint π` is $C^2$ at `(joinParam β (Var[ε; P]), popOtMoments P X Y G)` whenever
`0 < Var[ε; P]`. -/
theorem contDiffAt_otGradJoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) :
    ContDiffAt ℝ 2 (otGradJoint π) (joinParam β (Var[ε; P]), popOtMoments P X Y G) :=
  (contDiffOn_otGradJoint 2 π).contDiffAt
    ((isOpen_otGradJointDomain d K).mem_nhds (mem_otGradJointDomain_pop h hX4 hY4 hVar))

/-- `otScoreMap π (joinParam β (Var[ε; P]))` is $C^2$ at `popOtMoments P X Y G` whenever
`0 < Var[ε; P]`. -/
theorem contDiffAt_otScoreMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) :
    ContDiffAt ℝ 2 (otScoreMap π (joinParam β (Var[ε; P]))) (popOtMoments P X Y G) :=
  (contDiffAt_otGradJoint h hX4 hY4 hVar π).comp (popOtMoments P X Y G)
    (contDiffAt_const.prodMk contDiffAt_id)

/-- Block-diagonal population covariance matrix of the stacked within-group features
`otXFeat (X)` and `otYFeat (Y)`. -/
noncomputable def otMomentInputCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) :
    Matrix (OtMomentIdx d K) (OtMomentIdx d K) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' fun k : Fin K ↦
      TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otXFeat (X ω)))
    0 0
    (Matrix.blockDiagonal' fun k : Fin K ↦
      TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otYFeat (Y ω)))

lemma otMomentInputCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) :
    otMomentInputCov P X Y G =
      Matrix.fromBlocks
        (Matrix.blockDiagonal' fun k : Fin K ↦
          TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otXFeat (X ω)))
        0 0
        (Matrix.blockDiagonal' fun k : Fin K ↦
          TauCeti.covMatrix ((P[|G ⁻¹' {k}]).map fun ω ↦ otYFeat (Y ω))) := by
  rfl

/-- Positive semidefiniteness of `otMomentInputCov P X Y G` under fourth-moment integrability. -/
theorem posSemidef_otMomentInputCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P) :
    (otMomentInputCov P X Y G).PosSemidef := by
  rw [otMomentInputCov_def]
  refine posSemidef_fromBlocks_zero (posSemidef_blockDiagonal' fun k ↦ ?_)
    (posSemidef_blockDiagonal' fun k ↦ ?_)
  · have := isProbabilityMeasure_cond_group h k
    exact posSemidef_covMatrix_map (memLp_otXFeat_cond h hX4 k)
  · have := isProbabilityMeasure_cond_group h k
    exact posSemidef_covMatrix_map (memLp_otYFeat_cond h hY4 k)

/-- Jacobian matrix of `z ↦ otScoreMap π θ z` at `popOtMoments P X Y G`. -/
noncomputable def otScoreJacobian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (π : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    Matrix (Fin (d + 2)) (OtMomentIdx d K) ℝ :=
  Matrix.of fun (i : Fin (d + 2)) (s : OtMomentIdx d K) ↦
    fderiv ℝ (otScoreMap π θ) (popOtMoments P X Y G) (EuclideanSpace.single s (1 : ℝ)) i

lemma otScoreJacobian_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (π : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    otScoreJacobian P X Y G π θ =
      Matrix.of fun (i : Fin (d + 2)) (s : OtMomentIdx d K) ↦
        fderiv ℝ (otScoreMap π θ) (popOtMoments P X Y G) (EuclideanSpace.single s (1 : ℝ)) i := by
  rfl

/-- Explicit Fréchet derivative of `otScoreMap π (joinParam β (Var[ε; P]))` at
`popOtMoments P X Y G` via `otScoreJacobian`. -/
theorem hasFDerivAt_otScoreMap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) :
    HasFDerivAt (otScoreMap π (joinParam β (Var[ε; P])))
      (LinearMap.toContinuousLinearMap
        (otScoreJacobian P X Y G π (joinParam β (Var[ε; P]))).toEuclideanLin)
      (popOtMoments P X Y G) := by
  have hdiff := (contDiffAt_otScoreMap h hX4 hY4 hVar π).differentiableAt (by norm_num)
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  ext v i
  have hrhs : (LinearMap.toContinuousLinearMap
      (otScoreJacobian P X Y G π (joinParam β (Var[ε; P]))).toEuclideanLin) v i =
      ∑ s : OtMomentIdx d K,
        fderiv ℝ (otScoreMap π (joinParam β (Var[ε; P]))) (popOtMoments P X Y G)
          (EuclideanSpace.single s (1 : ℝ)) i * v s := by
    change ((otScoreJacobian P X Y G π (joinParam β (Var[ε; P]))).toEuclideanLin v) i = _
    rfl
  have hv : v = ∑ s : OtMomentIdx d K, v s • EuclideanSpace.single s (1 : ℝ) := by
    ext t
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrhs]
  conv_lhs => rw [hv, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- Asymptotic covariance matrix of the empirical optimal-transport score vector
$\sqrt{n + 1} \nabla \varphi_n(\boldsymbol{\theta}_0)$. -/
noncomputable def otScoreCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (π : Fin K → ℝ)
    (β : EuclideanSpace ℝ (Fin (d + 1))) (ε : Ω → ℝ) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  let D := otScoreJacobian P X Y G π (joinParam β (Var[ε; P]))
  D * otMomentInputCov P X Y G * Dᵀ

lemma otScoreCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (π : Fin K → ℝ)
    (β : EuclideanSpace ℝ (Fin (d + 1))) (ε : Ω → ℝ) :
    otScoreCov P X Y G π β ε =
      otScoreJacobian P X Y G π (joinParam β (Var[ε; P])) * otMomentInputCov P X Y G *
        (otScoreJacobian P X Y G π (joinParam β (Var[ε; P])))ᵀ := by
  rfl

/-- Positive semidefiniteness of `otScoreCov`. -/
theorem posSemidef_otScoreCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (π : Fin K → ℝ) :
    (otScoreCov P X Y G π β ε).PosSemidef := by
  rw [otScoreCov_def]
  exact posSemidef_mul_mul_transpose (posSemidef_otMomentInputCov h hX4 hY4) _

/-- Sandwich asymptotic covariance matrix
$\boldsymbol{\Gamma}_W = \mathbf{H}_0^{-1} \Sigma_{\mathrm{score}} \mathbf{H}_0^{-1}$ of the
optimal-transport estimator. -/
noncomputable def otAsympCov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (π : Fin K → ℝ)
    (β : EuclideanSpace ℝ (Fin (d + 1))) (ε : Ω → ℝ) :
    Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ :=
  let H₀ := euclidHessianMatrix
    (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
    (joinParam β (Var[ε; P]))
  H₀⁻¹ * otScoreCov P X Y G π β ε * H₀⁻¹

lemma otAsympCov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin d)) (Y : Ω → ℝ) (G : Ω → Fin K) (π : Fin K → ℝ)
    (β : EuclideanSpace ℝ (Fin (d + 1))) (ε : Ω → ℝ) :
    otAsympCov P X Y G π β ε =
      (euclidHessianMatrix
        (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
        (joinParam β (Var[ε; P])))⁻¹ *
        otScoreCov P X Y G π β ε *
        (euclidHessianMatrix
          (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
          (joinParam β (Var[ε; P])))⁻¹ := by
  rfl

/-- Positive semidefiniteness of `otAsympCov`. -/
theorem posSemidef_otAsympCov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ}
    {G : Ω → Fin K} {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ) :
    (otAsympCov P X Y G π β ε).PosSemidef := by
  have hX2 : MemLp X 2 P := hX4.mono_exponent (by norm_num)
  have hPos : ∀ k, (condCovX P X G k).PosSemidef := posSemidef_condCovX_of_memLp h hX2
  have hq : ∀ k, 0 < quadFormSymm (condCovX P X G k)
      (slopeVec (paramBeta (joinParam β (Var[ε; P])))) +
      paramSigmaSq (joinParam β (Var[ε; P])) :=
    quadFormSymm_add_paramSigmaSq_pos_of_mem_closedBall β hVar hPos
      (Metric.mem_closedBall_self (half_pos hVar).le)
  let H₀ := euclidHessianMatrix
    (otLoss π (condMeanX P X G) (condMeanY P Y G) (condStdY P Y G) (condCovX P X G))
    (joinParam β (Var[ε; P]))
  have hsymm : H₀.IsSymm := by
    dsimp [H₀]
    rw [euclidHessianMatrix_otLoss_eq π _ _ _ _
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian) hq]
    exact isSymm_otHessianMatrix π _ _ _
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hPos k).isHermitian) _
  have hinv_symm : H₀⁻¹ᵀ = H₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsymm.eq]
  rw [otAsympCov_def]
  change (H₀⁻¹ * otScoreCov P X Y G π β ε * H₀⁻¹).PosSemidef
  have hpsd := posSemidef_mul_mul_transpose (posSemidef_otScoreCov h hX4 hY4 π) H₀⁻¹
  rwa [hinv_symm] at hpsd

private lemma measurable_otScoreMap {d K : ℕ} (π : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin (d + 2))) :
    Measurable (otScoreMap π θ) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hvar (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      otStackVarY z k := (continuous_otStackVarY k).measurable
  have hstd (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      otStackStdY z k := (continuous_otStackStdY k).measurable
  have hmX (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      otStackMeanX z k := (continuous_otStackMeanX k).measurable
  have hmY (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      otStackMeanY z k := (continuous_otStackMeanY k).measurable
  have hcX (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      otStackCovX z k := (continuous_otStackCovX k).measurable
  have hrad (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      √(quadFormSymm (otStackCovX z k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) := by
    have hc : Continuous fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        √(quadFormSymm (otStackCovX z k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) := by
      refine Continuous.sqrt (Continuous.add ?_ continuous_const)
      simp_rw [quadFormSymm_apply, ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ)]
      exact continuous_const.inner
        ((Matrix.continuous_toEuclideanCLM.comp (continuous_otStackCovX k)).clm_apply
          continuous_const)
    exact hc.measurable
  have hrat (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      1 - otStackStdY z k /
        √(quadFormSymm (otStackCovX z k) (slopeVec (paramBeta θ)) + paramSigmaSq θ) :=
    measurable_const.sub ((hstd k).div (hrad k))
  have hres (k : Fin K) : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      otStackMeanY z k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), otStackMeanX z k⟫_ℝ :=
    ((hmY k).sub_const _).sub ((continuous_const.inner continuous_id).measurable.comp (hmX k))
  refine Fin.lastCases ?_ (fun r ↦ Fin.cases ?_ (fun j ↦ ?_) r) i
  · change Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      (otScoreMap π θ z).ofLp (Fin.last (d + 1))
    rw [show (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        (otScoreMap π θ z).ofLp (Fin.last (d + 1))) = fun z ↦ ∑ k : Fin K, π k *
        (1 - otStackStdY z k /
          √(quadFormSymm (otStackCovX z k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) from
      funext fun z ↦ otGrad_apply_last π _ _ _ _ θ]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ (hrat k).const_mul (π k)
  · change Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      (otScoreMap π θ z).ofLp (0 : Fin (d + 1)).castSucc
    rw [show (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        (otScoreMap π θ z).ofLp (0 : Fin (d + 1)).castSucc) = fun z ↦ -2 * ∑ k : Fin K, π k *
        (otStackMeanY z k - (paramBeta θ) 0 - ⟪slopeVec (paramBeta θ), otStackMeanX z k⟫_ℝ) from
      funext fun z ↦ otGrad_apply_zero π _ _ _ _ θ]
    exact (Finset.measurable_sum Finset.univ fun k _ ↦ (hres k).const_mul (π k)).const_mul (-2)
  · change Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
      (otScoreMap π θ z).ofLp j.succ.castSucc
    rw [show (fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        (otScoreMap π θ z).ofLp j.succ.castSucc) = fun z ↦ ∑ k : Fin K, π k *
        (-2 * (otStackMeanY z k - (paramBeta θ) 0 -
            ⟪slopeVec (paramBeta θ), otStackMeanX z k⟫_ℝ) * otStackMeanX z k j +
          2 * (1 - otStackStdY z k /
              √(quadFormSymm (otStackCovX z k) (slopeVec (paramBeta θ)) + paramSigmaSq θ)) *
            ((otStackCovX z k *ᵥ (slopeVec (paramBeta θ)).ofLp) j)) from
      funext fun z ↦ otGrad_apply_succ_castSucc π _ _ _ _ θ j]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.const_mul ?_ (π k)
    refine (((hres k).const_mul (-2)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp (hmX k))).add ?_
    have hmv : Measurable fun z : EuclideanSpace ℝ (OtMomentIdx d K) ↦
        (otStackCovX z k *ᵥ (slopeVec (paramBeta θ)).ofLp) j := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum Finset.univ fun c _ ↦
        ((measurable_pi_apply c).comp ((measurable_pi_apply j).comp (hcX k))).mul_const _
    exact ((hrat k).const_mul 2).mul hmv

private lemma measurable_empOtMoments_prefix {Ωs : Type*} [MeasurableSpace Ωs] {d K : ℕ}
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hX_meas : ∀ k i, Measurable (Xs k i)) (hY_meas : ∀ k i, Measurable (Ys k i))
    (nx ny : Fin K → ℕ) :
    Measurable (fun ω ↦ empOtMoments (prefixX Xs nx ω) (prefixY Ys ny ω)) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun s ↦ ?_)
  rcases s with ⟨k, s⟩ | ⟨k, j⟩
  · simp_rw [Sum.elim_inl, finiteMean_apply, prefixX_apply]
    exact (Finset.measurable_sum Finset.univ fun (i : Fin (nx k)) _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable.comp
        (measurable_otXFeat.comp (hX_meas k i.1))).const_mul _
  · simp_rw [Sum.elim_inr, finiteMean_apply, prefixY_apply]
    exact (Finset.measurable_sum Finset.univ fun (i : Fin (ny k)) _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (measurable_otYFeat.comp (hY_meas k i.1))).const_mul _

/-- Asymptotic normality of the normalized empirical optimal-transport score vector at the true
parameter $\boldsymbol{\theta}_0$:
$\sqrt{n + 1} \nabla \varphi_n(\boldsymbol{\theta}_0) \rightsquigarrow
\mathcal{N}(0, \Sigma_{\mathrm{score}})$. -/
theorem tendstoInDistribution_otScore_emp
    {Ω Ωs Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ωs] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Ps : Measure Ωs} [IsProbabilityMeasure Ps]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {d K : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)} {Y : Ω → ℝ} {G : Ω → Fin K}
    {ε : Ω → ℝ} {β : EuclideanSpace ℝ (Fin (d + 1))}
    (h : IsGroupedLinearModel P X Y G ε β) (hX4 : MemLp X 4 P) (hY4 : MemLp Y 4 P)
    (hVar : 0 < Var[ε; P]) (π : Fin K → ℝ)
    {Xs : Fin K → ℕ → Ωs → EuclideanSpace ℝ (Fin d)} {Ys : Fin K → ℕ → Ωs → ℝ}
    (hsamp : IsTwoCohortSample P Ps X Y G Xs Ys) {Z : Ω' → EuclideanSpace ℝ (Fin (d + 2))}
    (hZ : HasLaw Z (multivariateGaussian 0 (otScoreCov P X Y G π β ε)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) •
        gradient (otEmpiricalLoss π (prefixX Xs (fun _ ↦ n + 1) ω)
          (prefixY Ys (fun _ ↦ n + 1) ω)) (joinParam β (Var[ε; P])))
      atTop Z (fun _ ↦ Ps) P' := by
  have hmodel := isGroupedLinearModel_iff.mp h
  have hs := isTwoCohortSample_def P Ps X Y G Xs Ys ▸ hsamp
  let θ₀ := joinParam β (Var[ε; P])
  let z₀ := popOtMoments P X Y G
  let S_in := otMomentInputCov P X Y G
  have hS_in : S_in.PosSemidef := posSemidef_otMomentInputCov h hX4 hY4
  have hclt_in := tendstoInDistribution_twoCohort_groupStat_multivariateGaussian
    (Ω' := EuclideanSpace ℝ (OtMomentIdx d K))
    hmodel.1 hmodel.2.1 hsamp (fX := fun _ ↦ otXFeat) (fY := fun _ ↦ otYFeat)
    (fun _ ↦ measurable_otXFeat) (fun _ ↦ measurable_otYFeat)
    (fun k ↦ memLp_otXFeat_cond h hX4 k) (fun k ↦ memLp_otYFeat_cond h hY4 k)
    (HasLaw.id (μ := multivariateGaussian 0 S_in))
  have hrate : Tendsto (fun n : ℕ ↦ √((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hclt_eq : (fun (n : ℕ) ω ↦ √((n : ℝ) + 1) •
      (empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω) - z₀)) =
      fun (n : ℕ) ω ↦ WithLp.toLp 2 (Sum.elim
        (fun p : Σ _ : Fin K, OtXIdx d ↦
          √((n : ℝ) + 1) *
            (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otXFeat (Xs p.1 i.1 ω)) p.2 -
            (∫ ω', otXFeat (X ω') ∂(P[|G ⁻¹' {p.1}])) p.2))
        (fun q : Σ _ : Fin K, OtYIdx ↦
          √((n : ℝ) + 1) *
            (TauCeti.finiteMean ℝ (fun i : Fin (n + 1) ↦ otYFeat (Ys q.1 i.1 ω)) q.2 -
            (∫ ω', otYFeat (Y ω') ∂(P[|G ⁻¹' {q.1}])) q.2))) := by
    ext n ω s
    rcases s with p | q <;>
      simp [z₀, empOtMoments_def, popOtMoments_def, prefixX_apply, prefixY_apply]
  rw [← hclt_eq] at hclt_in
  have hgY (n : ℕ) : AEMeasurable
      (fun ω ↦ otScoreMap π θ₀
        (empOtMoments (prefixX Xs (fun _ ↦ n + 1) ω) (prefixY Ys (fun _ ↦ n + 1) ω))) Ps :=
    ((measurable_otScoreMap π θ₀).comp
      (measurable_empOtMoments_prefix hs.1 hs.2.1 (fun _ ↦ n + 1) (fun _ ↦ n + 1))).aemeasurable
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hS_in hrate hclt_in (HasLaw.id (μ := multivariateGaussian 0 S_in)) hgY
    (hasFDerivAt_otScoreMap h hX4 hY4 hVar π) hZ
  have hmem : θ₀ ∈ Metric.closedBall θ₀ (Var[ε; P] / 2) :=
    Metric.mem_closedBall_self (half_pos hVar).le
  have hpop0 : otScoreMap π θ₀ z₀ = 0 := otScoreMap_pop_eq_zero h hX4 hY4 hVar π
  simpa only [hpop0, sub_zero, otScoreMap_emp_eq_gradient π _ _ β hVar hmem] using hdelta

end ScoreSmoothnessAndCLT

end Papers.arxiv_2403_00140
