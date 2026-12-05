/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihan Zhu, Yanhao Zhang, Yong Xia,
   "Convergence Rate of Projected Subgradient Method with Time-varying Step-sizes",
   arXiv:2402.10221, https://arxiv.org/abs/2402.10221, DOI:
   https://doi.org/10.1007/s11590-024-02142-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import PaperLib.Optimization.FirstOrder.UniversalWeights
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Convex.SubgradientImage

/-!
# Projected Subgradient Setup, Schedules, and Discrete Power-Sum Bounds

Foundational projected subgradient (PSG) definitions, step-size schedules, and discrete power-sum
estimates for Zhihan Zhu, Yanhao Zhang, and Yong Xia, *Convergence Rate of Projected Subgradient
Method with Time-varying Step-sizes* (`arXiv:2402.10221`):

1. **Metric projection distance-minimizer characterization**: equivalence between
   `p = Optimization.metricProj X y` and minimizing `x ↦ ‖x - y‖` over nonempty closed convex `X`
   (`Papers.arxiv_2402_10221.eq_metricProj_iff_isMinOn_norm_sub`).
2. **Subdifferential Lipschitz bounds and canonical norm subgradient oracle**: Lipschitz-from-
   subgradient bounds (`Papers.arxiv_2402_10221.abs_sub_le_of_forall_mem_hilbertSubdiff_norm_le`),
   finite-dimensional subdifferentiability
   (`Papers.arxiv_2402_10221.nonempty_hilbertSubdiff_of_convexOn_univ`), and
   `Papers.arxiv_2402_10221.normSubgradOracle`.
3. **Projected subgradient step, `1`-indexed trajectories, and deterministic iterates**:
   `Papers.arxiv_2402_10221.projSubgradStep`, `Papers.arxiv_2402_10221.IsProjSubgradTraj`,
   `Papers.arxiv_2402_10221.projSubgradIter`, and trajectory existence.
4. **Canonical step-size schedules**: fixed-horizon `Papers.arxiv_2402_10221.psgConstStepsize`
   (`R / (L * √t)`, Eq. `(1)`) and anytime `Papers.arxiv_2402_10221.psgTimeVaryingStepsize`
   (`R / (L * √s)`, Eq. `(3)`).
5. **Discrete inverse-power and harmonic sum bounds over `Finset.Icc 1 t`**: upper and lower
   estimates for `∑ 1 / √s`, `∑ 1 / s`, `∑ s ^ ((k - 1) / 2)`, and `∑ s ^ (k / 2)`.

## Main declarations

- `Papers.arxiv_2402_10221.isMinOn_norm_sub_metricProj`,
  `Papers.arxiv_2402_10221.eq_metricProj_iff_isMinOn_norm_sub`.
- `Papers.arxiv_2402_10221.norm_le_of_lipschitzWith_of_mem_hilbertSubdiff`,
  `Papers.arxiv_2402_10221.abs_sub_le_of_forall_mem_hilbertSubdiff_norm_le`,
  `Papers.arxiv_2402_10221.nonempty_hilbertSubdiff_of_convexOn_univ`,
  `Papers.arxiv_2402_10221.normSubgradOracle`, `Papers.arxiv_2402_10221.normSubgradOracle_def`,
  `Papers.arxiv_2402_10221.normSubgradOracle_zero`,
  `Papers.arxiv_2402_10221.normSubgradOracle_of_ne_zero`,
  `Papers.arxiv_2402_10221.norm_normSubgradOracle_le_one`,
  `Papers.arxiv_2402_10221.normSubgradOracle_mem_hilbertSubdiff_norm`.
- `Papers.arxiv_2402_10221.projSubgradStep`, `Papers.arxiv_2402_10221.projSubgradStep_def`,
  `Papers.arxiv_2402_10221.projSubgradStep_zero_step`,
  `Papers.arxiv_2402_10221.projSubgradStep_zero_grad`,
  `Papers.arxiv_2402_10221.projSubgradStep_mem`, `Papers.arxiv_2402_10221.IsProjSubgradTraj`,
  `Papers.arxiv_2402_10221.isProjSubgradTraj_def`,
  `Papers.arxiv_2402_10221.isProjSubgradTraj_iff`,
  `Papers.arxiv_2402_10221.IsProjSubgradTraj.mem_one`,
  `Papers.arxiv_2402_10221.IsProjSubgradTraj.subgrad_mem`,
  `Papers.arxiv_2402_10221.IsProjSubgradTraj.step_eq`,
  `Papers.arxiv_2402_10221.IsProjSubgradTraj.mem`,
  `Papers.arxiv_2402_10221.isProjSubgradTraj_iff_isMinOn_norm_sub`,
  `Papers.arxiv_2402_10221.projSubgradIter`, `Papers.arxiv_2402_10221.projSubgradIter_def`,
  `Papers.arxiv_2402_10221.projSubgradIter_zero`, `Papers.arxiv_2402_10221.projSubgradIter_one`,
  `Papers.arxiv_2402_10221.projSubgradIter_succ_succ`,
  `Papers.arxiv_2402_10221.projSubgradIter_succ`, `Papers.arxiv_2402_10221.projSubgradIter_mem`,
  `Papers.arxiv_2402_10221.isProjSubgradTraj_projSubgradIter`,
  `Papers.arxiv_2402_10221.exists_isProjSubgradTraj`.
- `Papers.arxiv_2402_10221.psgConstStepsize`, `Papers.arxiv_2402_10221.psgConstStepsize_def`,
  `Papers.arxiv_2402_10221.psgConstStepsize_apply`,
  `Papers.arxiv_2402_10221.psgConstStepsize_pos`,
  `Papers.arxiv_2402_10221.antitoneOn_psgConstStepsize`,
  `Papers.arxiv_2402_10221.psgTimeVaryingStepsize`,
  `Papers.arxiv_2402_10221.psgTimeVaryingStepsize_def`,
  `Papers.arxiv_2402_10221.psgTimeVaryingStepsize_apply`,
  `Papers.arxiv_2402_10221.psgTimeVaryingStepsize_pos`,
  `Papers.arxiv_2402_10221.antitoneOn_psgTimeVaryingStepsize`,
  `Papers.arxiv_2402_10221.strictAntiOn_psgTimeVaryingStepsize`.
- `Papers.arxiv_2402_10221.sum_Icc_one_inv_sqrt_le`,
  `Papers.arxiv_2402_10221.two_mul_sqrt_add_one_sub_one_le_sum_Icc_one_inv_sqrt`,
  `Papers.arxiv_2402_10221.sum_Icc_one_inv_le_one_add_log`,
  `Papers.arxiv_2402_10221.sum_Icc_one_rpow_half_sub_le`,
  `Papers.arxiv_2402_10221.rpow_half_add_le_sum_Icc_one_rpow_half`.

## Source correspondence

Read against Zhihan Zhu, Yanhao Zhang, and Yong Xia, *Convergence Rate of Projected Subgradient
Method with Time-varying Step-sizes* (`main.tex`,
`arXiv:2402.10221`):

- Section 1 PSG recurrence (`x_{t+1} = \mathrm{argmin}_{x \in \mathcal{X}} \Vert x - y_{t+1} \Vert`,
  lines 131–136): `Papers.arxiv_2402_10221.eq_metricProj_iff_isMinOn_norm_sub`,
  `Papers.arxiv_2402_10221.projSubgradStep`, `Papers.arxiv_2402_10221.IsProjSubgradTraj`,
  `Papers.arxiv_2402_10221.isProjSubgradTraj_iff_isMinOn_norm_sub`,
  `Papers.arxiv_2402_10221.projSubgradIter`, `Papers.arxiv_2402_10221.exists_isProjSubgradTraj`.
- Section 1 step-size schedules `\eqref{size1}` and `\eqref{size2}` (lines 138–150):
  `Papers.arxiv_2402_10221.psgConstStepsize`, `Papers.arxiv_2402_10221.psgTimeVaryingStepsize`.
- Section 2 Remark 1 (`\label{r1}`, Eq. `\eqref{bound2}`, lines 236–246) and Remark 3
  (lines 273–276) discrete sum bounds: `Papers.arxiv_2402_10221.sum_Icc_one_inv_sqrt_le`,
  `Papers.arxiv_2402_10221.two_mul_sqrt_add_one_sub_one_le_sum_Icc_one_inv_sqrt`,
  `Papers.arxiv_2402_10221.sum_Icc_one_inv_le_one_add_log`,
  `Papers.arxiv_2402_10221.sum_Icc_one_rpow_half_sub_le`,
  `Papers.arxiv_2402_10221.rpow_half_add_le_sum_Icc_one_rpow_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10221

open Optimization Set BigOperators
open scoped NNReal InnerProductSpace

/-! ### 1. Distance-minimizer characterization of `Optimization.metricProj` -/

section MetricProjDistMin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_sub_metricProj_sq_add_le {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (y : H) {x : H} (hx : x ∈ X) :
    ‖x - metricProj X y‖ ^ 2 + ‖metricProj X y - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  set q := metricProj X y
  have hvi : ⟪y - q, x - q⟫_ℝ ≤ 0 := inner_sub_metricProj_le_zero hne hclosed hconv y hx
  have hexp : ‖x - y‖ ^ 2 = ‖x - q‖ ^ 2 - 2 * ⟪x - q, y - q⟫_ℝ + ‖y - q‖ ^ 2 := by
    rw [show x - y = (x - q) - (y - q) by abel, norm_sub_sq_real]
  rw [real_inner_comm] at hexp; rw [norm_sub_rev q y]; linarith

/-- On a nonempty closed convex set `X`, `Optimization.metricProj X y` minimizes `x ↦ ‖x - y‖`
over `X`. -/
theorem isMinOn_norm_sub_metricProj {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (y : H) : IsMinOn (fun x ↦ ‖x - y‖) X (metricProj X y) := fun x hx ↦ by
  have hsq : ‖metricProj X y - y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    linarith [norm_sub_metricProj_sq_add_le hne hclosed hconv y hx, sq_nonneg ‖x - metricProj X y‖]
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Distance-minimizer characterization of `Optimization.metricProj`: on a nonempty closed convex
set `X`, `p = metricProj X y` holds if and only if `p ∈ X` and `p` minimizes `x ↦ ‖x - y‖` on `X`.
-/
theorem eq_metricProj_iff_isMinOn_norm_sub {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {p y : H} :
    p = metricProj X y ↔ p ∈ X ∧ IsMinOn (fun x ↦ ‖x - y‖) X p := by
  refine ⟨?_, fun ⟨hp, hmin⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨metricProj_mem hne hclosed hconv y, isMinOn_norm_sub_metricProj hne hclosed hconv y⟩
  · set q := metricProj X y
    have hle_sq : ‖p - y‖ ^ 2 ≤ ‖q - y‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (p - y), norm_nonneg (q - y)])
        (hmin (metricProj_mem hne hclosed hconv y))
    have hquad := norm_sub_metricProj_sq_add_le hne hclosed hconv y hp
    have hpq : ‖p - q‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (p - q)]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hpq)

end MetricProjDistMin

/-! ### 2. Subgradient Lipschitz bounds, finite-dimensional existence, and norm oracle -/

section SubdiffSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every subgradient `g ∈ hilbertSubdiff f x` of a `K`-Lipschitz real function `f` satisfies
`‖g‖ ≤ K`. -/
theorem norm_le_of_lipschitzWith_of_mem_hilbertSubdiff {K : NNReal} {f : E → ℝ}
    (hf : LipschitzWith K f) {x g : E} (hg : g ∈ hilbertSubdiff f x) : ‖g‖ ≤ (K : ℝ) := by
  have hsub : f x + ⟪g, (x + g) - x⟫_ℝ ≤ f (x + g) := mem_hilbertSubdiff_iff.mp hg (x + g)
  rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
  have hlip : dist (f (x + g)) (f x) ≤ (K : ℝ) * dist (x + g) x := hf.dist_le_mul (x + g) x
  rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hlip
  have hsq : ‖g‖ * ‖g‖ ≤ (K : ℝ) * ‖g‖ := by
    calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq ‖g‖).symm
      _ ≤ f (x + g) - f x := by linarith
      _ ≤ |f (x + g) - f x| := le_abs_self _
      _ ≤ (K : ℝ) * ‖g‖ := hlip
  rcases (norm_nonneg g).eq_or_lt with hg0 | hg_pos
  · rw [← hg0]; exact K.coe_nonneg
  · exact le_of_mul_le_mul_right hsq hg_pos

private lemma sub_le_of_mem_hilbertSubdiff_of_norm_le {f : E → ℝ} {L : ℝ} {x y g : E}
    (hg : g ∈ hilbertSubdiff f x) (hL : ‖g‖ ≤ L) : f x - f y ≤ L * ‖x - y‖ := by
  have hsub : f x + ⟪g, y - x⟫_ℝ ≤ f y := mem_hilbertSubdiff_iff.mp hg y
  have hinner : -⟪g, y - x⟫_ℝ = ⟪g, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  calc f x - f y ≤ -⟪g, y - x⟫_ℝ := by linarith
    _ = ⟪g, x - y⟫_ℝ := hinner
    _ ≤ ‖g‖ * ‖x - y‖ := real_inner_le_norm g (x - y)
    _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- If `hilbertSubdiff f z` is nonempty and uniformly bounded in norm by `L` at every `z ∈ X`,
then `|f x - f y| ≤ L * ‖x - y‖` for all `x, y ∈ X`. -/
theorem abs_sub_le_of_forall_mem_hilbertSubdiff_norm_le {X : Set E} {f : E → ℝ} {L : ℝ}
    (hne : ∀ z ∈ X, (hilbertSubdiff f z).Nonempty)
    (hbound : ∀ z ∈ X, ∀ g ∈ hilbertSubdiff f z, ‖g‖ ≤ L)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) : |f x - f y| ≤ L * ‖x - y‖ := by
  obtain ⟨gx, hgx⟩ := hne x hx; obtain ⟨gy, hgy⟩ := hne y hy
  have hxy := sub_le_of_mem_hilbertSubdiff_of_norm_le hgx (hbound x hx gx hgx) (y := y)
  have hyx := sub_le_of_mem_hilbertSubdiff_of_norm_le hgy (hbound y hy gy hgy) (y := x)
  rw [norm_sub_rev y x] at hyx
  exact abs_le.mpr ⟨by linarith, hxy⟩

end SubdiffSeminormed

/-- Every globally convex finite-valued function `f : E → ℝ` on a finite-dimensional real inner
product space has a nonempty subdifferential at every point `x : E`. -/
theorem nonempty_hilbertSubdiff_of_convexOn_univ
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (x : E) : (hilbertSubdiff f x).Nonempty := by
  rw [hilbertSubdiff_def]
  have hepi : Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨x₁, t₁⟩ hx₁ ⟨x₂, t₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    change f (a • x₁ + b • x₂) ≤ a * t₁ + b * t₂
    have hconv := hf.2 (Set.mem_univ x₁) (Set.mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hconv
    linarith [mul_le_mul_of_nonneg_left hx₁ ha, mul_le_mul_of_nonneg_left hx₂ hb]
  have hmem : x ∈ interior {z : E | (f z : EReal) ≠ ⊤} := by
    have hdom : {z : E | (f z : EReal) ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall fun z : E ↦ EReal.coe_ne_top (f z)
    rw [hdom, interior_univ]; exact Set.mem_univ x
  exact TauCeti.nonempty_subdifferential_of_mem_interior hepi
    (fun z ↦ EReal.coe_ne_bot (f z)) hmem

section NormSubgradOracle

/-- Canonical subgradient oracle of the norm on a real normed space: `0` at `0` and `‖x‖⁻¹ • x`
for `x ≠ 0`. -/
@[expose] def normSubgradOracle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) : E :=
  @ite E (x = 0) (Classical.propDecidable _) 0 (‖x‖⁻¹ • x)

/-- Definitional unfolding of `Papers.arxiv_2402_10221.normSubgradOracle`. -/
theorem normSubgradOracle_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    normSubgradOracle x = @ite E (x = 0) (Classical.propDecidable _) 0 (‖x‖⁻¹ • x) := rfl

@[simp, grind =] theorem normSubgradOracle_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : normSubgradOracle (0 : E) = 0 := by
  rw [normSubgradOracle_def]; exact ite_eq_left rfl

/-- Away from the origin, `Papers.arxiv_2402_10221.normSubgradOracle x` equals `‖x‖⁻¹ • x`. -/
theorem normSubgradOracle_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : normSubgradOracle x = ‖x‖⁻¹ • x := by
  rw [normSubgradOracle_def]; exact ite_eq_right hx

/-- The canonical norm subgradient oracle always has norm at most `1`. -/
theorem norm_normSubgradOracle_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖normSubgradOracle x‖ ≤ 1 := by
  by_cases hx : x = 0
  · rw [hx, normSubgradOracle_zero, norm_zero]; exact zero_le_one
  · rw [normSubgradOracle_of_ne_zero hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- On any real inner product space, `Papers.arxiv_2402_10221.normSubgradOracle x` belongs to
`hilbertSubdiff norm x`. -/
theorem normSubgradOracle_mem_hilbertSubdiff_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    normSubgradOracle x ∈ hilbertSubdiff norm x := by
  rw [mem_hilbertSubdiff_iff]; intro y
  by_cases hx : x = 0
  · rw [hx, normSubgradOracle_zero, norm_zero, inner_zero_left, add_zero]; exact norm_nonneg y
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [normSubgradOracle_of_ne_zero hx, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq]
    have hmul : ‖x‖⁻¹ * (⟪x, y⟫_ℝ - ‖x‖ ^ 2) = ‖x‖⁻¹ * ⟪x, y⟫_ℝ - ‖x‖ := by
      field_simp [hx_pos.ne']
    have hle : ‖x‖⁻¹ * ⟪x, y⟫_ℝ ≤ ‖y‖ := by
      calc ‖x‖⁻¹ * ⟪x, y⟫_ℝ
          ≤ ‖x‖⁻¹ * (‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm x y) (inv_nonneg.mpr hx_pos.le)
        _ = ‖y‖ := inv_mul_cancel_left₀ hx_pos.ne' ‖y‖
    linarith

end NormSubgradOracle

/-! ### 3. Projected subgradient step, `1`-indexed trajectories, and deterministic iterates -/

section StepTrajAndIter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single projected subgradient step `Π_X(x - η • g)` in a complete real inner product space. -/
@[expose] def projSubgradStep (X : Set H) (η : ℝ) (x g : H) : H :=
  metricProj X (x - η • g)

/-- Definitional unfolding of `Papers.arxiv_2402_10221.projSubgradStep`. -/
theorem projSubgradStep_def (X : Set H) (η : ℝ) (x g : H) :
    projSubgradStep X η x g = metricProj X (x - η • g) := rfl

@[simp, grind =] theorem projSubgradStep_zero_step (X : Set H) (x g : H) :
    projSubgradStep X 0 x g = metricProj X x := by simp [projSubgradStep_def]

@[simp, grind =] theorem projSubgradStep_zero_grad (X : Set H) (η : ℝ) (x : H) :
    projSubgradStep X η x 0 = metricProj X x := by simp [projSubgradStep_def]

/-- For a nonempty closed convex constraint set `X`, `projSubgradStep X η x g` lies in `X`. -/
theorem projSubgradStep_mem {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X)
    (hconv : Convex ℝ X) (η : ℝ) (x g : H) : projSubgradStep X η x g ∈ X :=
  metricProj_mem hne hclosed hconv (x - η • g)

/-- Predicate asserting that `(x, g)` is a `1`-indexed projected subgradient trajectory for
`(X, f, η)`: `x 1 ∈ X`, and for all `s ≥ 1`, `g s ∈ hilbertSubdiff f (x s)` and
`x (s + 1) = projSubgradStep X (η s) (x s) (g s)`. -/
@[expose] def IsProjSubgradTraj (X : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) : Prop :=
  x 1 ∈ X ∧ ∀ s ≥ 1, g s ∈ hilbertSubdiff f (x s) ∧
    x (s + 1) = projSubgradStep X (η s) (x s) (g s)

/-- Definitional unfolding of `Papers.arxiv_2402_10221.IsProjSubgradTraj`. -/
theorem isProjSubgradTraj_def (X : Set H) (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) :
    IsProjSubgradTraj X f η x g = (x 1 ∈ X ∧ ∀ s ≥ 1, g s ∈ hilbertSubdiff f (x s) ∧
      x (s + 1) = projSubgradStep X (η s) (x s) (g s)) := rfl

@[simp, grind =] theorem isProjSubgradTraj_iff {X : Set H} {f : H → ℝ} {η : ℕ → ℝ}
    {x g : ℕ → H} : IsProjSubgradTraj X f η x g ↔
      x 1 ∈ X ∧ ∀ s ≥ 1, g s ∈ hilbertSubdiff f (x s) ∧
        x (s + 1) = projSubgradStep X (η s) (x s) (g s) := Iff.rfl

/-- Initial feasibility `x 1 ∈ X` along a `1`-indexed projected subgradient trajectory. -/
theorem IsProjSubgradTraj.mem_one {X : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (h : IsProjSubgradTraj X f η x g) : x 1 ∈ X := h.1

/-- Subgradient validity `g s ∈ hilbertSubdiff f (x s)` for `s ≥ 1`. -/
theorem IsProjSubgradTraj.subgrad_mem {X : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (h : IsProjSubgradTraj X f η x g) {s : ℕ} (hs : 1 ≤ s) : g s ∈ hilbertSubdiff f (x s) :=
  (h.2 s hs).1

/-- Projected subgradient update `x (s + 1) = projSubgradStep X (η s) (x s) (g s)` for `s ≥ 1`. -/
theorem IsProjSubgradTraj.step_eq {X : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (h : IsProjSubgradTraj X f η x g) {s : ℕ} (hs : 1 ≤ s) :
    x (s + 1) = projSubgradStep X (η s) (x s) (g s) := (h.2 s hs).2

/-- On a closed convex set `X`, every iterate `x s` (`s ≥ 1`) of a projected subgradient
trajectory belongs to `X`. -/
theorem IsProjSubgradTraj.mem {X : Set H} {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (h : IsProjSubgradTraj X f η x g) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {s : ℕ} (hs : 1 ≤ s) : x s ∈ X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  cases m with
  | zero => exact h.mem_one
  | succ k =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, h.step_eq (Nat.le_add_left 1 k)]
    exact projSubgradStep_mem ⟨x 1, h.mem_one⟩ hclosed hconv _ _ _

/-- Distance-minimizer characterization of `Papers.arxiv_2402_10221.IsProjSubgradTraj` on a
closed convex constraint set `X`. -/
theorem isProjSubgradTraj_iff_isMinOn_norm_sub {X : Set H} (hclosed : IsClosed X)
    (hconv : Convex ℝ X) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} :
    IsProjSubgradTraj X f η x g ↔
      x 1 ∈ X ∧ ∀ s ≥ 1, g s ∈ hilbertSubdiff f (x s) ∧ x (s + 1) ∈ X ∧
        IsMinOn (fun z ↦ ‖z - (x s - η s • g s)‖) X (x (s + 1)) := by
  rw [isProjSubgradTraj_iff]
  refine and_congr_right fun hx1 ↦ forall₂_congr fun s _ ↦ and_congr_right fun _ ↦ ?_
  rw [projSubgradStep_def]
  exact eq_metricProj_iff_isMinOn_norm_sub ⟨x 1, hx1⟩ hclosed hconv

/-- Deterministic `1`-indexed projected subgradient iterate sequence driven by `G : H → H` from
initial point `x₁ : H` (with `0`-th slot padded to `x₁`). -/
@[expose] def projSubgradIter (X : Set H) (η : ℕ → ℝ) (G : H → H) (x₁ : H) : ℕ → H
  | 0 => x₁
  | 1 => x₁
  | s + 2 => projSubgradStep X (η (s + 1))
      (projSubgradIter X η G x₁ (s + 1)) (G (projSubgradIter X η G x₁ (s + 1)))

/-- Case-split characterization of `Papers.arxiv_2402_10221.projSubgradIter`. -/
theorem projSubgradIter_def (X : Set H) (η : ℕ → ℝ) (G : H → H) (x₁ : H) (s : ℕ) :
    projSubgradIter X η G x₁ s =
      if s ≤ 1 then x₁
      else projSubgradStep X (η (s - 1))
        (projSubgradIter X η G x₁ (s - 1)) (G (projSubgradIter X η G x₁ (s - 1))) := by
  match s with
  | 0 | 1 | m + 2 => simp [projSubgradIter]

@[simp, grind =] theorem projSubgradIter_zero (X : Set H) (η : ℕ → ℝ) (G : H → H) (x₁ : H) :
    projSubgradIter X η G x₁ 0 = x₁ := rfl

@[simp, grind =] theorem projSubgradIter_one (X : Set H) (η : ℕ → ℝ) (G : H → H) (x₁ : H) :
    projSubgradIter X η G x₁ 1 = x₁ := rfl

@[simp, grind =] theorem projSubgradIter_succ_succ (X : Set H) (η : ℕ → ℝ) (G : H → H) (x₁ : H)
    (s : ℕ) : projSubgradIter X η G x₁ (s + 2) =
      projSubgradStep X (η (s + 1))
        (projSubgradIter X η G x₁ (s + 1)) (G (projSubgradIter X η G x₁ (s + 1))) := rfl

/-- One-step recurrence for `Papers.arxiv_2402_10221.projSubgradIter` at every index `s ≥ 1`. -/
theorem projSubgradIter_succ (X : Set H) (η : ℕ → ℝ) (G : H → H) (x₁ : H) {s : ℕ} (hs : 1 ≤ s) :
    projSubgradIter X η G x₁ (s + 1) =
      projSubgradStep X (η s) (projSubgradIter X η G x₁ s) (G (projSubgradIter X η G x₁ s)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs; rfl

/-- Every iterate of `Papers.arxiv_2402_10221.projSubgradIter` belongs to `X` when `X` is closed
and convex and `x₁ ∈ X`. -/
theorem projSubgradIter_mem {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (η : ℕ → ℝ) (G : H → H) {x₁ : H} (hx₁ : x₁ ∈ X) (s : ℕ) :
    projSubgradIter X η G x₁ s ∈ X := by
  match s with
  | 0 | 1 => exact hx₁
  | m + 2 => exact projSubgradStep_mem ⟨x₁, hx₁⟩ hclosed hconv _ _ _

/-- Any subgradient selection `G` satisfying `G z ∈ hilbertSubdiff f z` on `X` generates a valid
`1`-indexed projected subgradient trajectory via `Papers.arxiv_2402_10221.projSubgradIter`. -/
theorem isProjSubgradTraj_projSubgradIter {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : H → ℝ} (η : ℕ → ℝ) {G : H → H} {x₁ : H} (hx₁ : x₁ ∈ X)
    (hG : ∀ z ∈ X, G z ∈ hilbertSubdiff f z) :
    IsProjSubgradTraj X f η (projSubgradIter X η G x₁)
      (fun s ↦ G (projSubgradIter X η G x₁ s)) :=
  ⟨hx₁, fun s hs ↦ ⟨hG _ (projSubgradIter_mem hclosed hconv η G hx₁ s),
    projSubgradIter_succ X η G x₁ hs⟩⟩

/-- Existence of a `1`-indexed projected subgradient trajectory starting at `x₁ ∈ X` whenever
`hilbertSubdiff f z` is nonempty at every `z ∈ X`. -/
theorem exists_isProjSubgradTraj {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    {f : H → ℝ} (η : ℕ → ℝ) {x₁ : H} (hx₁ : x₁ ∈ X)
    (hne : ∀ z ∈ X, (hilbertSubdiff f z).Nonempty) :
    ∃ x g : ℕ → H, x 1 = x₁ ∧ IsProjSubgradTraj X f η x g := by
  classical
  let G : H → H := fun z ↦ if hz : z ∈ X then (hne z hz).some else 0
  have hG : ∀ z ∈ X, G z ∈ hilbertSubdiff f z := fun z hz ↦ by
    dsimp only [G]; rw [dite_eq_left hz]; exact (hne z hz).some_mem
  exact ⟨projSubgradIter X η G x₁, fun s ↦ G (projSubgradIter X η G x₁ s),
    projSubgradIter_one X η G x₁, isProjSubgradTraj_projSubgradIter hclosed hconv η hx₁ hG⟩

end StepTrajAndIter

/-! ### 4. Canonical constant and `1 / √s` step-size schedules -/

section StepsizeSchedules

/-- Fixed-horizon constant projected subgradient step-size schedule `s ↦ R / (L * √t)`. -/
@[expose] def psgConstStepsize (R L : ℝ) (t : ℕ) : ℕ → ℝ :=
  fun _ ↦ R / (L * Real.sqrt t)

/-- Definitional unfolding of `Papers.arxiv_2402_10221.psgConstStepsize`. -/
theorem psgConstStepsize_def (R L : ℝ) (t : ℕ) :
    psgConstStepsize R L t = fun _ ↦ R / (L * Real.sqrt t) := rfl

@[simp, grind =] theorem psgConstStepsize_apply (R L : ℝ) (t s : ℕ) :
    psgConstStepsize R L t s = R / (L * Real.sqrt t) := rfl

/-- Strict positivity of `psgConstStepsize R L t s` for `0 < R`, `0 < L`, `1 ≤ t`. -/
theorem psgConstStepsize_pos {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    0 < psgConstStepsize R L t s :=
  div_pos hR (mul_pos hL
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht))))

/-- `psgConstStepsize R L t` is nonincreasing on every subset `S : Set ℕ`. -/
theorem antitoneOn_psgConstStepsize (R L : ℝ) (t : ℕ) (S : Set ℕ) :
    AntitoneOn (psgConstStepsize R L t) S := fun _ _ _ _ _ ↦ le_rfl

/-- Anytime inverse-square-root projected subgradient step-size schedule `s ↦ R / (L * √s)`. -/
@[expose] def psgTimeVaryingStepsize (R L : ℝ) : ℕ → ℝ :=
  fun s : ℕ ↦ R / (L * Real.sqrt s)

/-- Definitional unfolding of `Papers.arxiv_2402_10221.psgTimeVaryingStepsize`. -/
theorem psgTimeVaryingStepsize_def (R L : ℝ) :
    psgTimeVaryingStepsize R L = fun s : ℕ ↦ R / (L * Real.sqrt s) := rfl

@[simp, grind =] theorem psgTimeVaryingStepsize_apply (R L : ℝ) (s : ℕ) :
    psgTimeVaryingStepsize R L s = R / (L * Real.sqrt s) := rfl

/-- Strict positivity of `psgTimeVaryingStepsize R L s` for `0 < R`, `0 < L`, `1 ≤ s`. -/
theorem psgTimeVaryingStepsize_pos {R L : ℝ} (hR : 0 < R) (hL : 0 < L) {s : ℕ} (hs : 1 ≤ s) :
    0 < psgTimeVaryingStepsize R L s :=
  div_pos hR (mul_pos hL
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs))))

/-- `psgTimeVaryingStepsize R L` is nonincreasing on `Set.Ici 1` for `0 ≤ R`, `0 ≤ L`. -/
theorem antitoneOn_psgTimeVaryingStepsize {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) :
    AntitoneOn (psgTimeVaryingStepsize R L) (Set.Ici 1) := by
  intro a ha _ _ hab; simp only [psgTimeVaryingStepsize_apply]
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · have ha_pos : 0 < Real.sqrt a :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ha))
    exact div_le_div_of_nonneg_left hR (mul_pos hL_pos ha_pos)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.cast_le.mpr hab)) hL)

/-- `psgTimeVaryingStepsize R L` is strictly decreasing on `Set.Ici 1` for `0 < R`, `0 < L`. -/
theorem strictAntiOn_psgTimeVaryingStepsize {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    StrictAntiOn (psgTimeVaryingStepsize R L) (Set.Ici 1) := by
  intro a ha b _ hab; simp only [psgTimeVaryingStepsize_apply]
  have ha_pos : 0 < Real.sqrt a :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ha))
  exact div_lt_div_of_pos_left hR (mul_pos hL ha_pos)
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (Nat.cast_nonneg a) (Nat.cast_lt.mpr hab)) hL)

end StepsizeSchedules

/-! ### 5. Discrete inverse-power and harmonic sum bounds over `Finset.Icc 1 t` -/

section DiscretePowerSums

/-- Upper bound `∑ s ∈ Finset.Icc 1 t, 1 / √s ≤ 2 * √t` for all `t : ℕ`. -/
theorem sum_Icc_one_inv_sqrt_le (t : ℕ) :
    ∑ s ∈ Finset.Icc 1 t, 1 / Real.sqrt s ≤ 2 * Real.sqrt t := by
  induction t with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    set a : ℝ := (m : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hdiff : (Real.sqrt a - Real.sqrt m) * (Real.sqrt a + Real.sqrt m) = 1 := by
      have h1 := Real.mul_self_sqrt ha_pos.le
      have h2 := Real.mul_self_sqrt (Nat.cast_nonneg m)
      nlinarith [show a - m = 1 by dsimp [a]; ring]
    have hstep : 1 / Real.sqrt a ≤ 2 * (Real.sqrt a - Real.sqrt m) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr ha_pos)]
      have hm_le : Real.sqrt m ≤ Real.sqrt a := Real.sqrt_le_sqrt (by dsimp [a]; linarith)
      nlinarith [mul_le_mul_of_nonneg_left (show Real.sqrt a + Real.sqrt m ≤ 2 * Real.sqrt a by
        linarith) (sub_nonneg.mpr hm_le)]
    push_cast at ihm ⊢; linarith

/-- Lower bound `2 * (√(t + 1) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, 1 / √s` for all `t : ℕ`. -/
theorem two_mul_sqrt_add_one_sub_one_le_sum_Icc_one_inv_sqrt (t : ℕ) :
    2 * (Real.sqrt (t + 1) - 1) ≤ ∑ s ∈ Finset.Icc 1 t, 1 / Real.sqrt s := by
  induction t with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    set a : ℝ := (m : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    have hdiff : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) = 1 := by
      have h1 := Real.mul_self_sqrt (by linarith : 0 ≤ a + 1)
      have h2 := Real.mul_self_sqrt ha_pos.le
      nlinarith
    have hstep : 2 * (Real.sqrt (a + 1) - Real.sqrt a) ≤ 1 / Real.sqrt a := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr ha_pos)]
      have ha_le : Real.sqrt a ≤ Real.sqrt (a + 1) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt a ≤ Real.sqrt (a + 1) + Real.sqrt a
        by linarith) (sub_nonneg.mpr ha_le)]
    push_cast at ihm ⊢; linarith

/-- Harmonic sum upper bound `∑ s ∈ Finset.Icc 1 t, 1 / s ≤ 1 + log t` for `1 ≤ t`. -/
theorem sum_Icc_one_inv_le_one_add_log {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, (1 / (s : ℝ)) ≤ 1 + Real.log t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => simp
  | succ k ih =>
    have ihk := ih (Nat.le_add_left 1 k)
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 2)]
    set s : ℝ := ((k + 2 : ℕ) : ℝ)
    have hs2 : (2 : ℝ) ≤ s := by dsimp [s]; exact_mod_cast (by omega : 2 ≤ k + 2)
    have hs_pos : 0 < s := by linarith
    have hs1_pos : 0 < s - 1 := by linarith
    have hexp : (s - 1) / s ≤ Real.exp (-(1 / s)) := by
      have heq : -(1 / s) + 1 = (s - 1) / s := by field_simp [hs_pos.ne']; ring
      linarith [Real.add_one_le_exp (-(1 / s))]
    have hlog := Real.log_le_log (div_pos hs1_pos hs_pos) hexp
    rw [Real.log_div hs1_pos.ne' hs_pos.ne', Real.log_exp,
      show s - 1 = ((k + 1 : ℕ) : ℝ) by dsimp [s]; push_cast; ring] at hlog
    linarith

private lemma exists_mem_Ioo_rpow_eq_sub_div {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    ∃ c ∈ Set.Ioo a (a + 1), c ^ p = ((a + 1) ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  let F : ℝ → ℝ := fun x ↦ x ^ (p + 1) / (p + 1)
  have hd : ∀ x ∈ Set.Icc a (a + 1), HasDerivAt F (x ^ p) x := fun x hx ↦ by
    have hpow := (Real.hasDerivAt_rpow_const (p := p + 1)
      (Or.inl (lt_of_lt_of_le ha hx.1).ne')).div_const (p + 1)
    rwa [add_sub_cancel_right, mul_div_cancel_left₀ _ hp1] at hpow
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ p) (by linarith)
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ hd x ⟨hx.1.le, hx.2.le⟩)
  exact ⟨c, hc_mem, by rw [hc_eq]; simp only [F, add_sub_cancel_left, div_one]; ring⟩

private lemma sum_Icc_two_rpow_sub_prev_eq (q : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 2 t, ((s : ℝ) ^ q - ((s : ℝ) - 1) ^ q) = (t : ℝ) ^ q - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => simp
  | succ n ihn =>
    rw [show n + 1 + 1 = (n + 1) + 1 from rfl, Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 2),
      ihn (Nat.le_add_left 1 n), show (((n + 2 : ℕ) : ℝ) - 1) = ((n + 1 : ℕ) : ℝ) by
        push_cast; ring]
    ring

/-- Upper bound on `∑ s ∈ Finset.Icc 1 t, s ^ ((k - 1) / 2)` for `-1 < k` and `1 ≤ t`. -/
theorem sum_Icc_one_rpow_half_sub_le {k : ℝ} {t : ℕ} (hk : -1 < k) (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ ((k - 1) / 2) ≤
      (if k ≤ 1 then 2 / (k + 1) else 1 + 2 / (k + 1)) * (t : ℝ) ^ ((k + 1) / 2) := by
  set p : ℝ := (k - 1) / 2
  have hp_gt : -1 < p := by dsimp [p]; linarith
  have hp1_eq : p + 1 = (k + 1) / 2 := by dsimp [p]; ring
  have hk1_pos : 0 < k + 1 := by linarith
  by_cases hk1 : k ≤ 1
  · rw [ite_eq_left hk1]
    have hsplit : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hstep : ∀ s ∈ Finset.Icc 2 t,
        (s : ℝ) ^ p ≤ ((s : ℝ) ^ (p + 1) - ((s : ℝ) - 1) ^ (p + 1)) / (p + 1) := fun s hs ↦ by
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      have ha_pos : 0 < (s : ℝ) - 1 := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_rpow_eq_sub_div ha_pos hp_gt
      rw [sub_add_cancel] at hc_mem hc_eq; rw [← hc_eq]
      exact Real.rpow_le_rpow_of_nonpos (ha_pos.trans hc_mem.1) hc_mem.2.le (by dsimp [p]; linarith)
    have htail : ∑ s ∈ Finset.Icc 2 t, (s : ℝ) ^ p ≤
        ((t : ℝ) ^ ((k + 1) / 2) - 1) * (2 / (k + 1)) := by
      calc ∑ s ∈ Finset.Icc 2 t, (s : ℝ) ^ p
          ≤ (∑ s ∈ Finset.Icc 2 t, ((s : ℝ) ^ (p + 1) - ((s : ℝ) - 1) ^ (p + 1))) * (p + 1)⁻¹ := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun s hs ↦ by rw [← div_eq_mul_inv]; exact hstep s hs
        _ = ((t : ℝ) ^ ((k + 1) / 2) - 1) * (2 / (k + 1)) := by
            rw [hp1_eq, sum_Icc_two_rpow_sub_prev_eq _ ht]; congr 1; field_simp [hk1_pos.ne']
    have hrem : 1 - 2 / (k + 1) ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hk1_pos]; linarith
    linarith
  · rw [ite_eq_right hk1]; push Not at hk1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    have hp_pos : 0 < p := by dsimp [p]; linarith
    have hinit := sum_Icc_one_rpow_le_of_nonneg hp_pos.le m
    have hcoeff : 1 / (p + 1) = 2 / (k + 1) := by rw [hp1_eq]; field_simp [hk1_pos.ne']
    rw [hcoeff, hp1_eq] at hinit
    have hlast : ((m + 1 : ℕ) : ℝ) ^ p ≤ ((m + 1 : ℕ) : ℝ) ^ ((k + 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.le_add_left 1 m)
        (by dsimp [p]; linarith)
    push_cast at hinit hlast ⊢
    linarith

/-- Lower bound on `∑ s ∈ Finset.Icc 1 t, s ^ (k / 2)` for `-1 < k` and `1 ≤ t`. -/
theorem rpow_half_add_le_sum_Icc_one_rpow_half {k : ℝ} {t : ℕ} (hk : -1 < k) (ht : 1 ≤ t) :
    (if k ≤ 0 then 1 else 2 / (k + 2)) * (t : ℝ) ^ ((k + 2) / 2) ≤
      ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ (k / 2) := by
  set q : ℝ := k / 2
  have hq_gt : -1 < q := by dsimp [q]; linarith
  have hk2_pos : 0 < k + 2 := by linarith
  have hq1_eq : q + 1 = (k + 2) / 2 := by dsimp [q]; ring
  by_cases hk0 : k ≤ 0
  · rw [ite_eq_left hk0, one_mul]
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one ht)
    have hcard : ((Finset.Icc 1 t).card : ℝ) = t := by
      simp only [Nat.card_Icc, show t + 1 - 1 = t by omega]
    calc (t : ℝ) ^ ((k + 2) / 2) = (t : ℝ) * (t : ℝ) ^ q := by
          rw [← hq1_eq, Real.rpow_add_one ht_pos.ne', mul_comm]
      _ = ∑ _s ∈ Finset.Icc 1 t, (t : ℝ) ^ q := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ ≤ ∑ s ∈ Finset.Icc 1 t, (s : ℝ) ^ q := Finset.sum_le_sum fun s hs ↦ by
          have hs_mem := Finset.mem_Icc.mp hs
          exact Real.rpow_le_rpow_of_nonpos
            (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hs_mem.1))
            (Nat.cast_le.mpr hs_mem.2) (by dsimp [q]; linarith)
  · rw [ite_eq_right hk0]; push Not at hk0
    have hsplit : Finset.Icc 1 t = insert 1 (Finset.Icc 2 t) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
    have hstep : ∀ s ∈ Finset.Icc 2 t,
        ((s : ℝ) ^ (q + 1) - ((s : ℝ) - 1) ^ (q + 1)) / (q + 1) ≤ (s : ℝ) ^ q := fun s hs ↦ by
      have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast (Finset.mem_Icc.mp hs).1
      have ha_pos : 0 < (s : ℝ) - 1 := by linarith
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_mem_Ioo_rpow_eq_sub_div ha_pos hq_gt
      rw [sub_add_cancel] at hc_mem hc_eq; rw [← hc_eq]
      exact Real.rpow_le_rpow (ha_pos.trans hc_mem.1).le hc_mem.2.le (by dsimp [q]; linarith)
    have htail : (2 / (k + 2)) * ((t : ℝ) ^ ((k + 2) / 2) - 1) ≤
        ∑ s ∈ Finset.Icc 2 t, (s : ℝ) ^ q := by
      calc (2 / (k + 2)) * ((t : ℝ) ^ ((k + 2) / 2) - 1)
          = (∑ s ∈ Finset.Icc 2 t, ((s : ℝ) ^ (q + 1) - ((s : ℝ) - 1) ^ (q + 1))) * (q + 1)⁻¹ := by
            rw [hq1_eq, sum_Icc_two_rpow_sub_prev_eq _ ht, mul_comm]
            congr 1; field_simp [hk2_pos.ne']
        _ ≤ ∑ s ∈ Finset.Icc 2 t, (s : ℝ) ^ q := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun s hs ↦ by rw [← div_eq_mul_inv]; exact hstep s hs
    have hfirst : 2 / (k + 2) ≤ 1 := by rw [div_le_one hk2_pos]; linarith
    linarith

end DiscretePowerSums

end Papers.arxiv_2402_10221

end
end
