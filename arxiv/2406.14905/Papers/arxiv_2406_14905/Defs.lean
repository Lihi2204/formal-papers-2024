module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morteza Maleknia, Majid Soleimani-damaneh,
   "An effective subgradient algorithm via Mifflin's line search for nonsmooth nonconvex
   multiobjective optimization", arXiv:2406.14905, https://arxiv.org/abs/2406.14905. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import TauCeti.Analysis.Calculus.Rademacher

/-!
# Nonsmooth Variational Preliminaries and Goldstein $\varepsilon$-Subdifferentials

Section 2 variational-analytic preliminaries for unconstrained nonsmooth nonconvex multiobjective
optimization on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), built on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers (`LocallyLipschitz`,
`VariationalAnalysis.clarkeGradSubdiff`, `VariationalAnalysis.clarkeDirDeriv`,
`NonsmoothOptimization.goldsteinSubdiff`, and `Optimization.metricProj`).

## Main declarations

- `ae_differentiableAt_of_locallyLipschitz`, `clarkeGradSubdiff_eq_convexHull_limitingGradient`,
  `gradient_mem_clarkeGradSubdiff`, `clarkeGradSubdiff_eq_singleton_gradient_of_contDiffAt`,
  `isCompact_clarkeGradSubdiff`, `isGreatest_inner_clarkeGradSubdiff`: Rademacher almost-everywhere
  differentiability, the limiting-gradient convex-hull formula for the Clarke subdifferential on
  $\mathbb{R}^n$, smooth collapses, compactness, and the attained-maximum directional-derivative
  formula.
- `goldsteinOpenSubdiff`, `isCompact_goldsteinOpenSubdiff`, `nonempty_goldsteinOpenSubdiff`,
  `exists_norm_bound_goldsteinOpenSubdiff_nhds`,
  `mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff`,
  `mem_goldsteinSubdiff_of_tendsto`, `eventually_goldsteinSubdiff_subset_of_isOpen`: the open-ball
  Goldstein $\varepsilon$-subdifferential $\partial_\varepsilon f(x) = \mathrm{cl\,conv}\{\partial
  f(y) : y \in \mathcal{B}(x, \varepsilon)\}$, its nonemptiness, convexity, compactness, local
  boundedness, joint upper semicontinuity as $(y, \varepsilon) \to (x^*, 0^+)$, and fixed-radius
  upper semicontinuity of the closed-ball Goldstein subdifferential.

## Source correspondence

Anchored to `Paper4.tex` (`arXiv:2406.14905`):
- Section 2 preliminaries (lines 111–129).

## Formalization notes

In `Paper4.tex` (lines 113 and 123–125), $\mathcal{B}(x, \varepsilon)$ is defined as the open ball
$\{y : \|y - x\| < \varepsilon\}$ and line 125 remarks that $x \mapsto \partial_\varepsilon f(x)$
is upper semicontinuous at fixed $\varepsilon > 0$. At fixed $\varepsilon > 0$, upper
semicontinuity in $x$ holds for the closed-ball Goldstein subdifferential
(`NonsmoothOptimization.goldsteinSubdiff`, proved here in
`eventually_goldsteinSubdiff_subset_of_isOpen`), whereas for the open ball a boundary kink can
enter $\mathcal{B}(y, \varepsilon)$ for $y \to x$ (counterexample in `Semismoothness.lean`,
documented in `README.md#formalization-notes`). For $(y, \varepsilon) \to (x^*, 0^+)$ — the limit
used in the proof of
Theorem 4.3 (lines 642–645) — closed-graph upper semicontinuity holds directly for the open-ball
definition (`mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff`).
-/

public section

namespace Papers.arxiv_2406_14905

open Filter Set MeasureTheory VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

/-! ### Section 2: Rademacher Differentiability and Clarke Subdifferential Bridges -/

private lemma isLocallyLipschitzWithAt_of_lipschitzOnWith {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hU : U ∈ 𝓝 x) (hf : LipschitzOnWith K f U) :
    IsLocallyLipschitzWithAt (K : ℝ) f x :=
  isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, hU, hf⟩

private lemma exists_lipschitzOnWith_nhds {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ (K : ℝ≥0) (U : Set (EuclideanSpace ℝ (Fin n))), U ∈ 𝓝 x ∧ LipschitzOnWith K f U := by
  have hx : IsLocallyLipschitzAt f x := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  obtain ⟨K, hK⟩ := hx
  exact ⟨K.toNNReal, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1
    (by rwa [Real.coe_toNNReal K hK.nonneg])⟩

private lemma exists_lipschitzOnWith_closedBall {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (x : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ z ∈ Metric.closedBall x R,
      ∃ U ∈ 𝓝 z, LipschitzOnWith K f U := by
  classical
  let S := Metric.closedBall x R
  have hS : IsCompact S := isCompact_closedBall x R
  choose Kf Uf hUf hlipf using fun z : EuclideanSpace ℝ (Fin n) ↦ exists_lipschitzOnWith_nhds hf z
  obtain ⟨t, hcov⟩ := hS.elim_finite_subcover (fun z ↦ interior (Uf z))
    (fun z ↦ isOpen_interior)
    (fun z _ ↦ mem_iUnion.2 ⟨z, mem_interior_iff_mem_nhds.2 (hUf z)⟩)
  refine ⟨t.sup Kf, fun z hz ↦ ?_⟩
  obtain ⟨w, hwt, hzw⟩ := mem_iUnion₂.1 (hcov hz)
  exact ⟨Uf w, mem_interior_iff_mem_nhds.1 hzw, (hlipf w).weaken (Finset.le_sup hwt)⟩

/-- Rademacher's theorem on $\mathbb{R}^n$: every locally Lipschitz function
`f : EuclideanSpace ℝ (Fin n) → ℝ` is Fréchet differentiable almost everywhere with respect to
Lebesgue measure. -/
theorem ae_differentiableAt_of_locallyLipschitz {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ f x := by
  have h := (locallyLipschitzOn_univ.2 hf).ae_differentiableAt_of_mem
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) isOpen_univ
  exact h.mono fun _ hx ↦ hx (mem_univ _)

/-- On $\mathbb{R}^n$, the Clarke subdifferential `clarkeGradSubdiff f x` of a locally Lipschitz
function coincides with the convex hull of limits of gradients $\nabla f(x_k)$ along sequences of
differentiability points $x_k \to x$. -/
theorem clarkeGradSubdiff_eq_convexHull_limitingGradient {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f)
    (x : EuclideanSpace ℝ (Fin n)) :
    clarkeGradSubdiff f x =
      convexHull ℝ {ξ : EuclideanSpace ℝ (Fin n) |
        ∃ u : ℕ → EuclideanSpace ℝ (Fin n),
          (∀ k, DifferentiableAt ℝ f (u k)) ∧
          Tendsto u atTop (𝓝 x) ∧
          Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 ξ)} := by
  have hx : IsLocallyLipschitzAt f x := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  let e := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
  let Lmap : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    e.symm.toLinearEquiv.toLinearMap
  have hinner : ∀ g : EuclideanSpace ℝ (Fin n), innerSL ℝ g = e g := fun _ ↦ rfl
  have hpre : clarkeGradSubdiff f x = Lmap '' clarkeJacobian f x := by
    ext g
    rw [mem_clarkeGradSubdiff_iff, ← clarkeJacobian_eq_clarkeSubdiff hx]
    constructor
    · intro hg
      exact ⟨e g, hg, e.symm_apply_apply g⟩
    · rintro ⟨L, hL, rfl⟩
      change innerSL ℝ (e.symm L) ∈ clarkeJacobian f x
      rw [hinner, e.apply_symm_apply]
      exact hL
  rw [hpre, clarkeJacobian_def, LinearMap.image_convexHull Lmap]
  congr 1
  ext ξ
  simp only [mem_image, mem_bouligandJacobian_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨M, ⟨u, hux, hud, huf⟩, rfl⟩
    refine ⟨u, hud, hux, ?_⟩
    change Tendsto (fun k ↦ gradient f (u k)) atTop (𝓝 (e.symm M))
    refine ((e.symm.continuous.tendsto M).comp huf).congr fun k ↦ ?_
    simp [gradient, e]
  · rintro ⟨u, hud, hux, hug⟩
    refine ⟨e ξ, ⟨u, hux, hud, ?_⟩, e.symm_apply_apply ξ⟩
    refine ((e.continuous.tendsto ξ).comp hug).congr fun k ↦ ?_
    simp [gradient, e]

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is differentiable at `x`, then `gradient f x` belongs
to `clarkeGradSubdiff f x`. -/
theorem gradient_mem_clarkeGradSubdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    gradient f x ∈ clarkeGradSubdiff f x := by
  rw [mem_clarkeGradSubdiff_iff]
  have hmem : fderiv ℝ f x ∈ clarkeSubdiff f x :=
    clarkeJacobian_subset_clarkeSubdiff f x (fderiv_mem_clarkeJacobian hf)
  have heq : innerSL ℝ (gradient f x) = fderiv ℝ f x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply (fderiv ℝ f x)
  rwa [heq]

/-- If `f : EuclideanSpace ℝ (Fin n) → ℝ` is $C^1$ at `x`, then `clarkeGradSubdiff f x` reduces
to the singleton `{gradient f x}`. -/
theorem clarkeGradSubdiff_eq_singleton_gradient_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f x) :
    clarkeGradSubdiff f x = {gradient f x} := by
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x) x := hf.hasStrictFDerivAt_fderiv one_ne_zero
  have heq : innerSL ℝ (gradient f x) = fderiv ℝ f x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).apply_symm_apply (fderiv ℝ f x)
  rw [← heq] at hstrict
  exact hstrict.clarkeGradSubdiff_eq_singleton

/-- For a locally Lipschitz function on $\mathbb{R}^n$, `clarkeGradSubdiff f x` is compact. -/
theorem isCompact_clarkeGradSubdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (clarkeGradSubdiff f x) := by
  obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  exact hK.isCompact_clarkeGradSubdiff

/-- For a locally Lipschitz function `f : EuclideanSpace ℝ (Fin n) → ℝ`, the Clarke generalized
directional derivative `(clarkeDirDeriv f x d).toReal` is the attained maximum of `ξ ↦ ⟪ξ, d⟫_ℝ`
over `ξ ∈ clarkeGradSubdiff f x`. -/
theorem isGreatest_inner_clarkeGradSubdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (x d : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun ξ ↦ ⟪ξ, d⟫_ℝ) '' clarkeGradSubdiff f x)
      (clarkeDirDeriv f x d).toReal := by
  obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  obtain ⟨ξ₀, hξ₀, heq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq d
  refine ⟨⟨ξ₀, hξ₀, ?_⟩, ?_⟩
  · have hcoe := hK.coe_toReal_clarkeDirDeriv d
    exact EReal.coe_injective (heq.trans hcoe.symm)
  · rintro _ ⟨ξ, hξ, rfl⟩
    have hle : (⟪ξ, d⟫_ℝ : EReal) ≤ ((clarkeDirDeriv f x d).toReal : EReal) :=
      (mem_clarkeGradSubdiff_iff_forall_inner_le.1 hξ d).trans
        (hK.coe_toReal_clarkeDirDeriv d).symm.le
    exact EReal.coe_le_coe_iff.1 hle

/-! ### Open-Ball and Closed-Ball Goldstein $\varepsilon$-Subdifferentials -/

/-- The open-ball Goldstein $\varepsilon$-subdifferential
$\partial_\varepsilon f(x) = \mathrm{cl\,conv}\{\partial f(y) : y \in \mathcal{B}(x, \varepsilon)\}$
of $f : \mathbb{R}^n \to \mathbb{R}$ at $x$. -/
noncomputable def goldsteinOpenSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  closure (convexHull ℝ (⋃ y ∈ Metric.ball x ε, clarkeGradSubdiff f y))

/-- Definitional unfolding of `goldsteinOpenSubdiff`. -/
theorem goldsteinOpenSubdiff_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinOpenSubdiff f ε x =
      closure (convexHull ℝ (⋃ y ∈ Metric.ball x ε, clarkeGradSubdiff f y)) := by rfl

/-- `goldsteinOpenSubdiff f ε x` is closed. -/
theorem isClosed_goldsteinOpenSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (goldsteinOpenSubdiff f ε x) := by
  rw [goldsteinOpenSubdiff_def]
  exact isClosed_closure

/-- `goldsteinOpenSubdiff f ε x` is convex. -/
theorem convex_goldsteinOpenSubdiff {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (goldsteinOpenSubdiff f ε x) := by
  rw [goldsteinOpenSubdiff_def]
  exact (convex_convexHull ℝ _).closure

/-- Every Clarke subgradient at $y \in \mathcal{B}(x, \varepsilon)$ belongs to
`goldsteinOpenSubdiff f ε x`. -/
theorem mem_goldsteinOpenSubdiff_of_mem_clarkeGradSubdiff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ} {x y ξ : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ Metric.ball x ε) (hξ : ξ ∈ clarkeGradSubdiff f y) :
    ξ ∈ goldsteinOpenSubdiff f ε x := by
  rw [goldsteinOpenSubdiff_def]
  exact subset_closure (subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨y, hy, hξ⟩))

/-- For $\varepsilon > 0$, `clarkeGradSubdiff f x ⊆ goldsteinOpenSubdiff f ε x`. -/
theorem clarkeGradSubdiff_subset_goldsteinOpenSubdiff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    clarkeGradSubdiff f x ⊆ goldsteinOpenSubdiff f ε x :=
  fun _ hξ ↦ mem_goldsteinOpenSubdiff_of_mem_clarkeGradSubdiff (Metric.mem_ball_self hε) hξ

/-- Monotonicity of `goldsteinOpenSubdiff` in the radius $\varepsilon$. -/
theorem goldsteinOpenSubdiff_mono {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinOpenSubdiff f ε₁ x ⊆ goldsteinOpenSubdiff f ε₂ x := by
  rw [goldsteinOpenSubdiff_def, goldsteinOpenSubdiff_def]
  exact closure_mono <| convexHull_mono <| biUnion_subset_biUnion_left (Metric.ball_subset_ball hε)

/-- Inclusion into the closed-ball Goldstein subdifferential
`NonsmoothOptimization.goldsteinSubdiff`. -/
theorem goldsteinOpenSubdiff_subset_goldsteinSubdiff {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    goldsteinOpenSubdiff f ε x ⊆ NonsmoothOptimization.goldsteinSubdiff f ε x := by
  rw [goldsteinOpenSubdiff_def, NonsmoothOptimization.goldsteinSubdiff_def,
    NonsmoothOptimization.clarkeGradBall_def]
  refine closure_mono (convexHull_mono ?_)
  intro ξ hξ
  obtain ⟨y, hy, hξy⟩ := mem_iUnion₂.1 hξ
  refine mem_iUnion₂.2 ⟨y, Metric.ball_subset_closedBall hy, ?_⟩
  rwa [NonsmoothOptimization.mem_clarkeGradSet_iff]

/-- For locally Lipschitz `f` and $\varepsilon > 0$, `goldsteinOpenSubdiff f ε x` is nonempty. -/
theorem nonempty_goldsteinOpenSubdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    (goldsteinOpenSubdiff f ε x).Nonempty := by
  have hx : IsLocallyLipschitzAt f x := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
  exact hx.nonempty_clarkeGradSubdiff.mono (clarkeGradSubdiff_subset_goldsteinOpenSubdiff f hε x)

private lemma exists_norm_bound_goldsteinSubdiff_ball {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (xStar : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Metric.ball xStar R, ∀ ε : ℝ, 0 ≤ ε → ε ≤ R →
      ∀ ξ ∈ NonsmoothOptimization.goldsteinSubdiff f ε y, ‖ξ‖ ≤ B := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall hf xStar (2 * |R| + 1)
  refine ⟨(K : ℝ), K.coe_nonneg, fun y hy ε _ hεR ξ hξ ↦ ?_⟩
  have hsub : NonsmoothOptimization.goldsteinSubdiff f ε y ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K := by
    rw [NonsmoothOptimization.goldsteinSubdiff_def, NonsmoothOptimization.clarkeGradBall_def]
    refine IsClosed.closure_subset_iff Metric.isClosed_closedBall |>.2 ?_
    refine convexHull_min ?_ (convex_closedBall 0 K)
    intro g hg
    obtain ⟨z, hzy, hgz⟩ := mem_iUnion₂.1 hg
    rw [NonsmoothOptimization.mem_clarkeGradSet_iff] at hgz
    have hz_cb : z ∈ Metric.closedBall xStar (2 * |R| + 1) := by
      rw [Metric.mem_closedBall]
      have h1 := Metric.mem_ball.1 hy
      have h2 := Metric.mem_closedBall.1 hzy
      have hR : R ≤ |R| := le_abs_self R
      linarith [dist_triangle z y xStar]
    obtain ⟨U, hU, hlip⟩ := hK z hz_cb
    have hlipAt := isLocallyLipschitzWithAt_of_lipschitzOnWith hU hlip
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hlipAt.norm_le_of_mem_clarkeGradSubdiff hgz
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hξ

/-- For locally Lipschitz `f`, `goldsteinOpenSubdiff f ε y` is uniformly norm-bounded for
$y \in \mathcal{B}(x^*, R)$ and $0 < \varepsilon \le R$. -/
theorem exists_norm_bound_goldsteinOpenSubdiff_ball {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (xStar : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Metric.ball xStar R, ∀ ε > 0, ε ≤ R →
      ∀ ξ ∈ goldsteinOpenSubdiff f ε y, ‖ξ‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_bound_goldsteinSubdiff_ball hf xStar R
  exact ⟨B, hB, fun y hy ε hε hεR ξ hξ ↦
    hbound y hy ε hε.le hεR ξ (goldsteinOpenSubdiff_subset_goldsteinSubdiff f ε y hξ)⟩

/-- Uniform local boundedness of `goldsteinOpenSubdiff f` on $y \in \mathcal{B}(x^*, 1)$ and
$\varepsilon \in (0, 1)$. -/
theorem exists_norm_bound_goldsteinOpenSubdiff_nhds {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ Metric.ball xStar 1, ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ ξ ∈ goldsteinOpenSubdiff f ε y, ‖ξ‖ ≤ B := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_bound_goldsteinOpenSubdiff_ball hf xStar 1
  exact ⟨B, hB, fun y hy ε hε ξ hξ ↦ hbound y hy ε hε.1 hε.2.le ξ hξ⟩

/-- For locally Lipschitz `f` on $\mathbb{R}^n$, `goldsteinOpenSubdiff f ε x` is compact. -/
theorem isCompact_goldsteinOpenSubdiff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (goldsteinOpenSubdiff f ε x) := by
  rcases le_or_gt ε 0 with hε | hε
  · have hemp : Metric.ball x ε = ∅ := Metric.ball_eq_empty.2 hε
    simp [goldsteinOpenSubdiff_def, hemp]
  · obtain ⟨B, _, hB⟩ := exists_norm_bound_goldsteinOpenSubdiff_ball hf x (ε + 1)
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).of_isClosed_subset
      (isClosed_goldsteinOpenSubdiff f ε x) fun ξ hξ ↦ ?_
    have hx_mem : x ∈ Metric.ball x (ε + 1) := Metric.mem_ball_self (by linarith)
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hB x hx_mem ε hε (by linarith) ξ hξ

private lemma exists_nhds_inner_clarkeGradSubdiff_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) (z v : EuclideanSpace ℝ (Fin n)) {b : ℝ}
    (hb : ∀ g ∈ clarkeGradSubdiff f z, ⟪g, v⟫_ℝ ≤ b) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ w ∈ Metric.ball z r, ∀ g ∈ clarkeGradSubdiff f w, ⟪g, v⟫_ℝ ≤ b + η := by
  obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf z
  obtain ⟨ξ₀, hξ₀, heq⟩ := hK.exists_mem_clarkeGradSubdiff_inner_eq v
  have hd_le : (clarkeDirDeriv f z v).toReal ≤ b := by
    have hcoe := hK.coe_toReal_clarkeDirDeriv v
    have hEq : ⟪ξ₀, v⟫_ℝ = (clarkeDirDeriv f z v).toReal :=
      EReal.coe_injective (heq.trans hcoe.symm)
    exact hEq ▸ hb ξ₀ hξ₀
  have hlt : Filter.limsup
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
      (𝓝 z ×ˢ 𝓝[>] (0 : ℝ)) < ((b + η : ℝ) : EReal) := by
    rw [← clarkeDirDeriv_def, ← hK.coe_toReal_clarkeDirDeriv v]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.1 (eventually_lt_of_limsup_lt hlt)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨r, hr, fun w hw g hg ↦ ?_⟩
  have hg_le := mem_clarkeGradSubdiff_iff_forall_inner_le.1 hg v
  have hlim_le : clarkeDirDeriv f w v ≤ ((b + η : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def, ← Filter.limsup_const (f := 𝓝 w ×ˢ 𝓝[>] (0 : ℝ))
      ((b + η : ℝ) : EReal), Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun c hc ↦ ?_
    have hev : ∀ᶠ p in 𝓝 w ×ˢ 𝓝[>] (0 : ℝ),
        (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) ≤ ((b + η : ℝ) : EReal) :=
      Filter.mem_of_superset (Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hw) hV)
        fun p hp ↦ show (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal) ≤ _ from
          le_of_lt (hUV ⟨hball hp.1, hp.2⟩)
    exact (hev.and hc).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  exact EReal.coe_le_coe_iff.1 (hg_le.trans hlim_le)

private lemma convex_inner_le_halfspace {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    Convex ℝ {g : EuclideanSpace ℝ (Fin n) | ⟪g, v⟫_ℝ ≤ c} := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hg₁ hg₂ ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
    RCLike.conj_to_real]
  have h1 := mul_le_mul_of_nonneg_left hg₁ ha
  have h2 := mul_le_mul_of_nonneg_left hg₂ hb
  calc a * ⟪g₁, v⟫_ℝ + b * ⟪g₂, v⟫_ℝ ≤ a * c + b * c := add_le_add h1 h2
    _ = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

/-- Joint upper semicontinuity (closed-graph limit) of the open-ball Goldstein
$\varepsilon$-subdifferential as $(y_k, \varepsilon_k) \to (x^*, 0^+)$: if
$\xi_k \in \partial_{\varepsilon_k} f(y_k)$ and $\xi_k \to \xi^*$, then
$\xi^* \in \partial f(x^*)$. -/
theorem mem_clarkeGradSubdiff_of_tendsto_goldsteinOpenSubdiff {n : ℕ}
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {ySeq ξSeq : ι → EuclideanSpace ℝ (Fin n)} {εSeq : ι → ℝ}
    {xStar ξStar : EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto ySeq l (𝓝 xStar)) (hε : Tendsto εSeq l (𝓝 0))
    (hε_pos : ∀ᶠ k in l, 0 < εSeq k)
    (hmem : ∀ᶠ k in l, ξSeq k ∈ goldsteinOpenSubdiff f (εSeq k) (ySeq k))
    (hξ : Tendsto ξSeq l (𝓝 ξStar)) :
    ξStar ∈ clarkeGradSubdiff f xStar := by
  rw [mem_clarkeGradSubdiff_iff_forall_inner_le]
  intro v
  obtain ⟨K, hK⟩ := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf xStar
  set d := (clarkeDirDeriv f xStar v).toReal
  have hd_coe : (d : EReal) = clarkeDirDeriv f xStar v := hK.coe_toReal_clarkeDirDeriv v
  rw [← hd_coe, EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hd_bound : ∀ g ∈ clarkeGradSubdiff f xStar, ⟪g, v⟫_ℝ ≤ d := fun g hg ↦
    EReal.coe_le_coe_iff.1 ((mem_clarkeGradSubdiff_iff_forall_inner_le.1 hg v).trans hd_coe.symm.le)
  obtain ⟨r, hr, hclarke_le⟩ :=
    exists_nhds_inner_clarkeGradSubdiff_le hf xStar v hd_bound (half_pos hη)
  have hhalf_closed : IsClosed {g : EuclideanSpace ℝ (Fin n) | ⟪g, v⟫_ℝ ≤ d + η / 2} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hhalf_conv := convex_inner_le_halfspace v (d + η / 2)
  have hev_le : ∀ᶠ k in l, ⟪ξSeq k, v⟫_ℝ ≤ d + η / 2 := by
    have hy_ev := hy.eventually (Metric.ball_mem_nhds xStar (half_pos hr))
    have hε_ev := hε.eventually (Metric.ball_mem_nhds 0 (half_pos hr))
    filter_upwards [hy_ev, hε_ev, hε_pos, hmem] with k hyk hεk hεpos hξk
    have hε_lt : εSeq k < r / 2 := by
      simpa [Real.dist_eq, abs_of_pos hεpos] using Metric.mem_ball.1 hεk
    have hball_sub : Metric.ball (ySeq k) (εSeq k) ⊆ Metric.ball xStar r := fun z hz ↦ by
      rw [Metric.mem_ball]
      have h1 := Metric.mem_ball.1 hz
      have h2 := Metric.mem_ball.1 hyk
      linarith [dist_triangle z (ySeq k) xStar]
    have hgold_sub : goldsteinOpenSubdiff f (εSeq k) (ySeq k) ⊆
        {g : EuclideanSpace ℝ (Fin n) | ⟪g, v⟫_ℝ ≤ d + η / 2} := by
      rw [goldsteinOpenSubdiff_def]
      refine IsClosed.closure_subset_iff hhalf_closed |>.2 (convexHull_min ?_ hhalf_conv)
      intro g hg
      obtain ⟨z, hzy, hgz⟩ := mem_iUnion₂.1 hg
      exact hclarke_le z (hball_sub hzy) g hgz
    exact hgold_sub hξk
  exact (le_of_tendsto (hξ.inner tendsto_const_nhds) hev_le).trans (by linarith)

/-- Closed-graph upper semicontinuity of the closed-ball Goldstein $\varepsilon$-subdifferential
`NonsmoothOptimization.goldsteinSubdiff` at any fixed radius $\varepsilon \ge 0$. -/
theorem mem_goldsteinSubdiff_of_tendsto {n : ℕ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε)
    {ySeq ξSeq : ι → EuclideanSpace ℝ (Fin n)} {x ξStar : EuclideanSpace ℝ (Fin n)}
    (hy : Tendsto ySeq l (𝓝 x))
    (hmem : ∀ᶠ k in l, ξSeq k ∈ NonsmoothOptimization.goldsteinSubdiff f ε (ySeq k))
    (hξ : Tendsto ξSeq l (𝓝 ξStar)) :
    ξStar ∈ NonsmoothOptimization.goldsteinSubdiff f ε x := by
  let G := NonsmoothOptimization.goldsteinSubdiff f ε x
  have hG_closed : IsClosed G := by
    rw [show G = _ from NonsmoothOptimization.goldsteinSubdiff_def f ε x]
    exact isClosed_closure
  have hG_conv : Convex ℝ G := by
    rw [show G = _ from NonsmoothOptimization.goldsteinSubdiff_def f ε x]
    exact (convex_convexHull ℝ _).closure
  have hG_ne : G.Nonempty := by
    have hx : IsLocallyLipschitzAt f x := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf x
    obtain ⟨g, hg⟩ := hx.nonempty_clarkeGradSubdiff
    refine ⟨g, ?_⟩
    rw [show G = _ from NonsmoothOptimization.goldsteinSubdiff_def f ε x,
      NonsmoothOptimization.clarkeGradBall_def]
    refine subset_closure (subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨x, ?_, ?_⟩))
    · simp [hε]
    · rwa [NonsmoothOptimization.mem_clarkeGradSet_iff]
  by_contra hnot
  let p := Optimization.metricProj G ξStar
  have hp_mem : p ∈ G := Optimization.metricProj_mem hG_ne hG_closed hG_conv ξStar
  let v := ξStar - p
  have hv_ne : v ≠ 0 := sub_ne_zero.2 fun hEq ↦ hnot (hEq ▸ hp_mem)
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv_ne)
  have hp_le : ∀ g ∈ G, ⟪g, v⟫_ℝ ≤ ⟪p, v⟫_ℝ := fun g hg ↦ by
    have h := Optimization.inner_sub_metricProj_le_zero hG_ne hG_closed hG_conv ξStar hg
    rw [inner_sub_right] at h
    have hcomm1 : ⟪v, g⟫_ℝ = ⟪g, v⟫_ℝ := real_inner_comm g v
    have hcomm2 : ⟪v, p⟫_ℝ = ⟪p, v⟫_ℝ := real_inner_comm p v
    linarith
  have hz_nhds : ∀ z ∈ Metric.closedBall x ε, ∃ r > 0, ∀ w ∈ Metric.ball z r,
      ∀ g ∈ clarkeGradSubdiff f w, ⟪g, v⟫_ℝ ≤ ⟪p, v⟫_ℝ + ‖v‖ ^ 2 / 2 := by
    intro z hz
    refine exists_nhds_inner_clarkeGradSubdiff_le hf z v (fun g hg ↦ hp_le g ?_) (by positivity)
    rw [show G = _ from NonsmoothOptimization.goldsteinSubdiff_def f ε x,
      NonsmoothOptimization.clarkeGradBall_def]
    refine subset_closure (subset_convexHull ℝ _ (mem_iUnion₂.2 ⟨z, hz, ?_⟩))
    rwa [NonsmoothOptimization.mem_clarkeGradSet_iff]
  choose rz hrz_pos hrz_le using fun z : Metric.closedBall x ε ↦ hz_nhds z.1 z.2
  let W : Set (EuclideanSpace ℝ (Fin n)) := ⋃ z : Metric.closedBall x ε, Metric.ball z.1 (rz z)
  have hW_open : IsOpen W := isOpen_iUnion fun z ↦ Metric.isOpen_ball
  have hcb_sub : Metric.closedBall x ε ⊆ W := fun z hz ↦
    mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hrz_pos ⟨z, hz⟩)⟩
  have hex_δ : ∃ δ > 0, Metric.closedBall x (ε + δ) ⊆ W := by
    by_contra hno
    push Not at hno
    have hex : ∀ m : ℕ, ∃ z ∈ Metric.closedBall x (ε + 1 / ((m : ℝ) + 1)), z ∉ W := fun m ↦ by
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) :=
        one_div_pos.2 (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m])
      exact not_subset.1 (hno (1 / ((m : ℝ) + 1)) hm_pos)
    choose zm hzm_cb hzm_not using hex
    have hzm_big : ∀ m, zm m ∈ Metric.closedBall x (ε + 1) := fun m ↦ by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      refine Metric.closedBall_subset_closedBall ?_ (hzm_cb m)
      have : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith
    obtain ⟨zStar, _, φ, hφ, hz_tend⟩ := (isCompact_closedBall x (ε + 1)).tendsto_subseq hzm_big
    have hzStar_cb : zStar ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall]
      have hdist_tend : Tendsto (fun k ↦ dist (zm (φ k)) x) atTop (𝓝 (dist zStar x)) :=
        hz_tend.dist tendsto_const_nhds
      have hbound_tend : Tendsto (fun k ↦ ε + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (ε + 0)) :=
        tendsto_const_nhds.add <| tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      have hle := le_of_tendsto_of_tendsto hdist_tend hbound_tend <|
        Eventually.of_forall fun k ↦ Metric.mem_closedBall.1 (hzm_cb (φ k))
      simpa using hle
    obtain ⟨k, hk⟩ := (hz_tend.eventually (hW_open.mem_nhds (hcb_sub hzStar_cb))).exists
    exact hzm_not (φ k) hk
  obtain ⟨δ, hδ_pos, hcb_δ⟩ := hex_δ
  have hhalf_closed : IsClosed {g : EuclideanSpace ℝ (Fin n) | ⟪g, v⟫_ℝ ≤ ⟪p, v⟫_ℝ + ‖v‖ ^ 2 / 2} :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hhalf_conv := convex_inner_le_halfspace v (⟪p, v⟫_ℝ + ‖v‖ ^ 2 / 2)
  have hev_le : ∀ᶠ k in l, ⟪ξSeq k, v⟫_ℝ ≤ ⟪p, v⟫_ℝ + ‖v‖ ^ 2 / 2 := by
    filter_upwards [hy.eventually (Metric.ball_mem_nhds x hδ_pos), hmem] with k hyk hξk
    have hgold_sub : NonsmoothOptimization.goldsteinSubdiff f ε (ySeq k) ⊆
        {g : EuclideanSpace ℝ (Fin n) | ⟪g, v⟫_ℝ ≤ ⟪p, v⟫_ℝ + ‖v‖ ^ 2 / 2} := by
      rw [NonsmoothOptimization.goldsteinSubdiff_def, NonsmoothOptimization.clarkeGradBall_def]
      refine IsClosed.closure_subset_iff hhalf_closed |>.2 (convexHull_min ?_ hhalf_conv)
      intro g hg
      obtain ⟨w, hwy, hgw⟩ := mem_iUnion₂.1 hg
      rw [NonsmoothOptimization.mem_clarkeGradSet_iff] at hgw
      have hw_cb : w ∈ Metric.closedBall x (ε + δ) := by
        rw [Metric.mem_closedBall]
        have h1 := Metric.mem_closedBall.1 hwy
        have h2 := Metric.mem_ball.1 hyk
        linarith [dist_triangle w (ySeq k) x]
      obtain ⟨z, hwz⟩ := mem_iUnion.1 (hcb_δ hw_cb)
      exact hrz_le z w hwz g hgw
    exact hgold_sub hξk
  have hlim_le : ⟪ξStar, v⟫_ℝ ≤ ⟪p, v⟫_ℝ + ‖v‖ ^ 2 / 2 :=
    le_of_tendsto (hξ.inner tendsto_const_nhds) hev_le
  have hdiff : ⟪ξStar, v⟫_ℝ - ⟪p, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Open-neighborhood upper semicontinuity of the closed-ball Goldstein
$\varepsilon$-subdifferential `NonsmoothOptimization.goldsteinSubdiff` at any fixed radius
$\varepsilon \ge 0$. -/
theorem eventually_goldsteinSubdiff_subset_of_isOpen {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LocallyLipschitz f) {ε : ℝ} (hε : 0 ≤ ε) {x : EuclideanSpace ℝ (Fin n)}
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : IsOpen W)
    (hsub : NonsmoothOptimization.goldsteinSubdiff f ε x ⊆ W) :
    ∀ᶠ y in 𝓝 x, NonsmoothOptimization.goldsteinSubdiff f ε y ⊆ W := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hex : ∀ k : ℕ, ∃ y ξ : EuclideanSpace ℝ (Fin n),
      dist y x < 1 / ((k : ℝ) + 1) ∧
      ξ ∈ NonsmoothOptimization.goldsteinSubdiff f ε y ∧ ξ ∉ W := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) :=
      one_div_pos.2 (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
    obtain ⟨y, hy_not, hy_ball⟩ := (hnot.and_eventually (Metric.ball_mem_nhds x hk_pos)).exists
    obtain ⟨ξ, hξ_mem, hξ_not⟩ := not_subset.1 hy_not
    exact ⟨y, ξ, Metric.mem_ball.1 hy_ball, hξ_mem, hξ_not⟩
  choose ySeq ξSeq hy_dist hξ_mem hξ_not using hex
  have hy_tend : Tendsto ySeq atTop (𝓝 x) :=
    Metric.tendsto_atTop.2 fun δ hδ ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun k hk ↦ (hy_dist k).trans ?_⟩
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [div_lt_iff₀ (by linarith)]
      have h1 : 1 < (N : ℝ) * δ := (div_lt_iff₀ hδ).1 hN
      have h2 : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      nlinarith
  obtain ⟨B, _, hB⟩ := exists_norm_bound_goldsteinSubdiff_ball hf x (ε + 1)
  have hξ_cb : ∀ k, ξSeq k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) B := fun k ↦ by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hy_ball : ySeq k ∈ Metric.ball x (ε + 1) := by
      rw [Metric.mem_ball]
      have hlt : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      linarith [hy_dist k]
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hB (ySeq k) hy_ball ε hε (by linarith) (ξSeq k) (hξ_mem k)
  obtain ⟨ξStar, _, φ, hφ, hξ_tend⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) B).tendsto_subseq hξ_cb
  have hξStar_mem : ξStar ∈ NonsmoothOptimization.goldsteinSubdiff f ε x :=
    mem_goldsteinSubdiff_of_tendsto hf hε (hy_tend.comp hφ.tendsto_atTop)
      (Eventually.of_forall fun k ↦ hξ_mem (φ k)) hξ_tend
  obtain ⟨k, hk⟩ := (hξ_tend.eventually (hW.mem_nhds (hsub hξStar_mem))).exists
  exact hξ_not (φ k) hk

end Papers.arxiv_2406_14905
