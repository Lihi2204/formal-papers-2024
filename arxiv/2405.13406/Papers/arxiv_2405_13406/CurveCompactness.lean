module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.DualAndCurveCharges
public import Mathlib.Topology.Compactification.OnePoint.Sphere

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Smirnov Decompositions of Vector Fields: Compactification of $K_\ell$

One-point compactification $\hat{K}_\ell$ of the $1$-Lipschitz curve space $K_\ell$ via
stereographic projection $i : \mathbb{R}^n \to S^n$, Arzelà–Ascoli compactness of $\hat{K}_\ell$
and of bounded closed balls $\{\gamma \in K_\ell : \lvert\gamma(0)\rvert \le R\}$, Borel
measurability of the embedding $I : K_\ell \to \hat{K}_\ell$, and continuity on $\hat{K}_\ell$ of
the test-field pairing $\gamma \mapsto [\gamma](\varphi)$ and initial-point norm
$\gamma \mapsto \lvert\varphi(\gamma(0))\rvert$.

## Main declarations

* `Papers.arxiv_2405_13406.onePointSphereEquiv`, `inftySpherePt`, `rnToSphere`:
  identification of the one-point compactification of $\mathbb{R}^n$ with $S^n \subseteq
  \mathbb{R}^{n+1}$.
* `Papers.arxiv_2405_13406.curveCompactEmbed`: continuous embedding $I : K_\ell \to
  C([0, \ell], S^n)$ given by $\gamma \mapsto i \circ \gamma$.
* `Papers.arxiv_2405_13406.CompactCurveSet`, `CompactCurveSpace`,
  `compactCurveEmbedToCompact`: compactified curve space $\hat{K}_\ell = \overline{I(K_\ell)}$,
  equipped with `CompactSpace`, `compactCurveSpace_eq_range_or_const`, and
  `measurableEmbedding_curveCompactEmbed`.
* `Papers.arxiv_2405_13406.compactCurvePair`, `continuous_compactCurvePair`: continuous
  extension of $\gamma \mapsto [\gamma](\varphi)$ to $\hat{K}_\ell$ vanishing at infinity.
* `Papers.arxiv_2405_13406.compactEval0Norm`, `continuous_compactEval0Norm`: continuous
  extension of $\gamma \mapsto \lvert\varphi(\gamma(0))\rvert$ to $\hat{K}_\ell$ vanishing at
  infinity.

## Source correspondence

* Section 2 (`SmirnovDecomposition-arxiv.tex`, lines 335–360, 514–535): one-point
  compactification $\hat{K}_\ell$, Arzelà–Ascoli compactness of $\{\gamma \in K_\ell :
  \lvert\gamma(0)\rvert \le m\}$ and $\hat{K}_\ell$, dichotomy $\hat{K}_\ell = I(K_\ell) \cup
  \{\infty\}$, and Borel measurability of the embedding and its inverse.
* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 929–952, 1107–1110): continuity on
  $\hat{K}_\ell$ of $\gamma \mapsto [\gamma](\varphi)$ (via $L^2$ weak compactness of
  derivatives) and $\gamma \mapsto \lvert\varphi(\gamma(0))\rvert$.

## Formalization Notes

None.
-/

public section

open scoped BoundedContinuousFunction Distributions InnerProductSpace MeasureTheory NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2405_13406

/-! ### One-Point Compactification of $\mathbb{R}^n$ as $S^n$ -/

section OnePointSphere

private lemma uniformContinuous_of_near_const_outside_ball {n : ℕ} {β : Type*}
    [MetricSpace β] {f : EuclideanSpace ℝ (Fin n) → β} (hf : Continuous f) (b : β)
    (hlim : ∀ ε > 0, ∃ R ≥ 0, ∀ x, R < ‖x‖ → dist (f x) b < ε / 2) :
    UniformContinuous f := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨R, _, hR⟩ := hlim ε hε
  have huc : UniformContinuousOn f (Metric.closedBall 0 (R + 1)) :=
    (isCompact_closedBall 0 (R + 1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun x y hxy ↦ ?_⟩
  have hxy1 : dist x y < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
  have hxyδ : dist x y < δ₁ := lt_of_lt_of_le hxy (min_le_left _ _)
  have mem_ball : ∀ u v : EuclideanSpace ℝ (Fin n), ‖u‖ ≤ R → dist u v < 1 →
      u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) ∧
        v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1) := by
    intro u v hu huv
    refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖v‖ = dist v 0 := (dist_zero_right v).symm
      _ ≤ dist v u + dist u 0 := dist_triangle v u 0
      _ ≤ 1 + R := by rw [dist_comm u v] at huv; rw [dist_zero_right]; linarith
      _ = R + 1 := add_comm _ _
  by_cases hx : ‖x‖ ≤ R
  · obtain ⟨hxm, hym⟩ := mem_ball x y hx hxy1; exact hδ₁_spec x hxm y hym hxyδ
  · by_cases hy : ‖y‖ ≤ R
    · obtain ⟨hym, hxm⟩ := mem_ball y x hy (dist_comm x y ▸ hxy1); exact hδ₁_spec x hxm y hym hxyδ
    · calc dist (f x) (f y) ≤ dist (f x) b + dist (f y) b := dist_triangle_right _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (hR x (not_le.mp hx)) (hR y (not_le.mp hy))
        _ = ε := add_halves ε

/-- Homeomorphism between the one-point compactification `OnePoint (EuclideanSpace ℝ (Fin n))`
and the unit sphere $S^n \subseteq \mathbb{R}^{n+1}$. -/
noncomputable def onePointSphereEquiv (n : ℕ) :
    OnePoint (EuclideanSpace ℝ (Fin n)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  onePointEquivSphereOfFinrankEq (by simp)

/-- The image of the point at infinity $\infty \in \widehat{\mathbb{R}^n}$ in the unit sphere
$S^n \subseteq \mathbb{R}^{n+1}$. -/
noncomputable def inftySpherePt (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  onePointSphereEquiv n OnePoint.infty

theorem inftySpherePt_def (n : ℕ) :
    inftySpherePt n = onePointSphereEquiv n OnePoint.infty := by
  unfold inftySpherePt; rfl

/-- Canonical topological embedding $i : \mathbb{R}^n \to S^n$ into the unit sphere in
$\mathbb{R}^{n+1}$. -/
noncomputable def rnToSphere (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  onePointSphereEquiv n (x : OnePoint (EuclideanSpace ℝ (Fin n)))

theorem rnToSphere_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    rnToSphere n x = onePointSphereEquiv n x := by
  unfold rnToSphere; rfl

theorem rnToSphere_continuous (n : ℕ) : Continuous (rnToSphere n) :=
  (onePointSphereEquiv n).continuous.comp OnePoint.continuous_coe

theorem rnToSphere_injective (n : ℕ) : Function.Injective (rnToSphere n) :=
  (onePointSphereEquiv n).injective.comp OnePoint.coe_injective

theorem rnToSphere_isOpenEmbedding (n : ℕ) : Topology.IsOpenEmbedding (rnToSphere n) :=
  (onePointSphereEquiv n).isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

theorem rnToSphere_isEmbedding (n : ℕ) : Topology.IsEmbedding (rnToSphere n) :=
  (rnToSphere_isOpenEmbedding n).isEmbedding

@[simp]
theorem rnToSphere_ne_inftySpherePt (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    rnToSphere n x ≠ inftySpherePt n := by
  intro h
  simp [rnToSphere_def, inftySpherePt_def] at h

theorem range_rnToSphere (n : ℕ) : Set.range (rnToSphere n) = {inftySpherePt n}ᶜ := by
  ext y
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ rnToSphere_ne_inftySpherePt n x, fun hy ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (onePointSphereEquiv n).surjective y
  induction z using OnePoint.rec with
  | infty => exact False.elim (hy (inftySpherePt_def n).symm)
  | coe x => exact ⟨x, rfl⟩

/-- The embedding $i : \mathbb{R}^n \to S^n$ is uniformly continuous because it extends
continuously to the one-point compactification. -/
theorem rnToSphere_uniformContinuous (n : ℕ) : UniformContinuous (rnToSphere n) := by
  refine uniformContinuous_of_near_const_outside_ball (rnToSphere_continuous n)
    (inftySpherePt n) fun ε hε ↦ ?_
  obtain ⟨K, _, hKcomp, hKmap⟩ :=
    OnePoint.continuousAt_infty.mp (onePointSphereEquiv n).continuous.continuousAt
      (Metric.ball (inftySpherePt n) (ε / 2)) (Metric.ball_mem_nhds _ (half_pos hε))
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKcomp.isBounded
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  exact Metric.mem_ball.mp (hKmap fun h ↦ not_le.mpr hx ((hR x h).trans (le_max_left R 0)))

end OnePointSphere

/-! ### Curve Embedding, Compactification $\hat{K}_\ell$, and Borel Measurability -/

section CompactCurveSpace

private noncomputable def rnToSphereCM (n : ℕ) :
    C(EuclideanSpace ℝ (Fin n), Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨rnToSphere n, rnToSphere_continuous n⟩

/-- Canonical continuous embedding $I : K_\ell \to C([0, \ell], S^n)$ sending $\gamma \mapsto
i \circ \gamma$. -/
noncomputable def curveCompactEmbed {n : ℕ} {ℓ : ℝ} (_hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    C(Set.Icc (0 : ℝ) ℓ, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (rnToSphereCM n).comp γ.1

@[simp]
theorem curveCompactEmbed_apply {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : Set.Icc (0 : ℝ) ℓ) :
    curveCompactEmbed hℓ γ t = rnToSphere n (γ.1 t) := by
  unfold curveCompactEmbed rnToSphereCM; rfl

theorem curveCompactEmbed_isEmbedding {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Topology.IsEmbedding (curveCompactEmbed (n := n) hℓ) := by
  change Topology.IsEmbedding ((ContinuousMap.comp (rnToSphereCM n)) ∘ Subtype.val)
  exact (ContinuousMap.isEmbedding_postcomp (rnToSphereCM n) (rnToSphere_isEmbedding n)).comp
    Topology.IsEmbedding.subtypeVal

theorem curveCompactEmbed_injective {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Function.Injective (curveCompactEmbed (n := n) hℓ) :=
  (curveCompactEmbed_isEmbedding hℓ).injective

theorem curveCompactEmbed_continuous {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (curveCompactEmbed (n := n) hℓ) :=
  (curveCompactEmbed_isEmbedding hℓ).continuous

/-- For each $R \in \mathbb{R}$, the bounded set $\{\gamma \in K_\ell : \lvert\gamma(0)\rvert
\le R\}$ is compact in $K_\ell$ by the Arzelà–Ascoli theorem. -/
theorem isCompact_curveSpace_ball {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (R : ℝ) :
    IsCompact { γ : CurveSpace n ℓ | ‖γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩‖ ≤ R } := by
  let t₀ : Set.Icc (0 : ℝ) ℓ := ⟨0, left_mem_Icc.mpr hℓ.le⟩
  let e := ContinuousMap.isometryEquivBoundedOfCompact
    (Set.Icc (0 : ℝ) ℓ) (EuclideanSpace ℝ (Fin n))
  let ι : CurveSpace n ℓ → (Set.Icc (0 : ℝ) ℓ →ᵇ EuclideanSpace ℝ (Fin n)) := e ∘ Subtype.val
  rw [(e.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal).isCompact_iff]
  let A : Set (Set.Icc (0 : ℝ) ℓ →ᵇ EuclideanSpace ℝ (Fin n)) := ι '' { γ | ‖γ.1 t₀‖ ≤ R }
  refine BoundedContinuousFunction.arzela_ascoli₂ (Metric.closedBall 0 (max R 0 + ℓ))
    (isCompact_closedBall 0 (max R 0 + ℓ)) A ?_ ?_ ?_
  · refine isSeqClosed_iff_isClosed.mp fun u f hu huf ↦ ?_
    choose γ hγ hγu using hu
    have hf_pt : ∀ t, Tendsto (fun k ↦ (γ k).1 t) atTop (𝓝 (f t)) := fun t ↦ by
      have ht := (BoundedContinuousFunction.continuous_coe.continuousAt.tendsto).comp huf
      simpa [← hγu, ι, e] using tendsto_pi_nhds.mp ht t
    have hflip : LipschitzWith 1 (f : Set.Icc (0 : ℝ) ℓ → EuclideanSpace ℝ (Fin n)) := by
      rw [lipschitzWith_iff_dist_le_mul]; intro s t; simp only [NNReal.coe_one, one_mul]
      exact le_of_tendsto ((hf_pt s).dist (hf_pt t))
        (Eventually.of_forall fun k ↦ by simpa using lipschitzWith_iff_dist_le_mul.mp (γ k).2 s t)
    exact ⟨⟨f.toContinuousMap, hflip⟩,
      le_of_tendsto (hf_pt t₀).norm (Eventually.of_forall hγ), by ext t; rfl⟩
  · rintro f t ⟨γ, hγ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlip : dist (γ.1 t) (γ.1 t₀) ≤ dist t t₀ := by
      simpa using lipschitzWith_iff_dist_le_mul.mp γ.2 t t₀
    have hdt : dist t t₀ ≤ ℓ := by
      rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
    calc ‖γ.1 t‖ ≤ dist (γ.1 t) (γ.1 t₀) + ‖γ.1 t₀‖ := by
          simpa [dist_zero_right] using dist_triangle (γ.1 t) (γ.1 t₀) 0
      _ ≤ ℓ + R := add_le_add (hlip.trans hdt) hγ
      _ ≤ max R 0 + ℓ := by linarith [le_max_left R 0]
  · refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun s t hst f ↦ ?_⟩)
    obtain ⟨γ, _, hγf⟩ := f.2
    have hlip : dist (γ.1 s) (γ.1 t) ≤ dist s t := by
      simpa using lipschitzWith_iff_dist_le_mul.mp γ.2 s t
    simpa [← hγf, ι, e] using hlip.trans_lt hst

/-- The compactified curve space $\hat{K}_\ell = \overline{I(K_\ell)}$ as a closed subset of
$C([0, \ell], S^n)$. -/
noncomputable def CompactCurveSet (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Set C(Set.Icc (0 : ℝ) ℓ, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  closure (Set.range (curveCompactEmbed hℓ))

/-- Type alias for $\hat{K}_\ell$ as a subtype of $C([0, \ell], S^n)$. -/
abbrev CompactCurveSpace (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) : Type :=
  CompactCurveSet n hℓ

theorem compactCurveSet_def (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    CompactCurveSet n hℓ = closure (Set.range (curveCompactEmbed hℓ)) := by
  unfold CompactCurveSet; rfl

theorem mem_compactCurveSet_iff {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {u : C(Set.Icc (0 : ℝ) ℓ, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} :
    u ∈ CompactCurveSet n hℓ ↔ u ∈ closure (Set.range (curveCompactEmbed hℓ)) := by
  rw [compactCurveSet_def]

/-- Compactness of $\hat{K}_\ell$ via the Arzelà–Ascoli theorem and uniform continuity of
$i : \mathbb{R}^n \to S^n$. -/
instance instCompactSpaceCompactCurveSpace (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    CompactSpace (CompactCurveSpace n hℓ) := by
  refine isCompact_iff_compactSpace.mp ?_
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Set.Icc (0 : ℝ) ℓ) S
  refine (e.toHomeomorph.isEmbedding.isCompact_iff).mpr ?_
  rw [compactCurveSet_def, e.toHomeomorph.image_closure]
  refine BoundedContinuousFunction.arzela_ascoli Set.univ isCompact_univ
    (e.toHomeomorph '' Set.range (curveCompactEmbed hℓ)) (fun _ _ _ ↦ Set.mem_univ _) ?_
  refine UniformEquicontinuous.equicontinuous (Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp (rnToSphere_uniformContinuous n) ε hε
  refine ⟨δ, hδ, fun s t hst f ↦ ?_⟩
  obtain ⟨_, ⟨γ, rfl⟩, hγf⟩ := f.2
  have hlip : dist (γ.1 s) (γ.1 t) ≤ dist s t := by
    simpa using lipschitzWith_iff_dist_le_mul.mp γ.2 s t
  have h1 := huc (lt_of_le_of_lt hlip hst)
  rw [← curveCompactEmbed_apply hℓ γ s, ← curveCompactEmbed_apply hℓ γ t] at h1
  simpa [← hγf, e, S] using h1

/-- Canonical embedding $K_\ell \to \hat{K}_\ell$ mapping $\gamma \mapsto i \circ \gamma$. -/
noncomputable def compactCurveEmbedToCompact {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    CompactCurveSpace n hℓ :=
  ⟨curveCompactEmbed hℓ γ, subset_closure (Set.mem_range_self γ)⟩

instance instNonemptyCompactCurveSpace (n : ℕ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Nonempty (CompactCurveSpace n hℓ) :=
  ⟨compactCurveEmbedToCompact hℓ
    ⟨ContinuousMap.const _ 0, LipschitzWith.mk_one fun _ _ ↦ by simp⟩⟩

@[simp]
theorem compactCurveEmbedToCompact_coe {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    (compactCurveEmbedToCompact hℓ γ).1 = curveCompactEmbed hℓ γ := by
  unfold compactCurveEmbedToCompact; rfl

theorem compactCurveEmbedToCompact_apply {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : Set.Icc (0 : ℝ) ℓ) :
    (compactCurveEmbedToCompact hℓ γ).1 t = rnToSphere n (γ.1 t) := by
  rw [compactCurveEmbedToCompact_coe, curveCompactEmbed_apply]

theorem compactCurveEmbedToCompact_isEmbedding {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Topology.IsEmbedding (compactCurveEmbedToCompact (n := n) hℓ) :=
  (curveCompactEmbed_isEmbedding hℓ).codRestrict _ _

theorem compactCurveEmbedToCompact_injective {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Function.Injective (compactCurveEmbedToCompact (n := n) hℓ) :=
  (compactCurveEmbedToCompact_isEmbedding hℓ).injective

theorem compactCurveEmbedToCompact_continuous {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (compactCurveEmbedToCompact (n := n) hℓ) :=
  (compactCurveEmbedToCompact_isEmbedding hℓ).continuous

/-- Dichotomy for $\hat{K}_\ell$: every element $u \in \hat{K}_\ell$ either lies in the image of
$K_\ell$ or is the constant curve with value $\infty$. (When $n = 0$, $\mathbb{R}^0$ is already
compact, so only the first alternative occurs.) -/
theorem compactCurveSpace_eq_range_or_const {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (u : CompactCurveSpace n hℓ) :
    (∃ γ : CurveSpace n ℓ, u = compactCurveEmbedToCompact hℓ γ) ∨
      (∀ t, u.1 t = inftySpherePt n) := by
  by_cases hconst : ∀ t, u.1 t = inftySpherePt n
  · exact Or.inr hconst
  · left
    push Not at hconst
    obtain ⟨t₁, ht₁⟩ := hconst
    have hmem : u.1 ∈ closure (Set.range (curveCompactEmbed hℓ)) := by
      simpa [compactCurveSet_def] using u.2
    obtain ⟨γ, hγ_mem, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
    choose seq hseq using hγ_mem
    have ht₁_lim : Tendsto (fun k ↦ rnToSphere n ((seq k).1 t₁)) atTop (𝓝 (u.1 t₁)) := by
      have hev := (continuous_eval_const t₁).continuousAt.tendsto.comp hlim
      exact hev.congr fun k ↦ by simp [← hseq]
    obtain ⟨y₁, hy₁⟩ : u.1 t₁ ∈ Set.range (rnToSphere n) := by
      rw [range_rnToSphere]; exact ht₁
    have hU_open : IsOpen (rnToSphere n '' Metric.ball y₁ 1) :=
      (rnToSphere_isOpenEmbedding n).isOpenMap _ Metric.isOpen_ball
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (ht₁_lim.eventually (hU_open.mem_nhds ⟨y₁, Metric.mem_ball_self zero_lt_one, hy₁⟩))
    let t₀ : Set.Icc (0 : ℝ) ℓ := ⟨0, left_mem_Icc.mpr hℓ.le⟩
    let R : ℝ := ‖y₁‖ + 1 + ℓ
    let Kball : Set (CurveSpace n ℓ) := { η | ‖η.1 t₀‖ ≤ R }
    have hseq_mem : ∀ k ≥ N, seq k ∈ Kball := fun k hk ↦ by
      obtain ⟨z, hz, hz_eq⟩ := hN k hk
      obtain rfl := (rnToSphere_injective n hz_eq).symm
      have hnorm_t₁ : ‖(seq k).1 t₁‖ ≤ ‖y₁‖ + 1 := by
        rw [Metric.mem_ball] at hz
        calc ‖(seq k).1 t₁‖ = dist ((seq k).1 t₁) 0 := (dist_zero_right _).symm
          _ ≤ dist ((seq k).1 t₁) y₁ + dist y₁ 0 := dist_triangle _ _ _
          _ ≤ 1 + ‖y₁‖ := by rw [dist_zero_right]; linarith
          _ = ‖y₁‖ + 1 := add_comm _ _
      have hlip : dist ((seq k).1 t₀) ((seq k).1 t₁) ≤ dist t₀ t₁ := by
        simpa using lipschitzWith_iff_dist_le_mul.mp (seq k).2 t₀ t₁
      have hdt : dist t₀ t₁ ≤ ℓ := by
        rw [Subtype.dist_eq, Real.dist_eq, show t₀.1 = 0 from rfl, zero_sub, abs_neg,
          abs_of_nonneg t₁.2.1]; exact t₁.2.2
      calc ‖(seq k).1 t₀‖ ≤ dist ((seq k).1 t₀) ((seq k).1 t₁) + ‖(seq k).1 t₁‖ := by
            simpa [dist_zero_right] using dist_triangle ((seq k).1 t₀) ((seq k).1 t₁) 0
        _ ≤ ℓ + (‖y₁‖ + 1) := add_le_add (hlip.trans hdt) hnorm_t₁
        _ = R := by ring
    have himg_closed : IsClosed (curveCompactEmbed hℓ '' Kball) :=
      ((isCompact_curveSpace_ball hℓ R).image (curveCompactEmbed_continuous hℓ)).isClosed
    have hu_in : u.1 ∈ curveCompactEmbed hℓ '' Kball :=
      himg_closed.mem_of_tendsto (by simpa [hseq] using hlim)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ ⟨seq k, hseq_mem k hk, rfl⟩⟩)
    obtain ⟨η, _, hη_eq⟩ := hu_in
    exact ⟨η, Subtype.ext hη_eq.symm⟩

theorem range_compactCurveEmbedToCompact {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Set.range (compactCurveEmbedToCompact (n := n) hℓ) =
      { u : CompactCurveSpace n hℓ | u.1 ≠ ContinuousMap.const _ (inftySpherePt n) } := by
  ext u
  constructor
  · rintro ⟨γ, rfl⟩ hconst
    have h0 := congrArg (fun f ↦ f ⟨0, left_mem_Icc.mpr hℓ.le⟩) hconst
    exact rnToSphere_ne_inftySpherePt n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) (by simp at h0)
  · intro hne
    rcases compactCurveSpace_eq_range_or_const hℓ u with ⟨γ, rfl⟩ | hconst
    · exact ⟨γ, rfl⟩
    · exact False.elim (hne (ContinuousMap.ext hconst))

theorem isOpen_range_compactCurveEmbedToCompact {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsOpen (Set.range (compactCurveEmbedToCompact (n := n) hℓ)) := by
  rw [range_compactCurveEmbedToCompact]
  have hclosed : IsClosed
      ({ContinuousMap.const (Set.Icc (0 : ℝ) ℓ) (inftySpherePt n)} :
        Set C(Set.Icc (0 : ℝ) ℓ, Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    isClosed_singleton
  exact (hclosed.preimage continuous_subtype_val).isOpen_compl

theorem compactCurveEmbedToCompact_isOpenEmbedding {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Topology.IsOpenEmbedding (compactCurveEmbedToCompact (n := n) hℓ) :=
  ⟨compactCurveEmbedToCompact_isEmbedding hℓ, isOpen_range_compactCurveEmbedToCompact hℓ⟩

/-- The compactification embedding $K_\ell \to \hat{K}_\ell$ is a Borel `MeasurableEmbedding`. -/
theorem measurableEmbedding_compactCurveEmbedToCompact {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    MeasurableEmbedding (compactCurveEmbedToCompact (n := n) hℓ) := by
  refine ⟨compactCurveEmbedToCompact_injective hℓ,
    (compactCurveEmbedToCompact_continuous hℓ).measurable, fun s hs ↦ ?_⟩
  have hcomap : MeasurableSpace.comap (compactCurveEmbedToCompact hℓ)
      (inferInstance : MeasurableSpace (CompactCurveSpace n hℓ)) =
      (inferInstance : MeasurableSpace (CurveSpace n ℓ)) := by
    rw [BorelSpace.measurable_eq (α := CompactCurveSpace n hℓ),
      BorelSpace.measurable_eq (α := CurveSpace n ℓ),
      ← borel_comap, ← (compactCurveEmbedToCompact_isEmbedding hℓ).isInducing.eq_induced]
  have hs' : @MeasurableSet _ (MeasurableSpace.comap (compactCurveEmbedToCompact hℓ)
      (inferInstance : MeasurableSpace (CompactCurveSpace n hℓ))) s := by
    rwa [hcomap]
  obtain ⟨t, ht, rfl⟩ := hs'
  rw [Set.image_preimage_eq_inter_range]
  exact ht.inter (isOpen_range_compactCurveEmbedToCompact hℓ).measurableSet

/-- The map $I : K_\ell \to C([0, \ell], S^n)$ is a Borel `MeasurableEmbedding`, sending Borel
subsets of $K_\ell$ to Borel subsets of $C([0, \ell], S^n)$. -/
theorem measurableEmbedding_curveCompactEmbed {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    MeasurableEmbedding (curveCompactEmbed (n := n) hℓ) := by
  have hcomp : curveCompactEmbed (n := n) hℓ = Subtype.val ∘ compactCurveEmbedToCompact hℓ := by
    ext γ t; simp
  rw [hcomp]
  exact (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).comp
    (measurableEmbedding_compactCurveEmbedToCompact hℓ)

/-- When $n \ge 1$, the constant curve with value $\infty$ lies in $\hat{K}_\ell$. -/
theorem const_inftySpherePt_mem_compactCurveSet {n : ℕ} (hn : 0 < n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ContinuousMap.const (Set.Icc (0 : ℝ) ℓ) (inftySpherePt n) ∈ CompactCurveSet n hℓ := by
  rw [compactCurveSet_def, mem_closure_iff_seq_limit]
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let γ : ℕ → CurveSpace n ℓ := fun k ↦
    ⟨ContinuousMap.const _ ((k : ℝ) • e₀), LipschitzWith.mk_one fun _ _ ↦ by simp⟩
  refine ⟨fun k ↦ curveCompactEmbed hℓ (γ k), fun k ↦ Set.mem_range_self _, ?_⟩
  have hpt : Tendsto (fun k : ℕ ↦ rnToSphere n ((k : ℝ) • e₀)) atTop
      (𝓝 (inftySpherePt n)) := by
    have hcc : Tendsto (fun k : ℕ ↦ (k : ℝ) • e₀) atTop (coclosedCompact _) := by
      rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
      intro K hK
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
      obtain ⟨N, hN⟩ := exists_nat_gt R
      filter_upwards [eventually_ge_atTop N] with k hk hkK
      have hnorm : ‖(k : ℝ) • e₀‖ = (k : ℝ) := by
        rw [norm_smul, Real.norm_natCast, PiLp.norm_single, norm_one, mul_one]
      linarith [show (k : ℝ) ≤ R from hnorm ▸ hR _ hkK, show (N : ℝ) ≤ k from Nat.cast_le.mpr hk]
    exact ((onePointSphereEquiv n).continuous.continuousAt.tendsto).comp
      (OnePoint.tendsto_coe_infty.comp hcc)
  have hcomp : (fun k : ℕ ↦ curveCompactEmbed hℓ (γ k)) =
      fun k : ℕ ↦ ContinuousMap.const (Set.Icc (0 : ℝ) ℓ) (rnToSphere n ((k : ℝ) • e₀)) :=
    funext fun k ↦ by ext t; simp [γ]
  rw [hcomp]
  exact (ContinuousMap.continuous_const'.tendsto (inftySpherePt n)).comp hpt

end CompactCurveSpace

/-! ### Continuity of Pairing and Initial-Point Norm on $\hat{K}_\ell$ -/

section ContinuousFunctionals

private lemma testFunction_uniformContinuous {n : ℕ}
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    UniformContinuous (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) := by
  refine uniformContinuous_of_near_const_outside_ball φ.continuous 0 fun ε hε ↦ ?_
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp φ.hasCompactSupport.isBounded
  refine ⟨max R 0, le_max_right R 0, fun x hx ↦ ?_⟩
  have hxK : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
    fun h ↦ not_le.mpr hx ((hR x h).trans (le_max_left R 0))
  simpa [image_eq_zero_of_notMem_tsupport hxK] using half_pos hε

private lemma isBounded_testFunction {n : ℕ} (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    Bornology.IsBounded (Set.range (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact isBounded_iff_forall_norm_le.mpr ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩

private lemma norm_deriv_curveExt_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : ℝ) : ‖deriv (curveExt hℓ γ) t‖ ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ)

private lemma memLp_deriv_curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ) :
    MemLp (deriv (curveExt hℓ γ)) 2 (volume.restrict (Set.Icc (0 : ℝ) ℓ)) :=
  MemLp.of_bound ((aestronglyMeasurable_deriv _ _).restrict) 1
    (Eventually.of_forall (norm_deriv_curveExt_le hℓ γ))

private lemma memLp_testFunction_curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (γ : CurveSpace n ℓ) :
    MemLp (fun t ↦ φ (curveExt hℓ γ t)) 2 (volume.restrict (Set.Icc (0 : ℝ) ℓ)) := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  exact MemLp.of_bound
    (φ.continuous.comp (curveExt_lipschitzWith hℓ γ).continuous).aestronglyMeasurable C
    (Eventually.of_forall fun t ↦ hC _)

private lemma intervalIntegral_deriv_curveExt {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace n ℓ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in Set.Ioc a b, deriv (curveExt hℓ γ) t = curveExt hℓ γ b - curveExt hℓ γ a := by
  ext j
  have hint : IntegrableOn (deriv (curveExt hℓ γ)) (Set.Ioc a b) volume :=
    Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
      (aestronglyMeasurable_deriv _ _).restrict (Eventually.of_forall (norm_deriv_curveExt_le hℓ γ))
  rw [← coordCLM_apply n j, ← coordCLM_apply n j,
    ← ContinuousLinearMap.integral_comp_comm (coordCLM n j) hint,
    ← intervalIntegral.integral_of_le hab]
  have hj_lip : LipschitzWith 1 ((coordCLM n j) ∘ curveExt hℓ γ) := by
    have hc : LipschitzWith 1 (coordCLM n j) := LipschitzWith.mk_one fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, coordCLM_apply]
      exact PiLp.norm_apply_le (x - y) j
    simpa using hc.comp (curveExt_lipschitzWith hℓ γ)
  have hae : ∀ᵐ t, coordCLM n j (deriv (curveExt hℓ γ) t) =
      deriv ((coordCLM n j) ∘ curveExt hℓ γ) t := by
    filter_upwards [(curveExt_lipschitzWith hℓ γ).ae_differentiableAt] with t ht
    exact ((coordCLM n j).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv.symm
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ ht _ ↦ ht),
    hj_lip.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub]
  simp

private lemma inner_eq_of_forall_setIntegral_Ioc_eq {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {F : ℝ → EuclideanSpace ℝ (Fin n)} (hF_cont : Continuous F)
    (hF_mem : MemLp F 2 (volume.restrict (Set.Icc (0 : ℝ) ℓ)))
    {g h : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict (Set.Icc (0 : ℝ) ℓ))}
    (heq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ℓ →
      ∫ t in Set.Ioc a b, g t ∂(volume.restrict (Set.Icc (0 : ℝ) ℓ)) =
        ∫ t in Set.Ioc a b, h t ∂(volume.restrict (Set.Icc (0 : ℝ) ℓ))) :
    ⟪hF_mem.toLp F, g⟫_ℝ = ⟪hF_mem.toLp F, h⟫_ℝ := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) ℓ)
  let FLp : Lp (EuclideanSpace ℝ (Fin n)) 2 μ₀ := hF_mem.toLp F
  suffices hsub : |⟪FLp, g - h⟫_ℝ| ≤ 0 by
    have hzero : ⟪FLp, g - h⟫_ℝ = 0 := abs_nonpos_iff.mp hsub
    rwa [inner_sub_right, sub_eq_zero] at hzero
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let M₀ : ℝ := (measureUnivNNReal μ₀ : ℝ) ^ ((2 : ENNReal).toReal)⁻¹
  let C : ℝ := M₀ * ‖g - h‖ + 1
  have hC : 0 < C := by positivity
  let δ₀ : ℝ := ε / C
  have hδ₀ : 0 < δ₀ := div_pos hε hC
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF_cont.continuousOn) δ₀ hδ₀
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hℓ)
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * (ℓ / ((N : ℝ) + 1))
  have ha_step : ℓ / ((N : ℝ) + 1) < δ := by
    have : ℓ * (1 / ((N : ℝ) + 1)) < ℓ * (δ / ℓ) := mul_lt_mul_of_pos_left hN hℓ
    rwa [mul_one_div, mul_div_cancel₀ _ hℓ.ne'] at this
  let P : Fin (N + 1) → Set ℝ := fun k ↦ Set.Ioc (a k) (a (k + 1))
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by simp only [a]; gcongr; linarith
  have ha_le : ∀ k : Fin (N + 1), a (k + 1) ≤ ℓ := fun k ↦ by
    have hk : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast k.isLt
    calc a (k + 1) = ((k : ℕ) + 1 : ℝ) * (ℓ / ((N : ℝ) + 1)) := by simp [a]
      _ ≤ ((N : ℝ) + 1) * (ℓ / ((N : ℝ) + 1)) := by gcongr
      _ = ℓ := by field_simp
  let SLp : Lp (EuclideanSpace ℝ (Fin n)) 2 μ₀ :=
    ∑ k : Fin (N + 1), indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ₀ (P k)) (F (a k))
  have hS_orth : ⟪SLp, g - h⟫_ℝ = 0 := by
    have hsum : ⟪SLp, g - h⟫_ℝ = ∑ k : Fin (N + 1),
        ⟪indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ₀ (P k)) (F (a k)), g - h⟫_ℝ :=
      map_sum ((innerSL ℝ).flip (g - h)) _ _
    rw [hsum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [inner_sub_right, L2.inner_indicatorConstLp_eq_inner_setIntegral,
      L2.inner_indicatorConstLp_eq_inner_setIntegral,
      heq (a k) (a (k + 1)) (by simp only [a]; positivity) (ha_mono k) (ha_le k), sub_self]
  have hP_cov : ∀ t ∈ Set.Ioc 0 ℓ, ∃ k : Fin (N + 1), t ∈ P k := fun t ht ↦ by
    have ha_top : a (N + 1) = ℓ := by simp [a]; field_simp
    have hex : ∃ m : ℕ, m < N + 1 ∧ t ≤ a (m + 1) :=
      ⟨N, Nat.lt_succ_self N, ha_top ▸ ht.2⟩
    let m₀ := Nat.find hex
    have hm₀ := Nat.find_spec hex
    have hlo : a m₀ < t := by
      rcases Nat.eq_zero_or_pos m₀ with hm₀_zero | hmpos
      · rw [hm₀_zero]; simpa [a] using ht.1
      · have hprev := Nat.find_min hex (Nat.sub_lt hmpos Nat.one_pos)
        rw [Nat.sub_add_cancel hmpos] at hprev; push Not at hprev
        exact hprev (lt_trans (Nat.sub_lt hmpos Nat.one_pos) hm₀.1)
    exact ⟨⟨m₀, hm₀.1⟩, hlo, hm₀.2⟩
  have hP_disj : ∀ {i j : Fin (N + 1)}, i ≠ j → Disjoint (P i) (P j) := by
    have hlt_disj : ∀ {i j : Fin (N + 1)}, i < j → Disjoint (P i) (P j) := fun {i j} hlt ↦ by
      rw [Set.disjoint_left]; intro t hti htj
      have hale : a ((i : ℕ) + 1) ≤ a (j : ℕ) := by
        simp only [a]; gcongr; exact_mod_cast (hlt : (i : ℕ) + 1 ≤ j)
      exact absurd htj.1 (not_lt.mpr (hti.2.trans hale))
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlt_disj hlt
    · exact (hlt_disj hgt).symm
  have hae_SLp : (SLp : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[μ₀]
      fun t ↦ ∑ k : Fin (N + 1), (P k).indicator (fun _ ↦ F (a k)) t := by
    refine (Lp.coeFn_finsetSum (Finset.univ : Finset (Fin (N + 1))) _).trans ?_
    filter_upwards [ae_all_iff.mpr fun k : Fin (N + 1) ↦ (indicatorConstLp_coeFn :
      (indicatorConstLp 2 (measurableSet_Ioc (a := a k) (b := a (k + 1)))
        (measure_ne_top μ₀ (P k)) (F (a k)) : ℝ → EuclideanSpace ℝ (Fin n)) =ᵐ[μ₀]
        (P k).indicator (fun _ ↦ F (a k)))] with t ht
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ ht k
  have hae_Ioc : ∀ᵐ t ∂μ₀, t ∈ Set.Ioc (0 : ℝ) ℓ := by
    have hne0 : ∀ᵐ t ∂μ₀, t ≠ (0 : ℝ) := by
      rw [ae_iff]; simp only [ne_eq, Decidable.not_not]
      exact measure_mono_null (fun _ hx ↦ hx)
        (le_antisymm (Measure.restrict_apply_le _ _ |>.trans_eq Real.volume_singleton) bot_le)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne0] with t ht ht0
    exact ⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩
  have hnorm_diff : ‖FLp - SLp‖ ≤ M₀ * δ₀ := by
    have hle := Lp.norm_le_of_ae_bound hδ₀.le (f := FLp - SLp) ?_
    · simpa only [M₀, ← NNReal.coe_rpow] using hle
    filter_upwards [Lp.coeFn_sub FLp SLp, hF_mem.coeFn_toLp, hae_SLp, hae_Ioc]
      with t hsub hF_eq hS_eq ht_Ioc
    obtain ⟨k₀, hk₀⟩ := hP_cov t ht_Ioc
    have hsum_eq : (∑ k : Fin (N + 1), (P k).indicator (fun _ ↦ F (a k)) t) = F (a k₀) := by
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀]
      · intro k _ hne; simp [Set.disjoint_left.mp (hP_disj hne.symm) hk₀]
      · intro hnot; exact absurd (Finset.mem_univ k₀) hnot
    rw [hsub, Pi.sub_apply, hF_eq, hS_eq, hsum_eq]
    have hdist : dist t (a (k₀ : ℕ)) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk₀.1)]
      have h1 : a ((k₀ : ℕ) + 1) - a (k₀ : ℕ) = ℓ / ((N : ℝ) + 1) := by
        simp only [a]; push_cast; ring
      linarith [hk₀.2]
    exact (hδ_spec t ⟨ht_Ioc.1.le, ht_Ioc.2⟩ (a k₀)
      ⟨by simp only [a]; positivity, (ha_mono k₀).trans (ha_le k₀)⟩ hdist).le
  calc |⟪FLp, g - h⟫_ℝ|
    _ = |⟪FLp - SLp, g - h⟫_ℝ| := by rw [inner_sub_left, hS_orth, sub_zero]
    _ ≤ ‖FLp - SLp‖ * ‖g - h‖ := abs_real_inner_le_norm _ _
    _ ≤ (M₀ * δ₀) * ‖g - h‖ := mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg _)
    _ = (M₀ * ‖g - h‖) * δ₀ := by ring
    _ ≤ C * δ₀ := mul_le_mul_of_nonneg_right (by linarith) hδ₀.le
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- Continuous extension of $\gamma \mapsto [\gamma](\varphi)$ to the compactified curve space
$\hat{K}_\ell$, taking the value $0$ on the constant infinity curve. -/
noncomputable def compactCurvePair {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (u : CompactCurveSpace n hℓ) : ℝ := by
  classical
  exact if h : ∃ γ : CurveSpace n ℓ, u = compactCurveEmbedToCompact hℓ γ then
    chargeTestPair (curveCharge hℓ h.choose) φ
  else 0

theorem compactCurvePair_def {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (u : CompactCurveSpace n hℓ) :
    compactCurvePair hℓ φ u =
      @dite ℝ (∃ γ : CurveSpace n ℓ, u = compactCurveEmbedToCompact hℓ γ)
        (Classical.propDecidable _)
        (fun h ↦ chargeTestPair (curveCharge hℓ h.choose) φ) (fun _ ↦ 0) := by
  unfold compactCurvePair; rfl

@[simp]
theorem compactCurvePair_embed {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (γ : CurveSpace n ℓ) :
    compactCurvePair hℓ φ (compactCurveEmbedToCompact hℓ γ) =
      chargeTestPair (curveCharge hℓ γ) φ := by
  classical
  rw [compactCurvePair_def]; split_ifs with hex
  · rw [(compactCurveEmbedToCompact_injective hℓ hex.choose_spec).symm]
  · exact absurd ⟨γ, rfl⟩ hex

theorem compactCurvePair_of_forall_eq_infty {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) {u : CompactCurveSpace n hℓ}
    (hu : ∀ t, u.1 t = inftySpherePt n) :
    compactCurvePair hℓ φ u = 0 := by
  classical
  rw [compactCurvePair_def]; split_ifs with hex
  · obtain ⟨γ, rfl⟩ := hex
    exact absurd (hu ⟨0, left_mem_Icc.mpr hℓ.le⟩) (rnToSphere_ne_inftySpherePt n _)
  · rfl

private lemma chargeTestPair_curveCharge_eq_inner_toLp {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (γ : CurveSpace n ℓ)
    {F : ℝ → EuclideanSpace ℝ (Fin n)} (hF_mem : MemLp F 2 (volume.restrict (Set.Icc (0 : ℝ) ℓ)))
    (hF_eq : F = fun t ↦ φ (curveExt hℓ γ t)) :
    ⟪hF_mem.toLp F, (memLp_deriv_curveExt hℓ γ).toLp (deriv (curveExt hℓ γ))⟫_ℝ =
      chargeTestPair (curveCharge hℓ γ) φ := by
  rw [L2.inner_def, integral_congr_ae (by
      filter_upwards [hF_mem.coeFn_toLp, (memLp_deriv_curveExt hℓ γ).coeFn_toLp]
        with t ht1 ht2
      rw [ht1, ht2, hF_eq]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓ.le, chargeTestPair_def,
    chargePair_curveCharge hℓ γ φ.continuous.measurable (isBounded_testFunction φ)]

private lemma tendsto_compactCurvePair_of_embed {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) {u : ℕ → CompactCurveSpace n hℓ}
    {γ : CurveSpace n ℓ} (hu : Tendsto u atTop (𝓝 (compactCurveEmbedToCompact hℓ γ))) :
    Tendsto (fun j ↦ compactCurvePair hℓ φ (u j)) atTop
      (𝓝 (chargeTestPair (curveCharge hℓ γ) φ)) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hu_sub : Tendsto (u ∘ ns) atTop (𝓝 (compactCurveEmbedToCompact hℓ γ)) := hu.comp hns
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hu_sub.eventually ((isOpen_range_compactCurveEmbedToCompact (n := n) hℓ).mem_nhds ⟨γ, rfl⟩))
  let γ_seq : ℕ → CurveSpace n ℓ := fun k ↦ if hk : N ≤ k then (hN k hk).choose else γ
  have hγ_emb : ∀ k ≥ N, u (ns k) = compactCurveEmbedToCompact hℓ (γ_seq k) := fun k hk ↦ by
    simp [γ_seq, hk, (hN k hk).choose_spec]
  have hγ_tendsto : Tendsto γ_seq atTop (𝓝 γ) := by
    rw [(compactCurveEmbedToCompact_isEmbedding hℓ).tendsto_nhds_iff]
    exact hu_sub.congr' (eventually_atTop.mpr ⟨N, fun k hk ↦ hγ_emb k hk⟩)
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) ℓ)
  let E := Lp (EuclideanSpace ℝ (Fin n)) 2 μ₀
  let D : ℕ → E := fun k ↦ (memLp_deriv_curveExt hℓ (γ_seq k)).toLp (deriv (curveExt hℓ (γ_seq k)))
  have hD_bdd : Bornology.IsBounded (Set.range D) := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨(measureUnivNNReal μ₀ : ℝ) ^ ((2 : ENNReal).toReal)⁻¹, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hle := Lp.norm_le_of_ae_bound (f := D k) zero_le_one
      ((memLp_deriv_curveExt hℓ (γ_seq k)).coeFn_toLp.mono fun t ht ↦ by
        rw [ht]; exact norm_deriv_curveExt_le hℓ (γ_seq k) t)
    simpa [NNReal.coe_rpow] using hle
  have hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp_weak : IsCompact (closure (toWeakSpace ℝ E '' Set.range D)) := by
    refine NormedSpace.isCompact_closure_of_isBounded ℝ E (toWeakSpace ℝ E '' Set.range D) ?_ ?_
    · rwa [Set.preimage_image_eq _ (toWeakSpace ℝ E).injective]
    · intro ψ _; obtain ⟨x, hx⟩ := hsurj (WeakDual.toStrongDual ψ)
      refine ⟨toWeakSpace ℝ E x, WeakDual.toStrongDual.injective ?_⟩
      ext f
      simpa only [WeakDual.toStrongDual_apply, NormedSpace.inclusionInDoubleDualWeak_apply,
        StrongDual.toWeakDual_apply, LinearEquiv.symm_apply_apply] using DFunLike.congr_fun hx f
  obtain ⟨g, τ, hτ_mono, hτ_weak⟩ :=
    TauCeti.isCompact_closure_toWeakSpace_iff.mp hcomp_weak D (fun k ↦ Set.mem_range_self k)
  let Dγ : E := (memLp_deriv_curveExt hℓ γ).toLp (deriv (curveExt hℓ γ))
  have hset_eq : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ℓ →
      ∫ t in Set.Ioc a b, g t ∂μ₀ = ∫ t in Set.Ioc a b, Dγ t ∂μ₀ := fun a b ha hab hb ↦ by
    have hsub : Set.Ioc a b ⊆ Set.Icc 0 ℓ := fun t ht ↦ ⟨ha.trans ht.1.le, ht.2.trans hb⟩
    have hμ_res : μ₀.restrict (Set.Ioc a b) = volume.restrict (Set.Ioc a b) := by
      simp only [μ₀, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    have hlim_rhs : Tendsto (fun m ↦ ∫ t in Set.Ioc a b, D (τ m) t ∂μ₀) atTop
        (𝓝 (∫ t in Set.Ioc a b, Dγ t ∂μ₀)) := by
      have heq_m : ∀ m, ∫ t in Set.Ioc a b, D (τ m) t ∂μ₀ =
          curveExt hℓ (γ_seq (τ m)) b - curveExt hℓ (γ_seq (τ m)) a := fun m ↦ by
        rw [setIntegral_congr_ae measurableSet_Ioc
            ((memLp_deriv_curveExt hℓ (γ_seq (τ m))).coeFn_toLp.mono fun _ ht _ ↦ ht)]
        change ∫ t, deriv (curveExt hℓ (γ_seq (τ m))) t ∂(μ₀.restrict (Set.Ioc a b)) = _
        rw [hμ_res]
        exact intervalIntegral_deriv_curveExt hℓ (γ_seq (τ m)) hab
      have heq_γ : ∫ t in Set.Ioc a b, Dγ t ∂μ₀ = curveExt hℓ γ b - curveExt hℓ γ a := by
        rw [setIntegral_congr_ae measurableSet_Ioc
            ((memLp_deriv_curveExt hℓ γ).coeFn_toLp.mono fun _ ht _ ↦ ht)]
        change ∫ t, deriv (curveExt hℓ γ) t ∂(μ₀.restrict (Set.Ioc a b)) = _
        rw [hμ_res]
        exact intervalIntegral_deriv_curveExt hℓ γ hab
      simp_rw [heq_m, heq_γ]
      have heval : ∀ r : ℝ, Tendsto (fun m ↦ curveExt hℓ (γ_seq (τ m)) r) atTop
          (𝓝 (curveExt hℓ γ r)) := fun r ↦ by
        simp only [curveExt_def]
        exact (continuous_eval_const _).continuousAt.tendsto.comp
          (continuous_subtype_val.continuousAt.tendsto.comp
            (hγ_tendsto.comp hτ_mono.tendsto_atTop))
      exact (heval b).sub (heval a)
    have hint_g₀ : Integrable (fun t ↦ g t) (μ₀.restrict (Set.Ioc a b)) :=
      ((Lp.memLp g).integrable one_le_two).integrableOn
    have hint_D₀ : Integrable (fun t ↦ Dγ t) (μ₀.restrict (Set.Ioc a b)) :=
      ((Lp.memLp Dγ).integrable one_le_two).integrableOn
    rw [← sub_eq_zero, ← integral_sub hint_g₀ hint_D₀]
    refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ (hint_g₀.sub hint_D₀) fun c ↦ ?_
    have hint_g : Integrable (fun t ↦ ⟪c, g t⟫_ℝ) (μ₀.restrict (Set.Ioc a b)) :=
      hint_g₀.const_inner c
    have hint_D : Integrable (fun t ↦ ⟪c, Dγ t⟫_ℝ) (μ₀.restrict (Set.Ioc a b)) :=
      hint_D₀.const_inner c
    simp_rw [inner_sub_right]
    rw [integral_sub hint_g hint_D, integral_inner hint_g₀, integral_inner hint_D₀]
    let ind : E := indicatorConstLp 2 measurableSet_Ioc (measure_ne_top μ₀ (Set.Ioc a b)) c
    have hweak_c : Tendsto (fun m ↦ ⟪ind, D (τ m)⟫_ℝ) atTop (𝓝 ⟪ind, g⟫_ℝ) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip (innerSL ℝ ind)).tendsto
        (toWeakSpace ℝ E g)).comp hτ_weak
    have hind_eq : ∀ f : E, ⟪ind, f⟫_ℝ = ⟪c, ∫ x in Set.Ioc a b, f x ∂μ₀⟫_ℝ := fun f ↦
      L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ measurableSet_Ioc
        (measure_ne_top μ₀ (Set.Ioc a b)) c f
    simp_rw [hind_eq] at hweak_c
    have hlim_inner :
        Tendsto (fun m ↦ ⟪c, ∫ x in Set.Ioc a b, D (τ m) x ∂μ₀⟫_ℝ) atTop
          (𝓝 ⟪c, ∫ x in Set.Ioc a b, Dγ x ∂μ₀⟫_ℝ) :=
      tendsto_const_nhds.inner hlim_rhs
    rw [tendsto_nhds_unique hweak_c hlim_inner, sub_self]
  let F : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φ (curveExt hℓ γ t)
  have hF_cont : Continuous F := φ.continuous.comp (curveExt_lipschitzWith hℓ γ).continuous
  let F_mem := memLp_testFunction_curveExt hℓ φ γ
  let FLp : E := F_mem.toLp F
  have hweak_F : Tendsto (fun m ↦ ⟪FLp, D (τ m)⟫_ℝ) atTop
      (𝓝 (chargeTestPair (curveCharge hℓ γ) φ)) := by
    rw [← chargeTestPair_curveCharge_eq_inner_toLp hℓ φ γ F_mem rfl,
      ← inner_eq_of_forall_setIntegral_Ioc_eq hℓ hF_cont F_mem hset_eq]
    exact ((WeakBilin.eval_continuous (topDualPairing ℝ E).flip (innerSL ℝ FLp)).tendsto
      (toWeakSpace ℝ E g)).comp hτ_weak
  have hdiff_zero : Tendsto (fun m ↦
      chargeTestPair (curveCharge hℓ (γ_seq (τ m))) φ - ⟪FLp, D (τ m)⟫_ℝ) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let C₁ : ℝ := μ₀.real Set.univ + 1
    have hC₁ : 0 < C₁ := by positivity
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuous_iff.mp
      (testFunction_uniformContinuous φ) (ε / C₁) (div_pos hε hC₁)
    have hdist_tendsto : Tendsto (fun m ↦ dist (γ_seq (τ m)).1 γ.1) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (continuous_subtype_val.continuousAt.tendsto.comp
        (hγ_tendsto.comp hτ_mono.tendsto_atTop))
    filter_upwards [hdist_tendsto.eventually (Metric.ball_mem_nhds 0 hδ)] with m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
    have hpair_m : chargeTestPair (curveCharge hℓ (γ_seq (τ m))) φ =
        ∫ t, ⟪φ (curveExt hℓ (γ_seq (τ m)) t), deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ ∂μ₀ := by
      rw [chargeTestPair_def,
        chargePair_curveCharge hℓ (γ_seq (τ m)) φ.continuous.measurable (isBounded_testFunction φ),
        intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc]
    have hinner_m : ⟪FLp, D (τ m)⟫_ℝ =
        ∫ t, ⟪F t, deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ ∂μ₀ := by
      rw [L2.inner_def]
      exact integral_congr_ae (by
        filter_upwards [F_mem.coeFn_toLp, (memLp_deriv_curveExt hℓ (γ_seq (τ m))).coeFn_toLp]
          with t ht1 ht2; rw [ht1, ht2])
    let F_m := memLp_testFunction_curveExt hℓ φ (γ_seq (τ m))
    have hint₁ : Integrable (fun t ↦
        ⟪φ (curveExt hℓ (γ_seq (τ m)) t), deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ) μ₀ :=
      (L2.integrable_inner (F_m.toLp _) (D (τ m))).congr (by
        filter_upwards [F_m.coeFn_toLp, (memLp_deriv_curveExt hℓ (γ_seq (τ m))).coeFn_toLp]
          with t ht1 ht2; rw [ht1, ht2])
    have hint₂ : Integrable (fun t ↦ ⟪F t, deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ) μ₀ :=
      (L2.integrable_inner FLp (D (τ m))).congr (by
        filter_upwards [F_mem.coeFn_toLp, (memLp_deriv_curveExt hℓ (γ_seq (τ m))).coeFn_toLp]
          with t ht1 ht2; rw [ht1, ht2])
    rw [Real.dist_eq, sub_zero, hpair_m, hinner_m, ← integral_sub hint₁ hint₂]
    calc |∫ t, (⟪φ (curveExt hℓ (γ_seq (τ m)) t), deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ -
            ⟪F t, deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ) ∂μ₀|
      _ ≤ ∫ t, ‖⟪φ (curveExt hℓ (γ_seq (τ m)) t) - F t,
            deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ‖ ∂μ₀ := by
          rw [← Real.norm_eq_abs]; simp_rw [← inner_sub_left]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, (ε / C₁) ∂μ₀ := by
          refine integral_mono ((hint₁.sub hint₂).congr (Eventually.of_forall fun t ↦
            (inner_sub_left _ _ _).symm)).norm (integrable_const _) fun t ↦ ?_
          have hpt : ‖φ (curveExt hℓ (γ_seq (τ m)) t) - F t‖ ≤ ε / C₁ := (hδ_spec (by
            simp only [curveExt_def]
            exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist _) hm)).le
          calc ‖⟪φ (curveExt hℓ (γ_seq (τ m)) t) - F t,
                  deriv (curveExt hℓ (γ_seq (τ m))) t⟫_ℝ‖
            _ ≤ ‖φ (curveExt hℓ (γ_seq (τ m)) t) - F t‖ *
                  ‖deriv (curveExt hℓ (γ_seq (τ m))) t‖ := norm_inner_le_norm _ _
            _ ≤ (ε / C₁) * 1 := mul_le_mul hpt (norm_deriv_curveExt_le hℓ (γ_seq (τ m)) t)
                  (norm_nonneg _) (div_pos hε hC₁).le
            _ = ε / C₁ := mul_one _
      _ = (ε / C₁) * μ₀.real Set.univ := by simp [smul_eq_mul, mul_comm]
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hC₁]
          exact mul_lt_mul_of_pos_left (by linarith) hε
  have hsum := hdiff_zero.add hweak_F
  simp only [sub_add_cancel, zero_add] at hsum
  refine ⟨τ, hsum.congr' ?_⟩
  filter_upwards [hτ_mono.tendsto_atTop.eventually (eventually_ge_atTop N)] with m hm
  rw [hγ_emb (τ m) hm, compactCurvePair_embed]

/-- Continuity of $\gamma \mapsto [\gamma](\varphi)$ on the compactified curve space $\hat{K}_\ell$
for every test vector field $\varphi \in \mathscr{D}(\mathbb{R}^n)^n$. -/
theorem continuous_compactCurvePair {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    Continuous (compactCurvePair hℓ φ) := by
  rw [continuous_iff_seqContinuous]
  intro u u₀ hu
  rcases compactCurveSpace_eq_range_or_const hℓ u₀ with ⟨γ, rfl⟩ | hconst
  · rw [compactCurvePair_embed]
    exact tendsto_compactCurvePair_of_embed hℓ φ hu
  · rw [compactCurvePair_of_forall_eq_infty hℓ φ hconst]
    let KS : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      rnToSphere n '' tsupport (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    have hKS_closed : IsClosed KS := (φ.hasCompactSupport.image (rnToSphere_continuous n)).isClosed
    let U : Set C(Set.Icc (0 : ℝ) ℓ,
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      { f | Set.MapsTo f Set.univ KSᶜ }
    have hU_open : IsOpen U :=
      ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hKS_closed.isOpen_compl
    have hu₀_mem : u₀.1 ∈ U := fun t _ ⟨x, _, hx⟩ ↦
      rnToSphere_ne_inftySpherePt n x (hx.trans (hconst t))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(continuous_subtype_val.continuousAt.tendsto.comp hu).eventually
      (hU_open.mem_nhds hu₀_mem)] with j hj
    symm
    rw [Function.comp_apply]
    rcases compactCurveSpace_eq_range_or_const hℓ (u j) with ⟨γ, hγ⟩ | hconst_j
    · rw [hγ, compactCurvePair_embed, chargeTestPair_def,
        chargePair_curveCharge hℓ γ φ.continuous.measurable (isBounded_testFunction φ)]
      have hzero : ∀ t : ℝ, φ (curveExt hℓ γ t) = 0 := fun t ↦ by
        apply image_eq_zero_of_notMem_tsupport
        intro htK
        let s : Set.Icc (0 : ℝ) ℓ :=
          ⟨max 0 (min t ℓ), ⟨le_max_left 0 _, max_le hℓ.le (min_le_right t ℓ)⟩⟩
        exact hj (Set.mem_univ s) ⟨curveExt hℓ γ t, htK, by simp [hγ, curveExt_def, s]⟩
      simp [hzero]
    · exact compactCurvePair_of_forall_eq_infty hℓ φ hconst_j

/-- Continuous extension of $\gamma \mapsto \lvert\varphi(\gamma(0))\rvert$ to the compactified
curve space $\hat{K}_\ell$, taking the value $0$ on the constant infinity curve. -/
noncomputable def compactEval0Norm {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (u : CompactCurveSpace n hℓ) : ℝ := by
  classical
  exact if h : ∃ γ : CurveSpace n ℓ, u = compactCurveEmbedToCompact hℓ γ then
    ‖φ (h.choose.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖
  else 0

theorem compactEval0Norm_def {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (u : CompactCurveSpace n hℓ) :
    compactEval0Norm hℓ φ u =
      @dite ℝ (∃ γ : CurveSpace n ℓ, u = compactCurveEmbedToCompact hℓ γ)
        (Classical.propDecidable _)
        (fun h ↦ ‖φ (h.choose.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖) (fun _ ↦ 0) := by
  unfold compactEval0Norm; rfl

@[simp]
theorem compactEval0Norm_embed {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (γ : CurveSpace n ℓ) :
    compactEval0Norm hℓ φ (compactCurveEmbedToCompact hℓ γ) =
      ‖φ (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩)‖ := by
  classical
  rw [compactEval0Norm_def]; split_ifs with hex
  · rw [(compactCurveEmbedToCompact_injective hℓ hex.choose_spec).symm]
  · exact absurd ⟨γ, rfl⟩ hex

theorem compactEval0Norm_of_forall_eq_infty {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) {u : CompactCurveSpace n hℓ}
    (hu : ∀ t, u.1 t = inftySpherePt n) :
    compactEval0Norm hℓ φ u = 0 := by
  classical
  rw [compactEval0Norm_def]; split_ifs with hex
  · obtain ⟨γ, rfl⟩ := hex
    exact absurd (hu ⟨0, left_mem_Icc.mpr hℓ.le⟩) (rnToSphere_ne_inftySpherePt n _)
  · rfl

theorem compactEval0Norm_nonneg {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) (u : CompactCurveSpace n hℓ) :
    0 ≤ compactEval0Norm hℓ φ u := by
  rcases compactCurveSpace_eq_range_or_const hℓ u with ⟨γ, rfl⟩ | hconst
  · rw [compactEval0Norm_embed]; exact norm_nonneg _
  · rw [compactEval0Norm_of_forall_eq_infty hℓ φ hconst]

/-- Continuity of $\gamma \mapsto \lvert\varphi(\gamma(0))\rvert$ on the compactified curve
space $\hat{K}_\ell$ for every test vector field $\varphi \in \mathscr{D}(\mathbb{R}^n)^n$. -/
theorem continuous_compactEval0Norm {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (φ : 𝓓(RnOpen n, EuclideanSpace ℝ (Fin n))) :
    Continuous (compactEval0Norm hℓ φ) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let t₀ : Set.Icc (0 : ℝ) ℓ := ⟨0, left_mem_Icc.mpr hℓ.le⟩
  rcases compactCurveSpace_eq_range_or_const hℓ u₀ with ⟨γ, rfl⟩ | hconst
  · have hcomp_cont : Continuous (fun η : CurveSpace n ℓ ↦ compactEval0Norm hℓ φ
        (compactCurveEmbedToCompact hℓ η)) := by
      simp only [compactEval0Norm_embed]
      exact (φ.continuous.comp ((continuous_eval_const t₀).comp continuous_subtype_val)).norm
    exact (compactCurveEmbedToCompact_isOpenEmbedding hℓ).continuousAt_iff.mp
      hcomp_cont.continuousAt
  · let K : Set (EuclideanSpace ℝ (Fin n)) :=
      tsupport (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    let KS : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := rnToSphere n '' K
    have hKS_closed : IsClosed KS := (φ.hasCompactSupport.image (rnToSphere_continuous n)).isClosed
    let W : Set (CompactCurveSpace n hℓ) := { u | u.1 t₀ ∈ KSᶜ }
    have hW_open : IsOpen W :=
      hKS_closed.isOpen_compl.preimage ((continuous_eval_const t₀).comp continuous_subtype_val)
    have hW_mem : u₀ ∈ W := by
      rw [mem_ofPred_eq, hconst t₀]
      rintro ⟨x, _, hx⟩
      exact rnToSphere_ne_inftySpherePt n x hx
    have hev : ∀ᶠ u in 𝓝 u₀, compactEval0Norm hℓ φ u = compactEval0Norm hℓ φ u₀ := by
      filter_upwards [hW_open.mem_nhds hW_mem] with u hu
      rw [compactEval0Norm_of_forall_eq_infty hℓ φ hconst]
      rcases compactCurveSpace_eq_range_or_const hℓ u with ⟨γ, rfl⟩ | hconst_u
      · rw [compactEval0Norm_embed]
        have hx0 : γ.1 t₀ ∉ K := fun hmem ↦ hu ⟨γ.1 t₀, hmem, rfl⟩
        rw [show γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩ = γ.1 t₀ from rfl,
          image_eq_zero_of_notMem_tsupport hx0, norm_zero]
      · exact compactEval0Norm_of_forall_eq_infty hℓ φ hconst_u
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end ContinuousFunctionals

end Papers.arxiv_2405_13406
