module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdul Awal Hadi Ahmed, Bipan Hazarika, "On
   Abstract Nonlinear Integro-Dynamic Equations in Time Scale", arXiv:2404.11616 (v1),
   https://arxiv.org/abs/2404.11616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_11616.Defs
public import PaperLib.Analysis.FixedPoint.Karakostas
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Preliminaries for Abstract Nonlinear Integro-Dynamic Equations on Time Scales

Preliminary theorems, lemmas, uniqueness results, and time-scale examples from Section 2 and
Section 3 of `arXiv:2404.11616v1`:

1. **Arzelà–Ascoli and Krasnosel'skii fixed-point theorems** (`thm_2_3`, `thm_2_3_compactMetric`,
   `thm_2_1`).
2. **Time-scale exponential bounds and Gronwall inequality** (`thm_2_2`, `lemma_2_1`,
   `lemma_2_2`, `lemma_2_2_linear`, plus a counterexample to the literal dummy-variable typo
   in `main.tex:205, 208`).
3. **Translation periods, graininess, and uniqueness of AAA decompositions**
   (`remark_symmetric_semigroup_translationInvariant` with `{0}` sharpness witness,
   `lemma_guerekata_periods` with the `= ∅` repair, `isAlmostAutomorphic_mu`,
   `aaa_decomposition_unique`, `aaa3_decomposition_unique`).
4. **The alternating-interval time scale `P_ab`** (`P_ab`, shift invariance, disproof of
   translation invariance and symmetry, and unboundedness `M_F = ∞` of the example forcing
   `exampleF` from `main.tex:793–827`).

All proofs use only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `main.tex` (`\label{thm-2.3}` through line 315, and lines
  793–827).
-/

public section

namespace Papers.arxiv_2404_11616

open Filter MeasureTheory Set Metric TimeScale
open scoped Topology BoundedContinuousFunction

/-! ### 1. Arzelà–Ascoli and Krasnosel'skii Fixed-Point Theorems -/

section ArzelaAscoliAndFixedPoint

/-- Arzelà–Ascoli theorem on a compact topological space `α` for `α →ᵇ ℝ`: a subset `A` is
relatively compact if and only if it is bounded and equicontinuous. -/
theorem arzela_ascoli_boundedContinuous {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (A : Set (α →ᵇ ℝ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ Equicontinuous ((↑) : A → α → ℝ) := by
  constructor
  · intro hcomp
    refine ⟨hcomp.isBounded.subset subset_closure, ?_⟩
    have htb : TotallyBounded A := hcomp.totallyBounded.subset subset_closure
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    obtain ⟨t, ht_fin, hcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 3) (by positivity)
    have hmem : ∀ᶠ x in 𝓝 x₀, ∀ g ∈ t, dist (g x₀) (g x) < ε / 3 := by
      have hsub : ∀ g ∈ t, ∀ᶠ x in 𝓝 x₀, dist (g x₀) (g x) < ε / 3 := fun g _ ↦ by
        filter_upwards [(g.continuous.continuousAt.tendsto).eventually
          (Metric.ball_mem_nhds (g x₀) (by positivity : 0 < ε / 3))] with x hx
        rw [dist_comm]
        exact hx
      exact (ht_fin.eventually_all).mpr hsub
    filter_upwards [hmem] with x hx ⟨f, hfA⟩
    obtain ⟨g, hgt, hfg⟩ := mem_iUnion₂.mp (hcov hfA)
    have hfg' : dist f g < ε / 3 := by simpa [Metric.mem_ball] using hfg
    calc dist (f x₀) (f x)
        ≤ dist (f x₀) (g x₀) + dist (g x₀) (f x) := dist_triangle _ _ _
      _ ≤ dist (f x₀) (g x₀) + (dist (g x₀) (g x) + dist (g x) (f x)) := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ dist f g + (dist (g x₀) (g x) + dist f g) := by
          gcongr
          · exact BoundedContinuousFunction.dist_coe_le_dist x₀
          · rw [dist_comm]
            exact BoundedContinuousFunction.dist_coe_le_dist x
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          gcongr
          exact hx g hgt
      _ = ε := by ring
  · rintro ⟨hbdd, hequi⟩
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : α →ᵇ ℝ)
    have hin : ∀ (f : α →ᵇ ℝ) (x : α), f ∈ A → f x ∈ closedBall (0 : ℝ) R := by
      intro f x hfA
      rw [mem_closedBall, dist_zero_right]
      have hfx : dist (f x) ((0 : α →ᵇ ℝ) x) ≤ dist f 0 :=
        BoundedContinuousFunction.dist_coe_le_dist x
      have hfR : dist f 0 ≤ R := mem_closedBall.mp (hR hfA)
      simpa [Real.norm_eq_abs, dist_zero_right] using hfx.trans hfR
    exact BoundedContinuousFunction.arzela_ascoli (closedBall (0 : ℝ) R)
      (isCompact_closedBall 0 R) A hin hequi

/-- **Arzelà–Ascoli theorem on compact metric spaces** (`main.tex`, lines 184–186): a subset of
`C(α, ℝ)` on a compact metric space `α` is relatively compact if and only if it is bounded and
equicontinuous. -/
theorem thm_2_3_compactMetric {α : Type*} [MetricSpace α] [CompactSpace α]
    (A : Set C(α, ℝ)) :
    IsCompact (closure A) ↔
      Bornology.IsBounded A ∧ Equicontinuous ((↑) : A → α → ℝ) := by
  let Φ : C(α, ℝ) ≃ᵢ (α →ᵇ ℝ) := ContinuousMap.isometryEquivBoundedOfCompact α ℝ
  have hcomp_iff : IsCompact (closure A) ↔ IsCompact (closure (Φ '' A)) := by
    have hcl : Φ '' closure A = closure (Φ '' A) := Φ.toHomeomorph.image_closure A
    rw [← hcl]
    exact Φ.toHomeomorph.isCompact_image.symm
  have hbdd_iff : Bornology.IsBounded A ↔ Bornology.IsBounded (Φ '' A) := by
    simp only [Metric.isBounded_iff, Set.forall_mem_image, Φ.dist_eq]
  have heq_iff :
      Equicontinuous ((↑) : A → α → ℝ) ↔ Equicontinuous ((↑) : (Φ '' A) → α → ℝ) := by
    constructor
    · intro h x₀
      have hx₀ := Metric.equicontinuousAt_iff_right.mp (h x₀)
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_
      filter_upwards [hx₀ ε hε] with x hx ⟨_, ⟨f, hfA, rfl⟩⟩
      exact hx ⟨f, hfA⟩
    · intro h x₀
      have hx₀ := Metric.equicontinuousAt_iff_right.mp (h x₀)
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε ↦ ?_
      filter_upwards [hx₀ ε hε] with x hx ⟨f, hfA⟩
      exact hx ⟨Φ f, ⟨f, hfA, rfl⟩⟩
  rw [hcomp_iff, hbdd_iff, heq_iff]
  exact arzela_ascoli_boundedContinuous (Φ '' A)

/-- **Theorem 2.3** (`main.tex`, `\label{thm-2.3}`, lines 181–183): on a compact time-scale
interval `𝕋.Icc a b`, every bounded and equicontinuous subset of `(𝕋.Icc a b →ᵇ ℝ)` is
relatively compact. -/
theorem thm_2_3 {𝕋 : TimeScale} {a b : ℝ} (A : Set (𝕋.Icc a b →ᵇ ℝ))
    (hbdd : Bornology.IsBounded A) (hequi : Equicontinuous ((↑) : A → 𝕋.Icc a b → ℝ)) :
    IsCompact (closure A) := by
  have hcomp : CompactSpace (𝕋.Icc a b) := isCompact_iff_compactSpace.mp (𝕋.isCompact_Icc a b)
  exact (arzela_ascoli_boundedContinuous A).mpr ⟨hbdd, hequi⟩

/-- `ContinuousMap` variant of `thm_2_3` on `𝕋.Icc a b` (`main.tex`, `\label{thm-2.3}`). -/
theorem thm_2_3_continuousMap {𝕋 : TimeScale} {a b : ℝ} (A : Set C(𝕋.Icc a b, ℝ))
    (hbdd : ∃ C : ℝ, ∀ f ∈ A, ∀ t : 𝕋.Icc a b, ‖f t‖ ≤ C)
    (hequi : Equicontinuous ((↑) : A → 𝕋.Icc a b → ℝ)) :
    IsCompact (closure A) := by
  let _ : CompactSpace (𝕋.Icc a b) := isCompact_iff_compactSpace.mp (𝕋.isCompact_Icc a b)
  obtain ⟨C, hC⟩ := hbdd
  have hbdd' : Bornology.IsBounded A := by
    refine Metric.isBounded_iff.mpr ⟨2 * max C 0, fun f hf g hg ↦ ?_⟩
    rw [ContinuousMap.dist_le (by positivity)]
    intro x
    calc dist (f x) (g x) = |f x - g x| := Real.dist_eq _ _
      _ ≤ |f x| + |g x| := abs_sub _ _
      _ ≤ max C 0 + max C 0 :=
          add_le_add ((hC f hf x).trans (le_max_left _ _)) ((hC g hg x).trans (le_max_left _ _))
      _ = 2 * max C 0 := by ring
  exact (thm_2_3_compactMetric A).mpr ⟨hbdd', hequi⟩

/-- **Theorem 2.1 (Krasnosel'skii fixed point theorem)** (`main.tex`, `\label{thm-2.1}`, lines
190–197): if `B` is a nonempty closed convex subset of a real Banach space `Y`, `F₁` is continuous
on `B` with `closure (F₁ '' B)` compact, `F₂` is a strict contraction on `B`, and
`F₁ y₁ + F₂ y₂ ∈ B` for all `y₁, y₂ ∈ B`, then there exists `y ∈ B` with `F₁ y + F₂ y = y`. -/
theorem thm_2_1 {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {B : Set Y} {F₁ F₂ : Y → Y}
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (hF₁_cont : ContinuousOn F₁ B) (hF₁_comp : IsCompact (closure (F₁ '' B)))
    (hF₂_contr : ∃ k < 1, ∀ ⦃x₁⦄, x₁ ∈ B → ∀ ⦃x₂⦄, x₂ ∈ B → ‖F₂ x₁ - F₂ x₂‖ ≤ k * ‖x₁ - x₂‖)
    (h_maps : ∀ ⦃y₁⦄, y₁ ∈ B → ∀ ⦃y₂⦄, y₂ ∈ B → F₁ y₁ + F₂ y₂ ∈ B) :
    ∃ y ∈ B, F₁ y + F₂ y = y := by
  obtain ⟨y, hyB, hy⟩ := FixedPoint.krasnoselskiiSumFixedPoint hB_closed hB_conv hB_ne hF₂_contr
    hF₁_cont hF₁_comp (fun _ hx _ hy' ↦ by simpa [add_comm] using h_maps hy' hx)
  exact ⟨y, hyB, by simpa [add_comm] using hy⟩

/-- Variant of `thm_2_1` when `B` is bounded and `F₁` is completely continuous
(`IsCompletelyContinuous F₁`). -/
theorem thm_2_1_completelyContinuous {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {B : Set Y} {F₁ F₂ : Y → Y}
    (hB_closed : IsClosed B) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (hB_bdd : Bornology.IsBounded B) (hF₁ : IsCompletelyContinuous F₁)
    (hF₂_contr : ∃ k < 1, ∀ ⦃x₁⦄, x₁ ∈ B → ∀ ⦃x₂⦄, x₂ ∈ B → ‖F₂ x₁ - F₂ x₂‖ ≤ k * ‖x₁ - x₂‖)
    (h_maps : ∀ ⦃y₁⦄, y₁ ∈ B → ∀ ⦃y₂⦄, y₂ ∈ B → F₁ y₁ + F₂ y₂ ∈ B) :
    ∃ y ∈ B, F₁ y + F₂ y = y := by
  rw [isCompletelyContinuous_iff, isCompactMap_iff] at hF₁
  exact thm_2_1 hB_closed hB_conv hB_ne hF₁.1.continuousOn (hF₁.2 B hB_bdd) hF₂_contr h_maps

end ArzelaAscoliAndFixedPoint

/-! ### 2. Time-Scale Exponential Bounds and Gronwall Inequality -/

section ExponentialAndGronwall

/-- **Theorem 2.2** (`main.tex`, `\label{thm-2.2}`, lines 198–200): if `α > 0` and `s ≤ t` in
`𝕋`, then `e_{⊖α}(t, s) ≤ 1`. -/
theorem thm_2_2 {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α) {t s : ℝ}
    (ht : t ∈ 𝕋) (hs : s ∈ 𝕋) (hst : s ≤ t) :
    𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s ≤ 1 :=
  timeScaleExp_circleNeg_le_one hα.le ht hs hst

/-- **Lemma 2.1, forward limit** (`main.tex`, `\label{lemma-2.1}`, lines 201–203): for fixed
`α > 0` and `s ∈ 𝕋`, `lim_{t → +∞, t ∈ 𝕋} e_{⊖α}(t, s) = 0`. -/
theorem lemma_2_1_atTop {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α) {s : ℝ} (hs : s ∈ 𝕋) :
    Tendsto (fun t ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s)
      (atTop ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) :=
  tendsto_timeScaleExp_circleNeg_atTop hα hs

/-- **Lemma 2.1, backward limit** (`main.tex`, `\label{lemma-2.1}`, lines 201–203): for fixed
`α > 0` and `t ∈ 𝕋`, `lim_{s → -∞, s ∈ 𝕋} e_{⊖α}(t, s) = 0`. -/
theorem lemma_2_1_atBot {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α) {t : ℝ} (ht : t ∈ 𝕋) :
    Tendsto (fun s ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t s)
      (atBot ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) :=
  tendsto_timeScaleExp_circleNeg_atBot hα ht

/-- **Lemma 2.1** (`main.tex`, `\label{lemma-2.1}`, lines 201–203): both forward (`t → +∞`) and
backward (`s → -∞`) decay of `e_{⊖α}(t, s)` for `α > 0`. -/
theorem lemma_2_1 {𝕋 : TimeScale} {α : ℝ} (hα : 0 < α) {u : ℝ} (hu : u ∈ 𝕋) :
    Tendsto (fun t ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) t u)
        (atTop ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) ∧
      Tendsto (fun s ↦ 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) u s)
        (atBot ⊓ 𝓟 (𝕋 : Set ℝ)) (𝓝 0) :=
  ⟨lemma_2_1_atTop hα hu, lemma_2_1_atBot hα hu⟩

/-- **Lemma 2.2(a)** (`main.tex`, `\label{lemma-2.2}`, lines 204–208), with dummy-variable
repair (`u` and `Δu` in place of the repeated bound variable `s`/`t` in `main.tex:205, 208`). -/
theorem lemma_2_2_a {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + ∫ u in 𝕋.Ico a t,
        h u * (y u + ∫ τ in 𝕋.Ico a u, g τ * y τ ∂𝕋.deltaMeasure) ∂𝕋.deltaMeasure) :
    y s ≤ f s * (1 + ∫ u in 𝕋.Ico a s,
      h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a ∂𝕋.deltaMeasure) := by
  have hineq' : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ))) := by
    intro t ht
    simpa [TimeScale.deltaIntegral_def] using hineq t ht
  simpa [TimeScale.deltaIntegral_def] using
    TimeScale.gronwall_timeScale ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn hineq'

/-- **Lemma 2.2(b)** (`main.tex`, `\label{lemma-2.2}`, lines 204–209), exponential form with
dummy-variable repair. -/
theorem lemma_2_2_b {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + ∫ u in 𝕋.Ico a t,
        h u * (y u + ∫ τ in 𝕋.Ico a u, g τ * y τ ∂𝕋.deltaMeasure) ∂𝕋.deltaMeasure) :
    y s ≤ f s * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a := by
  have hineq' : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ))) := by
    intro t ht
    simpa [TimeScale.deltaIntegral_def] using hineq t ht
  exact TimeScale.gronwall_timeScale_exp ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn hineq'

/-- **Lemma 2.2** (`main.tex`, `\label{lemma-2.2}`, lines 204–211), combined parts `(a)` and
`(b)` with dummy-variable repair. -/
theorem lemma_2_2 {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + ∫ u in 𝕋.Ico a t,
        h u * (y u + ∫ τ in 𝕋.Ico a u, g τ * y τ ∂𝕋.deltaMeasure) ∂𝕋.deltaMeasure) :
    y s ≤ f s * (1 + ∫ u in 𝕋.Ico a s,
        h u * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) u a ∂𝕋.deltaMeasure) ∧
      y s ≤ f s * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a :=
  ⟨lemma_2_2_a ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn hineq,
   lemma_2_2_b ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn hineq⟩

/-- **Lemma 2.2, zero-forcing corollary** (`main.tex`, line 211): if `f s = 0` in `lemma_2_2`,
then `y t = 0` for all `t ∈ 𝕋.Icc a s`. -/
theorem lemma_2_2_zero {𝕋 : TimeScale} {y f g h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hg : 𝕋.IsRdContinuous g) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ g t)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + ∫ u in 𝕋.Ico a t,
        h u * (y u + ∫ τ in 𝕋.Ico a u, g τ * y τ ∂𝕋.deltaMeasure) ∂𝕋.deltaMeasure)
    (hfs : f s = 0) :
    ∀ t ∈ 𝕋.Icc a s, y t = 0 := by
  have hineq' : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + 𝕋.deltaIntegral a t
        (fun u ↦ h u * (y u + 𝕋.deltaIntegral a u (fun τ ↦ g τ * y τ))) := by
    intro t ht
    simpa [TimeScale.deltaIntegral_def] using hineq t ht
  exact TimeScale.gronwall_timeScale_eq_zero ha hs has hy hg hh hy_nn hf_nn hf_mono hg_nn hh_nn
    hineq' hfs

/-- **Lemma 2.2, linear (`g = 0`) specialization**: if
`y t ≤ f t + ∫ τ in 𝕋.Ico a t, h τ * y τ ∂𝕋.deltaMeasure` for all `t ∈ 𝕋.Icc a s`, then
`y s ≤ f s * 𝕋.timeScaleExp h s a`. -/
theorem lemma_2_2_linear {𝕋 : TimeScale} {y f h : ℝ → ℝ} {a s : ℝ}
    (ha : a ∈ 𝕋) (hs : s ∈ 𝕋) (has : a ≤ s)
    (hy : 𝕋.IsRdContinuous y) (hh : 𝕋.IsRdContinuous h)
    (hy_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ y t)
    (hf_nn : ∀ t ∈ 𝕋.Icc a s, 0 ≤ f t)
    (hf_mono : ∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hh_nn : ∀ t ∈ 𝕋.Ico a s, 0 ≤ h t)
    (hineq : ∀ t ∈ 𝕋.Icc a s,
      y t ≤ f t + ∫ τ in 𝕋.Ico a t, h τ * y τ ∂𝕋.deltaMeasure) :
    y s ≤ f s * 𝕋.timeScaleExp h s a := by
  have hineq' : ∀ t ∈ 𝕋.Icc a s, y t ≤ f t + 𝕋.deltaIntegral a t (fun u ↦ h u * y u) := by
    intro t ht
    simpa [TimeScale.deltaIntegral_def] using hineq t ht
  exact TimeScale.gronwall_timeScale_linear ha hs has hy hh hy_nn hf_nn hf_mono hh_nn hineq'

/-- **Counterexample for the `main.tex:208` dummy-variable typo**: evaluating `h` at the upper
endpoint `s` instead of the integration variable `u` inside the conclusion of `lemma-2.2(a)` fails
already on `TimeScale.real` (`a = 0, s = 1, f = 1, g = 0, h u = 1 - u, y u = 1 + u - u ^ 2 / 2`),
since `h 1 = 0` makes the literal typo right-hand side `1` while `y 1 = 3 / 2`. -/
theorem lemma_2_2_literal_typo_counterexample :
    ∃ (𝕋 : TimeScale) (y f g h : ℝ → ℝ) (a s : ℝ),
      a ∈ 𝕋 ∧ s ∈ 𝕋 ∧ a ≤ s ∧
      𝕋.IsRdContinuous y ∧ 𝕋.IsRdContinuous f ∧ 𝕋.IsRdContinuous g ∧ 𝕋.IsRdContinuous h ∧
      (∀ t ∈ 𝕋.Icc a s, 0 ≤ y t) ∧
      (∀ t ∈ 𝕋.Icc a s, 0 ≤ f t) ∧
      (∀ ⦃t₁ t₂⦄, t₁ ∈ 𝕋.Icc a s → t₂ ∈ 𝕋.Icc a s → t₁ ≤ t₂ → f t₁ ≤ f t₂) ∧
      (∀ t ∈ 𝕋.Ico a s, 0 ≤ g t) ∧
      (∀ t ∈ 𝕋.Ico a s, 0 ≤ h t) ∧
      (∀ t ∈ 𝕋.Icc a s,
        y t ≤ f t + ∫ u in 𝕋.Ico a t,
          h u * (y u + ∫ τ in 𝕋.Ico a u, g τ * y τ ∂𝕋.deltaMeasure) ∂𝕋.deltaMeasure) ∧
      ¬ (y s ≤ f s * (1 + ∫ _u in 𝕋.Ico a s,
          h s * 𝕋.timeScaleExp (fun τ ↦ h τ + g τ) s a ∂𝕋.deltaMeasure)) := by
  let y : ℝ → ℝ := fun t ↦ 1 + t - t ^ 2 / 2
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun _ ↦ 0
  let h : ℝ → ℝ := fun t ↦ 1 - t
  refine ⟨TimeScale.real, y, f, g, h, 0, 1, TimeScale.mem_real 0, TimeScale.mem_real 1,
    zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact TimeScale.continuousOn_isRdContinuous (by fun_prop)
  · exact TimeScale.isRdContinuous_const TimeScale.real 1
  · exact TimeScale.isRdContinuous_const TimeScale.real 0
  · exact TimeScale.continuousOn_isRdContinuous (by fun_prop)
  · intro t ht
    simp only [TimeScale.mem_Icc, TimeScale.mem_real, and_true] at ht
    dsimp [y]
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  · intro _ _; exact zero_le_one
  · intro _ _ _ _ _; exact le_rfl
  · intro _ _; exact le_rfl
  · intro t ht
    simp only [TimeScale.mem_Ico, TimeScale.mem_real, and_true] at ht
    linarith [ht.2]
  · intro t ht
    simp only [TimeScale.mem_Icc, TimeScale.mem_real, and_true] at ht
    have hIco : TimeScale.real.Ico 0 t = Set.Ico 0 t := by
      ext u; simp [TimeScale.mem_Ico, TimeScale.mem_real]
    have hmono :
        ∫ u in (0 : ℝ)..t, (1 - u) * 1 ≤ ∫ u in (0 : ℝ)..t, (1 - u) * y u := by
      refine intervalIntegral.integral_mono_on ht.1
        (Continuous.intervalIntegrable (by fun_prop) 0 t)
        (Continuous.intervalIntegrable (by fun_prop) 0 t) fun u hu ↦ ?_
      have hy1 : 1 ≤ y u := by
        dsimp [y]
        nlinarith [hu.1, hu.2]
      exact mul_le_mul_of_nonneg_left hy1 (by linarith [hu.2])
    have hcalc : ∫ u in (0 : ℝ)..t, (1 - u) * 1 = t - t ^ 2 / 2 := by
      have hderiv : ∀ u ∈ Set.uIcc 0 t,
          HasDerivAt (fun x : ℝ ↦ x - x ^ 2 / 2) ((1 - u) * 1) u := fun u _ ↦ by
        have hd := (hasDerivAt_id u).fun_sub ((hasDerivAt_pow 2 u).div_const 2)
        refine hd.congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 t)]
      ring
    have heq_int :
        ∫ u in TimeScale.real.Ico 0 t,
          h u * (y u + ∫ τ in TimeScale.real.Ico 0 u, g τ * y τ ∂TimeScale.real.deltaMeasure)
          ∂TimeScale.real.deltaMeasure =
        ∫ u in (0 : ℝ)..t, (1 - u) * y u := by
      rw [hIco, TimeScale.deltaMeasure_real]
      simp_rw [g, zero_mul, integral_zero, add_zero]
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    rw [heq_int]
    dsimp [y, f]
    linarith [hmono, hcalc]
  · simp [h, f, y]
    norm_num

end ExponentialAndGronwall

/-! ### 3. Translation Periods, Graininess, and Uniqueness of AAA Decompositions -/

section TranslationPeriodsAndUniqueness

/-- **Remark on symmetric semigroup time scales** (`main.tex`, lines 248–250), with the
nontriviality hypothesis: a nontrivial symmetric semigroup time scale containing `0` is invariant
under translations (`Π ≠ {0}`). -/
theorem remark_symmetric_semigroup_translationInvariant {𝕋 : TimeScale}
    (hnt : Nontrivial 𝕋) (h0 : (0 : ℝ) ∈ 𝕋)
    (hsym : IsSymmetricTimeScale 𝕋) (hsemi : IsSemigroupTimeScale 𝕋) :
    IsTranslationInvariant 𝕋 := by
  obtain ⟨⟨τ, hτ⟩, hne⟩ := @exists_ne 𝕋 hnt (⟨0, h0⟩ : 𝕋)
  have hτ_ne : τ ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have hτ_per : τ ∈ translationPeriods 𝕋 := by
    rw [translationPeriods_eq_of_symmetric_semigroup h0 hsym hsemi]
    exact hτ
  rw [isTranslationInvariant_iff]
  exact ⟨τ, hτ_per, hτ_ne⟩

/-- **Sharpness witness for the translation-invariance remark**: `𝕋 = {0}` is a symmetric
semigroup time scale containing `0`, yet `Π = {0}`, so `¬ IsTranslationInvariant 𝕋`. -/
theorem remark_symmetric_semigroup_not_translationInvariant_of_singleton :
    ∃ 𝕋 : TimeScale, (0 : ℝ) ∈ 𝕋 ∧ IsSymmetricTimeScale 𝕋 ∧
      IsSemigroupTimeScale 𝕋 ∧ ¬ IsTranslationInvariant 𝕋 := by
  let 𝕋₀ : TimeScale := ⟨{0}, ⟨0, rfl⟩, isClosed_singleton⟩
  have h0 : (0 : ℝ) ∈ 𝕋₀ := Set.mem_singleton 0
  refine ⟨𝕋₀, h0, ?_, ?_, ?_⟩
  · rw [isSymmetricTimeScale_iff]
    intro t ht
    rcases Set.mem_singleton_iff.mp ht with rfl
    rw [neg_zero]
    exact h0
  · rw [isSemigroupTimeScale_iff]
    intro a b ha hb hlt
    rcases Set.mem_singleton_iff.mp ha with rfl
    rcases Set.mem_singleton_iff.mp hb with rfl
    exact absurd hlt (lt_irrefl 0)
  · rw [isTranslationInvariant_iff]
    rintro ⟨τ, hτ, hne⟩
    rw [mem_translationPeriods] at hτ
    have hτ0 : 0 + τ ∈ 𝕋₀ := (hτ 0 rfl).1
    rw [zero_add] at hτ0
    exact hne (Set.mem_singleton_iff.mp hτ0)

/-- **Guérékata's translation-period lemma** (`main.tex`, lines 251–257), with repair of
item (ii) (`Π ∩ 𝕋 = ∅ ↔ 0 ∉ 𝕋`):
1. `Π ⊆ 𝕋 ↔ 0 ∈ 𝕋`,
2. `Π ∩ 𝕋 = ∅ ↔ 0 ∉ 𝕋`. -/
theorem lemma_guerekata_periods (𝕋 : TimeScale) :
    (translationPeriods 𝕋 ⊆ (𝕋 : Set ℝ) ↔ (0 : ℝ) ∈ 𝕋) ∧
      (translationPeriods 𝕋 ∩ (𝕋 : Set ℝ) = ∅ ↔ (0 : ℝ) ∉ 𝕋) := by
  refine ⟨⟨fun hsub ↦ hsub (zero_mem_translationPeriods 𝕋), fun h0 τ hτ ↦ ?_⟩,
    ⟨fun hemp h0 ↦ ?_, fun hn0 ↦ ?_⟩⟩
  · rw [mem_translationPeriods] at hτ
    simpa using (hτ 0 h0).1
  · have hmem : (0 : ℝ) ∈ translationPeriods 𝕋 ∩ (𝕋 : Set ℝ) :=
      ⟨zero_mem_translationPeriods 𝕋, h0⟩
    rw [hemp] at hmem
    exact hmem
  · ext τ
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
    intro hτ hτT
    rw [mem_translationPeriods] at hτ
    have hzero : τ - τ ∈ 𝕋 := (hτ τ hτT).2
    rw [sub_self] at hzero
    exact hn0 hzero

/-- **Disproof of the `= ∅`-omitted reading of `main.tex:256`**: interpreting
`\Pi \cap \mathbb{T}` as `(Π ∩ 𝕋).Nonempty` makes `(Π ∩ 𝕋).Nonempty ↔ 0 ∉ 𝕋` false on every
time scale (in fact `(Π ∩ 𝕋).Nonempty ↔ 0 ∈ 𝕋`). -/
theorem lemma_guerekata_periods_ii_literal_false (𝕋 : TimeScale) :
    ¬ ((translationPeriods 𝕋 ∩ (𝕋 : Set ℝ)).Nonempty ↔ (0 : ℝ) ∉ 𝕋) := by
  intro hiff
  by_cases h0 : (0 : ℝ) ∈ 𝕋
  · exact (hiff.mp ⟨0, zero_mem_translationPeriods 𝕋, h0⟩) h0
  · obtain ⟨τ, hτ, hτT⟩ := hiff.mpr h0
    rw [mem_translationPeriods] at hτ
    have hzero : τ - τ ∈ 𝕋 := (hτ τ hτT).2
    rw [sub_self] at hzero
    exact h0 hzero

/-- **Almost automorphy of the graininess function** (`main.tex`, line 267): for any time scale
`𝕋`, every translation period `τ ∈ Π` preserves `𝕋.sigma` (`𝕋.sigma (t + τ) = 𝕋.sigma t + τ`),
so `𝕋.mu` is `Π`-periodic and hence `IsAlmostAutomorphic 𝕋 𝕋.mu`. -/
theorem isAlmostAutomorphic_mu (𝕋 : TimeScale) : IsAlmostAutomorphic 𝕋 𝕋.mu := by
  have hper : ∀ (t τ : ℝ), τ ∈ translationPeriods 𝕋 → 𝕋.mu (t + τ) = 𝕋.mu t := by
    intro t τ hτ
    rw [mem_translationPeriods] at hτ
    have hsig : 𝕋.sigma (t + τ) = 𝕋.sigma t + τ := by
      by_cases hex : ∃ s ∈ 𝕋, t < s
      · have hex' : ∃ s ∈ 𝕋, t + τ < s := by
          obtain ⟨s, hs, hts⟩ := hex
          exact ⟨s + τ, (hτ s hs).1, by linarith⟩
        rw [TimeScale.sigma_eq_sInf_of_exists hex, TimeScale.sigma_eq_sInf_of_exists hex']
        have hne : ({s ∈ 𝕋 | t < s} : Set ℝ).Nonempty := by
          obtain ⟨s, hs, hts⟩ := hex; exact ⟨s, hs, hts⟩
        have hne' : ({s ∈ 𝕋 | t + τ < s} : Set ℝ).Nonempty := by
          obtain ⟨s, hs, hts⟩ := hex'; exact ⟨s, hs, hts⟩
        apply le_antisymm
        · rw [← sub_le_iff_le_add]
          refine le_csInf hne ?_
          rintro u ⟨hu, htu⟩
          have hu' : u + τ ∈ 𝕋 := (hτ u hu).1
          have hle : sInf {s ∈ 𝕋 | t + τ < s} ≤ u + τ :=
            csInf_le ⟨t + τ, fun _ hv ↦ hv.2.le⟩ ⟨hu', by linarith⟩
          linarith
        · refine le_csInf hne' ?_
          rintro u ⟨hu, htu⟩
          have hu' : u - τ ∈ 𝕋 := (hτ u hu).2
          have hle : sInf {s ∈ 𝕋 | t < s} ≤ u - τ :=
            csInf_le ⟨t, fun _ hv ↦ hv.2.le⟩ ⟨hu', by linarith⟩
          linarith
      · have hex' : ¬ ∃ s ∈ 𝕋, t + τ < s := by
          rintro ⟨s, hs, hts⟩
          exact hex ⟨s - τ, (hτ s hs).2, by linarith⟩
        rw [TimeScale.sigma_eq_self_of_not_exists hex,
          TimeScale.sigma_eq_self_of_not_exists hex']
    simp only [TimeScale.mu_def, hsig]
    ring
  rw [isAlmostAutomorphic_iff]
  refine ⟨𝕋.isRdContinuous_mu, fun s hs ↦ ⟨id, 𝕋.mu, strictMono_id, ?_, ?_⟩⟩
  · intro t _
    simp [hper t (s _) (hs _)]
  · intro t _
    have hsub : ∀ n, 𝕋.mu (t - s n) = 𝕋.mu t := fun n ↦ by
      rw [sub_eq_add_neg]
      exact hper t (-s n) (neg_mem_translationPeriods (hs n))
    simp [hsub]

/-- Restriction of `TimeScale.IsRdContinuous` from `𝕋` to `𝕋.nonneg hne`. -/
theorem isRdContinuous_nonneg {𝕋 : TimeScale}
    (hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty) {Y : Type*} [TopologicalSpace Y]
    {f : ℝ → Y} (hf : 𝕋.IsRdContinuous f) :
    (𝕋.nonneg hne).IsRdContinuous f := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_rd : 𝕋.IsRightDense t := by
      rw [TimeScale.isRightDense_iff_forall_exists] at ht ⊢
      refine ⟨ht.1.1, fun ε hε ↦ ?_⟩
      obtain ⟨s, hs, hts, hst⟩ := ht.2 ε hε
      exact ⟨s, hs.1, hts, hst⟩
    exact (hf.continuousWithinAt_of_isRightDense ht_rd).mono Set.inter_subset_left
  · have ht_ld : 𝕋.IsLeftDense t := by
      rw [TimeScale.isLeftDense_iff_forall_exists] at ht ⊢
      refine ⟨ht.1.1, fun ε hε ↦ ?_⟩
      obtain ⟨s, hs, hts, hst⟩ := ht.2 ε hε
      exact ⟨s, hs.1, hts, hst⟩
    obtain ⟨l, hl⟩ := hf.exists_tendsto_left_of_isLeftDense ht_ld
    refine ⟨l, hl.mono_left (nhdsWithin_mono t ?_)⟩
    intro s hs
    exact ⟨hs.1.1, hs.2⟩

/-- **Uniqueness of the `AAA(𝕋^+, Y)` decomposition** (`main.tex`, lines 313–315): if `𝕋` is
translation-invariant and `g₁ + φ₁ = g₂ + φ₂` on `𝕋^+` with `g₁, g₂ ∈ AA(𝕋, Y)` and
`φ₁, φ₂ ∈ C_{rd_0}(𝕋^+, Y)`, then `g₁ = g₂` on `𝕋` and `φ₁ = φ₂` on `𝕋^+`. -/
theorem aaa_decomposition_unique {𝕋 : TimeScale} (h𝕋 : IsTranslationInvariant 𝕋)
    {Y : Type*} [NormedAddCommGroup Y] {g₁ g₂ φ₁ φ₂ : ℝ → Y}
    (hg₁ : IsAlmostAutomorphic 𝕋 g₁) (hg₂ : IsAlmostAutomorphic 𝕋 g₂)
    (hφ₁ : IsCrdZero 𝕋 φ₁) (hφ₂ : IsCrdZero 𝕋 φ₂)
    (heq : ∀ s ∈ 𝕋, 0 ≤ s → g₁ s + φ₁ s = g₂ s + φ₂ s) :
    (∀ t ∈ 𝕋, g₁ t = g₂ t) ∧ (∀ t ∈ 𝕋, 0 ≤ t → φ₁ t = φ₂ t) := by
  obtain ⟨τ, hτ, hτ_pos⟩ := exists_pos_translationPeriod_gt h𝕋 0
  let s : ℕ → ℝ := fun n ↦ (n : ℝ) * τ
  have hs_per : ∀ n, s n ∈ translationPeriods 𝕋 := fun n ↦ nsmul_mem_translationPeriods hτ n
  rw [isAlmostAutomorphic_iff] at hg₁ hg₂
  rw [isCrdZero_iff] at hφ₁ hφ₂
  obtain ⟨ψ₁, gbar₁, hψ₁, hf₁, hb₁⟩ := hg₁.2 s hs_per
  obtain ⟨ψ₂, gbar₂, hψ₂, hf₂, hb₂⟩ := hg₂.2 (s ∘ ψ₁) (fun n ↦ hs_per (ψ₁ n))
  let σ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hσ_mono : StrictMono σ := hψ₁.comp hψ₂
  have hσ_top : Tendsto σ atTop atTop := hσ_mono.tendsto_atTop
  have hψ₂_top : Tendsto ψ₂ atTop atTop := hψ₂.tendsto_atTop
  have hs_mem_shift : ∀ (k : ℕ) {u : ℝ}, u ∈ 𝕋 → u + s k ∈ 𝕋 ∧ u - s k ∈ 𝕋 := by
    intro k u hu
    have hk := hs_per k
    rw [mem_translationPeriods] at hk
    exact hk u hu
  have hne : ((𝕋 : Set ℝ) ∩ Set.Ici 0).Nonempty := by
    obtain ⟨t₀, ht₀⟩ := 𝕋.nonempty
    obtain ⟨N, hN⟩ := exists_nat_gt (-t₀ / τ)
    have h0le : 0 ≤ t₀ + (N : ℝ) * τ := by
      have h1 := (div_lt_iff₀ hτ_pos).mp hN
      linarith
    exact ⟨t₀ + s N, (hs_mem_shift N ht₀).1, h0le⟩
  have hφ₁_lim : Tendsto (fun n ↦ ‖φ₁ n‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0) :=
    (hφ₁ hne).2
  have hφ₂_lim : Tendsto (fun n ↦ ‖φ₂ n‖) (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) (𝓝 0) :=
    (hφ₂ hne).2
  have hbar_eq : ∀ u ∈ 𝕋, gbar₁ u = gbar₂ u := by
    intro u hu
    have hu_top : Tendsto (fun n ↦ u + s (σ n)) atTop (atTop ⊓ 𝓟 ((𝕋 : Set ℝ) ∩ Set.Ici 0)) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
      · have hs_top : Tendsto (fun n ↦ s (σ n)) atTop atTop := by
          have : Tendsto (fun n : ℕ ↦ ((σ n : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp hσ_top
          exact (tendsto_mul_const_atTop_of_pos hτ_pos).mpr this
        exact tendsto_const_nhds.add_atTop hs_top
      · obtain ⟨N, hN⟩ := exists_nat_gt (-u / τ)
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨(hs_mem_shift (σ n) hu).1, ?_⟩⟩
        have hn' : (N : ℝ) ≤ (σ n : ℝ) := Nat.cast_le.mpr (hn.trans (hσ_mono.id_le n))
        have h1 : -u < (N : ℝ) * τ := (div_lt_iff₀ hτ_pos).mp hN
        have h2 : (N : ℝ) * τ ≤ (σ n : ℝ) * τ := mul_le_mul_of_nonneg_right hn' hτ_pos.le
        change 0 ≤ u + (σ n : ℝ) * τ
        linarith
    have h1 : Tendsto (fun n ↦ g₁ (u + s (σ n))) atTop (𝓝 (gbar₁ u)) :=
      (hf₁ u hu).comp hψ₂_top
    have h2 : Tendsto (fun n ↦ g₂ (u + s (σ n))) atTop (𝓝 (gbar₂ u)) := hf₂ u hu
    have hφ₁_u : Tendsto (fun n ↦ φ₁ (u + s (σ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hφ₁_lim.comp hu_top)
    have hφ₂_u : Tendsto (fun n ↦ φ₂ (u + s (σ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (hφ₂_lim.comp hu_top)
    have hdiff_lim1 : Tendsto (fun n ↦ g₁ (u + s (σ n)) - g₂ (u + s (σ n))) atTop
        (𝓝 (gbar₁ u - gbar₂ u)) := h1.sub h2
    have hdiff_lim2 : Tendsto (fun n ↦ g₁ (u + s (σ n)) - g₂ (u + s (σ n))) atTop (𝓝 0) := by
      have hev : ∀ᶠ n in atTop,
          g₁ (u + s (σ n)) - g₂ (u + s (σ n)) = φ₂ (u + s (σ n)) - φ₁ (u + s (σ n)) := by
        filter_upwards [hu_top (mem_inf_of_right (mem_principal_self _))] with n hn
        have heqn := heq (u + s (σ n)) hn.1 hn.2
        calc g₁ (u + s (σ n)) - g₂ (u + s (σ n))
            = (g₁ (u + s (σ n)) + φ₁ (u + s (σ n))) -
                (g₂ (u + s (σ n)) + φ₁ (u + s (σ n))) := by abel
          _ = (g₂ (u + s (σ n)) + φ₂ (u + s (σ n))) -
                (g₂ (u + s (σ n)) + φ₁ (u + s (σ n))) := by rw [heqn]
          _ = φ₂ (u + s (σ n)) - φ₁ (u + s (σ n)) := by abel
      have hrhs : Tendsto (fun n ↦ φ₂ (u + s (σ n)) - φ₁ (u + s (σ n))) atTop (𝓝 (0 - 0)) :=
        hφ₂_u.sub hφ₁_u
      rw [sub_zero] at hrhs
      exact hrhs.congr' (hev.mono fun _ h ↦ h.symm)
    exact sub_eq_zero.mp (tendsto_nhds_unique hdiff_lim1 hdiff_lim2)
  have hg_eq : ∀ t ∈ 𝕋, g₁ t = g₂ t := by
    intro t ht
    have hb₁' : Tendsto (fun n ↦ gbar₁ (t - s (σ n))) atTop (𝓝 (g₁ t)) :=
      (hb₁ t ht).comp hψ₂_top
    have hb₂' : Tendsto (fun n ↦ gbar₂ (t - s (σ n))) atTop (𝓝 (g₂ t)) := hb₂ t ht
    have hcongr : Tendsto (fun n ↦ gbar₂ (t - s (σ n))) atTop (𝓝 (g₁ t)) := by
      refine hb₁'.congr fun n ↦ hbar_eq _ (hs_mem_shift (σ n) ht).2
    exact tendsto_nhds_unique hcongr hb₂'
  refine ⟨hg_eq, fun t ht ht0 ↦ ?_⟩
  have heqt := heq t ht ht0
  rw [hg_eq t ht] at heqt
  exact add_left_cancel heqt

/-- **Uniqueness of the `AAA(𝕋^+ × X × Y, Z)` decomposition** (`main.tex`, lines 307–311): if
`𝕋` is translation-invariant and `G₁ + I₁ = G₂ + I₂` on `𝕋^+ × X × Y` with
`G₁, G₂ ∈ AA(𝕋 × X × Y, Z)` and `I₁, I₂ ∈ C_{rd_0}(𝕋^+ × X × Y, Z)`, then `G₁ = G₂` on
`𝕋 × X × Y` and `I₁ = I₂` on `𝕋^+ × X × Y`. -/
theorem aaa3_decomposition_unique {𝕋 : TimeScale} (h𝕋 : IsTranslationInvariant 𝕋)
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup Z]
    {G₁ G₂ I₁ I₂ : ℝ → X → Y → Z}
    (hG₁ : IsAlmostAutomorphic3 𝕋 G₁) (hG₂ : IsAlmostAutomorphic3 𝕋 G₂)
    (hI₁ : IsCrdZero3 𝕋 I₁) (hI₂ : IsCrdZero3 𝕋 I₂)
    (heq : ∀ s ∈ 𝕋, 0 ≤ s → ∀ (x : X) (y : Y), G₁ s x y + I₁ s x y = G₂ s x y + I₂ s x y) :
    (∀ t ∈ 𝕋, ∀ (x : X) (y : Y), G₁ t x y = G₂ t x y) ∧
      (∀ t ∈ 𝕋, 0 ≤ t → ∀ (x : X) (y : Y), I₁ t x y = I₂ t x y) := by
  rw [isAlmostAutomorphic3_iff] at hG₁ hG₂
  rw [isCrdZero3_iff] at hI₁ hI₂
  have hG₁_rd := hG₁.1
  have hG₂_rd := hG₂.1
  rw [isRdContinuous3_iff] at hG₁_rd hG₂_rd
  have hpt : ∀ (x : X) (y : Y),
      (∀ t ∈ 𝕋, G₁ t x y = G₂ t x y) ∧ (∀ t ∈ 𝕋, 0 ≤ t → I₁ t x y = I₂ t x y) := by
    intro x y
    refine aaa_decomposition_unique h𝕋 ?_ ?_ ?_ ?_ (fun s hs hs0 ↦ heq s hs hs0 x y)
    · rw [isAlmostAutomorphic_iff]
      refine ⟨hG₁_rd.2 x y, fun s hs ↦ ?_⟩
      obtain ⟨φ, Gt, hφ, hf, hb⟩ := hG₁.2 s hs
      exact ⟨φ, (fun t ↦ Gt t x y), hφ, fun t ht ↦ hf t ht x y, fun t ht ↦ hb t ht x y⟩
    · rw [isAlmostAutomorphic_iff]
      refine ⟨hG₂_rd.2 x y, fun s hs ↦ ?_⟩
      obtain ⟨φ, Gt, hφ, hf, hb⟩ := hG₂.2 s hs
      exact ⟨φ, (fun t ↦ Gt t x y), hφ, fun t ht ↦ hf t ht x y, fun t ht ↦ hb t ht x y⟩
    · rw [isCrdZero_iff]
      intro hne
      have hI₁_rd := (hI₁ hne).1
      rw [isRdContinuous3_iff] at hI₁_rd
      exact ⟨hI₁_rd.2 x y, (hI₁ hne).2 x y⟩
    · rw [isCrdZero_iff]
      intro hne
      have hI₂_rd := (hI₂ hne).1
      rw [isRdContinuous3_iff] at hI₂_rd
      exact ⟨hI₂_rd.2 x y, (hI₂ hne).2 x y⟩
  exact ⟨fun t ht x y ↦ (hpt x y).1 t ht, fun t ht ht0 x y ↦ (hpt x y).2 t ht ht0⟩

end TranslationPeriodsAndUniqueness

/-! ### 4. The Alternating-Interval Time Scale `P_ab` (`main.tex:793–827`) -/

section ExamplePab

/-- The alternating-interval time scale
`ℙ_{a,b} = ⋃ k : ℕ, [k * (a + b), k * (a + b) + a]` (`main.tex`, line 794). -/
def P_ab (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : TimeScale where
  carrier := ⋃ k : ℕ, Set.Icc ((k : ℝ) * (a + b)) ((k : ℝ) * (a + b) + a)
  nonempty' := ⟨0, Set.mem_iUnion.mpr ⟨0, by simp [ha.le]⟩⟩
  isClosed' := by
    refine LocallyFinite.isClosed_iUnion ?_ (fun _ ↦ isClosed_Icc)
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt ((x + 1) / (a + b))
    have hab : 0 < a + b := add_pos ha hb
    have hNx : x + 1 < (N : ℝ) * (a + b) := (div_lt_iff₀ hab).mp hN
    refine ⟨Set.Ioo (x - 1) (x + 1), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
    refine (Finset.finite_toSet (Finset.range N)).subset ?_
    rintro k ⟨y, hyU, hyI⟩
    dsimp only at hyU
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hk
    push Not at hk
    have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hleft : (N : ℝ) * (a + b) ≤ (k : ℝ) * (a + b) :=
      mul_le_mul_of_nonneg_right hkN hab.le
    linarith [hyU.1, hyI.2, hNx, hleft]

/-- Definitional expansion of `P_ab`. -/
theorem P_ab_def (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (P_ab a b ha hb : Set ℝ) =
      ⋃ k : ℕ, Set.Icc ((k : ℝ) * (a + b)) ((k : ℝ) * (a + b) + a) := by
  rw [P_ab]
  rfl

/-- Membership characterization for `P_ab`. -/
@[simp]
theorem mem_P_ab {a b : ℝ} {ha : 0 < a} {hb : 0 < b} {s : ℝ} :
    s ∈ P_ab a b ha hb ↔
      ∃ k : ℕ, (k : ℝ) * (a + b) ≤ s ∧ s ≤ (k : ℝ) * (a + b) + a := by
  rw [← SetLike.mem_coe, P_ab_def]
  simp only [Set.mem_iUnion, Set.mem_Icc]

/-- `0 ∈ P_ab a b ha hb` (`main.tex`, line 795). -/
theorem zero_mem_P_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (0 : ℝ) ∈ P_ab a b ha hb :=
  mem_P_ab.mpr ⟨0, by simp [ha.le]⟩

/-- Every element of `P_ab a b ha hb` is nonnegative. -/
theorem nonneg_of_mem_P_ab {a b : ℝ} {ha : 0 < a} {hb : 0 < b} {s : ℝ}
    (hs : s ∈ P_ab a b ha hb) : 0 ≤ s := by
  obtain ⟨k, hk, _⟩ := mem_P_ab.mp hs
  have hab : 0 ≤ a + b := (add_pos ha hb).le
  exact (mul_nonneg (Nat.cast_nonneg k) hab).trans hk

/-- Forward shift invariance of `P_ab`: if `s ∈ P_ab a b`, then `s + (a + b) ∈ P_ab a b`. -/
theorem P_ab_shift_forward {a b : ℝ} {ha : 0 < a} {hb : 0 < b} {s : ℝ}
    (hs : s ∈ P_ab a b ha hb) : s + (a + b) ∈ P_ab a b ha hb := by
  obtain ⟨k, hk1, hk2⟩ := mem_P_ab.mp hs
  refine mem_P_ab.mpr ⟨k + 1, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- The translation-period set of the unilateral `P_ab` is `{0}` (`main.tex:795` misstates that
`P_ab` is translation-invariant; only forward shifts `s + (a + b)` remain in `P_ab`). -/
theorem translationPeriods_P_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    translationPeriods (P_ab a b ha hb) = {0} := by
  ext τ
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hτ ↦ ?_, fun hτ ↦ hτ ▸ zero_mem_translationPeriods _⟩
  rw [mem_translationPeriods] at hτ
  have hmem := hτ 0 (zero_mem_P_ab ha hb)
  rw [zero_add, zero_sub] at hmem
  have hpos : 0 ≤ τ := nonneg_of_mem_P_ab hmem.1
  have hneg : 0 ≤ -τ := nonneg_of_mem_P_ab hmem.2
  linarith

/-- **Disproof of `main.tex:795`**: `P_ab a b` is NOT translation-invariant. -/
theorem not_isTranslationInvariant_P_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ IsTranslationInvariant (P_ab a b ha hb) := by
  rw [isTranslationInvariant_iff]
  rintro ⟨τ, hτ, hne⟩
  have hτ0 : τ ∈ ({0} : Set ℝ) := by
    rw [← translationPeriods_P_ab ha hb]
    exact hτ
  exact hne (Set.mem_singleton_iff.mp hτ0)

/-- `P_ab a b` is NOT symmetric (`-(a + b) ∉ P_ab`). -/
theorem not_isSymmetricTimeScale_P_ab {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ¬ IsSymmetricTimeScale (P_ab a b ha hb) := by
  rw [isSymmetricTimeScale_iff]
  intro hsym
  have h1 : a + b ∈ P_ab a b ha hb := by
    have h0 := zero_mem_P_ab ha hb
    simpa using P_ab_shift_forward h0
  have h2 : 0 ≤ -(a + b) := nonneg_of_mem_P_ab (hsym h1)
  linarith [add_pos ha hb]

/-- The nonlinear forcing function `F` from the example in `main.tex:804`. -/
noncomputable def exampleF (𝕋 : TimeScale) (α α₁ α₂ s₀ : ℝ) (s x y : ℝ) : ℝ :=
  α₁ * Real.sin (1 / (2 + Real.cos s + Real.cos (Real.sqrt 2 * s))) * (Real.sin x + y) +
    α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀

/-- Definitional expansion of `exampleF`. -/
theorem exampleF_def (𝕋 : TimeScale) (α α₁ α₂ s₀ : ℝ) :
    exampleF 𝕋 α α₁ α₂ s₀ = fun s x y ↦
      α₁ * Real.sin (1 / (2 + Real.cos s + Real.cos (Real.sqrt 2 * s))) * (Real.sin x + y) +
        α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀ := by
  funext s x y
  rw [exampleF]

/-- Evaluation lemma for `exampleF`. -/
@[simp]
theorem exampleF_apply (𝕋 : TimeScale) (α α₁ α₂ s₀ s x y : ℝ) :
    exampleF 𝕋 α α₁ α₂ s₀ s x y =
      α₁ * Real.sin (1 / (2 + Real.cos s + Real.cos (Real.sqrt 2 * s))) * (Real.sin x + y) +
        α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) s s₀ := by
  rw [exampleF_def]

/-- The integral kernel `H` from the example in `main.tex:805`. -/
noncomputable def exampleH (s t y : ℝ) : ℝ :=
  Real.sin s * Real.cos t + Real.sin y + Real.cos y

/-- Definitional expansion of `exampleH`. -/
theorem exampleH_def :
    exampleH = fun s t y ↦ Real.sin s * Real.cos t + Real.sin y + Real.cos y := by
  funext s t y
  rw [exampleH]

/-- Evaluation lemma for `exampleH`. -/
@[simp]
theorem exampleH_apply (s t y : ℝ) :
    exampleH s t y = Real.sin s * Real.cos t + Real.sin y + Real.cos y := by
  rw [exampleH_def]

/-- **Disproof that `M_F < ∞` holds for `exampleF` (`main.tex:804`)**: whenever `0 ∈ 𝕋`
and `α₁ ≠ 0`, `exampleF` is unbounded in its third argument at `s = 0, x = 0`, so
`¬ IsF0BoundedOn (tsIci 𝕋 0) (exampleF 𝕋 α α₁ α₂ s₀)` (in particular on `P_ab`). -/
theorem example_F_not_isF0BoundedOn {𝕋 : TimeScale} (h0 : (0 : ℝ) ∈ 𝕋)
    {α α₁ α₂ s₀ : ℝ} (hα₁ : α₁ ≠ 0) :
    ¬ IsF0BoundedOn (tsIci 𝕋 0) (exampleF 𝕋 α α₁ α₂ s₀) := by
  rw [isF0BoundedOn_iff]
  rintro ⟨C, hC⟩
  have h0_mem : (0 : ℝ) ∈ tsIci 𝕋 0 := mem_tsIci.mpr ⟨le_rfl, h0⟩
  have hsin_pos : 0 < Real.sin (1 / 4 : ℝ) :=
    Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  let c : ℝ := α₁ * Real.sin (1 / 4 : ℝ)
  have hc_ne : c ≠ 0 := mul_ne_zero hα₁ hsin_pos.ne'
  let d : ℝ := α₂ * 𝕋.timeScaleExp (𝕋.circleNeg (fun _ ↦ α)) 0 s₀
  let z : ℝ := (|C| + |d| + 1) / c
  have hval : exampleF 𝕋 α α₁ α₂ s₀ 0 0 z = c * z + d := by
    simp only [exampleF_apply, Real.cos_zero, mul_zero, Real.sin_zero, zero_add]
    have hfour : (1 : ℝ) / (2 + 1 + 1) = (1 / 4 : ℝ) := by norm_num
    rw [hfour]
  have hmul : c * z = |C| + |d| + 1 := mul_div_cancel₀ _ hc_ne
  have hle : |c * z + d| ≤ C := by
    have hr := hC ⟨0, h0_mem, z, rfl⟩
    rwa [hval, Real.norm_eq_abs] at hr
  have htri : |c * z| - |d| ≤ |c * z + d| := by
    have := abs_sub_abs_le_abs_sub (c * z) (-d)
    simpa [abs_neg, sub_neg_eq_add] using this
  have hcz_abs : |c * z| = |C| + |d| + 1 := by
    rw [hmul, abs_of_nonneg (by positivity)]
  linarith [le_abs_self C]

end ExamplePab

end Papers.arxiv_2404_11616
