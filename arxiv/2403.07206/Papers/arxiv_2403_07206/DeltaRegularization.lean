module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.NonstandardDelta
import Mathlib.Order.Filter.FilterProduct

/-!
# Section 4, Theorem 4.2(iii)–(v) and Section 5, Definition 5.1: Cutoff and Distribution Embedding

This module formalizes Section 4, Theorem 4.2(iii)–(v)
and Section 5, Definition 5.1 of
Todor D. Todorov, *Non-Standard Version of Egorov Algebra of Generalized Functions*
(`arXiv:2403.07206v1`).
-/
public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Convolution Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Section 4, Lemma 4.1: Non-Standard Delta-Function -/

/-- Theorem 4.2(iii): For $d \ge 1$, the support radius
$\rho$ of a non-standard delta-function $\Delta$ is strictly positive in ${}^*\mathbb{R}$. -/
theorem deltaSupportRadius_pos [NeZero d]
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    0 < deltaSupportRadius U Δ := by
  have hint := hΔ.integral_cont_eq (ContinuousMap.const (EucSpace d) (1 : ℂ))
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    rw [deltaSupportRadius_coe]
    change ((fun _ : I ↦ (0 : ℝ)) : StarReal U) < ((fun i ↦ stdSupportRadius (ψ i)) : StarReal U)
    rw [Filter.Germ.coe_lt]
    rw [starTestIntegralCont_coe] at hint
    filter_upwards [Filter.Germ.coe_eq.mp hint] with i hi
    exact stdSupportRadius_pos_of_integral_one (by simpa using hi)

/-- Theorem 4.2(iii): The support radius $\rho$ of a
non-standard delta-function $\Delta$ is infinitesimal in ${}^*\mathbb{R}$. -/
theorem deltaSupportRadius_isInfinitesimal
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    IsInfinitesimalReal U (deltaSupportRadius U Δ) := by
  by_cases hpos : 0 < deltaSupportRadius U Δ
  · induction Δ using Filter.Germ.inductionOn with | h ψ =>
      rw [deltaSupportRadius_coe] at hpos ⊢
      have hr_pos : ∀ᶠ i in (U : Filter I), 0 < stdSupportRadius (ψ i) :=
        Filter.Germ.coe_lt.mp hpos
      have hex : ∀ᶠ i in (U : Filter I), ∃ x : EucSpace d,
          ψ i x ≠ 0 ∧ stdSupportRadius (ψ i) / 2 < ‖x‖ := by
        filter_upwards [hr_pos] with i hi
        have hne : ((fun x : EucSpace d ↦ ‖x‖) ''
            Function.support (ψ i : EucSpace d → ℂ)).Nonempty := by
          by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
          exact hi.ne' (by simp [stdSupportRadius_def, hemp])
        rcases exists_lt_of_lt_csSup hne (half_lt_self hi) with ⟨_, ⟨x, hx, rfl⟩, hlt⟩
        exact ⟨x, hx, hlt⟩
      let x : I → EucSpace d := fun i ↦
        Classical.epsilon (fun y : EucSpace d ↦ ψ i y ≠ 0 ∧ stdSupportRadius (ψ i) / 2 < ‖y‖)
      have hx_spec : ∀ᶠ i in (U : Filter I),
          ψ i (x i) ≠ 0 ∧ stdSupportRadius (ψ i) / 2 < ‖x i‖ :=
        hex.mono fun _ hi ↦ Classical.epsilon_spec hi
      have hval_ne : starTestEval U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d)))
          (x : StarEuc U d) ≠ 0 := fun hzero ↦ by
        have hfalse : ∀ᶠ _ : I in (U : Filter I), False := by
          filter_upwards [hx_spec, Filter.Germ.coe_eq.mp hzero] with i hi hzi; exact hi.1 hzi
        exact absurd (Filter.eventually_false_iff_eq_bot.mp hfalse) U.neBot.ne
      have hinf_vec : IsInfinitesimalVec U (x : StarEuc U d) := by
        by_contra hnot; exact hval_ne (hΔ.vanishes_of_not_infinitesimal (x : StarEuc U d) hnot)
      have hinf_norm :=
        (isInfinitesimalVec_iff_isInfinitesimalReal_starNorm U (x : StarEuc U d)).mp hinf_vec
      rw [isInfinitesimalReal_iff, starNorm_coe, U.coe_mem_monadSet_iff_tendsto_nhds] at hinf_norm
      rw [isInfinitesimalReal_iff, U.coe_mem_monadSet_iff_tendsto_nhds]
      have h2 : Tendsto (fun i ↦ 2 * ‖x i‖) (U : Filter I) (𝓝 0) := by
        simpa using hinf_norm.const_mul 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Filter.Eventually.of_forall fun i ↦ stdSupportRadius_nonneg (ψ i)) ?_
      filter_upwards [hx_spec] with i hi; linarith [hi.2]
  · induction Δ using Filter.Germ.inductionOn with | h ψ =>
      rw [deltaSupportRadius_coe] at hpos ⊢
      have hzero : ((fun i ↦ stdSupportRadius (ψ i)) : StarReal U) = 0 := by
        refine le_antisymm ?_ ?_
        · exact le_of_not_gt hpos
        · change ((fun _ : I ↦ (0 : ℝ)) : StarReal U) ≤
              ((fun i ↦ stdSupportRadius (ψ i)) : StarReal U)
          rw [Filter.Germ.coe_le]
          exact Filter.Eventually.of_forall fun i ↦ stdSupportRadius_nonneg (ψ i)
      rw [hzero, isInfinitesimalReal_iff]
      exact U.const_mem_monadSet (0 : ℝ)

/-- Standard inner approximation set $\Omega_r$ (Lemma 4.1). -/
def stdInnerApproxSet (Ω : Opens (EucSpace d)) (r : ℝ) : Set (EucSpace d) :=
  {x : EucSpace d | x ∈ Ω ∧ (∀ y ∈ frontier (Ω : Set (EucSpace d)), r ≤ ‖x - y‖) ∧ ‖x‖ ≤ 1 / r}

theorem stdInnerApproxSet_def (Ω : Opens (EucSpace d)) (r : ℝ) : stdInnerApproxSet Ω r =
    {x : EucSpace d | x ∈ Ω ∧ (∀ y ∈ frontier (Ω : Set (EucSpace d)), r ≤ ‖x - y‖) ∧
      ‖x‖ ≤ 1 / r} := by rfl

@[simp] theorem mem_stdInnerApproxSet_iff {Ω : Opens (EucSpace d)} {r : ℝ} {x : EucSpace d} :
    x ∈ stdInnerApproxSet Ω r ↔
      x ∈ Ω ∧ (∀ y ∈ frontier (Ω : Set (EucSpace d)), r ≤ ‖x - y‖) ∧ ‖x‖ ≤ 1 / r := Iff.rfl

theorem mem_stdInnerApproxSet_iff_infEdist {Ω : Opens (EucSpace d)} {r : ℝ} {x : EucSpace d} :
    x ∈ stdInnerApproxSet Ω r ↔
      x ∈ Ω ∧ ENNReal.ofReal r ≤ Metric.infEDist x (frontier (Ω : Set (EucSpace d))) ∧
        ‖x‖ ≤ 1 / r := by
  simp only [mem_stdInnerApproxSet_iff, Metric.le_infEDist, edist_dist, dist_eq_norm,
    ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]

theorem stdInnerApproxSet_subset_open (Ω : Opens (EucSpace d)) (r : ℝ) :
    stdInnerApproxSet Ω r ⊆ Ω := fun _ hx ↦ hx.1

theorem stdInnerApproxSet_subset_closedBall (Ω : Opens (EucSpace d)) (r : ℝ) :
    stdInnerApproxSet Ω r ⊆ Metric.closedBall 0 (1 / r) :=
  fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.2

theorem stdInnerApproxSet_anti (Ω : Opens (EucSpace d)) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) : stdInnerApproxSet Ω r₂ ⊆ stdInnerApproxSet Ω r₁ :=
  fun _ ⟨hxΩ, hfr, hnorm⟩ ↦
    ⟨hxΩ, fun y hy ↦ hle.trans (hfr y hy), hnorm.trans (one_div_le_one_div_of_le hr₁ hle)⟩

theorem isClosed_stdInnerApproxSet (Ω : Opens (EucSpace d)) {r : ℝ} (hr : 0 < r) :
    IsClosed (stdInnerApproxSet Ω r) := by
  let S : Set (EucSpace d) :=
    (⋂ y ∈ frontier (Ω : Set (EucSpace d)), {x : EucSpace d | r ≤ ‖x - y‖}) ∩
      {x : EucSpace d | ‖x‖ ≤ 1 / r}
  have hS : IsClosed S :=
    (isClosed_biInter fun y _ ↦
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_norm continuous_const)
  have heq : stdInnerApproxSet Ω r = closure (Ω : Set (EucSpace d)) ∩ S := by
    ext x; simp only [stdInnerApproxSet, S, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun ⟨hxΩ, hfr, hnorm⟩ ↦ ⟨subset_closure hxΩ, hfr, hnorm⟩,
      fun ⟨hxcl, hfr, hnorm⟩ ↦ ⟨?_, hfr, hnorm⟩⟩
    by_contra hxΩ
    have hxfr : x ∈ frontier (Ω : Set (EucSpace d)) := by
      rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hxcl, hxΩ⟩
    have hle := hfr x hxfr; rw [sub_self, norm_zero] at hle; exact hr.not_ge hle
  rw [heq]; exact isClosed_closure.inter hS

theorem isCompact_stdInnerApproxSet (Ω : Opens (EucSpace d)) {r : ℝ} (hr : 0 < r) :
    IsCompact (stdInnerApproxSet Ω r) :=
  (isCompact_closedBall (0 : EucSpace d) (1 / r)).of_isClosed_subset
    (isClosed_stdInnerApproxSet Ω hr) (stdInnerApproxSet_subset_closedBall Ω r)

theorem measurableSet_stdInnerApproxSet (Ω : Opens (EucSpace d)) {r : ℝ} (hr : 0 < r) :
    MeasurableSet (stdInnerApproxSet Ω r) := (isClosed_stdInnerApproxSet Ω hr).measurableSet

private theorem ball_subset_open_of_forall_frontier_le (Ω : Opens (EucSpace d))
    {x : EucSpace d} {R : ℝ} (hx : x ∈ Ω)
    (hfr : ∀ y ∈ frontier (Ω : Set (EucSpace d)), R ≤ ‖x - y‖) : Metric.ball x R ⊆ Ω := by
  intro z hz
  have hR : 0 < R := dist_nonneg.trans_lt (Metric.mem_ball.mp hz)
  have hsub : Metric.ball x R ⊆
      (Ω : Set (EucSpace d)) ∪ (closure (Ω : Set (EucSpace d)))ᶜ := fun y hy ↦ by
    by_cases hyΩ : y ∈ (Ω : Set (EucSpace d))
    · exact Or.inl hyΩ
    · refine Or.inr fun hycl ↦ ?_
      have hyfr : y ∈ frontier (Ω : Set (EucSpace d)) := by
        rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hycl, hyΩ⟩
      have hlt : ‖x - y‖ < R := by simpa [Metric.mem_ball, dist_eq_norm'] using hy
      exact hlt.not_ge (hfr y hyfr)
  rcases (convex_ball x R).isPreconnected.subset_or_subset Ω.isOpen isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub with h | h
  · exact h hz
  · exact (h (Metric.mem_ball_self hR) (subset_closure hx)).elim

private theorem mem_stdInnerApproxSet_two_of_three (Ω : Opens (EucSpace d)) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 4) {x y : EucSpace d}
    (hy : y ∈ stdInnerApproxSet Ω (3 * r)) (hxy : ‖x - y‖ ≤ r) :
    x ∈ stdInnerApproxSet Ω (2 * r) := by
  rcases hy with ⟨hyΩ, hyfr, hynorm⟩
  refine ⟨ball_subset_open_of_forall_frontier_le Ω hyΩ hyfr
    (by rw [Metric.mem_ball, dist_eq_norm]; linarith), fun w hw ↦ ?_, ?_⟩
  · have h3 : 3 * r ≤ ‖y - w‖ := hyfr w hw
    have htri : ‖y - w‖ ≤ ‖x - y‖ + ‖x - w‖ := by
      simpa [norm_sub_rev] using norm_add_le (y - x) (x - w)
    linarith
  · have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa using norm_add_le y (x - y)
    have hdiff : 1 / (2 * r) - 1 / (3 * r) = 1 / (6 * r) := by field_simp; ring
    have hr6 : r ≤ 1 / (6 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith

private theorem mem_stdInnerApproxSet_three_of_four (Ω : Opens (EucSpace d)) {r : ℝ}
    (hr₀ : 0 < r) (hr₁ : r ≤ 1 / 4) {x y : EucSpace d}
    (hx : x ∈ stdInnerApproxSet Ω (4 * r)) (hxy : ‖x - y‖ ≤ r) :
    y ∈ stdInnerApproxSet Ω (3 * r) := by
  rcases hx with ⟨hxΩ, hxfr, hxnorm⟩
  refine ⟨ball_subset_open_of_forall_frontier_le Ω hxΩ hxfr
    (by rw [Metric.mem_ball, dist_eq_norm']; linarith), fun w hw ↦ ?_, ?_⟩
  · have h4 : 4 * r ≤ ‖x - w‖ := hxfr w hw
    have htri : ‖x - w‖ ≤ ‖x - y‖ + ‖y - w‖ := by simpa using norm_add_le (x - y) (y - w)
    linarith
  · have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by simpa [norm_sub_rev] using norm_add_le x (y - x)
    have hdiff : 1 / (3 * r) - 1 / (4 * r) = 1 / (12 * r) := by field_simp; ring
    have hr12 : r ≤ 1 / (12 * r) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith

/-- Non-standard internal set representing $\Omega_\varepsilon$ (Lemma 4.1). -/
def innerApproxInternalSet (Ω : Opens (EucSpace d)) (ε : StarReal U) :
    U.InternalSet (EucSpace d) := ε.map (stdInnerApproxSet Ω)

theorem innerApproxInternalSet_def (Ω : Opens (EucSpace d)) (ε : StarReal U) :
    innerApproxInternalSet U Ω ε = ε.map (stdInnerApproxSet Ω) := by rfl

/-- Non-standard inner approximation subset $\Omega_\varepsilon \subseteq {}^*\mathbb{R}^d$
(Lemma 4.1). -/
def innerApproxSet (Ω : Opens (EucSpace d)) (ε : StarReal U) : Set (StarEuc U d) :=
  Ultrafilter.InternalSet.toSet U (innerApproxInternalSet U Ω ε)

theorem innerApproxSet_def (Ω : Opens (EucSpace d)) (ε : StarReal U) :
    innerApproxSet U Ω ε = Ultrafilter.InternalSet.toSet U (innerApproxInternalSet U Ω ε) := by rfl

@[simp] theorem mem_innerApproxSet_coe (Ω : Opens (EucSpace d)) (r : I → ℝ) (x : I → EucSpace d) :
    (x : StarEuc U d) ∈ innerApproxSet U Ω (r : StarReal U) ↔
      ∀ᶠ i in (U : Filter I), x i ∈ stdInnerApproxSet Ω (r i) := by
  rw [innerApproxSet_def, innerApproxInternalSet_def, Ultrafilter.InternalSet.mem_toSet_iff]
  exact U.internalMem_coe

theorem innerApproxSet_subset_starOpen (Ω : Opens (EucSpace d)) (ε : StarReal U) :
    innerApproxSet U Ω ε ⊆ starOpen U Ω := by
  induction ε using Filter.Germ.inductionOn with | h r =>
  intro ξ hξ; induction ξ using Filter.Germ.inductionOn with | h x =>
    rw [mem_innerApproxSet_coe] at hξ; rw [mem_starOpen_iff, U.coe_mem_starSet]
    exact hξ.mono fun _ hi ↦ hi.1

theorem innerApproxSet_anti (Ω : Opens (EucSpace d)) {ε₁ ε₂ : StarReal U}
    (hpos : 0 < ε₁) (hle : ε₁ ≤ ε₂) : innerApproxSet U Ω ε₂ ⊆ innerApproxSet U Ω ε₁ := by
  induction ε₁ using Filter.Germ.inductionOn with | h r₁ =>
  induction ε₂ using Filter.Germ.inductionOn with | h r₂ =>
    intro ξ hξ; induction ξ using Filter.Germ.inductionOn with | h x =>
      rw [mem_innerApproxSet_coe] at hξ ⊢
      filter_upwards [Filter.Germ.coe_lt.mp hpos, Filter.Germ.coe_le.mp hle, hξ] with
        i hi₁ hi₁₂ hxi
      exact stdInnerApproxSet_anti Ω hi₁ hi₁₂ hxi

theorem nearstandardSet_subset_innerApproxSet (Ω : Opens (EucSpace d)) {ε : StarReal U}
    (hpos : 0 < ε) (hinf : IsInfinitesimalReal U ε) :
    nearstandardSet U (Ω : Set (EucSpace d)) ⊆ innerApproxSet U Ω ε := by
  induction ε using Filter.Germ.inductionOn with | h r =>
    have hr_pos : ∀ᶠ i in (U : Filter I), 0 < r i := Filter.Germ.coe_lt.mp hpos
    rw [isInfinitesimalReal_iff, U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
    intro ξ hξ
    rcases (mem_nearstandardSet_iff U).mp hξ with ⟨x₀, hx₀Ω, hmon⟩
    rcases Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀Ω with ⟨δ, hδ, hball⟩
    let r₀ : ℝ := min (δ / 2) (1 / (‖x₀‖ + δ / 2 + 1))
    have hr₀_pos : 0 < r₀ :=
      lt_min (half_pos hδ) (by have : 0 ≤ ‖x₀‖ := norm_nonneg x₀; positivity)
    have hr_lt : ∀ᶠ i in (U : Filter I), r i < r₀ :=
      (hinf.eventually (Metric.ball_mem_nhds 0 hr₀_pos)).mono fun i hi ↦
        (le_abs_self (r i)).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hi)
    have hξ_ball : ξ ∈ U.starSet (Metric.ball x₀ (δ / 2)) :=
      Metric.isOpen_ball.monadSet_subset_starSet U (Metric.mem_ball_self (half_pos hδ)) hmon
    induction ξ using Filter.Germ.inductionOn with | h x =>
      rw [mem_innerApproxSet_coe]
      filter_upwards [hr_pos, hr_lt, (U.coe_mem_starSet x).mp hξ_ball] with i hri_pos hri_lt hxi
      have hxi_Ω : x i ∈ Ω := hball (Metric.ball_subset_ball (half_lt_self hδ).le hxi)
      have hxi_dist : ‖x i - x₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hxi
      refine ⟨hxi_Ω, fun y hy ↦ ?_, ?_⟩
      · have hy_not_ball : y ∉ Metric.ball x₀ δ := fun hyb ↦ by
          have : y ∈ (Ω : Set (EucSpace d)) ∩ frontier (Ω : Set (EucSpace d)) := ⟨hball hyb, hy⟩
          rw [Ω.isOpen.inter_frontier_eq] at this; exact this
        have hδ_le : δ ≤ ‖x₀ - y‖ := by simpa [Metric.mem_ball, dist_eq_norm'] using hy_not_ball
        have htri : ‖x₀ - y‖ ≤ ‖x i - x₀‖ + ‖x i - y‖ := by
          simpa [norm_sub_rev] using norm_add_le (x₀ - x i) (x i - y)
        have hr₀_le : r₀ ≤ δ / 2 := min_le_left _ _
        linarith
      · have htri : ‖x i‖ ≤ ‖x₀‖ + ‖x i - x₀‖ := by simpa using norm_add_le x₀ (x i - x₀)
        have hr₀_le : r i ≤ 1 / (‖x₀‖ + δ / 2 + 1) := hri_lt.le.trans (min_le_right _ _)
        have hinv : ‖x₀‖ + δ / 2 + 1 ≤ 1 / r i := by
          simpa using one_div_le_one_div_of_le hri_pos hr₀_le
        linarith

private theorem mul_const_pos_and_infinitesimal {c : ℝ} (hc : 0 < c)
    {ε : StarReal U} (hpos : 0 < ε) (hinf : IsInfinitesimalReal U ε) :
    0 < (c : StarReal U) * ε ∧ IsInfinitesimalReal U ((c : StarReal U) * ε) := by
  induction ε using Filter.Germ.inductionOn with | h r =>
    constructor
    · change ((fun _ : I ↦ (0 : ℝ)) : StarReal U) < ((fun i ↦ c * r i) : StarReal U)
      rw [Filter.Germ.coe_lt]
      filter_upwards [Filter.Germ.coe_lt.mp hpos] with i hi; exact mul_pos hc hi
    · rw [isInfinitesimalReal_iff, U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
      rw [isInfinitesimalReal_iff]
      change ((fun i ↦ c * r i) : StarReal U) ∈ U.monadSet 0
      rw [U.coe_mem_monadSet_iff_tendsto_nhds]; simpa using hinf.const_mul c

/-- Theorem 4.2(iii):
$\mu(\Omega) \subseteq \Omega_{2\rho} \subseteq \Omega_\rho \subseteq {}^*\Omega$ ($d \ge 1$). -/
theorem nearstandardSet_subset_innerApprox_two_rho [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    nearstandardSet U (Ω : Set (EucSpace d)) ⊆ innerApproxSet U Ω (2 * deltaSupportRadius U Δ) ∧
      innerApproxSet U Ω (2 * deltaSupportRadius U Δ) ⊆
        innerApproxSet U Ω (deltaSupportRadius U Δ) ∧
      innerApproxSet U Ω (deltaSupportRadius U Δ) ⊆ starOpen U Ω := by
  have hpos : 0 < deltaSupportRadius U Δ := deltaSupportRadius_pos U hΔ
  have h2 := mul_const_pos_and_infinitesimal U (c := 2) zero_lt_two hpos
    (deltaSupportRadius_isInfinitesimal U hΔ)
  have h2le : deltaSupportRadius U Δ ≤ 2 * deltaSupportRadius U Δ := by
    induction Δ using Filter.Germ.inductionOn with | h ψ =>
      rw [deltaSupportRadius_coe] at hpos ⊢
      change ((fun i ↦ stdSupportRadius (ψ i)) : StarReal U) ≤
        ((fun i ↦ 2 * stdSupportRadius (ψ i)) : StarReal U)
      rw [Filter.Germ.coe_le]; filter_upwards [Filter.Germ.coe_lt.mp hpos] with i hi; linarith
  exact ⟨nearstandardSet_subset_innerApproxSet U Ω h2.1 h2.2,
    innerApproxSet_anti U Ω hpos h2le, innerApproxSet_subset_starOpen U Ω (deltaSupportRadius U Δ)⟩

/-- Theorem 4.2(iii): Strict inclusion
$\Omega_{2\rho} \subset \Omega_\rho$ whenever $\Omega$ is nonempty ($d \ge 1$). -/
theorem innerApproxSet_two_rho_ssubset_rho [NeZero d] (Ω : Opens (EucSpace d))
    (hΩ : (Ω : Set (EucSpace d)).Nonempty)
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    innerApproxSet U Ω (2 * deltaSupportRadius U Δ) ⊂
      innerApproxSet U Ω (deltaSupportRadius U Δ) := by
  rw [Set.ssubset_iff_of_subset (nearstandardSet_subset_innerApprox_two_rho U Ω hΔ).2.1]
  have hpos : 0 < deltaSupportRadius U Δ := deltaSupportRadius_pos U hΔ
  have hinf := deltaSupportRadius_isInfinitesimal U hΔ
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    rw [deltaSupportRadius_coe] at hpos hinf
    have hr_pos : ∀ᶠ i in (U : Filter I), 0 < stdSupportRadius (ψ i) :=
      Filter.Germ.coe_lt.mp hpos
    rw [isInfinitesimalReal_iff, U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
    by_cases hfr : (frontier (Ω : Set (EucSpace d))).Nonempty
    · rcases hΩ with ⟨x₀, hx₀⟩
      rcases hfr with ⟨w₀, hw₀⟩
      let K : Set (EucSpace d) :=
        frontier (Ω : Set (EucSpace d)) ∩ Metric.closedBall x₀ (dist x₀ w₀)
      have hK_cpt : IsCompact K := (isCompact_closedBall _ _).inter_left isClosed_frontier
      have hw₀K : w₀ ∈ K := ⟨hw₀, by simp [Metric.mem_closedBall, dist_comm]⟩
      rcases hK_cpt.exists_isMinOn ⟨w₀, hw₀K⟩
          (continuous_const.dist continuous_id).continuousOn with ⟨y₀, hy₀K, hy₀_min⟩
      have hy₀_fr : y₀ ∈ frontier (Ω : Set (EucSpace d)) := hy₀K.1
      have hmin : ∀ y ∈ frontier (Ω : Set (EucSpace d)), ‖x₀ - y₀‖ ≤ ‖x₀ - y‖ := fun y hy ↦ by
        by_cases hyK : y ∈ K
        · simpa [dist_eq_norm] using hy₀_min hyK
        · have hy_out : dist x₀ w₀ < dist x₀ y := by
            by_contra hle; exact hyK ⟨hy, by simpa [Metric.mem_closedBall, dist_comm] using hle⟩
          have hy₀w₀ : dist x₀ y₀ ≤ dist x₀ w₀ := hy₀_min hw₀K
          simpa [dist_eq_norm] using hy₀w₀.trans hy_out.le
      have hD_pos : 0 < ‖x₀ - y₀‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        rintro rfl
        have hbad : x₀ ∈ (Ω : Set (EucSpace d)) ∩ frontier (Ω : Set (EucSpace d)) := ⟨hx₀, hy₀_fr⟩
        rwa [Ω.isOpen.inter_frontier_eq] at hbad
      let D : ℝ := ‖x₀ - y₀‖
      have hD_ne : D ≠ 0 := hD_pos.ne'
      let c : ℝ := min (D / 3) (1 / (‖x₀‖ + D + 1))
      have hc_pos : 0 < c :=
        lt_min (by positivity) (by have : 0 ≤ ‖x₀‖ := norm_nonneg x₀; positivity)
      have hrc : ∀ᶠ i in (U : Filter I), stdSupportRadius (ψ i) < c :=
        (hinf.eventually (Metric.ball_mem_nhds 0 hc_pos)).mono fun i hi ↦
          (le_abs_self _).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hi)
      let z : I → EucSpace d := fun i ↦
        x₀ + (1 - (3 * stdSupportRadius (ψ i)) / (2 * D)) • (y₀ - x₀)
      refine ⟨(z : StarEuc U d), ?_, ?_⟩
      · change (z : StarEuc U d) ∈
          innerApproxSet U Ω (((fun i ↦ stdSupportRadius (ψ i)) : I → ℝ) : StarReal U)
        rw [mem_innerApproxSet_coe]
        filter_upwards [hr_pos, hrc] with i hri_pos hri_lt
        have h3D : 3 * stdSupportRadius (ψ i) < D := by
          have : stdSupportRadius (ψ i) < D / 3 := hri_lt.trans_le (min_le_left _ _)
          linarith
        let t : ℝ := (3 * stdSupportRadius (ψ i)) / (2 * D)
        have ht_pos : 0 < t := by positivity
        have ht_lt : t < 1 := by
          dsimp [t]; rw [div_lt_one (by positivity)]; linarith
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt
        have hzx : z i - x₀ = (1 - t) • (y₀ - x₀) := by dsimp [z, t]; abel
        have hzx_norm : ‖z i - x₀‖ = (1 - t) * D := by
          rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_pos h1t_pos, norm_sub_rev]
        have hzy : y₀ - z i = t • (y₀ - x₀) := by
          dsimp [z, t]; rw [sub_smul, one_smul]; abel
        have hzy_norm : ‖z i - y₀‖ = (3 / 2) * stdSupportRadius (ψ i) := by
          rw [norm_sub_rev, hzy, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, norm_sub_rev]
          change t * D = _; dsimp [t]; field_simp [hD_ne]
        have hzΩ : z i ∈ Ω :=
          ball_subset_open_of_forall_frontier_le Ω hx₀ hmin
            (by rw [Metric.mem_ball, dist_eq_norm, hzx_norm]; nlinarith)
        refine ⟨hzΩ, fun y hy ↦ ?_, ?_⟩
        · have htri : ‖x₀ - y‖ ≤ ‖x₀ - z i‖ + ‖z i - y‖ := by
            simpa using norm_add_le (x₀ - z i) (z i - y)
          have hsum : ‖x₀ - z i‖ + ‖z i - y₀‖ = D := by
            rw [norm_sub_rev x₀ (z i), hzx_norm, hzy_norm]
            dsimp [t]; field_simp [hD_ne]; ring
          have hy0_le : D ≤ ‖x₀ - y‖ := hmin y hy
          linarith
        · have htri : ‖z i‖ ≤ ‖x₀‖ + ‖z i - x₀‖ := by simpa using norm_add_le x₀ (z i - x₀)
          rw [hzx_norm] at htri
          have hz_bd : ‖z i‖ ≤ ‖x₀‖ + D := by nlinarith
          have hinv : ‖x₀‖ + D + 1 ≤ 1 / stdSupportRadius (ψ i) := by
            simpa using one_div_le_one_div_of_le hri_pos (hri_lt.le.trans (min_le_right _ _))
          linarith
      · change ¬ (z : StarEuc U d) ∈
          innerApproxSet U Ω (((fun i ↦ 2 * stdSupportRadius (ψ i)) : I → ℝ) : StarReal U)
        rw [mem_innerApproxSet_coe]
        intro hmem
        have hfalse : ∀ᶠ _ : I in (U : Filter I), False := by
          filter_upwards [hr_pos, hmem] with i hri_pos hzi
          have hzy : y₀ - z i = ((3 * stdSupportRadius (ψ i)) / (2 * D)) • (y₀ - x₀) := by
            dsimp [z]; rw [sub_smul, one_smul]; abel
          have hzy_norm : ‖z i - y₀‖ = (3 / 2) * stdSupportRadius (ψ i) := by
            rw [norm_sub_rev, hzy, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              norm_sub_rev]
            change ((3 * stdSupportRadius (ψ i)) / (2 * D)) * D = _
            field_simp [hD_ne]
          have hle := hzi.2.1 y₀ hy₀_fr
          linarith
        exact absurd (Filter.eventually_false_iff_eq_bot.mp hfalse) U.neBot.ne
    · rw [Set.not_nonempty_iff_eq_empty] at hfr
      have hcl : closure (Ω : Set (EucSpace d)) ⊆ (Ω : Set (EucSpace d)) := fun x hx ↦ by
        by_contra hxΩ
        have hxfr : x ∈ frontier (Ω : Set (EucSpace d)) := by
          rw [frontier, Ω.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
        rw [hfr] at hxfr; exact hxfr
      have hclopen : IsClopen (Ω : Set (EucSpace d)) :=
        ⟨isClosed_of_closure_subset hcl, Ω.isOpen⟩
      have huniv : (Ω : Set (EucSpace d)) = Set.univ := hclopen.eq_univ hΩ
      let e₀ : EucSpace d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      let z : I → EucSpace d := fun i ↦ (1 / stdSupportRadius (ψ i)) • e₀
      refine ⟨(z : StarEuc U d), ?_, ?_⟩
      · change (z : StarEuc U d) ∈
          innerApproxSet U Ω (((fun i ↦ stdSupportRadius (ψ i)) : I → ℝ) : StarReal U)
        rw [mem_innerApproxSet_coe]
        filter_upwards [hr_pos] with i hri_pos
        refine ⟨show z i ∈ (Ω : Set (EucSpace d)) from huniv ▸ Set.mem_univ (z i),
          fun y hy ↦ by rw [hfr] at hy; exact hy.elim, ?_⟩
        dsimp [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
      · change ¬ (z : StarEuc U d) ∈
          innerApproxSet U Ω (((fun i ↦ 2 * stdSupportRadius (ψ i)) : I → ℝ) : StarReal U)
        rw [mem_innerApproxSet_coe]
        intro hmem
        have hfalse : ∀ᶠ _ : I in (U : Filter I), False := by
          filter_upwards [hr_pos, hmem] with i hri_pos hzi
          have hnorm : ‖z i‖ = 1 / stdSupportRadius (ψ i) := by
            dsimp [z]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
          have hle : 1 / stdSupportRadius (ψ i) ≤ 1 / (2 * stdSupportRadius (ψ i)) := by
            simpa [hnorm] using hzi.2.2
          have hlt : 1 / (2 * stdSupportRadius (ψ i)) < 1 / stdSupportRadius (ψ i) := by
            rw [one_div_lt_one_div (by positivity) hri_pos]; linarith
          exact hlt.not_ge hle
        exact absurd (Filter.eventually_false_iff_eq_bot.mp hfalse) U.neBot.ne

/-! ### Section 4, Theorem 4.2(iv): Cutoff $\Pi_\Omega \in {}^*\mathcal{D}(\Omega)$ -/

/-- Indicator function $1_{\Omega_r} : \mathbb{R}^d \to \mathbb{C}$. -/
def stdInnerIndicator (Ω : Opens (EucSpace d)) (r : ℝ) : EucSpace d → ℂ :=
  (stdInnerApproxSet Ω r).indicator (fun _ ↦ (1 : ℂ))

private theorem locallyIntegrable_stdInnerIndicator (Ω : Opens (EucSpace d)) {r : ℝ} (hr : 0 < r) :
    LocallyIntegrable (stdInnerIndicator Ω r) volume := by
  refine Integrable.locallyIntegrable ?_
  rw [stdInnerIndicator, integrable_indicator_iff (measurableSet_stdInnerApproxSet Ω hr)]
  exact integrableOn_const (isCompact_stdInnerApproxSet Ω hr).measure_lt_top.ne

/-- Uncut standard convolution $\int_{\Omega_{3r}} \psi(x - y)\,dy$. -/
def stdCutoffRaw (Ω : Opens (EucSpace d)) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) : EucSpace d → ℂ :=
  stdInnerIndicator Ω (3 * stdSupportRadius ψ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
    (ψ : EucSpace d → ℂ)

private theorem contDiff_stdCutoffRaw (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr : 0 < stdSupportRadius ψ) :
    ContDiff ℝ ∞ (stdCutoffRaw Ω ψ) :=
  ψ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    (locallyIntegrable_stdInnerIndicator Ω (by linarith)) ψ.contDiff

private theorem stdCutoffRaw_eq_zero_of_notMem_two (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr₀ : 0 < stdSupportRadius ψ)
    (hr₁ : stdSupportRadius ψ ≤ 1 / 4) {x : EucSpace d}
    (hx : x ∉ stdInnerApproxSet Ω (2 * stdSupportRadius ψ)) : stdCutoffRaw Ω ψ x = 0 := by
  simp only [stdCutoffRaw, convolution_def, ContinuousLinearMap.mul_apply']
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ stdInnerApproxSet Ω (3 * stdSupportRadius ψ)
  · have hxy : stdSupportRadius ψ < ‖x - y‖ := by
      by_contra hle
      exact hx (mem_stdInnerApproxSet_two_of_three Ω hr₀ hr₁ hy (le_of_not_gt hle))
    simp [apply_eq_zero_of_stdSupportRadius_lt hxy]
  · simp [stdInnerIndicator, Set.indicator_of_notMem hy]

private theorem tsupport_stdCutoffRaw_subset_two (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr₀ : 0 < stdSupportRadius ψ)
    (hr₁ : stdSupportRadius ψ ≤ 1 / 4) :
    tsupport (stdCutoffRaw Ω ψ) ⊆ stdInnerApproxSet Ω (2 * stdSupportRadius ψ) := by
  refine closure_minimal ?_ (isClosed_stdInnerApproxSet Ω (by linarith))
  intro x hx; by_contra hnot; exact hx (stdCutoffRaw_eq_zero_of_notMem_two Ω hr₀ hr₁ hnot)

private theorem hasCompactSupport_stdCutoffRaw (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr₀ : 0 < stdSupportRadius ψ)
    (hr₁ : stdSupportRadius ψ ≤ 1 / 4) : HasCompactSupport (stdCutoffRaw Ω ψ) :=
  (isCompact_stdInnerApproxSet Ω (by linarith)).of_isClosed_subset
    (isClosed_tsupport (stdCutoffRaw Ω ψ)) (tsupport_stdCutoffRaw_subset_two Ω hr₀ hr₁)

private theorem tsupport_stdCutoffRaw_subset_open (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr₀ : 0 < stdSupportRadius ψ)
    (hr₁ : stdSupportRadius ψ ≤ 1 / 4) : tsupport (stdCutoffRaw Ω ψ) ⊆ Ω :=
  (tsupport_stdCutoffRaw_subset_two Ω hr₀ hr₁).trans
    (stdInnerApproxSet_subset_open Ω (2 * stdSupportRadius ψ))

/-- Standard cutoff test function $\Pi_{\Omega,\psi} \in \mathcal{D}(\Omega)$
(Lemma 4.1, Theorem 4.2(iv)). -/
def stdCutoffPi (Ω : Opens (EucSpace d)) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) : 𝓓(Ω, ℂ) := by
  classical
  exact if h : 0 < stdSupportRadius ψ ∧ stdSupportRadius ψ ≤ 1 / 4 then
    ⟨stdCutoffRaw Ω ψ, contDiff_stdCutoffRaw Ω h.1, hasCompactSupport_stdCutoffRaw Ω h.1 h.2,
      tsupport_stdCutoffRaw_subset_open Ω h.1 h.2⟩
  else 0

theorem stdCutoffPi_apply_of_mem_range (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hr₀ : 0 < stdSupportRadius ψ) (hr₁ : stdSupportRadius ψ ≤ 1 / 4) (x : EucSpace d) :
    stdCutoffPi Ω ψ x = stdCutoffRaw Ω ψ x := by
  dsimp [stdCutoffPi]; split_ifs with h
  · rfl
  · exact (h ⟨hr₀, hr₁⟩).elim

theorem tsupport_stdCutoffPi_subset_two (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hr₀ : 0 < stdSupportRadius ψ) (hr₁ : stdSupportRadius ψ ≤ 1 / 4) :
    tsupport (stdCutoffPi Ω ψ : EucSpace d → ℂ) ⊆
      stdInnerApproxSet Ω (2 * stdSupportRadius ψ) := by
  have heq : (stdCutoffPi Ω ψ : EucSpace d → ℂ) = stdCutoffRaw Ω ψ :=
    funext (stdCutoffPi_apply_of_mem_range Ω hr₀ hr₁)
  rw [heq]; exact tsupport_stdCutoffRaw_subset_two Ω hr₀ hr₁

theorem stdCutoffPi_eq_integral_of_mem_four (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hr₀ : 0 < stdSupportRadius ψ) (hr₁ : stdSupportRadius ψ ≤ 1 / 4)
    {x : EucSpace d} (hx : x ∈ stdInnerApproxSet Ω (4 * stdSupportRadius ψ)) :
    stdCutoffPi Ω ψ x = ∫ y, (ψ y : ℂ) := by
  rw [stdCutoffPi_apply_of_mem_range Ω hr₀ hr₁ x]
  simp only [stdCutoffRaw, convolution_def, ContinuousLinearMap.mul_apply']
  have heq : (fun y : EucSpace d ↦
      stdInnerIndicator Ω (3 * stdSupportRadius ψ) y * (ψ (x - y) : ℂ)) =
      fun y ↦ (ψ (x - y) : ℂ) := by
    ext y
    by_cases hy : y ∈ stdInnerApproxSet Ω (3 * stdSupportRadius ψ)
    · simp [stdInnerIndicator, Set.indicator_of_mem hy]
    · have hxy : stdSupportRadius ψ < ‖x - y‖ := by
        by_contra hle
        exact hy (mem_stdInnerApproxSet_three_of_four Ω hr₀ hr₁ hx (le_of_not_gt hle))
      simp [stdInnerIndicator, Set.indicator_of_notMem hy,
        apply_eq_zero_of_stdSupportRadius_lt hxy]
  rw [heq]; exact integral_sub_left_eq_self (fun y : EucSpace d ↦ (ψ y : ℂ)) volume x

/-- Non-standard cutoff function $\Pi_\Omega \in {}^*\mathcal{D}(\Omega)$
(Lemma 4.1, Theorem 4.2(iv)). -/
def cutoffPi (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : StarTestFunction U Ω :=
  Filter.Germ.map (stdCutoffPi Ω) Δ

theorem cutoffPi_def (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    cutoffPi U Ω Δ = Filter.Germ.map (stdCutoffPi Ω) Δ := by rfl

@[simp] theorem cutoffPi_coe (Ω : Opens (EucSpace d)) (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    cutoffPi U Ω (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) =
      ((fun i ↦ stdCutoffPi Ω (ψ i)) : StarTestFunction U Ω) := by rfl

/-- Image of $\Pi_\Omega \in {}^*\mathcal{D}(\Omega)$ in ${}^*\mathcal{E}(\Omega)$. -/
def cutoffPiSmooth (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : StarSmoothMap U Ω :=
  starTestToSmooth U Ω (cutoffPi U Ω Δ)

theorem cutoffPiSmooth_def (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    cutoffPiSmooth U Ω Δ = starTestToSmooth U Ω (cutoffPi U Ω Δ) := by rfl

private theorem eventually_stdSupportRadius_bounds [NeZero d]
    {ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)}
    (hΔ : IsNonstandardDelta U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d)))) :
    ∀ᶠ i in (U : Filter I), 0 < stdSupportRadius (ψ i) ∧ stdSupportRadius (ψ i) ≤ 1 / 4 := by
  have hpos : ∀ᶠ i in (U : Filter I), 0 < stdSupportRadius (ψ i) :=
    Filter.Germ.coe_lt.mp (deltaSupportRadius_pos U hΔ)
  have hinf := deltaSupportRadius_isInfinitesimal U hΔ
  rw [deltaSupportRadius_coe, isInfinitesimalReal_iff,
    U.coe_mem_monadSet_iff_tendsto_nhds] at hinf
  have hlt : ∀ᶠ i in (U : Filter I), stdSupportRadius (ψ i) ≤ 1 / 4 := by
    filter_upwards [hinf.eventually (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < 1 / 4))]
      with i hi
    have h1 : |stdSupportRadius (ψ i)| < 1 / 4 := by
      simpa [Metric.mem_ball, dist_zero_right] using hi
    exact (le_abs_self _).trans h1.le
  exact hpos.and hlt

/-- Theorem 4.2(iv): $\Pi_\Omega(\xi) = 1$ for all
$\xi \in \Omega_{4\rho}$ ($d \ge 1$). -/
theorem cutoffPi_eq_one_on_innerApprox_four_rho [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {ξ : StarEuc U d} (hξ : ξ ∈ innerApproxSet U Ω (4 * deltaSupportRadius U Δ)) :
    starTestEval U (cutoffPi U Ω Δ) ξ = 1 := by
  have hint := hΔ.integral_cont_eq (ContinuousMap.const (EucSpace d) (1 : ℂ))
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    change (x : StarEuc U d) ∈
      innerApproxSet U Ω (((fun i ↦ 4 * stdSupportRadius (ψ i)) : I → ℝ) : StarReal U) at hξ
    rw [mem_innerApproxSet_coe] at hξ
    have hint_ev : ∀ᶠ i in (U : Filter I), (∫ y, (ψ i y : ℂ)) = 1 := by
      rw [starTestIntegralCont_coe] at hint
      filter_upwards [Filter.Germ.coe_eq.mp hint] with i hi; simpa using hi
    rw [cutoffPi_coe, starTestEval_coe]
    change ((fun i ↦ (stdCutoffPi Ω (ψ i) (x i) : ℂ)) : StarComplex U) =
      ((fun _ : I ↦ (1 : ℂ)) : StarComplex U)
    rw [Filter.Germ.coe_eq]
    filter_upwards [eventually_stdSupportRadius_bounds U hΔ, hξ, hint_ev] with
      i ⟨hr₀, hr₁⟩ hxi4 hi_int
    rw [stdCutoffPi_eq_integral_of_mem_four Ω hr₀ hr₁ hxi4, hi_int]

/-- Theorem 4.2(iv): $\Pi_\Omega\upharpoonright
\mu(\Omega) = 1$ ($d \ge 1$). -/
theorem cutoffPi_eq_one_on_nearstandard [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {ξ : StarEuc U d} (hξ : ξ ∈ nearstandardSet U (Ω : Set (EucSpace d))) :
    starTestEval U (cutoffPi U Ω Δ) ξ = 1 := by
  have h4 := mul_const_pos_and_infinitesimal U (c := 4) (by positivity)
    (deltaSupportRadius_pos U hΔ) (deltaSupportRadius_isInfinitesimal U hΔ)
  exact cutoffPi_eq_one_on_innerApprox_four_rho U Ω hΔ
    (nearstandardSet_subset_innerApproxSet U Ω h4.1 h4.2 hξ)

/-- Theorem 4.2(iv): $\Pi_\Omega(\xi) = 0$ for all
$\xi \notin \Omega_{2\rho}$ ($d \ge 1$). -/
theorem cutoffPi_eq_zero_outside_innerApprox_two_rho [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    {ξ : StarEuc U d} (hξ : ξ ∉ innerApproxSet U Ω (2 * deltaSupportRadius U Δ)) :
    starTestEval U (cutoffPi U Ω Δ) ξ = 0 := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    change ¬ (x : StarEuc U d) ∈
      innerApproxSet U Ω (((fun i ↦ 2 * stdSupportRadius (ψ i)) : I → ℝ) : StarReal U) at hξ
    rw [mem_innerApproxSet_coe] at hξ
    have hx_not : ∀ᶠ i in (U : Filter I),
        x i ∉ stdInnerApproxSet Ω (2 * stdSupportRadius (ψ i)) :=
      Ultrafilter.eventually_not.mpr hξ
    rw [cutoffPi_coe, starTestEval_coe]
    change ((fun i ↦ (stdCutoffPi Ω (ψ i) (x i) : ℂ)) : StarComplex U) =
      ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
    rw [Filter.Germ.coe_eq]
    filter_upwards [eventually_stdSupportRadius_bounds U hΔ, hx_not] with i ⟨hr₀, hr₁⟩ hxi
    rw [stdCutoffPi_apply_of_mem_range Ω hr₀ hr₁ (x i)]
    exact stdCutoffRaw_eq_zero_of_notMem_two Ω hr₀ hr₁ hxi

/-- Internal set representing the topological support $\mathrm{supp}(\Pi_\Omega) =
{}^*\overline{\{\Pi_\Omega \neq 0\}}$ (Theorem 4.2(iv)). -/
def cutoffPiSupportInternalSet (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : U.InternalSet (EucSpace d) :=
  Δ.map (fun ψ ↦ tsupport (stdCutoffPi Ω ψ : EucSpace d → ℂ))

/-- Internal topological support $\mathrm{supp}(\Pi_\Omega) \subseteq {}^*\mathbb{R}^d$ of
$\Pi_\Omega \in {}^*\mathcal{D}(\Omega)$ (Theorem 4.2(iv)). -/
def cutoffPiSupport (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Set (StarEuc U d) :=
  Ultrafilter.InternalSet.toSet U (cutoffPiSupportInternalSet U Ω Δ)

theorem cutoffPiSupport_def (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    cutoffPiSupport U Ω Δ = Ultrafilter.InternalSet.toSet U (cutoffPiSupportInternalSet U Ω Δ) := by
  rfl

@[simp] theorem mem_cutoffPiSupport_coe (Ω : Opens (EucSpace d))
    (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : I → EucSpace d) :
    (x : StarEuc U d) ∈ cutoffPiSupport U Ω (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) ↔
      ∀ᶠ i in (U : Filter I), x i ∈ tsupport (stdCutoffPi Ω (ψ i) : EucSpace d → ℂ) := by
  rw [cutoffPiSupport_def, cutoffPiSupportInternalSet, Ultrafilter.InternalSet.mem_toSet_iff]
  exact U.internalMem_coe

/-- Sharp support upper inclusion in Theorem 4.2(iv): $\mathrm{supp}(\Pi_\Omega) \subseteq
\Omega_{2\rho}$ ($d \ge 1$). -/
theorem cutoffPiSupport_subset_innerApprox_two_rho [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    cutoffPiSupport U Ω Δ ⊆ innerApproxSet U Ω (2 * deltaSupportRadius U Δ) := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  intro ξ hξ
  induction ξ using Filter.Germ.inductionOn with | h x =>
    rw [mem_cutoffPiSupport_coe] at hξ
    change (x : StarEuc U d) ∈
      innerApproxSet U Ω (((fun i ↦ 2 * stdSupportRadius (ψ i)) : I → ℝ) : StarReal U)
    rw [mem_innerApproxSet_coe]
    filter_upwards [eventually_stdSupportRadius_bounds U hΔ, hξ] with i ⟨hr₀, hr₁⟩ hxi
    exact tsupport_stdCutoffPi_subset_two Ω hr₀ hr₁ hxi

/-- Sharp support lower inclusion in Theorem 4.2(iv): $\Omega_{4\rho} \subseteq
\mathrm{supp}(\Pi_\Omega)$ ($d \ge 1$). -/
theorem innerApprox_four_rho_subset_cutoffPiSupport [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    innerApproxSet U Ω (4 * deltaSupportRadius U Δ) ⊆ cutoffPiSupport U Ω Δ := by
  intro ξ hξ
  have h1 := cutoffPi_eq_one_on_innerApprox_four_rho U Ω hΔ hξ
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    rw [cutoffPi_coe, starTestEval_coe] at h1
    change ((fun i ↦ (stdCutoffPi Ω (ψ i) (x i) : ℂ)) : StarComplex U) =
      ((fun _ : I ↦ (1 : ℂ)) : StarComplex U) at h1
    rw [mem_cutoffPiSupport_coe]
    filter_upwards [Filter.Germ.coe_eq.mp h1] with i hi
    exact subset_tsupport _ (by simp [hi])

/-- Counterexample to the reverse inclusion $\Omega_{2\rho} \subseteq \mathrm{supp}(\Pi_\Omega)$
in Theorem 4.2(iv) for $\Omega = \mathbb{R}^d$: the point $\xi = \frac{1}{2\rho} e_1$ lies in
$(\mathbb{R}^d)_{2\rho}$ while $\Pi_{\mathbb{R}^d}(\xi) = 0$ and $\xi \notin
\mathrm{supp}(\Pi_{\mathbb{R}^d})$. -/
theorem exists_mem_innerApprox_two_rho_cutoffPi_eq_zero [NeZero d]
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    ∃ ξ ∈ innerApproxSet U (⊤ : Opens (EucSpace d)) (2 * deltaSupportRadius U Δ),
      starTestEval U (cutoffPi U (⊤ : Opens (EucSpace d)) Δ) ξ = 0 ∧
        ξ ∉ cutoffPiSupport U (⊤ : Opens (EucSpace d)) Δ := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    have hbounds := eventually_stdSupportRadius_bounds U hΔ
    let e₀ : EucSpace d := EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x : I → EucSpace d := fun i ↦ (1 / (2 * stdSupportRadius (ψ i))) • e₀
    have hball_zero : ∀ᶠ i in (U : Filter I), ∀ y ∈ Metric.ball (x i) (stdSupportRadius (ψ i)),
        stdCutoffPi (⊤ : Opens (EucSpace d)) (ψ i) y = 0 := by
      filter_upwards [hbounds] with i ⟨hr₀, hr₁⟩ y hy
      rw [stdCutoffPi_apply_of_mem_range _ hr₀ hr₁ y]
      simp only [stdCutoffRaw, convolution_def, ContinuousLinearMap.mul_apply']
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ stdInnerApproxSet (⊤ : Opens (EucSpace d)) (3 * stdSupportRadius (ψ i))
      · have hz_norm : ‖z‖ ≤ 1 / (3 * stdSupportRadius (ψ i)) := hz.2.2
        have hx_norm : ‖x i‖ = 1 / (2 * stdSupportRadius (ψ i)) := by
          dsimp [x]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
        have hyx_norm : ‖x i - y‖ < stdSupportRadius (ψ i) := by
          simpa [Metric.mem_ball, dist_eq_norm'] using hy
        have htri1 : ‖x i‖ ≤ ‖x i - y‖ + ‖y‖ := by simpa using norm_add_le (x i - y) y
        have htri2 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
        have hdiff : 1 / (2 * stdSupportRadius (ψ i)) -
            1 / (3 * stdSupportRadius (ψ i)) = 1 / (6 * stdSupportRadius (ψ i)) := by
          field_simp; ring
        have hgap : 2 * stdSupportRadius (ψ i) < 1 / (6 * stdSupportRadius (ψ i)) := by
          rw [lt_div_iff₀ (by positivity)]; nlinarith
        have hlt : stdSupportRadius (ψ i) < ‖y - z‖ := by linarith
        simp [apply_eq_zero_of_stdSupportRadius_lt hlt]
      · simp [stdInnerIndicator, Set.indicator_of_notMem hz]
    refine ⟨(x : StarEuc U d), ?_, ?_, ?_⟩
    · change (x : StarEuc U d) ∈ innerApproxSet U (⊤ : Opens (EucSpace d))
          (((fun i ↦ 2 * stdSupportRadius (ψ i)) : I → ℝ) : StarReal U)
      rw [mem_innerApproxSet_coe]
      filter_upwards [hbounds] with i ⟨hr₀, _⟩
      refine ⟨trivial, fun y hy ↦ ?_, ?_⟩
      · have : frontier ((⊤ : Opens (EucSpace d)) : Set (EucSpace d)) = ∅ := by simp
        rw [this] at hy; exact hy.elim
      · dsimp [x]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀, mul_one]
    · rw [cutoffPi_coe, starTestEval_coe]
      change ((fun i ↦ (stdCutoffPi (⊤ : Opens (EucSpace d)) (ψ i) (x i) : ℂ)) :
          StarComplex U) = ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
      rw [Filter.Germ.coe_eq]
      filter_upwards [hbounds, hball_zero] with i ⟨hr₀, _⟩ hball
      exact hball (x i) (Metric.mem_ball_self hr₀)
    · rw [mem_cutoffPiSupport_coe]
      intro hsupp
      have hfalse : ∀ᶠ _ : I in (U : Filter I), False := by
        filter_upwards [hbounds, hball_zero, hsupp] with i ⟨hr₀, _⟩ hball hxi
        rcases Metric.mem_closure_iff.mp hxi (stdSupportRadius (ψ i)) hr₀ with
          ⟨y, hy_supp, hy_dist⟩
        have hy_ball : y ∈ Metric.ball (x i) (stdSupportRadius (ψ i)) := by
          simpa [Metric.mem_ball, dist_comm] using hy_dist
        exact hy_supp (hball y hy_ball)
      exact absurd (Filter.eventually_false_iff_eq_bot.mp hfalse) U.neBot.ne

/-- Disproof of the exact equality $\mathrm{supp}(\Pi_\Omega) = \Omega_{2\rho}$ for
$\Omega = \mathbb{R}^d$ ($d \ge 1$) under any non-standard delta-function $\Delta$ satisfying
`IsNonstandardDelta U Δ`. -/
theorem cutoffPiSupport_ne_innerApprox_two_rho [NeZero d]
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ) :
    cutoffPiSupport U (⊤ : Opens (EucSpace d)) Δ ≠
      innerApproxSet U (⊤ : Opens (EucSpace d)) (2 * deltaSupportRadius U Δ) := by
  rcases exists_mem_innerApprox_two_rho_cutoffPi_eq_zero U hΔ with ⟨ξ, hξ_mem, _, hξ_not⟩
  intro heq
  exact hξ_not (heq ▸ hξ_mem)

/-- Joint standing-hypothesis non-vacuity witness for `cutoffPiSupport_ne_innerApprox_two_rho`:
for every $d \ge 1$, there exist a saturated ultrapower `(I, U)` and a non-standard delta-function
$\Delta \in {}^*\mathcal{D}(\mathbb{R}^d)$ satisfying `IsNonstandardDelta` for which
$\mathrm{supp}(\Pi_{\mathbb{R}^d}) \neq (\mathbb{R}^d)_{2\rho}$. -/
theorem exists_nonvacuous_cutoffPiSupport_ne_innerApprox_two_rho (d : ℕ) [NeZero d] :
    ∃ (I : Type) (U : Ultrafilter I) (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))),
      U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ) ∧ IsNonstandardDelta U Δ ∧
        cutoffPiSupport U (⊤ : Opens (EucSpace d)) Δ ≠
          innerApproxSet U (⊤ : Opens (EucSpace d)) (2 * deltaSupportRadius U Δ) := by
  rcases exists_saturatedUltrapower_isNonstandardDelta d with ⟨I, U, hU, Δ, hΔ⟩
  exact ⟨I, U, Δ, hU, hΔ, cutoffPiSupport_ne_innerApprox_two_rho U hΔ⟩

/-! ### Section 4, Theorem 4.2(v): Regularized Distributions $\Pi_\Omega({}^*T \star \Delta)$ -/

/-- Reflection $\psi^{\mathrm{rev}}(z) = \psi(-z)$ of $\psi \in \mathcal{D}(\mathbb{R}^d)$. -/
def reflectTestFunction (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) : 𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  toFun z := ψ (-z)
  contDiff' := ψ.contDiff.comp contDiff_neg
  hasCompactSupport' := ψ.hasCompactSupport.comp_homeomorph (Homeomorph.neg (EucSpace d))
  tsupport_subset' := subset_univ _

@[simp] theorem reflectTestFunction_apply (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (z : EucSpace d) :
    reflectTestFunction ψ z = ψ (-z) := by rfl

theorem norm_le_stdSupportRadius_of_mem_tsupport_reflect
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} {z : EucSpace d}
    (hz : z ∈ tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) : ‖z‖ ≤ stdSupportRadius ψ := by
  have hsub : tsupport (reflectTestFunction ψ : EucSpace d → ℂ) ⊆
      Metric.closedBall 0 (stdSupportRadius ψ) := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro w hw; rw [Metric.mem_closedBall, dist_zero_right, ← norm_neg]
    exact norm_le_stdSupportRadius hw
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz

/-- Standard regularization $(T \star \psi)(x) = \langle T(y), \psi(x - y) \rangle$ of
$T \in \mathcal{D}'(\Omega)$ by $\psi \in \mathcal{D}(\mathbb{R}^d)$ (Theorem 4.2(v)). -/
def stdDistConv {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : EucSpace d) : ℂ :=
  T.translatePairing
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (reflectTestFunction ψ)) x +
    Complex.I * T.translatePairing
      (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (reflectTestFunction ψ)) x

theorem stdDistConv_def {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : EucSpace d) :
    stdDistConv T ψ x =
      T.translatePairing
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (reflectTestFunction ψ)) x +
        Complex.I * T.translatePairing
          (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (reflectTestFunction ψ)) x := by rfl

theorem contDiffOn_stdDistConv {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    ContDiffOn ℝ ∞ (stdDistConv T ψ)
      {x : EucSpace d |
        MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω} := by
  let U_ψ : Set (EucSpace d) :=
    {x : EucSpace d | MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω}
  have hre_sub : U_ψ ⊆ {x : EucSpace d | MapsTo (· + x)
      (tsupport (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (reflectTestFunction ψ))) Ω} :=
    fun x hx z hz ↦ hx (tsupport_comp_subset Complex.reCLM.map_zero _ hz)
  have him_sub : U_ψ ⊆ {x : EucSpace d | MapsTo (· + x)
      (tsupport (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (reflectTestFunction ψ))) Ω} :=
    fun x hx z hz ↦ hx (tsupport_comp_subset Complex.imCLM.map_zero _ hz)
  exact ((T.contDiffOn_translatePairing _).mono hre_sub).add
    (contDiffOn_const.mul ((T.contDiffOn_translatePairing _).mono him_sub))

private theorem ball_subset_mapsTo_of_mem_stdInnerApproxSet_two (Ω : Opens (EucSpace d))
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hr₀ : 0 < stdSupportRadius ψ)
    {x₀ : EucSpace d} (hx₀ : x₀ ∈ stdInnerApproxSet Ω (2 * stdSupportRadius ψ)) :
    Metric.ball x₀ (stdSupportRadius ψ / 2) ⊆
      {x : EucSpace d |
        MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω} := by
  intro x hx z hz
  have hz_norm : ‖z‖ ≤ stdSupportRadius ψ :=
    norm_le_stdSupportRadius_of_mem_tsupport_reflect hz
  have hx_dist : ‖x - x₀‖ < stdSupportRadius ψ / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  refine ball_subset_open_of_forall_frontier_le Ω hx₀.1 hx₀.2.1 ?_
  rw [Metric.mem_ball, dist_eq_norm]
  have htri : ‖z + x - x₀‖ ≤ ‖z‖ + ‖x - x₀‖ := by
    simpa [add_sub_assoc] using norm_add_le z (x - x₀)
  linarith

private theorem contDiff_stdCutoffPi_mul_stdDistConv (Ω : Opens (EucSpace d))
    (T : 𝓓'(Ω, ℂ)) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    ContDiff ℝ ∞ (fun x : EucSpace d ↦ (stdCutoffPi Ω ψ x : ℂ) * stdDistConv T ψ x) := by
  by_cases h : 0 < stdSupportRadius ψ ∧ stdSupportRadius ψ ≤ 1 / 4
  · rw [contDiff_iff_contDiffAt]; intro x₀
    by_cases hx₀ : x₀ ∈ tsupport (stdCutoffPi Ω ψ : EucSpace d → ℂ)
    · have hx₀_two : x₀ ∈ stdInnerApproxSet Ω (2 * stdSupportRadius ψ) :=
        tsupport_stdCutoffPi_subset_two Ω h.1 h.2 hx₀
      have hnhds : {x : EucSpace d |
          MapsTo (· + x) (tsupport (reflectTestFunction ψ : EucSpace d → ℂ)) Ω} ∈ 𝓝 x₀ :=
        Filter.mem_of_superset (Metric.ball_mem_nhds x₀ (half_pos h.1))
          (ball_subset_mapsTo_of_mem_stdInnerApproxSet_two Ω h.1 hx₀_two)
      exact (stdCutoffPi Ω ψ).contDiff.contDiffAt.mul
        ((contDiffOn_stdDistConv T ψ).contDiffAt hnhds)
    · have hcompl : (tsupport (stdCutoffPi Ω ψ : EucSpace d → ℂ))ᶜ ∈ 𝓝 x₀ :=
        (isClosed_tsupport (stdCutoffPi Ω ψ : EucSpace d → ℂ)).isOpen_compl.mem_nhds hx₀
      have hev : (fun x : EucSpace d ↦ (stdCutoffPi Ω ψ x : ℂ) * stdDistConv T ψ x) =ᶠ[𝓝 x₀]
          fun _ ↦ (0 : ℂ) := by
        filter_upwards [hcompl] with x hx; simp [image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hzero : stdCutoffPi Ω ψ = 0 := by
      dsimp [stdCutoffPi]; split_ifs with h'
      · exact (h h').elim
      · rfl
    simpa [hzero] using (contDiff_const : ContDiff ℝ ∞ fun _ : EucSpace d ↦ (0 : ℂ))

/-- Standard regularized distribution $\Pi_{\Omega,\psi}(T \star \psi) \in \mathcal{D}(\Omega)$
(Theorem 4.2(v)). -/
def stdCutoffDistConv (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) : 𝓓(Ω, ℂ) where
  toFun x := (stdCutoffPi Ω ψ x : ℂ) * stdDistConv T ψ x
  contDiff' := contDiff_stdCutoffPi_mul_stdDistConv Ω T ψ
  hasCompactSupport' := (stdCutoffPi Ω ψ).hasCompactSupport.mul_right
  tsupport_subset' := tsupport_mul_subset_left.trans (stdCutoffPi Ω ψ).tsupport_subset

@[simp] theorem stdCutoffDistConv_apply (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : EucSpace d) :
    stdCutoffDistConv Ω T ψ x = (stdCutoffPi Ω ψ x : ℂ) * stdDistConv T ψ x := by rfl

/-- Theorem 4.2(v): Non-standard cut-off regularized
distribution $\Pi_\Omega({}^*T \star \Delta) \in {}^*\mathcal{D}(\Omega)$ for
$T \in \mathcal{D}'(\Omega)$. -/
def starCutoffDistConv (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : StarTestFunction U Ω :=
  Filter.Germ.map (stdCutoffDistConv Ω T) Δ

theorem starCutoffDistConv_def (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    starCutoffDistConv U Ω T Δ = Filter.Germ.map (stdCutoffDistConv Ω T) Δ := by rfl

@[simp] theorem starCutoffDistConv_coe (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    starCutoffDistConv U Ω T (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) =
      ((fun i ↦ stdCutoffDistConv Ω T (ψ i)) : StarTestFunction U Ω) := by rfl

/-- Image of $\Pi_\Omega({}^*T \star \Delta) \in {}^*\mathcal{D}(\Omega)$ in
${}^*\mathcal{E}(\Omega)$ (Theorem 4.2(v), Definition 5.1). -/
def starCutoffDistConvSmooth (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : StarSmoothMap U Ω :=
  starTestToSmooth U Ω (starCutoffDistConv U Ω T Δ)

theorem starCutoffDistConvSmooth_def (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    starCutoffDistConvSmooth U Ω T Δ = starTestToSmooth U Ω (starCutoffDistConv U Ω T Δ) := by rfl

@[simp] theorem starSmoothEval_starCutoffDistConvSmooth (Ω : Opens (EucSpace d)) (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (ξ : StarEuc U d) :
    starSmoothEval U (starCutoffDistConvSmooth U Ω T Δ) ξ =
      starTestEval U (cutoffPi U Ω Δ) ξ * Filter.Germ.map₂ (stdDistConv T) Δ ξ := by
  rw [starCutoffDistConvSmooth_def, starSmoothEval_starTestToSmooth_eq]
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x => rfl


/-! ### Section 5, Definition 5.1: Embedding of Distributions -/

@[simp] theorem stdDistConv_add (Ω : Opens (EucSpace d)) (T S : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : EucSpace d) :
    stdDistConv (T + S) ψ x = stdDistConv T ψ x + stdDistConv S ψ x := by
  simp only [stdDistConv, Distribution.translatePairing_add, Pi.add_apply]
  ring

@[simp] theorem stdDistConv_smul (Ω : Opens (EucSpace d)) (c : ℂ) (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : EucSpace d) :
    stdDistConv (c • T) ψ x = c * stdDistConv T ψ x := by
  simp only [stdDistConv, Distribution.translatePairing_smul, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] theorem stdCutoffDistConv_add (Ω : Opens (EucSpace d)) (T S : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    stdCutoffDistConv Ω (T + S) ψ = stdCutoffDistConv Ω T ψ + stdCutoffDistConv Ω S ψ := by
  ext x; simp [mul_add]

@[simp] theorem stdCutoffDistConv_smul (Ω : Opens (EucSpace d)) (c : ℂ) (T : 𝓓'(Ω, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    stdCutoffDistConv Ω (c • T) ψ = c • stdCutoffDistConv Ω T ψ := by
  ext x; simp [mul_left_comm]

@[simp] theorem starCutoffDistConvSmooth_add (Ω : Opens (EucSpace d)) (T S : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    starCutoffDistConvSmooth U Ω (T + S) Δ =
      starCutoffDistConvSmooth U Ω T Δ + starCutoffDistConvSmooth U Ω S Δ := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    rw [starCutoffDistConvSmooth_def, starCutoffDistConvSmooth_def, starCutoffDistConvSmooth_def,
      starCutoffDistConv_coe, starCutoffDistConv_coe, starCutoffDistConv_coe,
      starTestToSmooth_coe, starTestToSmooth_coe, starTestToSmooth_coe, ← Filter.Germ.coe_add]
    congr 1; funext i; simp [map_add]

@[simp] theorem starCutoffDistConvSmooth_smul (Ω : Opens (EucSpace d)) (c : ℂ) (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    starCutoffDistConvSmooth U Ω (c • T) Δ =
      c • starCutoffDistConvSmooth U Ω T Δ := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    rw [starCutoffDistConvSmooth_def, starCutoffDistConvSmooth_def,
      starCutoffDistConv_coe, starCutoffDistConv_coe,
      starTestToSmooth_coe, starTestToSmooth_coe]
    change ((fun i ↦ testToSmooth Ω (stdCutoffDistConv Ω (c • T) (ψ i))) : StarSmoothMap U Ω) =
      ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) c *
        testToSmooth Ω (stdCutoffDistConv Ω T (ψ i))) : StarSmoothMap U Ω)
    congr 1; funext i; ext x; simp [SmoothMap.algebraMap_apply]

/-- Non-standard pointwise convolution $({}^*T \star \Delta)(\xi) =
\langle {}^*T(\eta), \Delta(\xi - \eta)\rangle$ (Definition 5.1). -/
def starDistConvEval {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (ξ : StarEuc U d) : StarComplex U :=
  Filter.Germ.map₂ (stdDistConv T) Δ ξ

theorem starDistConvEval_def {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (ξ : StarEuc U d) :
    starDistConvEval U T Δ ξ = Filter.Germ.map₂ (stdDistConv T) Δ ξ := by rfl

@[simp] theorem starDistConvEval_coe {Ω : Opens (EucSpace d)} (T : 𝓓'(Ω, ℂ))
    (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : I → EucSpace d) :
    starDistConvEval U T (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) (x : StarEuc U d) =
      ((fun i ↦ stdDistConv T (ψ i) (x i)) : StarComplex U) := by rfl

/-- Definition 5.1: The embedding
$\iota_\Omega : \mathcal{D}'(\Omega) \to \widehat{{}^*\mathcal{E}}(\Omega)$ defined by
$\iota_\Omega(T) = \widehat{\Pi_\Omega({}^*T \star \Delta)}$ as a $\mathbb{C}$-linear map. -/
def distEmbedding (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    𝓓'(Ω, ℂ) →ₗ[ℂ] EgorovAlgebra U Ω where
  toFun T := mkEgorov U Ω (starCutoffDistConvSmooth U Ω T Δ)
  map_add' T S := by
    rw [starCutoffDistConvSmooth_add, map_add]
  map_smul' c T := by
    rw [starCutoffDistConvSmooth_smul]
    change mkEgorov U Ω (algebraMap (StarComplex U) (StarSmoothMap U Ω) (c : StarComplex U) *
      starCutoffDistConvSmooth U Ω T Δ) = (c : StarComplex U) • mkEgorov U Ω _
    rw [← Algebra.smul_def, map_smul]

theorem distEmbedding_def (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (T : 𝓓'(Ω, ℂ)) :
    distEmbedding U Ω Δ T = mkEgorov U Ω (starCutoffDistConvSmooth U Ω T Δ) := by rfl

@[simp] theorem distEmbedding_apply (Ω : Opens (EucSpace d))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (T : 𝓓'(Ω, ℂ)) :
    distEmbedding U Ω Δ T = mkEgorov U Ω (starCutoffDistConvSmooth U Ω T Δ) := by rfl

/-- Definition 5.1: On
$\mu(\Omega)$, $\iota_\Omega(T)(\xi) = (\Pi_\Omega({}^*T \star \Delta))(\xi) =
({}^*T \star \Delta)(\xi)$ ($d \ge 1$). -/
theorem egorovEval_distEmbedding [NeZero d] (Ω : Opens (EucSpace d))
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (T : 𝓓'(Ω, ℂ)) (ξ : nearstandardSet U (Ω : Set (EucSpace d))) :
    egorovEval U (distEmbedding U Ω Δ T) ξ = starDistConvEval U T Δ ξ.1 := by
  rw [distEmbedding_apply, egorovEval_mk, starSmoothEval_starCutoffDistConvSmooth,
    cutoffPi_eq_one_on_nearstandard U Ω hΔ ξ.2, one_mul, starDistConvEval_def]

end Papers.arxiv_2403_07206
