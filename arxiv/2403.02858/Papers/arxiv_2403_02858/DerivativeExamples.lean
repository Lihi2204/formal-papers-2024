module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nira Dyn, Elza Farkhi, and Alona Mokhov,
   "Metrically differentiable set-valued functions and their local linear approximants",
   arXiv:2403.02858 (v1), https://arxiv.org/abs/2403.02858. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2403_02858.DividedDifferences

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Examples of Metric Divided Differences and One-Sided Metric Derivatives

Concrete univariate multifunctions into $\mathbb{R}$, $\mathcal{K}_1$, and $\mathcal{K}_2$
illustrating first-order anchored metric divided differences, crossing and non-crossing metric
pairs, one-sided anchored metric derivatives, and boundary left-right derivative disparity.

## Main declarations

- `SetValuedMap.twoPowerSVF`, `SetValuedMap.twoPowerEuclideanSVF`,
  `SetValuedMap.coe_metricPairs_twoPowerSVF_one`,
  `SetValuedMap.anchoredDividedDiffSet_twoPowerSVF_one`,
  `SetValuedMap.eventually_twoPowerSVF_ne_one`, `SetValuedMap.isMetricallyDiffAt_twoPowerSVF`,
  `SetValuedMap.isMetricallyDiffAt_twoPowerEuclideanSVF`,
  `SetValuedMap.coe_rightMetricDerivAnchored_twoPowerSVF_one`,
  `SetValuedMap.coe_rightMetricDerivAnchored_twoPowerSVF_fst`,
  `SetValuedMap.coe_rightMetricDerivAnchored_twoPowerSVF_snd`,
  `SetValuedMap.leftMetricDerivAnchored_twoPowerSVF_eq_right`: $F(x) = \{x^\alpha, x^\beta\}$ on
  $(0, 2)$, its divided differences, and its coinciding one-sided metric derivatives.
- `SetValuedMap.linearIntervalSVF`, `SetValuedMap.linearIntervalEuclideanSVF`,
  `SetValuedMap.coe_metricPairs_linearIntervalSVF_right`,
  `SetValuedMap.anchoredDividedDiffSet_linearIntervalSVF_right_of_lt_one`,
  `SetValuedMap.anchoredDividedDiffSet_linearIntervalSVF_right_one`,
  `SetValuedMap.isRightMetricallyDiffAt_linearIntervalSVF_zero`,
  `SetValuedMap.anchoredDividedDiffSet_linearIntervalSVF_left_of_le`,
  `SetValuedMap.anchoredDividedDiffSet_linearIntervalSVF_left_one`,
  `SetValuedMap.anchoredDividedDiffSet_linearIntervalSVF_left_of_mem_Ioo`,
  `SetValuedMap.bddAbove_hausdorffDist_linearIntervalSVF_left`,
  `SetValuedMap.sSup_hausdorffDist_linearIntervalSVF_left_eq_one`,
  `SetValuedMap.not_isLeftMetricallyDiffAt_linearIntervalSVF_zero`,
  `SetValuedMap.not_isMetricallyDiffAt_of_eqOn_linearIntervalEuclideanSVF`: right and left
  divided-difference analysis of $F(x) = [0, 1 + x]$ at $x_0 = 0$.
- `SetValuedMap.tendsto_anchoredDividedDiffSet_linearIntervalSVF_left_of_lt_one`,
  `SetValuedMap.tendsto_anchoredDividedDiffSet_linearIntervalSVF_left_one`,
  `SetValuedMap.tendsto_sSup_linearIntervalSVF_left_subinterval`,
  `SetValuedMap.hingedIntervalSVF`, `SetValuedMap.hingedIntervalEuclideanSVF`,
  `SetValuedMap.isMetricallyDiffAt_hingedIntervalSVF_zero`,
  `SetValuedMap.rightMetricDerivAnchored_hingedIntervalSVF_one_ne_left`: pointwise left limits,
  uniform left convergence on $[0, 1 - \eta]$, and the two-sided metrically differentiable hinged
  interval map $x \mapsto [0, 1 + \max(0, x)]$.
- `SetValuedMap.planarPowerPt`, `SetValuedMap.planarPowerSVF`,
  `SetValuedMap.coe_metricPairs_planarPowerSVF_one`,
  `SetValuedMap.anchoredDividedDiffSet_planarPowerSVF_one`,
  `SetValuedMap.eventually_planarPowerSVF_ne_one`,
  `SetValuedMap.isMetricallyDiffAt_planarPowerSVF`,
  `SetValuedMap.coe_rightMetricDerivAnchored_planarPowerSVF_one`,
  `SetValuedMap.coe_rightMetricDerivAnchored_planarPowerSVF_fst`,
  `SetValuedMap.coe_rightMetricDerivAnchored_planarPowerSVF_snd`,
  `SetValuedMap.leftMetricDerivAnchored_planarPowerSVF_eq_right`: planar two-branch power
  multifunction $F(x) = \{(x^\alpha, x^\beta), (x^{\alpha+1}, x^{\beta+1})\}$ into $\mathcal{K}_2$.

## Source correspondence

- `arXiv:2403.02858v1`, Section 3 (`\label{Sect_MetricDD_MetricDeriv}`): `\label{ex_ddif1}`
  (lines 344--355), `\label{Example_MetricDerivSVF}` (lines 448--471), `\label{ex_ddif2}`
  (lines 493--511), and `\label{ex_ddif3}` (lines 515--566).

## Formalization notes

- Statement discrepancy in Example 3.8 (Section 3, line 470): for $F(x) = [0, 1 + x]$ at
  $x_0 = 0$, the right metric derivative exists uniformly on $F(0) = [0, 1]$, and $[0, -h]^M F|_y$
  converges pointwise as $h \to 0^+$ to $\{0\}$ for $y \in [0, 1)$ and $\{1\}$ at $y = 1$ (and
  uniformly on $[0, 1 - \eta]$ for $\eta \in (0, 1)$). On the boundary layer $y \in (1 - h, 1)$,
  however, $[0, -h]^M F|_y = \{(y - (1 - h)) / h\}$, so the supremum Hausdorff error over $[0, 1]$
  against the pointwise limit equals $1$ for all $h \in (0, 1)$, precluding uniform left metric
  differentiability on $F(0)$. The hinged map $x \mapsto [0, 1 + \max(0, x)]$
  (`SetValuedMap.hingedIntervalSVF`) is two-sided metrically differentiable at $0$ with strict
  boundary derivative disparity $D^M_+ G(0)|_1 = [0, 1] \neq \{0\} = D^M_- G(0)|_1$.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped ENNReal Pointwise

namespace Papers.arxiv_2403_02858.SetValuedMap

/-! ### Private two-branch multifunction infrastructure -/

section TwoBranchHelpers

private abbrev pairCompacts {X : Type*} [TopologicalSpace X] (a b : X) : NonemptyCompacts X :=
  ⟨⟨{a, b}, isCompact_singleton.insert a⟩, Set.insert_nonempty a {b}⟩

private lemma coe_pairCompacts {X : Type*} [TopologicalSpace X] (a b : X) :
    (pairCompacts a b : Set X) = {a, b} := rfl

private lemma pairCompacts_self {X : Type*} [TopologicalSpace X] (a : X) :
    pairCompacts a a = {a} := NonemptyCompacts.ext (Set.pair_eq_singleton a)

private lemma hausdorffDist_pair_le {X : Type*} [MetricSpace X] (a₁ a₂ b₁ b₂ : X) :
    Metric.hausdorffDist ({a₁, a₂} : Set X) {b₁, b₂} ≤ max (dist a₁ b₁) (dist a₂ b₂) := by
  refine Metric.hausdorffDist_le_of_mem_dist (le_max_of_le_left dist_nonneg) ?_ ?_
  · intro u hu; rcases hu with rfl | hu
    · exact ⟨b₁, Or.inl rfl, le_max_left _ _⟩
    · rw [mem_singleton_iff] at hu; subst hu; exact ⟨b₂, Or.inr rfl, le_max_right _ _⟩
  · intro v hv; rcases hv with rfl | hv
    · exact ⟨a₁, Or.inl rfl, by rw [dist_comm]; exact le_max_left _ _⟩
    · rw [mem_singleton_iff] at hv; subst hv
      exact ⟨a₂, Or.inr rfl, by rw [dist_comm]; exact le_max_right _ _⟩

private lemma metricProjSet_pair_of_lt {X : Type*} [MetricSpace X] {x u v : X}
    (h : dist x u < dist x v) : metricProjSet x {u, v} = {u} := by
  have hv_not : v ∉ metricProjSet x {u, v} := by
    rw [mem_metricProjSet_iff]; rintro ⟨_, hv_eq⟩
    exact h.not_ge (hv_eq ▸ Metric.infDist_le_dist_of_mem (Or.inl rfl))
  obtain ⟨w, hw⟩ :=
    metricProjSet_nonempty x (isCompact_singleton.insert u) (Set.insert_nonempty u {v})
  have hw_eq : w = u := by
    rcases (mem_metricProjSet_iff.mp hw).1 with rfl | hw_v
    · rfl
    · rw [mem_singleton_iff] at hw_v; exact (hv_not (hw_v ▸ hw)).elim
  subst hw_eq; ext z; simp only [mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz.symm ▸ hw⟩
  rcases (mem_metricProjSet_iff.mp hz).1 with rfl | hz_v
  · rfl
  · rw [mem_singleton_iff] at hz_v; exact (hv_not (hz_v ▸ hz)).elim

private lemma metricPairs_pairCompacts_of_dist_lt {X : Type*} [MetricSpace X] {a₀ b₀ a b : X}
    (ha : dist a₀ a < dist a₀ b₀ / 3) (hb : dist b₀ b < dist a₀ b₀ / 3) :
    (metricPairs (pairCompacts a₀ b₀) (pairCompacts a b) : Set (X × X)) = {(a₀, a), (b₀, b)} := by
  have ha0 : 0 ≤ dist a₀ a := dist_nonneg
  have hb0 : 0 ≤ dist b₀ b := dist_nonneg
  have ht₁ : dist a₀ b₀ ≤ dist a₀ b + dist b₀ b := dist_comm b b₀ ▸ dist_triangle a₀ b b₀
  have ht₂ : dist a₀ b₀ ≤ dist a₀ a + dist b₀ a := dist_comm a b₀ ▸ dist_triangle a₀ a b₀
  have hp_a₀ : metricProjSet a₀ {a, b} = {a} := metricProjSet_pair_of_lt (by linarith)
  have hp_b₀ : metricProjSet b₀ {a, b} = {b} :=
    Set.pair_comm b a ▸ metricProjSet_pair_of_lt (by linarith)
  have hp_a : metricProjSet a {a₀, b₀} = {a₀} :=
    metricProjSet_pair_of_lt (by rw [dist_comm a a₀, dist_comm a b₀]; linarith)
  have hp_b : metricProjSet b {a₀, b₀} = {b₀} :=
    Set.pair_comm b₀ a₀ ▸ metricProjSet_pair_of_lt
      (by rw [dist_comm b b₀, dist_comm b a₀]; linarith)
  ext ⟨p₁, p₂⟩
  rw [coe_metricPairs, metricPairsSet_def, mem_ofPred_eq, mem_prod, coe_pairCompacts,
    coe_pairCompacts]
  dsimp only; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ⟨⟨hp₁, hp₂⟩, hproj⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hp₁ with hp₁ | hp₁ <;> rcases hp₂ with hp₂ | hp₂
    · exact Or.inl ⟨hp₁, hp₂⟩
    · rw [hp₁, hp₂] at hproj; rcases hproj with h1 | h2
      · rw [hp_b, mem_singleton_iff] at h1; exact Or.inr ⟨hp₁.trans h1, hp₂⟩
      · rw [hp_a₀, mem_singleton_iff] at h2; exact Or.inl ⟨hp₁, hp₂.trans h2⟩
    · rw [hp₁, hp₂] at hproj; rcases hproj with h1 | h2
      · rw [hp_a, mem_singleton_iff] at h1; exact Or.inl ⟨hp₁.trans h1, hp₂⟩
      · rw [hp_b₀, mem_singleton_iff] at h2; exact Or.inr ⟨hp₁, hp₂.trans h2⟩
    · exact Or.inr ⟨hp₁, hp₂⟩
  · rcases h with (⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩) <;> rw [hp₁, hp₂]
    · exact ⟨⟨Or.inl rfl, Or.inl rfl⟩, Or.inr (by rw [hp_a₀, mem_singleton_iff])⟩
    · exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, Or.inr (by rw [hp_b₀, mem_singleton_iff])⟩

private lemma coe_metricPairs_pairCompacts_of_eq {X : Type*} [MetricSpace X] {f g : ℝ → X}
    {c : X} {t₀ x : ℝ} (hf0 : f t₀ = c) (hg0 : g t₀ = c) :
    (metricPairs (pairCompacts (f t₀) (g t₀)) (pairCompacts (f x) (g x)) : Set (X × X)) =
      {(c, f x), (c, g x)} := by
  rw [hf0, hg0, pairCompacts_self]; ext ⟨u, v⟩
  rw [SetLike.mem_coe, mem_metricPairs_singleton_left_iff]; dsimp only
  change (u = c ∧ v ∈ ({f x, g x} : Set X)) ↔ (u, v) ∈ ({(c, f x), (c, g x)} : Set (X × X))
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]; tauto

private lemma anchoredDividedDiffSet_pairCompacts_of_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {c : E} {t₀ x : ℝ} (hf0 : f t₀ = c) (hg0 : g t₀ = c) :
    anchoredDividedDiffSet (fun t ↦ pairCompacts (f t) (g t)) t₀ x c =
      {(x - t₀)⁻¹ • (f x - c), (x - t₀)⁻¹ • (g x - c)} := by
  have hmp := coe_metricPairs_pairCompacts_of_eq (x := x) hf0 hg0
  ext v; rw [mem_anchoredDividedDiffSet_iff]
  change (∃ y, (c, y) ∈ (metricPairs (pairCompacts (f t₀) (g t₀)) (pairCompacts (f x) (g x)) :
    Set (E × E)) ∧ v = (x - t₀)⁻¹ • (y - c)) ↔ _
  rw [hmp]; simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, true_and]
  exact ⟨fun ⟨_, h, hv⟩ ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ hv)) (fun h2 ↦ Or.inr (h2 ▸ hv)),
    fun h ↦ h.elim (fun hv ↦ ⟨f x, Or.inl rfl, hv⟩) (fun hv ↦ ⟨g x, Or.inr rfl, hv⟩)⟩

private lemma hasMetricDerivAt_of_forall_punctured {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → NonemptyCompacts E} {D : E → NonemptyCompacts E} {t₀ : ℝ}
    (hbound : ∀ ε > 0, ∃ δ > 0, ∀ x, x ≠ t₀ → dist x t₀ < δ →
      ∀ y ∈ F t₀, Metric.hausdorffDist (D y : Set E) (anchoredDividedDiffSet F t₀ x y) < ε) :
    HasRightMetricDerivAt F D t₀ ∧ HasLeftMetricDerivAt F D t₀ :=
  ⟨hasRightMetricDerivAt_iff_forall.mpr fun ε hε ↦
      let ⟨δ, hδ, hpt⟩ := hbound ε hε
      ⟨δ, hδ, fun x hxpos hxlt y hy ↦ hpt x (sub_pos.mp hxpos).ne'
        (by rwa [Real.dist_eq, abs_of_pos hxpos]) y hy⟩,
    hasLeftMetricDerivAt_iff_forall.mpr fun ε hε ↦
      let ⟨δ, hδ, hpt⟩ := hbound ε hε
      ⟨δ, hδ, fun x hxpos hxlt y hy ↦ hpt x (sub_pos.mp hxpos).ne
        (by rwa [dist_comm, Real.dist_eq, abs_of_pos hxpos]) y hy⟩⟩

private lemma hasMetricDerivAt_pairCompacts_of_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {f' g' c : E} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) (hf0 : f t₀ = c) (hg0 : g t₀ = c) :
    HasRightMetricDerivAt (fun t ↦ pairCompacts (f t) (g t)) (fun _ ↦ pairCompacts f' g') t₀ ∧
    HasLeftMetricDerivAt (fun t ↦ pairCompacts (f t) (g t)) (fun _ ↦ pairCompacts f' g') t₀ := by
  refine hasMetricDerivAt_of_forall_punctured fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, hf_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hf) ε hε
  obtain ⟨δ₂, hδ₂, hg_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hg) ε hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hne hdist y hy ↦ ?_⟩
  have hy_eq : y = c := by
    change y ∈ ({f t₀, g t₀} : Set E) at hy
    rw [hf0, hg0, Set.pair_eq_singleton] at hy; exact mem_singleton_iff.mp hy
  subst hy_eq; rw [coe_pairCompacts, anchoredDividedDiffSet_pairCompacts_of_eq hf0 hg0]
  refine (hausdorffDist_pair_le f' g' _ _).trans_lt (max_lt ?_ ?_)
  · have h1 := hf_lim hne (hdist.trans_le (min_le_left _ _))
    rwa [slope_def_module, hf0, dist_comm] at h1
  · have h2 := hg_lim hne (hdist.trans_le (min_le_right _ _))
    rwa [slope_def_module, hg0, dist_comm] at h2

private lemma eventually_pairCompacts_of_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {t₀ : ℝ} (hf : ContinuousAt f t₀) (hg : ContinuousAt g t₀)
    (hne : f t₀ ≠ g t₀) :
    ∀ᶠ x in 𝓝 t₀,
      (metricPairs (pairCompacts (f t₀) (g t₀)) (pairCompacts (f x) (g x)) : Set (E × E)) =
        {(f t₀, f x), (g t₀, g x)} ∧
      anchoredDividedDiffSet (fun t ↦ pairCompacts (f t) (g t)) t₀ x (f t₀) =
        {(x - t₀)⁻¹ • (f x - f t₀)} ∧
      anchoredDividedDiffSet (fun t ↦ pairCompacts (f t) (g t)) t₀ x (g t₀) =
        {(x - t₀)⁻¹ • (g x - g t₀)} := by
  have hr : 0 < dist (f t₀) (g t₀) / 3 := div_pos (dist_pos.mpr hne) (by norm_num)
  have hev_f : ∀ᶠ x in 𝓝 t₀, dist (f t₀) (f x) < dist (f t₀) (g t₀) / 3 := by
    filter_upwards [hf.tendsto (Metric.ball_mem_nhds (f t₀) hr)] with x hx
    rw [mem_preimage, Metric.mem_ball, dist_comm] at hx; exact hx
  have hev_g : ∀ᶠ x in 𝓝 t₀, dist (g t₀) (g x) < dist (f t₀) (g t₀) / 3 := by
    filter_upwards [hg.tendsto (Metric.ball_mem_nhds (g t₀) hr)] with x hx
    rw [mem_preimage, Metric.mem_ball, dist_comm] at hx; exact hx
  filter_upwards [hev_f, hev_g] with x hfx hgx
  have hmp := metricPairs_pairCompacts_of_dist_lt hfx hgx
  refine ⟨hmp, ?_, ?_⟩
  · ext v; rw [mem_anchoredDividedDiffSet_iff]
    change (∃ y, (f t₀, y) ∈ (metricPairs (pairCompacts (f t₀) (g t₀))
      (pairCompacts (f x) (g x)) : Set (E × E)) ∧ v = (x - t₀)⁻¹ • (y - f t₀)) ↔ _
    rw [hmp]
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, true_and, hne, false_and, or_false,
      exists_eq_left]
  · ext v; rw [mem_anchoredDividedDiffSet_iff]
    change (∃ y, (g t₀, y) ∈ (metricPairs (pairCompacts (f t₀) (g t₀))
      (pairCompacts (f x) (g x)) : Set (E × E)) ∧ v = (x - t₀)⁻¹ • (y - g t₀)) ↔ _
    rw [hmp]
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq, hne.symm, false_and, true_and,
      false_or, exists_eq_left]

private lemma hasMetricDerivAt_pairCompacts_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {f' g' : E} {t₀ : ℝ}
    (hf : HasDerivAt f f' t₀) (hg : HasDerivAt g g' t₀) (hne : f t₀ ≠ g t₀) :
    let D : E → NonemptyCompacts E := fun y ↦
      @dite _ (y = f t₀) (Classical.propDecidable _) (fun _ ↦ {f'}) (fun _ ↦ {g'})
    HasRightMetricDerivAt (fun t ↦ pairCompacts (f t) (g t)) D t₀ ∧
      HasLeftMetricDerivAt (fun t ↦ pairCompacts (f t) (g t)) D t₀ := by
  intro D
  refine hasMetricDerivAt_of_forall_punctured fun ε hε ↦ ?_
  obtain ⟨δ₀, hδ₀, hev⟩ := Metric.mem_nhds_iff.mp
    (eventually_pairCompacts_of_ne hf.continuousAt hg.continuousAt hne)
  obtain ⟨δ₁, hδ₁, hf_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hf) ε hε
  obtain ⟨δ₂, hδ₂, hg_lim⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hg) ε hε
  refine ⟨min δ₀ (min δ₁ δ₂), lt_min hδ₀ (lt_min hδ₁ hδ₂), fun x hne_x hdist y hy ↦ ?_⟩
  obtain ⟨_, hdd_f, hdd_g⟩ := hev (hdist.trans_le (min_le_left _ _))
  change y ∈ ({f t₀, g t₀} : Set E) at hy
  rcases hy with rfl | hy
  · have hDy : D (f t₀) = {f'} := dite_eq_left rfl
    rw [hDy, NonemptyCompacts.coe_singleton, hdd_f, Metric.hausdorffDist_singleton]
    have h1 := hf_lim hne_x (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rwa [slope_def_module, dist_comm] at h1
  · rw [mem_singleton_iff] at hy; subst hy
    have hDy : D (g t₀) = {g'} := dite_eq_right hne.symm
    rw [hDy, NonemptyCompacts.coe_singleton, hdd_g, Metric.hausdorffDist_singleton]
    have h2 := hg_lim hne_x (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rwa [slope_def_module, dist_comm] at h2

private lemma eventually_shift_pairCompacts_of_ne {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {t₀ : ℝ} (ht1 : t₀ ≠ 1) (hf : ContinuousAt f t₀)
    (hg : ContinuousAt g t₀) (hne : f t₀ ≠ g t₀) :
    ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
      h ≠ 0 ∧ ((t₀ ≤ 1 ∧ t₀ + h ≤ 1) ∨ (1 ≤ t₀ ∧ 1 ≤ t₀ + h)) ∧
      (metricPairs (pairCompacts (f t₀) (g t₀)) (pairCompacts (f (t₀ + h)) (g (t₀ + h))) :
        Set (E × E)) = {(f t₀, f (t₀ + h)), (g t₀, g (t₀ + h))} ∧
      anchoredDividedDiffSet (fun t ↦ pairCompacts (f t) (g t)) t₀ (t₀ + h) (f t₀) =
        {(t₀ + h - t₀)⁻¹ • (f (t₀ + h) - f t₀)} ∧
      anchoredDividedDiffSet (fun t ↦ pairCompacts (f t) (g t)) t₀ (t₀ + h) (g t₀) =
        {(t₀ + h - t₀)⁻¹ • (g (t₀ + h) - g t₀)} := by
  have hside : ∀ᶠ h in 𝓝 (0 : ℝ), (t₀ ≤ 1 ∧ t₀ + h ≤ 1) ∨ (1 ≤ t₀ ∧ 1 ≤ t₀ + h) := by
    rcases ht1.lt_or_gt with hlt | hgt
    · filter_upwards [(isOpen_lt (continuous_const.add continuous_id) continuous_const).mem_nhds
        (by simpa using hlt)] with h hh using Or.inl ⟨hlt.le, hh.le⟩
    · filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds
        (by simpa using hgt)] with h hh using Or.inr ⟨hgt.le, hh.le⟩
  have hcont0 : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
    have hc : ContinuousAt (fun h : ℝ ↦ t₀ + h) 0 := by fun_prop
    simpa only [add_zero] using hc.tendsto
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hside,
    nhdsWithin_le_nhds (hcont0.eventually (eventually_pairCompacts_of_ne hf hg hne))] with
    h hh hs hp using ⟨mem_compl_singleton_iff.mp hh, hs, hp⟩

end TwoBranchHelpers

/-! ### Two-branch power multifunction $F(x) = \{x^\alpha, x^\beta\}$ -/

section TwoPowerSVF

/-- The two-branch power multifunction $F(x) = \{x^\alpha, x^\beta\}$ into `NonemptyCompacts ℝ`. -/
def twoPowerSVF (α β : ℕ) (x : ℝ) : NonemptyCompacts ℝ :=
  ⟨⟨{x ^ α, x ^ β}, isCompact_singleton.insert (x ^ α)⟩, Set.insert_nonempty (x ^ α) {x ^ β}⟩

/-- Definitional unfolding of `SetValuedMap.twoPowerSVF`. -/
theorem twoPowerSVF_def (α β : ℕ) (x : ℝ) :
    twoPowerSVF α β x =
      ⟨⟨{x ^ α, x ^ β}, isCompact_singleton.insert (x ^ α)⟩,
        Set.insert_nonempty (x ^ α) {x ^ β}⟩ := rfl

@[simp, norm_cast]
theorem coe_twoPowerSVF (α β : ℕ) (x : ℝ) :
    (twoPowerSVF α β x : Set ℝ) = {x ^ α, x ^ β} := rfl

@[simp, grind =]
theorem mem_twoPowerSVF_iff {α β : ℕ} {x y : ℝ} :
    y ∈ twoPowerSVF α β x ↔ y = x ^ α ∨ y = x ^ β := by
  change y ∈ ({x ^ α, x ^ β} : Set ℝ) ↔ _; simp

/-- Symmetry of `twoPowerSVF` in the exponents `α` and `β`. -/
theorem twoPowerSVF_comm (α β : ℕ) (x : ℝ) : twoPowerSVF α β x = twoPowerSVF β α x :=
  NonemptyCompacts.ext (Set.pair_comm (x ^ α) (x ^ β))

/-- The canonical lift of `twoPowerSVF` into $\mathcal{K}_1$. -/
def twoPowerEuclideanSVF (α β : ℕ) (x : ℝ) : EuclideanCompacts 1 :=
  mapLinearIsometryEquiv euclideanOneEquiv (twoPowerSVF α β x)

/-- Definitional unfolding of `SetValuedMap.twoPowerEuclideanSVF`. -/
theorem twoPowerEuclideanSVF_def (α β : ℕ) (x : ℝ) :
    twoPowerEuclideanSVF α β x = mapLinearIsometryEquiv euclideanOneEquiv (twoPowerSVF α β x) := rfl

@[simp, norm_cast]
theorem coe_twoPowerEuclideanSVF (α β : ℕ) (x : ℝ) :
    (twoPowerEuclideanSVF α β x : Set (EuclideanSpace ℝ (Fin 1))) =
      {euclideanOneEquiv (x ^ α), euclideanOneEquiv (x ^ β)} := by
  rw [twoPowerEuclideanSVF_def, coe_mapLinearIsometryEquiv, coe_twoPowerSVF, Set.image_pair]

@[simp, grind =]
theorem mem_twoPowerEuclideanSVF_iff {α β : ℕ} {x : ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ twoPowerEuclideanSVF α β x ↔
      v = euclideanOneEquiv (x ^ α) ∨ v = euclideanOneEquiv (x ^ β) := by
  rw [← SetLike.mem_coe, coe_twoPowerEuclideanSVF, mem_insert_iff, mem_singleton_iff]

/-- At $x_0 = 1$, the carrier of `twoPowerSVF α β 1` collapses to `{1}`. -/
theorem coe_twoPowerSVF_one (α β : ℕ) : (twoPowerSVF α β 1 : Set ℝ) = {1} := by
  rw [coe_twoPowerSVF, one_pow, one_pow, Set.pair_eq_singleton]

/-- Metric pairs between `twoPowerSVF α β 1` and `twoPowerSVF α β (1 + h)` at $x_0 = 1$. -/
theorem coe_metricPairs_twoPowerSVF_one (α β : ℕ) (h : ℝ) :
    (metricPairs (twoPowerSVF α β 1) (twoPowerSVF α β (1 + h)) : Set (ℝ × ℝ)) =
      {(1, (1 + h) ^ α), (1, (1 + h) ^ β)} :=
  coe_metricPairs_pairCompacts_of_eq (f := fun x : ℝ ↦ x ^ α) (g := fun x : ℝ ↦ x ^ β)
    (t₀ := 1) (x := 1 + h) (one_pow α) (one_pow β)

/-- Anchored first metric divided difference of `twoPowerSVF α β` at $x_0 = 1$ for $h \neq 0$. -/
theorem anchoredDividedDiffSet_twoPowerSVF_one (α β : ℕ) {h : ℝ} (hh : h ≠ 0) :
    anchoredDividedDiffSet (twoPowerSVF α β) 1 (1 + h) 1 =
      {((1 + h) ^ α - 1) / h, ((1 + h) ^ β - 1) / h} := by
  have heq := anchoredDividedDiffSet_pairCompacts_of_eq
    (f := fun x : ℝ ↦ x ^ α) (g := fun x : ℝ ↦ x ^ β) (t₀ := 1) (x := 1 + h)
    (one_pow α) (one_pow β)
  have hdiv : ∀ u : ℝ, (1 + h - 1)⁻¹ • (u - 1) = (u - 1) / h := fun u ↦ by
    rw [add_sub_cancel_left, smul_eq_mul, eq_div_iff hh, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hh, one_mul]
  change anchoredDividedDiffSet (fun t ↦ pairCompacts (t ^ α) (t ^ β)) 1 (1 + h) 1 = _
  rw [heq, hdiv, hdiv]

/-- Branch separation `x₀ ^ α ≠ x₀ ^ β` and carrier nontriviality for `x₀ ∈ (0, 2)`, `x₀ ≠ 1`. -/
theorem pow_ne_pow_and_nontrivial_twoPowerSVF {α β : ℕ} (hαβ : α ≠ β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x₀ ≠ 1) :
    x₀ ^ α ≠ x₀ ^ β ∧ (twoPowerSVF α β x₀ : Set ℝ).Nontrivial := by
  have hne : x₀ ^ α ≠ x₀ ^ β := (pow_right_injective₀ hx₀.1 hx1).ne hαβ
  exact ⟨hne, ⟨x₀ ^ α, by simp, x₀ ^ β, by simp, hne⟩⟩

/-- Eventual metric-pair and anchored divided-difference formulas for `twoPowerSVF α β` at
`x₀ ∈ (0, 2)`, `x₀ ≠ 1`. -/
theorem eventually_twoPowerSVF_ne_one {α β : ℕ} (hαβ : α ≠ β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x₀ ≠ 1) :
    ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
      ((x₀ ≤ 1 ∧ x₀ + h ≤ 1) ∨ (1 ≤ x₀ ∧ 1 ≤ x₀ + h)) ∧
      (metricPairs (twoPowerSVF α β x₀) (twoPowerSVF α β (x₀ + h)) : Set (ℝ × ℝ)) =
        {(x₀ ^ α, (x₀ + h) ^ α), (x₀ ^ β, (x₀ + h) ^ β)} ∧
      anchoredDividedDiffSet (twoPowerSVF α β) x₀ (x₀ + h) (x₀ ^ α) =
        {((x₀ + h) ^ α - x₀ ^ α) / h} ∧
      anchoredDividedDiffSet (twoPowerSVF α β) x₀ (x₀ + h) (x₀ ^ β) =
        {((x₀ + h) ^ β - x₀ ^ β) / h} := by
  have hne := (pow_ne_pow_and_nontrivial_twoPowerSVF hαβ hx₀ hx1).1
  filter_upwards [eventually_shift_pairCompacts_of_ne (f := fun x : ℝ ↦ x ^ α)
    (g := fun x : ℝ ↦ x ^ β) hx1 (continuousAt_id.pow α) (continuousAt_id.pow β) hne] with
    h ⟨hh_ne, hside, hmp, hdd_α, hdd_β⟩
  have hdiv : ∀ u v : ℝ, (x₀ + h - x₀)⁻¹ • (u - v) = (u - v) / h := fun u v ↦ by
    rw [add_sub_cancel_left, smul_eq_mul, eq_div_iff hh_ne, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ hh_ne, one_mul]
  exact ⟨hside, hmp, hdd_α.trans (by rw [hdiv]), hdd_β.trans (by rw [hdiv])⟩

private lemma hasDerivAt_pow_of_one_le {n : ℕ} (hn : 1 ≤ n) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x ^ n) ((n : ℝ) * x₀ ^ (n - 1)) x₀ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) x₀

/-- For `α ≠ β`, `twoPowerSVF α β` is two-sided metrically differentiable on `(0, 2)`. -/
theorem isMetricallyDiffAt_twoPowerSVF {α β : ℕ} (hαβ : α ≠ β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) : IsMetricallyDiffAt (twoPowerSVF α β) x₀ := by
  by_cases hx1 : x₀ = 1
  · subst hx1
    obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_eq (hasDerivAt_pow α 1)
      (hasDerivAt_pow β 1) (one_pow α) (one_pow β)
    exact ⟨⟨_, hR⟩, ⟨_, hL⟩⟩
  · have hne := (pow_ne_pow_and_nontrivial_twoPowerSVF hαβ hx₀ hx1).1
    obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_ne (hasDerivAt_pow α x₀)
      (hasDerivAt_pow β x₀) hne
    exact ⟨⟨_, hR⟩, ⟨_, hL⟩⟩

/-- For `α ≠ β`, `twoPowerEuclideanSVF α β` is two-sided metrically differentiable on `(0, 2)`. -/
theorem isMetricallyDiffAt_twoPowerEuclideanSVF {α β : ℕ} (hαβ : α ≠ β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) : IsMetricallyDiffAt (twoPowerEuclideanSVF α β) x₀ :=
  (isMetricallyDiffAt_mapLinearIsometryEquiv_iff euclideanOneEquiv).mpr
    (isMetricallyDiffAt_twoPowerSVF hαβ hx₀)

/-- Right anchored metric derivative of `twoPowerSVF α β` at `(1, 1)` equals `{α, β}`. -/
theorem coe_rightMetricDerivAnchored_twoPowerSVF_one (α β : ℕ) :
    (rightMetricDerivAnchored (twoPowerSVF α β) 1 1 : Set ℝ) = {(α : ℝ), (β : ℝ)} := by
  have hf : HasDerivAt (fun x : ℝ ↦ x ^ α) (α : ℝ) 1 := by simpa using hasDerivAt_pow α (1 : ℝ)
  have hg : HasDerivAt (fun x : ℝ ↦ x ^ β) (β : ℝ) 1 := by simpa using hasDerivAt_pow β (1 : ℝ)
  obtain ⟨hR, _⟩ := hasMetricDerivAt_pairCompacts_of_eq hf hg (one_pow α) (one_pow β)
  have hy : (1 : ℝ) ∈ twoPowerSVF α β 1 := by simp
  have heq : rightMetricDerivAnchored (twoPowerSVF α β) 1 1 = pairCompacts (α : ℝ) (β : ℝ) :=
    hR.rightMetricDerivAnchored_eq hy
  rw [heq, coe_pairCompacts]

/-- Equality of left and right anchored metric derivatives of `twoPowerSVF α β` at `(1, 1)`. -/
theorem leftMetricDerivAnchored_twoPowerSVF_one (α β : ℕ) :
    leftMetricDerivAnchored (twoPowerSVF α β) 1 1 =
      rightMetricDerivAnchored (twoPowerSVF α β) 1 1 := by
  have hf : HasDerivAt (fun x : ℝ ↦ x ^ α) (α : ℝ) 1 := by simpa using hasDerivAt_pow α (1 : ℝ)
  have hg : HasDerivAt (fun x : ℝ ↦ x ^ β) (β : ℝ) 1 := by simpa using hasDerivAt_pow β (1 : ℝ)
  obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_eq hf hg (one_pow α) (one_pow β)
  have hy : (1 : ℝ) ∈ twoPowerSVF α β 1 := by simp
  exact (hL.leftMetricDerivAnchored_eq hy).trans (hR.rightMetricDerivAnchored_eq hy).symm

/-- Right anchored metric derivative of `twoPowerSVF α β` at `(x₀, x₀ ^ α)` for `x₀ ≠ 1`. -/
theorem coe_rightMetricDerivAnchored_twoPowerSVF_fst {α β : ℕ} (hα : 1 ≤ α) (hαβ : α ≠ β)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x₀ ≠ 1) :
    (rightMetricDerivAnchored (twoPowerSVF α β) x₀ (x₀ ^ α) : Set ℝ) =
      {(α : ℝ) * x₀ ^ (α - 1)} := by
  have hne := (pow_ne_pow_and_nontrivial_twoPowerSVF hαβ hx₀ hx1).1
  obtain ⟨hR, _⟩ := hasMetricDerivAt_pairCompacts_of_ne
    (hasDerivAt_pow_of_one_le hα x₀) (hasDerivAt_pow β x₀) hne
  have heq := hR.rightMetricDerivAnchored_eq (mem_twoPowerSVF_iff.mpr (Or.inl rfl))
  change (rightMetricDerivAnchored (fun t ↦ pairCompacts (t ^ α) (t ^ β)) x₀ (x₀ ^ α) : Set ℝ) = _
  rw [heq, dite_eq_left rfl, NonemptyCompacts.coe_singleton]

/-- Right anchored metric derivative of `twoPowerSVF α β` at `(x₀, x₀ ^ β)` for `x₀ ≠ 1`. -/
theorem coe_rightMetricDerivAnchored_twoPowerSVF_snd {α β : ℕ} (hβ : 1 ≤ β) (hαβ : α ≠ β)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x₀ ≠ 1) :
    (rightMetricDerivAnchored (twoPowerSVF α β) x₀ (x₀ ^ β) : Set ℝ) =
      {(β : ℝ) * x₀ ^ (β - 1)} := by
  rw [show twoPowerSVF α β = twoPowerSVF β α from funext (twoPowerSVF_comm α β)]
  exact coe_rightMetricDerivAnchored_twoPowerSVF_fst hβ hαβ.symm hx₀ hx1

/-- Coincidence of left and right anchored metric derivatives of `twoPowerSVF α β` on `(0, 2)`. -/
theorem leftMetricDerivAnchored_twoPowerSVF_eq_right {α β : ℕ} (hαβ : α ≠ β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) {y : ℝ} (hy : y ∈ twoPowerSVF α β x₀) :
    leftMetricDerivAnchored (twoPowerSVF α β) x₀ y =
      rightMetricDerivAnchored (twoPowerSVF α β) x₀ y := by
  by_cases hx1 : x₀ = 1
  · subst hx1; have hy1 : y = 1 := by simpa using hy
    subst hy1; exact leftMetricDerivAnchored_twoPowerSVF_one α β
  · have hne := (pow_ne_pow_and_nontrivial_twoPowerSVF hαβ hx₀ hx1).1
    obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_ne (hasDerivAt_pow α x₀)
      (hasDerivAt_pow β x₀) hne
    exact (hL.leftMetricDerivAnchored_eq hy).trans (hR.rightMetricDerivAnchored_eq hy).symm

/-- Coincidence of left and right anchored metric derivatives of `twoPowerEuclideanSVF α β` on
`(0, 2)`. -/
theorem leftMetricDerivAnchored_twoPowerEuclideanSVF_eq_right {α β : ℕ} (hαβ : α ≠ β) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 2) {v : EuclideanSpace ℝ (Fin 1)}
    (hv : v ∈ twoPowerEuclideanSVF α β x₀) :
    leftMetricDerivAnchored (twoPowerEuclideanSVF α β) x₀ v =
      rightMetricDerivAnchored (twoPowerEuclideanSVF α β) x₀ v := by
  have hy : euclideanOneEquiv.symm v ∈ twoPowerSVF α β x₀ := by
    rwa [twoPowerEuclideanSVF_def, mem_mapLinearIsometryEquiv_iff] at hv
  have hL := leftMetricDerivAnchored_mapLinearIsometryEquiv euclideanOneEquiv (twoPowerSVF α β)
    x₀ hy
  have hR := rightMetricDerivAnchored_mapLinearIsometryEquiv euclideanOneEquiv (twoPowerSVF α β)
    x₀ hy
  rw [euclideanOneEquiv.apply_symm_apply] at hL hR
  exact hL.trans ((congrArg _ (leftMetricDerivAnchored_twoPowerSVF_eq_right hαβ hx₀ hy)).trans
    hR.symm)

end TwoPowerSVF

/-! ### Linear interval multifunction $F(x) = [0, 1 + x]$ and boundary disparity -/

section LinearIntervalSVF

/-- The linear interval multifunction $F(x) = [0, \max(0, 1 + x)]$, agreeing with $[0, 1 + x]$ on
$[-1, \infty)$. -/
def linearIntervalSVF (x : ℝ) : NonemptyCompacts ℝ :=
  ⟨⟨Set.Icc 0 (max 0 (1 + x)), isCompact_Icc⟩, Set.nonempty_Icc.mpr (le_max_left 0 (1 + x))⟩

/-- Definitional unfolding of `SetValuedMap.linearIntervalSVF`. -/
theorem linearIntervalSVF_def (x : ℝ) :
    linearIntervalSVF x =
      ⟨⟨Set.Icc 0 (max 0 (1 + x)), isCompact_Icc⟩,
        Set.nonempty_Icc.mpr (le_max_left 0 (1 + x))⟩ := rfl

@[simp, norm_cast]
theorem coe_linearIntervalSVF (x : ℝ) :
    (linearIntervalSVF x : Set ℝ) = Set.Icc 0 (max 0 (1 + x)) := rfl

@[simp, grind =]
theorem mem_linearIntervalSVF_iff {x y : ℝ} :
    y ∈ linearIntervalSVF x ↔ 0 ≤ y ∧ y ≤ max 0 (1 + x) := Iff.rfl

/-- For `x ≥ -1`, `linearIntervalSVF x` has carrier `[0, 1 + x]`. -/
theorem coe_linearIntervalSVF_of_ge_neg_one {x : ℝ} (hx : -1 ≤ x) :
    (linearIntervalSVF x : Set ℝ) = Set.Icc 0 (1 + x) := by
  rw [coe_linearIntervalSVF, max_eq_right (by linarith)]

/-- At `x = 0`, `linearIntervalSVF 0` has carrier `[0, 1]`. -/
theorem coe_linearIntervalSVF_zero : (linearIntervalSVF 0 : Set ℝ) = Set.Icc 0 1 := by simp

/-- The canonical lift of `linearIntervalSVF` into $\mathcal{K}_1$. -/
def linearIntervalEuclideanSVF (x : ℝ) : EuclideanCompacts 1 :=
  mapLinearIsometryEquiv euclideanOneEquiv (linearIntervalSVF x)

/-- Definitional unfolding of `SetValuedMap.linearIntervalEuclideanSVF`. -/
theorem linearIntervalEuclideanSVF_def (x : ℝ) :
    linearIntervalEuclideanSVF x =
      mapLinearIsometryEquiv euclideanOneEquiv (linearIntervalSVF x) := rfl

@[simp, norm_cast]
theorem coe_linearIntervalEuclideanSVF (x : ℝ) :
    (linearIntervalEuclideanSVF x : Set (EuclideanSpace ℝ (Fin 1))) =
      euclideanOneEquiv '' Set.Icc 0 (max 0 (1 + x)) := rfl

@[simp, grind =]
theorem mem_linearIntervalEuclideanSVF_iff {x : ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ linearIntervalEuclideanSVF x ↔ 0 ≤ v 0 ∧ v 0 ≤ max 0 (1 + x) := by
  rw [linearIntervalEuclideanSVF_def, mem_mapLinearIsometryEquiv_iff,
    euclideanOneEquiv_symm_apply, mem_linearIntervalSVF_iff]

private lemma metricProjSet_Icc_zero {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    metricProjSet y (Set.Icc 0 c) = {min y c} := by
  rcases le_total y c with hyc | hcy
  · rw [min_eq_left hyc]; exact metricProjSet_of_mem ⟨hy, hyc⟩
  · rw [min_eq_right hcy]
    have hinf : Metric.infDist y (Set.Icc 0 c) = y - c := by
      refine le_antisymm ?_ ?_
      · exact (Metric.infDist_le_dist_of_mem (⟨hc, le_rfl⟩ : c ∈ Set.Icc 0 c)).trans_eq
          (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcy)])
      · rw [Metric.le_infDist (Set.nonempty_Icc.mpr hc)]; intro z hz
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hz.2.trans hcy))]; linarith [hz.2]
    ext z; rw [mem_metricProjSet_iff, hinf, mem_singleton_iff]
    refine ⟨fun ⟨hz, hd⟩ ↦ ?_, fun hzc ↦ ?_⟩
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hz.2.trans hcy))] at hd; linarith
    · subst hzc; exact ⟨⟨hc, le_rfl⟩, by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcy)]⟩

/-- Right-side metric pairs between `linearIntervalSVF 0` and `linearIntervalSVF h` (`0 < h`). -/
theorem coe_metricPairs_linearIntervalSVF_right {h : ℝ} (hh : 0 < h) :
    (metricPairs (linearIntervalSVF 0) (linearIntervalSVF h) : Set (ℝ × ℝ)) =
      {p | (p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 = p.1) ∨
        (p.1 = 1 ∧ p.2 ∈ Set.Icc 1 (1 + h))} := by
  have hc₀ : (linearIntervalSVF 0 : Set ℝ) = Set.Icc 0 1 := coe_linearIntervalSVF_zero
  have hch : (linearIntervalSVF h : Set ℝ) = Set.Icc 0 (1 + h) :=
    coe_linearIntervalSVF_of_ge_neg_one (by linarith)
  ext ⟨a, b⟩
  rw [coe_metricPairs, metricPairsSet_def, mem_ofPred_eq, mem_prod, hc₀, hch, mem_ofPred_eq]
  dsimp only; constructor
  · rintro ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hproj⟩
    rw [metricProjSet_Icc_zero zero_le_one hb0,
      metricProjSet_Icc_zero (by linarith) ha0, mem_singleton_iff, mem_singleton_iff] at hproj
    rcases ha1.lt_or_eq with ha_lt | rfl
    · refine Or.inl ⟨⟨ha0, ha_lt⟩, ?_⟩
      rcases hproj with ha_eq | hb_eq
      · by_cases hb_lt : b ≤ 1
        · rw [min_eq_left hb_lt] at ha_eq; exact ha_eq.symm
        · rw [min_eq_right (le_of_not_ge hb_lt)] at ha_eq; linarith
      · rw [min_eq_left (by linarith)] at hb_eq; exact hb_eq
    · refine Or.inr ⟨rfl, ?_, hb1⟩
      rcases hproj with ha_eq | hb_eq
      · by_contra hb_lt; push Not at hb_lt; rw [min_eq_left hb_lt.le] at ha_eq; linarith
      · rw [min_eq_left (by linarith)] at hb_eq; linarith
  · rintro (⟨⟨ha0, ha1⟩, hb_eq⟩ | ⟨rfl, ⟨hb1, hb1h⟩⟩)
    · change b = a at hb_eq; subst hb_eq
      refine ⟨⟨⟨ha0, ha1.le⟩, ⟨ha0, by linarith⟩⟩, Or.inl ?_⟩
      rw [metricProjSet_Icc_zero zero_le_one ha0, min_eq_left ha1.le, mem_singleton_iff]
    · refine ⟨⟨⟨zero_le_one, le_rfl⟩, ⟨by linarith, hb1h⟩⟩, Or.inl ?_⟩
      rw [metricProjSet_Icc_zero zero_le_one (by linarith), min_eq_right hb1, mem_singleton_iff]

/-- Right anchored divided difference `[0, h]^M F|_y = {0}` for `0 < h` and `y ∈ [0, 1)`. -/
theorem anchoredDividedDiffSet_linearIntervalSVF_right_of_lt_one {h y : ℝ} (hh : 0 < h)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    anchoredDividedDiffSet linearIntervalSVF 0 h y = {0} := by
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_singleton_iff]
  change (∃ z, (y, z) ∈ (metricPairs (linearIntervalSVF 0) (linearIntervalSVF h) : Set (ℝ × ℝ)) ∧
    v = (h - 0)⁻¹ • (z - y)) ↔ v = 0
  rw [coe_metricPairs_linearIntervalSVF_right hh]
  simp only [mem_ofPred_eq, mem_Ico, mem_Icc, hy0, hy1, and_self, true_and, hy1.ne, false_and,
    or_false]
  exact ⟨fun ⟨_, rfl, hv⟩ ↦ by simp [hv], fun hv ↦ ⟨y, rfl, by simp [hv]⟩⟩

/-- Right anchored divided difference `[0, h]^M F|_1 = [0, 1]` for `0 < h`. -/
theorem anchoredDividedDiffSet_linearIntervalSVF_right_one {h : ℝ} (hh : 0 < h) :
    anchoredDividedDiffSet linearIntervalSVF 0 h 1 = Set.Icc 0 1 := by
  ext v; rw [mem_anchoredDividedDiffSet_iff]
  change (∃ z, (1, z) ∈ (metricPairs (linearIntervalSVF 0) (linearIntervalSVF h) : Set (ℝ × ℝ)) ∧
    v = (h - 0)⁻¹ • (z - 1)) ↔ v ∈ Set.Icc 0 1
  rw [coe_metricPairs_linearIntervalSVF_right hh]
  simp only [mem_ofPred_eq, mem_Ico, lt_self_iff_false, and_false, false_and, true_and, false_or,
    mem_Icc, sub_zero, smul_eq_mul]
  refine ⟨?_, fun ⟨hv0, hv1⟩ ↦ ⟨1 + h * v, ⟨by nlinarith, by nlinarith⟩,
    by rw [add_sub_cancel_left, inv_mul_cancel_left₀ hh.ne']⟩⟩
  rintro ⟨z, ⟨hz1, hzh⟩, rfl⟩
  refine ⟨mul_nonneg (inv_nonneg.mpr hh.le) (sub_nonneg.mpr hz1), ?_⟩
  rw [inv_mul_le_iff₀ hh, mul_one]; linarith

private def linearIntervalRightDeriv (y : ℝ) : NonemptyCompacts ℝ :=
  if y < 1 then {0} else ⟨⟨Set.Icc 0 1, isCompact_Icc⟩, Set.nonempty_Icc.mpr zero_le_one⟩

private lemma hasRightMetricDerivAt_linearIntervalSVF_zero :
    HasRightMetricDerivAt linearIntervalSVF linearIntervalRightDeriv 0 := by
  refine hasRightMetricDerivAt_iff_forall.mpr fun ε hε ↦ ⟨1, one_pos, fun x hxpos _ y hy ↦ ?_⟩
  rw [sub_zero] at hxpos; rw [← SetLike.mem_coe, coe_linearIntervalSVF_zero, mem_Icc] at hy
  rcases hy.2.lt_or_eq with hy1 | rfl
  · have hDy : (linearIntervalRightDeriv y : Set ℝ) = {0} := by
      dsimp only [linearIntervalRightDeriv]; rw [ite_eq_left hy1, NonemptyCompacts.coe_singleton]
    rw [hDy, anchoredDividedDiffSet_linearIntervalSVF_right_of_lt_one hxpos hy.1 hy1,
      Metric.hausdorffDist_self_zero]; exact hε
  · have hD1 : (linearIntervalRightDeriv 1 : Set ℝ) = Set.Icc 0 1 := by
      dsimp only [linearIntervalRightDeriv]; rw [ite_eq_right (lt_irrefl 1)]; rfl
    rw [hD1, anchoredDividedDiffSet_linearIntervalSVF_right_one hxpos,
      Metric.hausdorffDist_self_zero]; exact hε

/-- `linearIntervalSVF` is metrically differentiable from the right at `0`. -/
theorem isRightMetricallyDiffAt_linearIntervalSVF_zero :
    IsRightMetricallyDiffAt linearIntervalSVF 0 :=
  ⟨linearIntervalRightDeriv, hasRightMetricDerivAt_linearIntervalSVF_zero⟩

/-- `linearIntervalEuclideanSVF` is metrically differentiable from the right at `0`. -/
theorem isRightMetricallyDiffAt_linearIntervalEuclideanSVF_zero :
    IsRightMetricallyDiffAt linearIntervalEuclideanSVF 0 :=
  (isRightMetricallyDiffAt_mapLinearIsometryEquiv_iff euclideanOneEquiv).mpr
    isRightMetricallyDiffAt_linearIntervalSVF_zero

/-- Right anchored metric derivative `{0}` of `linearIntervalSVF` at `0` for `y ∈ [0, 1)`. -/
theorem coe_rightMetricDerivAnchored_linearIntervalSVF_of_lt_one {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    (rightMetricDerivAnchored linearIntervalSVF 0 y : Set ℝ) = {0} := by
  have hy_mem : y ∈ linearIntervalSVF 0 := by
    rw [← SetLike.mem_coe, coe_linearIntervalSVF_zero]; exact ⟨hy.1, hy.2.le⟩
  rw [hasRightMetricDerivAt_linearIntervalSVF_zero.rightMetricDerivAnchored_eq hy_mem]
  dsimp only [linearIntervalRightDeriv]; rw [ite_eq_left hy.2, NonemptyCompacts.coe_singleton]

/-- Right anchored metric derivative `[0, 1]` of `linearIntervalSVF` at `(0, 1)`. -/
theorem coe_rightMetricDerivAnchored_linearIntervalSVF_one :
    (rightMetricDerivAnchored linearIntervalSVF 0 1 : Set ℝ) = Set.Icc 0 1 := by
  have h1_mem : (1 : ℝ) ∈ linearIntervalSVF 0 := by simp
  rw [hasRightMetricDerivAt_linearIntervalSVF_zero.rightMetricDerivAnchored_eq h1_mem]
  dsimp only [linearIntervalRightDeriv]; rw [ite_eq_right (lt_irrefl 1)]; rfl

/-! ### Complete left-side divided differences of `linearIntervalSVF` at `0` -/

private lemma mem_metricPairs_linearIntervalSVF_left_iff {h y z : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (y, z) ∈ metricPairs (linearIntervalSVF 0) (linearIntervalSVF (-h)) ↔ z = min y (1 - h) := by
  have hc₀ : (linearIntervalSVF 0 : Set ℝ) = Set.Icc 0 1 := coe_linearIntervalSVF_zero
  have hch : (linearIntervalSVF (-h) : Set ℝ) = Set.Icc 0 (1 - h) := by
    simpa [sub_eq_add_neg] using coe_linearIntervalSVF_of_ge_neg_one (x := -h) (by linarith)
  rw [← SetLike.mem_coe, coe_metricPairs, metricPairsSet_def, mem_ofPred_eq, mem_prod, hc₀, hch]
  dsimp only; constructor
  · rintro ⟨⟨_, ⟨hz0, hz1⟩⟩, hproj⟩
    rw [metricProjSet_Icc_zero zero_le_one hz0,
      metricProjSet_Icc_zero (by linarith) hy.1, mem_singleton_iff, mem_singleton_iff] at hproj
    rcases hproj with hy_eq | hz_eq
    · rw [min_eq_left (by linarith)] at hy_eq; subst hy_eq; exact (min_eq_left hz1).symm
    · exact hz_eq
  · rintro rfl
    refine ⟨⟨hy, ⟨le_min hy.1 (by linarith), min_le_right _ _⟩⟩, Or.inr ?_⟩
    rw [metricProjSet_Icc_zero (by linarith) hy.1, mem_singleton_iff]

private lemma anchoredDividedDiffSet_linearIntervalSVF_left_eq {h y : ℝ} (hh0 : 0 < h)
    (hh1 : h ≤ 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    anchoredDividedDiffSet linearIntervalSVF 0 (-h) y = {(y - min y (1 - h)) / h} := by
  ext v; rw [mem_anchoredDividedDiffSet_iff, mem_singleton_iff]
  simp only [mem_metricPairs_linearIntervalSVF_left_iff hh0 hh1 hy, sub_zero, smul_eq_mul,
    exists_eq_left]
  have hcalc : (-h)⁻¹ * (min y (1 - h) - y) = (y - min y (1 - h)) / h := by
    rw [eq_div_iff hh0.ne', inv_neg]
    calc
      -(h⁻¹) * (min y (1 - h) - y) * h = (h⁻¹ * h) * (y - min y (1 - h)) := by ring
      _ = y - min y (1 - h) := by rw [inv_mul_cancel₀ hh0.ne', one_mul]
  rw [hcalc]

/-- Left anchored divided difference `[0, -h]^M F|_y = {0}` for `0 < h < 1` and `y ∈ [0, 1 - h]`. -/
theorem anchoredDividedDiffSet_linearIntervalSVF_left_of_le {h y : ℝ} (hh0 : 0 < h) (hh1 : h < 1)
    (hy : y ∈ Set.Icc (0 : ℝ) (1 - h)) :
    anchoredDividedDiffSet linearIntervalSVF 0 (-h) y = {0} := by
  rw [anchoredDividedDiffSet_linearIntervalSVF_left_eq hh0 hh1.le ⟨hy.1, by linarith [hy.2]⟩,
    min_eq_left hy.2, sub_self, zero_div]

/-- Left anchored divided difference `[0, -h]^M F|_1 = {1}` for `0 < h < 1`. -/
theorem anchoredDividedDiffSet_linearIntervalSVF_left_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    anchoredDividedDiffSet linearIntervalSVF 0 (-h) 1 = {1} := by
  rw [anchoredDividedDiffSet_linearIntervalSVF_left_eq hh0 hh1.le ⟨zero_le_one, le_rfl⟩,
    min_eq_right (by linarith), sub_sub_cancel, div_self hh0.ne']

/-- Left anchored divided difference `[0, -h]^M F|_y = {(y - (1 - h)) / h}` on `(1 - h, 1)`. -/
theorem anchoredDividedDiffSet_linearIntervalSVF_left_of_mem_Ioo {h y : ℝ} (hh0 : 0 < h)
    (hh1 : h < 1) (hy : y ∈ Set.Ioo (1 - h) 1) :
    anchoredDividedDiffSet linearIntervalSVF 0 (-h) y = {(y - (1 - h)) / h} := by
  rw [anchoredDividedDiffSet_linearIntervalSVF_left_eq hh0 hh1.le ⟨by linarith [hy.1], hy.2.le⟩,
    min_eq_right hy.1.le]

/-! ### Failure of uniform left metric differentiability at `0` for `linearIntervalSVF` -/

private lemma hausdorffDist_linearIntervalSVF_left_le_one {h y : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Metric.hausdorffDist (if y < 1 then ({0} : Set ℝ) else {1})
      (anchoredDividedDiffSet linearIntervalSVF 0 (-h) y) ≤ 1 := by
  rcases hy.2.lt_or_eq with hy1 | rfl
  · rw [ite_eq_left hy1]
    rcases le_or_gt y (1 - h) with hyle | hygt
    · rw [anchoredDividedDiffSet_linearIntervalSVF_left_of_le hh.1 hh.2 ⟨hy.1, hyle⟩,
        Metric.hausdorffDist_self_zero]; exact zero_le_one
    · rw [anchoredDividedDiffSet_linearIntervalSVF_left_of_mem_Ioo hh.1 hh.2 ⟨hygt, hy1⟩,
        Metric.hausdorffDist_singleton, dist_zero_left, Real.norm_eq_abs,
        abs_of_pos (div_pos (sub_pos.mpr hygt) hh.1)]
      exact (div_le_one hh.1).mpr (by linarith)
  · rw [ite_eq_right (lt_irrefl 1), anchoredDividedDiffSet_linearIntervalSVF_left_one hh.1 hh.2,
      Metric.hausdorffDist_self_zero]; exact zero_le_one

/-- Boundedness above on `[0, 1]` of the Hausdorff distance between the pointwise left limit and
`[0, -h]^M F|_y` for `h ∈ (0, 1)`. -/
theorem bddAbove_hausdorffDist_linearIntervalSVF_left {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((fun y ↦ Metric.hausdorffDist (if y < 1 then ({0} : Set ℝ) else {1})
      (anchoredDividedDiffSet linearIntervalSVF 0 (-h) y)) '' Set.Icc 0 1) :=
  ⟨1, by rintro _ ⟨y, hy, rfl⟩; exact hausdorffDist_linearIntervalSVF_left_le_one hh hy⟩

/-- For every `h ∈ (0, 1)`, the supremum over `y ∈ [0, 1]` of the Hausdorff distance between the
pointwise left limit `if y < 1 then {0} else {1}` and `[0, -h]^M F|_y` equals `1`. -/
theorem sSup_hausdorffDist_linearIntervalSVF_left_eq_one {h : ℝ} (hh : h ∈ Set.Ioo (0 : ℝ) 1) :
    sSup ((fun y ↦ Metric.hausdorffDist (if y < 1 then ({0} : Set ℝ) else {1})
      (anchoredDividedDiffSet linearIntervalSVF 0 (-h) y)) '' Set.Icc 0 1) = 1 := by
  let g : ℝ → ℝ := fun y ↦ Metric.hausdorffDist (if y < 1 then ({0} : Set ℝ) else {1})
    (anchoredDividedDiffSet linearIntervalSVF 0 (-h) y)
  have hle_one : ∀ r ∈ g '' Set.Icc (0 : ℝ) 1, r ≤ 1 := by
    rintro _ ⟨y, hy, rfl⟩; exact hausdorffDist_linearIntervalSVF_left_le_one hh hy
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image g) hle_one)
    (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  set t := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let y : ℝ := 1 - t * h
  have hy_Ioo : y ∈ Set.Ioo (1 - h) 1 :=
    ⟨by dsimp only [y]; nlinarith [hh.1], by dsimp only [y]; nlinarith [hh.1]⟩
  have hy_Icc : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hh.2, hy_Ioo.1], hy_Ioo.2.le⟩
  have hgy : g y = 1 - t := by
    dsimp only [g]
    rw [ite_eq_left hy_Ioo.2,
      anchoredDividedDiffSet_linearIntervalSVF_left_of_mem_Ioo hh.1 hh.2 hy_Ioo,
      Metric.hausdorffDist_singleton, dist_zero_left, Real.norm_eq_abs]
    have hquot : (y - (1 - h)) / h = 1 - t := by dsimp only [y]; rw [div_eq_iff hh.1.ne']; ring
    rw [hquot, abs_of_pos (by linarith)]
  have hle_sup : 1 - t ≤ sSup (g '' Set.Icc 0 1) :=
    hgy ▸ le_csSup (bddAbove_hausdorffDist_linearIntervalSVF_left hh) (mem_image_of_mem g hy_Icc)
  linarith [(min_le_right (1 / 2) (ε / 2)).trans (half_le_self hε.le)]

/-- `linearIntervalSVF` is not metrically differentiable from the left at `0`. -/
theorem not_isLeftMetricallyDiffAt_linearIntervalSVF_zero :
    ¬ IsLeftMetricallyDiffAt linearIntervalSVF 0 := by
  rintro ⟨D, hD⟩
  obtain ⟨δ, hδ, hpt⟩ := hasLeftMetricDerivAt_iff_forall.mp hD (1 / 3) (by norm_num)
  set h₁ := min (δ / 2) (1 / 2)
  have hh₁_pos : 0 < h₁ := lt_min (half_pos hδ) (by norm_num)
  have hh₁_lt_δ : h₁ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hh₁_lt_one : h₁ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  set y₁ := 1 - h₁ / 4 with hy₁_def
  have hy₁_mem : y₁ ∈ linearIntervalSVF 0 := by
    rw [← SetLike.mem_coe, coe_linearIntervalSVF_zero, mem_Icc]; exact ⟨by linarith, by linarith⟩
  have hdd₁ : anchoredDividedDiffSet linearIntervalSVF 0 (-h₁) y₁ = {3 / 4} := by
    rw [anchoredDividedDiffSet_linearIntervalSVF_left_of_mem_Ioo hh₁_pos hh₁_lt_one
      ⟨by linarith, by linarith⟩]
    congr 1; rw [hy₁_def, div_eq_iff hh₁_pos.ne']; ring
  have hd₁ : dist (D y₁) ({(3 / 4 : ℝ)} : NonemptyCompacts ℝ) < 1 / 3 := by
    have hlt := hpt (-h₁) (by linarith) (by linarith) y₁ hy₁_mem
    rwa [hdd₁, ← NonemptyCompacts.coe_singleton, ← NonemptyCompacts.dist_eq] at hlt
  set h₂ := h₁ / 8 with hh₂_def
  have hdd₂ : anchoredDividedDiffSet linearIntervalSVF 0 (-h₂) y₁ = {0} :=
    anchoredDividedDiffSet_linearIntervalSVF_left_of_le (by positivity) (by linarith)
      ⟨by linarith, by linarith⟩
  have hd₂ : dist (D y₁) ({(0 : ℝ)} : NonemptyCompacts ℝ) < 1 / 3 := by
    have hlt := hpt (-h₂) (by linarith) (by linarith) y₁ hy₁_mem
    rwa [hdd₂, ← NonemptyCompacts.coe_singleton, ← NonemptyCompacts.dist_eq] at hlt
  have hsep : dist ({(3 / 4 : ℝ)} : NonemptyCompacts ℝ) {0} = 3 / 4 := by
    rw [NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton, NonemptyCompacts.coe_singleton,
      Metric.hausdorffDist_singleton, Real.dist_eq, sub_zero]; norm_num
  linarith [dist_triangle_left ({(3 / 4 : ℝ)} : NonemptyCompacts ℝ) {0} (D y₁)]

/-- `linearIntervalSVF` is not two-sided metrically differentiable at `0`. -/
theorem not_isMetricallyDiffAt_linearIntervalSVF_zero :
    ¬ IsMetricallyDiffAt linearIntervalSVF 0 :=
  fun h ↦ not_isLeftMetricallyDiffAt_linearIntervalSVF_zero h.2

/-- `linearIntervalEuclideanSVF` is not metrically differentiable from the left at `0`. -/
theorem not_isLeftMetricallyDiffAt_linearIntervalEuclideanSVF_zero :
    ¬ IsLeftMetricallyDiffAt linearIntervalEuclideanSVF 0 := by
  rw [show linearIntervalEuclideanSVF =
      fun t ↦ mapLinearIsometryEquiv euclideanOneEquiv (linearIntervalSVF t) from rfl,
    isLeftMetricallyDiffAt_mapLinearIsometryEquiv_iff]
  exact not_isLeftMetricallyDiffAt_linearIntervalSVF_zero

/-- `linearIntervalEuclideanSVF` is not two-sided metrically differentiable at `0`. -/
theorem not_isMetricallyDiffAt_linearIntervalEuclideanSVF_zero :
    ¬ IsMetricallyDiffAt linearIntervalEuclideanSVF 0 :=
  fun h ↦ not_isLeftMetricallyDiffAt_linearIntervalEuclideanSVF_zero h.2

/-- Any `G : ℝ → EuclideanCompacts 1` agreeing with `linearIntervalEuclideanSVF` on `[-1, 1]` is
not metrically differentiable from the left at `0`. -/
theorem not_isLeftMetricallyDiffAt_of_eqOn_linearIntervalEuclideanSVF
    {G : ℝ → EuclideanCompacts 1}
    (hG : Set.EqOn G linearIntervalEuclideanSVF (Set.Icc (-1 : ℝ) 1)) :
    ¬ IsLeftMetricallyDiffAt G 0 := by
  rintro ⟨D, hD⟩
  have hev : G =ᶠ[nhdsWithin (0 : ℝ) (Set.Iic 0)] linearIntervalEuclideanSVF :=
    Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num)))
      fun _ hx ↦ hG hx
  exact not_isLeftMetricallyDiffAt_linearIntervalEuclideanSVF_zero ⟨D, hD.congr_of_eventuallyEq hev⟩

/-- Any `G : ℝ → EuclideanCompacts 1` agreeing with `linearIntervalEuclideanSVF` on `[-1, 1]` is
not two-sided metrically differentiable at `0`. -/
theorem not_isMetricallyDiffAt_of_eqOn_linearIntervalEuclideanSVF
    {G : ℝ → EuclideanCompacts 1}
    (hG : Set.EqOn G linearIntervalEuclideanSVF (Set.Icc (-1 : ℝ) 1)) :
    ¬ IsMetricallyDiffAt G 0 :=
  fun h ↦ not_isLeftMetricallyDiffAt_of_eqOn_linearIntervalEuclideanSVF hG h.2

/-! ### Sharp repaired left-convergence statements and hinged boundary-disparity example -/

/-- Pointwise left convergence of `[0, -h]^M F|_y` to `{0}` as `h → 0⁺` for fixed `y ∈ [0, 1)`. -/
theorem tendsto_anchoredDividedDiffSet_linearIntervalSVF_left_of_lt_one {y : ℝ}
    (hy : y ∈ Set.Ico (0 : ℝ) 1) :
    Filter.Tendsto
      (fun h ↦ Metric.hausdorffDist (anchoredDividedDiffSet linearIntervalSVF 0 (-h) y)
        ({0} : Set ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hy.2)] with h hh
  exact (Metric.hausdorffDist_self_zero (s := ({0} : Set ℝ))).symm.trans
    (by rw [anchoredDividedDiffSet_linearIntervalSVF_left_of_le hh.1 (by linarith [hy.1, hh.2])
      ⟨hy.1, by linarith [hh.2]⟩])

/-- Pointwise left convergence of `[0, -h]^M F|_1` to `{1}` as `h → 0⁺`. -/
theorem tendsto_anchoredDividedDiffSet_linearIntervalSVF_left_one :
    Filter.Tendsto
      (fun h ↦ Metric.hausdorffDist (anchoredDividedDiffSet linearIntervalSVF 0 (-h) 1)
        ({1} : Set ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with h hh
  exact (Metric.hausdorffDist_self_zero (s := ({1} : Set ℝ))).symm.trans
    (by rw [anchoredDividedDiffSet_linearIntervalSVF_left_one hh.1 hh.2])

/-- Disparity between the right anchored metric derivative `[0, 1]` and the pointwise left limit
`{1}` at `(0, 1)` for `linearIntervalSVF`. -/
theorem coe_rightMetricDerivAnchored_linearIntervalSVF_one_ne_singleton_one :
    (rightMetricDerivAnchored linearIntervalSVF 0 1 : Set ℝ) ≠ {1} := by
  rw [coe_rightMetricDerivAnchored_linearIntervalSVF_one]; intro heq
  have hmem : (0 : ℝ) ∈ ({1} : Set ℝ) := heq ▸ ⟨le_rfl, zero_le_one⟩
  norm_num at hmem

/-- Uniform left convergence to `{0}` on `[0, 1 - η]` for every `η ∈ (0, 1)`. -/
theorem tendsto_sSup_linearIntervalSVF_left_subinterval {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto
      (fun x ↦ sSup ((fun y ↦ Metric.hausdorffDist ({0} : Set ℝ)
        (anchoredDividedDiffSet linearIntervalSVF 0 x y)) '' Set.Icc 0 (1 - η)))
      (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hη.1)] with x hx
  set h := -x with hh_def
  have hh0 : 0 < h := neg_pos.mpr hx.2
  have hh_lt_η : h < η := by linarith [hx.1]
  have hx_eq : x = -h := by rw [hh_def, neg_neg]
  have himg : ((fun y ↦ Metric.hausdorffDist ({0} : Set ℝ)
      (anchoredDividedDiffSet linearIntervalSVF 0 x y)) '' Set.Icc 0 (1 - η)) = {0} := by
    ext r; rw [mem_image, mem_singleton_iff]; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hx_eq, anchoredDividedDiffSet_linearIntervalSVF_left_of_le hh0 (hh_lt_η.trans hη.2)
        ⟨hy.1, by linarith [hy.2]⟩, Metric.hausdorffDist_self_zero]
    · rintro rfl; refine ⟨0, ⟨le_rfl, by linarith [hη.2]⟩, ?_⟩
      rw [hx_eq, anchoredDividedDiffSet_linearIntervalSVF_left_of_le hh0 (hh_lt_η.trans hη.2)
        ⟨le_rfl, by linarith [hh_lt_η, hη.2]⟩, Metric.hausdorffDist_self_zero]
  rw [himg, csSup_singleton]

/-- The hinged interval multifunction $G(x) = [0, 1 + \max(0, x)]$. -/
def hingedIntervalSVF (x : ℝ) : NonemptyCompacts ℝ :=
  ⟨⟨Set.Icc 0 (1 + max 0 x), isCompact_Icc⟩,
    Set.nonempty_Icc.mpr (by linarith [le_max_left (0 : ℝ) x])⟩

/-- Definitional unfolding of `SetValuedMap.hingedIntervalSVF`. -/
theorem hingedIntervalSVF_def (x : ℝ) :
    hingedIntervalSVF x =
      ⟨⟨Set.Icc 0 (1 + max 0 x), isCompact_Icc⟩,
        Set.nonempty_Icc.mpr (by linarith [le_max_left (0 : ℝ) x])⟩ := rfl

@[simp, norm_cast]
theorem coe_hingedIntervalSVF (x : ℝ) :
    (hingedIntervalSVF x : Set ℝ) = Set.Icc 0 (1 + max 0 x) := rfl

@[simp, grind =]
theorem mem_hingedIntervalSVF_iff {x y : ℝ} :
    y ∈ hingedIntervalSVF x ↔ 0 ≤ y ∧ y ≤ 1 + max 0 x := Iff.rfl

/-- The canonical lift of `hingedIntervalSVF` into $\mathcal{K}_1$. -/
def hingedIntervalEuclideanSVF (x : ℝ) : EuclideanCompacts 1 :=
  mapLinearIsometryEquiv euclideanOneEquiv (hingedIntervalSVF x)

/-- Definitional unfolding of `SetValuedMap.hingedIntervalEuclideanSVF`. -/
theorem hingedIntervalEuclideanSVF_def (x : ℝ) :
    hingedIntervalEuclideanSVF x =
      mapLinearIsometryEquiv euclideanOneEquiv (hingedIntervalSVF x) := rfl

@[simp, norm_cast]
theorem coe_hingedIntervalEuclideanSVF (x : ℝ) :
    (hingedIntervalEuclideanSVF x : Set (EuclideanSpace ℝ (Fin 1))) =
      euclideanOneEquiv '' Set.Icc 0 (1 + max 0 x) := rfl

@[simp, grind =]
theorem mem_hingedIntervalEuclideanSVF_iff {x : ℝ} {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ hingedIntervalEuclideanSVF x ↔ 0 ≤ v 0 ∧ v 0 ≤ 1 + max 0 x := by
  rw [hingedIntervalEuclideanSVF_def, mem_mapLinearIsometryEquiv_iff,
    euclideanOneEquiv_symm_apply, mem_hingedIntervalSVF_iff]

private lemma hasRightMetricDerivAt_hingedIntervalSVF_zero :
    HasRightMetricDerivAt hingedIntervalSVF linearIntervalRightDeriv 0 := by
  refine hasRightMetricDerivAt_linearIntervalSVF_zero.congr_of_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x)
  exact NonemptyCompacts.ext
    (by rw [coe_linearIntervalSVF_of_ge_neg_one (by linarith), coe_hingedIntervalSVF,
      max_eq_right hx])

private lemma hasLeftMetricDerivAt_hingedIntervalSVF_zero :
    HasLeftMetricDerivAt hingedIntervalSVF (fun _ ↦ {0}) 0 := by
  refine (hasLeftMetricDerivAt_const (hingedIntervalSVF 0) 0).congr_of_eventuallyEq ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≤ 0)
  exact NonemptyCompacts.ext
    (by rw [coe_hingedIntervalSVF, coe_hingedIntervalSVF, max_eq_left hx, max_self])

/-- `hingedIntervalSVF` is two-sided metrically differentiable at `0`. -/
theorem isMetricallyDiffAt_hingedIntervalSVF_zero : IsMetricallyDiffAt hingedIntervalSVF 0 :=
  ⟨⟨_, hasRightMetricDerivAt_hingedIntervalSVF_zero⟩,
    ⟨_, hasLeftMetricDerivAt_hingedIntervalSVF_zero⟩⟩

/-- `hingedIntervalEuclideanSVF` is two-sided metrically differentiable at `0`. -/
theorem isMetricallyDiffAt_hingedIntervalEuclideanSVF_zero :
    IsMetricallyDiffAt hingedIntervalEuclideanSVF 0 :=
  (isMetricallyDiffAt_mapLinearIsometryEquiv_iff euclideanOneEquiv).mpr
    isMetricallyDiffAt_hingedIntervalSVF_zero

/-- Right anchored metric derivative `[0, 1]` of `hingedIntervalSVF` at `(0, 1)`. -/
theorem coe_rightMetricDerivAnchored_hingedIntervalSVF_one :
    (rightMetricDerivAnchored hingedIntervalSVF 0 1 : Set ℝ) = Set.Icc 0 1 := by
  have h1_mem : (1 : ℝ) ∈ hingedIntervalSVF 0 := by simp
  rw [hasRightMetricDerivAt_hingedIntervalSVF_zero.rightMetricDerivAnchored_eq h1_mem]
  dsimp only [linearIntervalRightDeriv]; rw [ite_eq_right (lt_irrefl 1)]; rfl

/-- Left anchored metric derivative `{0}` of `hingedIntervalSVF` at `(0, 1)`. -/
theorem coe_leftMetricDerivAnchored_hingedIntervalSVF_one :
    (leftMetricDerivAnchored hingedIntervalSVF 0 1 : Set ℝ) = {0} := by
  have h1_mem : (1 : ℝ) ∈ hingedIntervalSVF 0 := by simp
  rw [hasLeftMetricDerivAt_hingedIntervalSVF_zero.leftMetricDerivAnchored_eq h1_mem,
    NonemptyCompacts.coe_singleton]

/-- Strict boundary disparity between the right and left anchored metric derivatives of
`hingedIntervalSVF` at `(0, 1)`. -/
theorem rightMetricDerivAnchored_hingedIntervalSVF_one_ne_left :
    rightMetricDerivAnchored hingedIntervalSVF 0 1 ≠
      leftMetricDerivAnchored hingedIntervalSVF 0 1 := by
  intro heq
  have hcoe := congrArg (fun A : NonemptyCompacts ℝ ↦ (A : Set ℝ)) heq
  rw [coe_rightMetricDerivAnchored_hingedIntervalSVF_one,
    coe_leftMetricDerivAnchored_hingedIntervalSVF_one] at hcoe
  have hmem : (1 : ℝ) ∈ ({0} : Set ℝ) := hcoe ▸ ⟨zero_le_one, le_rfl⟩
  norm_num at hmem

/-- Strict boundary disparity for `hingedIntervalEuclideanSVF` at `(0, euclideanOneEquiv 1)`. -/
theorem rightMetricDerivAnchored_hingedIntervalEuclideanSVF_one_ne_left :
    rightMetricDerivAnchored hingedIntervalEuclideanSVF 0 (euclideanOneEquiv 1) ≠
      leftMetricDerivAnchored hingedIntervalEuclideanSVF 0 (euclideanOneEquiv 1) := by
  have h1_mem : (1 : ℝ) ∈ hingedIntervalSVF 0 := by simp
  change rightMetricDerivAnchored (fun t ↦ mapLinearIsometryEquiv euclideanOneEquiv
      (hingedIntervalSVF t)) 0 (euclideanOneEquiv 1) ≠
    leftMetricDerivAnchored (fun t ↦ mapLinearIsometryEquiv euclideanOneEquiv
      (hingedIntervalSVF t)) 0 (euclideanOneEquiv 1)
  rw [rightMetricDerivAnchored_mapLinearIsometryEquiv euclideanOneEquiv hingedIntervalSVF 0 h1_mem,
    leftMetricDerivAnchored_mapLinearIsometryEquiv euclideanOneEquiv hingedIntervalSVF 0 h1_mem]
  exact fun heq ↦ rightMetricDerivAnchored_hingedIntervalSVF_one_ne_left
    ((mapLinearIsometryEquiv euclideanOneEquiv).injective heq)

end LinearIntervalSVF

/-! ### Planar two-branch power multifunction into $\mathcal{K}_2$ -/

section PlanarPowerSVF

/-- The planar power curve $p_{\alpha, \beta}(x) = (x^\alpha, x^\beta) \in \mathbb{R}^2$. -/
def planarPowerPt (α β : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x ^ α, x ^ β]

/-- Definitional unfolding of `SetValuedMap.planarPowerPt`. -/
theorem planarPowerPt_def (α β : ℕ) (x : ℝ) :
    planarPowerPt α β x = WithLp.toLp 2 ![x ^ α, x ^ β] := rfl

@[simp]
theorem planarPowerPt_apply_zero (α β : ℕ) (x : ℝ) : planarPowerPt α β x 0 = x ^ α := rfl

@[simp]
theorem planarPowerPt_apply_one (α β : ℕ) (x : ℝ) : planarPowerPt α β x 1 = x ^ β := rfl

/-- At `x = 1`, `planarPowerPt α β 1` equals `(1, 1)`. -/
theorem planarPowerPt_one (α β : ℕ) : planarPowerPt α β 1 = WithLp.toLp 2 ![1, 1] := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i <;> simp

/-- The planar two-branch power multifunction
$F(x) = \{(x^\alpha, x^\beta), (x^{\alpha+1}, x^{\beta+1})\} \in \mathcal{K}_2$. -/
def planarPowerSVF (α β : ℕ) (x : ℝ) : EuclideanCompacts 2 :=
  ⟨⟨{planarPowerPt α β x, planarPowerPt (α + 1) (β + 1) x},
      isCompact_singleton.insert (planarPowerPt α β x)⟩,
    Set.insert_nonempty (planarPowerPt α β x) {planarPowerPt (α + 1) (β + 1) x}⟩

/-- Definitional unfolding of `SetValuedMap.planarPowerSVF`. -/
theorem planarPowerSVF_def (α β : ℕ) (x : ℝ) :
    planarPowerSVF α β x =
      ⟨⟨{planarPowerPt α β x, planarPowerPt (α + 1) (β + 1) x},
          isCompact_singleton.insert (planarPowerPt α β x)⟩,
        Set.insert_nonempty (planarPowerPt α β x) {planarPowerPt (α + 1) (β + 1) x}⟩ := rfl

@[simp, norm_cast]
theorem coe_planarPowerSVF (α β : ℕ) (x : ℝ) :
    (planarPowerSVF α β x : Set (EuclideanSpace ℝ (Fin 2))) =
      {planarPowerPt α β x, planarPowerPt (α + 1) (β + 1) x} := rfl

@[simp, grind =]
theorem mem_planarPowerSVF_iff {α β : ℕ} {x : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarPowerSVF α β x ↔
      p = planarPowerPt α β x ∨ p = planarPowerPt (α + 1) (β + 1) x := by
  change p ∈ ({planarPowerPt α β x, planarPowerPt (α + 1) (β + 1) x} :
    Set (EuclideanSpace ℝ (Fin 2))) ↔ _; simp

/-- At `x = 1`, `planarPowerSVF α β 1` collapses to `{(1, 1)}`. -/
theorem coe_planarPowerSVF_one (α β : ℕ) :
    (planarPowerSVF α β 1 : Set (EuclideanSpace ℝ (Fin 2))) = {WithLp.toLp 2 ![1, 1]} := by
  rw [coe_planarPowerSVF, planarPowerPt_one, planarPowerPt_one, Set.pair_eq_singleton]

/-- Metric pairs of `planarPowerSVF α β` between `1` and `1 + h`. -/
theorem coe_metricPairs_planarPowerSVF_one (α β : ℕ) (h : ℝ) :
    (metricPairs (planarPowerSVF α β 1) (planarPowerSVF α β (1 + h)) :
      Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =
      {(WithLp.toLp 2 ![1, 1], planarPowerPt α β (1 + h)),
        (WithLp.toLp 2 ![1, 1], planarPowerPt (α + 1) (β + 1) (1 + h))} :=
  coe_metricPairs_pairCompacts_of_eq (f := planarPowerPt α β) (g := planarPowerPt (α + 1) (β + 1))
    (t₀ := 1) (x := 1 + h) (planarPowerPt_one α β) (planarPowerPt_one (α + 1) (β + 1))

private lemma smul_sub_planarPowerPt (a b : ℕ) {x h : ℝ} (hh : h ≠ 0) :
    (x + h - x)⁻¹ • (planarPowerPt a b (x + h) - planarPowerPt a b x) =
      WithLp.toLp 2 ![((x + h) ^ a - x ^ a) / h, ((x + h) ^ b - x ^ b) / h] := by
  refine PiLp.ext fun i ↦ ?_; fin_cases i
  · change (x + h - x)⁻¹ * (planarPowerPt a b (x + h) 0 - planarPowerPt a b x 0) =
      ((x + h) ^ a - x ^ a) / h
    rw [add_sub_cancel_left, planarPowerPt_apply_zero, planarPowerPt_apply_zero, eq_div_iff hh,
      mul_comm, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]
  · change (x + h - x)⁻¹ * (planarPowerPt a b (x + h) 1 - planarPowerPt a b x 1) =
      ((x + h) ^ b - x ^ b) / h
    rw [add_sub_cancel_left, planarPowerPt_apply_one, planarPowerPt_apply_one, eq_div_iff hh,
      mul_comm, ← mul_assoc, mul_inv_cancel₀ hh, one_mul]

/-- Anchored first metric divided difference of `planarPowerSVF α β` at `(1, (1, 1))` (`h ≠ 0`). -/
theorem anchoredDividedDiffSet_planarPowerSVF_one (α β : ℕ) {h : ℝ} (hh : h ≠ 0) :
    anchoredDividedDiffSet (planarPowerSVF α β) 1 (1 + h) (WithLp.toLp 2 ![1, 1]) =
      {WithLp.toLp 2 ![((1 + h) ^ α - 1) / h, ((1 + h) ^ β - 1) / h],
        WithLp.toLp 2 ![((1 + h) ^ (α + 1) - 1) / h, ((1 + h) ^ (β + 1) - 1) / h]} := by
  have heq := anchoredDividedDiffSet_pairCompacts_of_eq
    (f := planarPowerPt α β) (g := planarPowerPt (α + 1) (β + 1)) (t₀ := 1) (x := 1 + h)
    (planarPowerPt_one α β) (planarPowerPt_one (α + 1) (β + 1))
  have h1 := smul_sub_planarPowerPt α β (x := 1) hh
  have h2 := smul_sub_planarPowerPt (α + 1) (β + 1) (x := 1) hh
  rw [planarPowerPt_one, one_pow, one_pow] at h1 h2
  change anchoredDividedDiffSet
    (fun t ↦ pairCompacts (planarPowerPt α β t) (planarPowerPt (α + 1) (β + 1) t))
    1 (1 + h) (WithLp.toLp 2 ![1, 1]) = _
  rw [heq, h1, h2]

/-- Branch separation `planarPowerPt α β x ≠ planarPowerPt (α + 1) (β + 1) x` for `x ∈ (0, 2)`,
`x ≠ 1`. -/
theorem planarPowerPt_ne_succ (α β : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x ≠ 1) :
    planarPowerPt α β x ≠ planarPowerPt (α + 1) (β + 1) x := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp only [planarPowerPt_apply_zero, pow_succ] at h0
  exact hx1 (mul_left_cancel₀ (pow_pos hx.1 α).ne' (by linarith))

private lemma hasDerivAt_planarPowerPt_aux {f₀ f₁ : ℝ → ℝ} {f₀' f₁' x : ℝ}
    (hf₀ : HasDerivAt f₀ f₀' x) (hf₁ : HasDerivAt f₁ f₁' x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 ![f₀ t, f₁ t]) (WithLp.toLp 2 ![f₀', f₁']) x := by
  have hpi : HasDerivAt (fun t : ℝ ↦ (![f₀ t, f₁ t] : Fin 2 → ℝ)) ![f₀', f₁'] x := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using hf₀
    · simpa using hf₁
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm :
    (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt x hpi

private lemma hasDerivAt_planarPowerPt (α β : ℕ) (x : ℝ) :
    HasDerivAt (planarPowerPt α β)
      (WithLp.toLp 2 ![(α : ℝ) * x ^ (α - 1), (β : ℝ) * x ^ (β - 1)]) x :=
  hasDerivAt_planarPowerPt_aux (hasDerivAt_pow α x) (hasDerivAt_pow β x)

private lemma hasDerivAt_planarPowerPt_of_one_le {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (x : ℝ) :
    HasDerivAt (planarPowerPt α β)
      (WithLp.toLp 2 ![(α : ℝ) * x ^ (α - 1), (β : ℝ) * x ^ (β - 1)]) x :=
  hasDerivAt_planarPowerPt_aux (hasDerivAt_pow_of_one_le hα x) (hasDerivAt_pow_of_one_le hβ x)

private lemma hasDerivAt_planarPowerPt_succ (α β : ℕ) (x : ℝ) :
    HasDerivAt (planarPowerPt (α + 1) (β + 1))
      (WithLp.toLp 2 ![((α + 1 : ℕ) : ℝ) * x ^ α, ((β + 1 : ℕ) : ℝ) * x ^ β]) x := by
  simpa using hasDerivAt_planarPowerPt (α + 1) (β + 1) x

/-- Eventual metric-pair and anchored divided-difference formulas for `planarPowerSVF α β` at
`x ∈ (0, 2)`, `x ≠ 1`. -/
theorem eventually_planarPowerSVF_ne_one (α β : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2)
    (hx1 : x ≠ 1) :
    ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
      ((x ≤ 1 ∧ x + h ≤ 1) ∨ (1 ≤ x ∧ 1 ≤ x + h)) ∧
      (metricPairs (planarPowerSVF α β x) (planarPowerSVF α β (x + h)) :
        Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =
        {(planarPowerPt α β x, planarPowerPt α β (x + h)),
          (planarPowerPt (α + 1) (β + 1) x, planarPowerPt (α + 1) (β + 1) (x + h))} ∧
      anchoredDividedDiffSet (planarPowerSVF α β) x (x + h) (planarPowerPt α β x) =
        {WithLp.toLp 2 ![((x + h) ^ α - x ^ α) / h, ((x + h) ^ β - x ^ β) / h]} ∧
      anchoredDividedDiffSet (planarPowerSVF α β) x (x + h) (planarPowerPt (α + 1) (β + 1) x) =
        {WithLp.toLp 2 ![((x + h) ^ (α + 1) - x ^ (α + 1)) / h,
          ((x + h) ^ (β + 1) - x ^ (β + 1)) / h]} := by
  filter_upwards [eventually_shift_pairCompacts_of_ne hx1
    (hasDerivAt_planarPowerPt α β x).continuousAt
    (hasDerivAt_planarPowerPt_succ α β x).continuousAt (planarPowerPt_ne_succ α β hx hx1)] with
    h ⟨hh_ne, hside, hmp, hdd₁, hdd₂⟩
  exact ⟨hside, hmp, hdd₁.trans (by rw [smul_sub_planarPowerPt α β hh_ne]),
    hdd₂.trans (by rw [smul_sub_planarPowerPt (α + 1) (β + 1) hh_ne])⟩

/-- `planarPowerSVF α β` is two-sided metrically differentiable at every `x ∈ (0, 2)`. -/
theorem isMetricallyDiffAt_planarPowerSVF (α β : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    IsMetricallyDiffAt (planarPowerSVF α β) x := by
  by_cases hx1 : x = 1
  · subst hx1
    obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_eq
      (hasDerivAt_planarPowerPt α β 1) (hasDerivAt_planarPowerPt_succ α β 1)
      (planarPowerPt_one α β) (planarPowerPt_one (α + 1) (β + 1))
    exact ⟨⟨_, hR⟩, ⟨_, hL⟩⟩
  · obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_ne
      (hasDerivAt_planarPowerPt α β x) (hasDerivAt_planarPowerPt_succ α β x)
      (planarPowerPt_ne_succ α β hx hx1)
    exact ⟨⟨_, hR⟩, ⟨_, hL⟩⟩

/-- Right anchored metric derivative of `planarPowerSVF α β` at `(1, (1, 1))`. -/
theorem coe_rightMetricDerivAnchored_planarPowerSVF_one (α β : ℕ) :
    (rightMetricDerivAnchored (planarPowerSVF α β) 1 (WithLp.toLp 2 ![1, 1]) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      {WithLp.toLp 2 ![(α : ℝ), (β : ℝ)],
        WithLp.toLp 2 ![((α + 1 : ℕ) : ℝ), ((β + 1 : ℕ) : ℝ)]} := by
  have hf : HasDerivAt (planarPowerPt α β) (WithLp.toLp 2 ![(α : ℝ), (β : ℝ)]) 1 := by
    simpa using hasDerivAt_planarPowerPt α β 1
  have hg : HasDerivAt (planarPowerPt (α + 1) (β + 1))
      (WithLp.toLp 2 ![((α + 1 : ℕ) : ℝ), ((β + 1 : ℕ) : ℝ)]) 1 := by
    simpa using hasDerivAt_planarPowerPt_succ α β 1
  obtain ⟨hR, _⟩ := hasMetricDerivAt_pairCompacts_of_eq hf hg
    (planarPowerPt_one α β) (planarPowerPt_one (α + 1) (β + 1))
  have hp_mem : WithLp.toLp 2 ![1, 1] ∈ planarPowerSVF α β 1 := by
    rw [← SetLike.mem_coe, coe_planarPowerSVF_one, mem_singleton_iff]
  have heq := hR.rightMetricDerivAnchored_eq hp_mem
  change (rightMetricDerivAnchored
    (fun t ↦ pairCompacts (planarPowerPt α β t) (planarPowerPt (α + 1) (β + 1) t))
    1 (WithLp.toLp 2 ![1, 1]) : Set (EuclideanSpace ℝ (Fin 2))) = _
  rw [heq, coe_pairCompacts]

/-- Right anchored metric derivative of `planarPowerSVF α β` at `(x, planarPowerPt α β x)` for
`x ≠ 1`. -/
theorem coe_rightMetricDerivAnchored_planarPowerSVF_fst {α β : ℕ} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x ≠ 1) :
    (rightMetricDerivAnchored (planarPowerSVF α β) x (planarPowerPt α β x) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      {WithLp.toLp 2 ![(α : ℝ) * x ^ (α - 1), (β : ℝ) * x ^ (β - 1)]} := by
  have hne := planarPowerPt_ne_succ α β hx hx1
  obtain ⟨hR, _⟩ := hasMetricDerivAt_pairCompacts_of_ne
    (hasDerivAt_planarPowerPt_of_one_le hα hβ x) (hasDerivAt_planarPowerPt_succ α β x) hne
  have heq := hR.rightMetricDerivAnchored_eq (mem_planarPowerSVF_iff.mpr (Or.inl rfl))
  change (rightMetricDerivAnchored
    (fun t ↦ pairCompacts (planarPowerPt α β t) (planarPowerPt (α + 1) (β + 1) t))
    x (planarPowerPt α β x) : Set (EuclideanSpace ℝ (Fin 2))) = _
  rw [heq, dite_eq_left rfl, NonemptyCompacts.coe_singleton]

/-- Right anchored metric derivative of `planarPowerSVF α β` at
`(x, planarPowerPt (α + 1) (β + 1) x)` for `x ≠ 1`. -/
theorem coe_rightMetricDerivAnchored_planarPowerSVF_snd (α β : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) (hx1 : x ≠ 1) :
    (rightMetricDerivAnchored (planarPowerSVF α β) x (planarPowerPt (α + 1) (β + 1) x) :
      Set (EuclideanSpace ℝ (Fin 2))) =
      {WithLp.toLp 2 ![((α + 1 : ℕ) : ℝ) * x ^ α, ((β + 1 : ℕ) : ℝ) * x ^ β]} := by
  have hne := planarPowerPt_ne_succ α β hx hx1
  obtain ⟨hR, _⟩ := hasMetricDerivAt_pairCompacts_of_ne
    (hasDerivAt_planarPowerPt α β x) (hasDerivAt_planarPowerPt_succ α β x) hne
  have heq := hR.rightMetricDerivAnchored_eq (mem_planarPowerSVF_iff.mpr (Or.inr rfl))
  change (rightMetricDerivAnchored
    (fun t ↦ pairCompacts (planarPowerPt α β t) (planarPowerPt (α + 1) (β + 1) t))
    x (planarPowerPt (α + 1) (β + 1) x) : Set (EuclideanSpace ℝ (Fin 2))) = _
  rw [heq, dite_eq_right hne.symm, NonemptyCompacts.coe_singleton]

/-- Coincidence of left and right anchored metric derivatives of `planarPowerSVF α β` on `(0, 2)`.
-/
theorem leftMetricDerivAnchored_planarPowerSVF_eq_right (α β : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 2) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planarPowerSVF α β x) :
    leftMetricDerivAnchored (planarPowerSVF α β) x p =
      rightMetricDerivAnchored (planarPowerSVF α β) x p := by
  by_cases hx1 : x = 1
  · subst hx1
    obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_eq
      (hasDerivAt_planarPowerPt α β 1) (hasDerivAt_planarPowerPt_succ α β 1)
      (planarPowerPt_one α β) (planarPowerPt_one (α + 1) (β + 1))
    exact (hL.leftMetricDerivAnchored_eq hp).trans (hR.rightMetricDerivAnchored_eq hp).symm
  · obtain ⟨hR, hL⟩ := hasMetricDerivAt_pairCompacts_of_ne
      (hasDerivAt_planarPowerPt α β x) (hasDerivAt_planarPowerPt_succ α β x)
      (planarPowerPt_ne_succ α β hx hx1)
    exact (hL.leftMetricDerivAnchored_eq hp).trans (hR.rightMetricDerivAnchored_eq hp).symm

end PlanarPowerSVF

end Papers.arxiv_2403_02858.SetValuedMap
