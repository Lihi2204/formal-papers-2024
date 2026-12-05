module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2410_09214.Preliminaries
import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Level-Set Disintegration along Boundary-Distance Parallel Sets

This module formalizes the level-set disintegration theory of Section 3 (lines 1203–1370 and
1542–1570, excluding the normal-trace limit formula) of Gui-Qiang G. Chen, Christopher Irving, and
Monica Torres, *Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), in Lean with standard axioms.

## Main declarations

- **Level-set geometry of `frontierDist` ($d_U$) and `parallelSet` ($U^t$)**:
  `isClosed_levelSet_frontierDist`, `closure_parallelSet_subset_setOf_frontierDist_ge`,
  `frontier_parallelSet_subset_levelSet`, `parallelSet_diff_closure_parallelSet_eq_union`,
  `setOf_frontierDist_Ioo_subset_parallelSet_diff_closure`,
  `parallelSet_diff_closure_subset_setOf_frontierDist_Ioc`,
  `parallelSet_diff_closure_parallelSet_eq`, `countable_frontier_parallelSet_ne_levelSet`,
  `volume_frontier_parallelSet_ne_levelSet`, `countable_levelSet_frontierDist_measure_ne_zero`,
  `countable_frontier_parallelSet_measure_ne_zero`.
- **Level-set disintegration ($\mu = \tau \otimes_{\partial U^t} \mu_t$)**:
  `variation_withDensityᵥ_of_abs_eq_one`, `IsLevelSetDisintegration`,
  `isLevelSetDisintegration_def`, `isLevelSetDisintegration_iff`,
  `IsLevelSetDisintegration.tau_eq_map_variation`,
  `IsLevelSetDisintegration.setIntegral_eq_setIntegral_Ioi`,
  `IsLevelSetDisintegration.apply_inter_Ioo_frontierDist`,
  `IsLevelSetDisintegration.apply_inter_parallelSet_diff_closure`,
  `IsLevelSetDisintegration.ae_volume_concentrated_frontier_parallelSet`,
  `exists_isLevelSetDisintegration`, `exists_counterexample_disintegration_slice_closure`.
- **Polar density of slices and 1D Lebesgue–Besicovitch / nonnegative disintegration**:
  `ae_signedMeasureDensity_slice_eq`, `realEquivEucOne`, `realUpperMeasureDensity`,
  `realLowerMeasureDensity`, `realMeasureDensity`, `realSingularMeasurePart`,
  `realMeasure_eq_withDensity_realMeasureDensity_add_singular`,
  `realSingularMeasurePart_volume_eq_restrict`, `volume_realUpperMeasureDensity_eq_top`,
  `realMeasureDensity_realSingularMeasurePart_ae_eq_zero`,
  `ae_tendsto_realSingularMeasurePart_Ioo_div_zero`,
  `exists_nonneg_levelSetDisintegration_decomp`.

## Source correspondence

- Lines 1210–1306 (`\label{prop:disintegration}`, `\label{localdisintegration}`,
  `\label{eq:disint_notation}`): `IsLevelSetDisintegration`, `exists_isLevelSetDisintegration`,
  `IsLevelSetDisintegration.apply_inter_Ioo_frontierDist`,
  `IsLevelSetDisintegration.apply_inter_parallelSet_diff_closure`, and
  `exists_counterexample_disintegration_slice_closure`.
- Lines 1308–1355 (`\label{lem:disint_polar}`): `ae_signedMeasureDensity_slice_eq`.
- Lines 1358–1370 (`\label{primera}`): `realMeasureDensity`, `realSingularMeasurePart`,
  `realMeasure_eq_withDensity_realMeasureDensity_add_singular`,
  `realSingularMeasurePart_volume_eq_restrict`, `volume_realUpperMeasureDensity_eq_top`, and
  `realMeasureDensity_realSingularMeasurePart_ae_eq_zero`.
- Lines 1545–1569 (`\label{lem:disint_tau_decomp}`): `exists_nonneg_levelSetDisintegration_decomp`.

## Formalization notes

- In the disintegration slice formula (`arXiv:2410.09214v1`, Section 3, line 1217), the display
  $\mu(A \cap U^{t_1} \setminus \overline{U}^{t_2}) = \int_{t_1}^{t_2} \int_{d^{-1}(t)}
  \chi_A(x)\, \mathrm{d}\mu_t(x)\, \mathrm{d}\tau(t)$ omits excluding critical values $t_2$ where
  $\partial U^{t_2} \subsetneq d_U^{-1}(t_2)$ and $\tau(\{t_2\}) > 0$ (and line 1263 swaps $t_1,
  t_2$ in $U^{t_2} \setminus \overline{U}^{t_1}$). On $\mathbb{R}^2$, for $U = B_3(0, 0) \cup
  B_1(5, 0)$, $x_0 = (5, 0) \in U$ has $d_U(x_0) = 1$ while $x_0 \notin \overline{U^1}$, so with
  $\mu = \delta_{x_0}$, $A = U$, $t_1 = 1/2$, $t_2 = 1$, one has $\mu(A \cap (U^{1/2} \setminus
  \overline{U^1})) = 1$ whereas the $(1/2, 1)$ slice integral is $0$ for every disintegration
  satisfying Eq. (3.2) (`exists_counterexample_disintegration_slice_closure`). Replacing $U^{t_1}
  \setminus \overline{U^{t_2}}$ by $\{x \in U : t_1 < d_U(x) < t_2\}$ holds unconditionally
  (`IsLevelSetDisintegration.apply_inter_Ioo_frontierDist`), and the literal formula holds whenever
  $\tau(\{t_2\}) = 0$ or $\partial U^{t_2} = d_U^{-1}(t_2)$
  (`IsLevelSetDisintegration.apply_inter_parallelSet_diff_closure`), both holding outside a
  countable subset of $(0, \infty)$.
-/

public section

namespace Papers.arxiv_2410_09214

open MeasureTheory

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped CompactlySupported ENNReal Function NNReal Topology

local notation "Euc" => EuclideanSpace ℝ

/-! ### 1. Level-set geometry of `frontierDist` and `parallelSet` -/

section LevelSetGeometry

variable {n : ℕ}

private lemma nonempty_frontier_of_nonempty_of_ne_univ {U : Set (Euc (Fin n))}
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) : (frontier U).Nonempty := by
  rw [nonempty_iff_ne_empty]
  intro hfr
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr) with rfl | rfl
  · exact hU_ne.ne_empty rfl
  · exact hU_univ rfl

/-- For an open set `U ⊆ ℝ^n` and `0 < t`, `{x ∈ U | frontierDist U x = t}` is closed in `ℝ^n`. -/
theorem isClosed_levelSet_frontierDist {U : Set (Euc (Fin n))} (hU : IsOpen U) {t : ℝ}
    (ht : 0 < t) : IsClosed {x ∈ U | frontierDist U x = t} := by
  have heq : {x ∈ U | frontierDist U x = t} = closure U ∩ frontierDist U ⁻¹' {t} := by
    ext x
    simp only [Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ⟨subset_closure hx.1, hx.2⟩, fun ⟨hxcl, hxt⟩ ↦ ⟨?_, hxt⟩⟩
    rw [closure_eq_interior_union_frontier, hU.interior_eq] at hxcl
    rcases hxcl with hxU | hxfr
    · exact hxU
    · rw [frontierDist_def, Metric.infDist_zero_of_mem hxfr] at hxt; exact absurd hxt ht.ne
  rw [heq]
  exact isClosed_closure.inter (isClosed_singleton.preimage (continuous_frontierDist U))

/-- For an open nonempty proper subset `U ⊆ ℝ^n` and `0 < t`, `closure (parallelSet U t)` is
contained in `{x ∈ U | t ≤ frontierDist U x}`. -/
theorem closure_parallelSet_subset_setOf_frontierDist_ge {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {t : ℝ} (ht : 0 < t) :
    closure (parallelSet U t) ⊆ {x ∈ U | t ≤ frontierDist U x} := by
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ hU_ne hU_univ
  have hcl_ge : closure (parallelSet U t) ⊆ {x : Euc (Fin n) | t ≤ frontierDist U x} := by
    refine closure_minimal ?_ (isClosed_Ici.preimage (continuous_frontierDist U))
    rw [parallelSet_eq_setOf_frontierDist_gt ht hfr]; exact fun _ hx ↦ hx.2.le
  exact fun x hx ↦ ⟨closure_parallelSet_subset hU ht hx, hcl_ge hx⟩

/-- For an open nonempty proper subset `U ⊆ ℝ^n` and `0 < t`, `frontier (parallelSet U t)` is
contained in `{x ∈ U | frontierDist U x = t}`. -/
theorem frontier_parallelSet_subset_levelSet {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {t : ℝ} (ht : 0 < t) :
    frontier (parallelSet U t) ⊆ {x ∈ U | frontierDist U x = t} := by
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ hU_ne hU_univ
  intro x hx
  rw [frontier, (isOpen_parallelSet hU t).interior_eq] at hx
  obtain ⟨hxU, hge⟩ := closure_parallelSet_subset_setOf_frontierDist_ge hU hU_ne hU_univ ht hx.1
  have hnotgt : ¬ (t < frontierDist U x) := fun hgt ↦
    hx.2 (by rw [parallelSet_eq_setOf_frontierDist_gt ht hfr]; exact ⟨hxU, hgt⟩)
  exact ⟨hxU, le_antisymm (not_lt.mp hnotgt) hge⟩

/-- Exact decomposition of `U^{t₁} \ closure (U^{t₂})` into the open strip
`{x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}` and
`{x ∈ U | frontierDist U x = t₂} \ frontier (parallelSet U t₂)`. -/
theorem parallelSet_diff_closure_parallelSet_eq_union {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    parallelSet U t₁ \ closure (parallelSet U t₂) =
      {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂} ∪
        ({x ∈ U | frontierDist U x = t₂} \ frontier (parallelSet U t₂)) := by
  have ht₂ : 0 < t₂ := ht₁.trans hlt
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ hU_ne hU_univ
  ext x
  rw [parallelSet_eq_setOf_frontierDist_gt ht₁ hfr]
  simp only [Set.mem_sdiff, Set.mem_sep_iff, Set.mem_union]
  constructor
  · rintro ⟨⟨hxU, hgt₁⟩, hxnotcl⟩
    have hnotgt₂ : ¬ (t₂ < frontierDist U x) := fun hgt₂ ↦
      hxnotcl (subset_closure (by
        rw [parallelSet_eq_setOf_frontierDist_gt ht₂ hfr]; exact ⟨hxU, hgt₂⟩))
    rcases lt_or_eq_of_le (not_lt.mp hnotgt₂) with hlt₂ | heq₂
    · exact Or.inl ⟨hxU, hgt₁, hlt₂⟩
    · exact Or.inr ⟨⟨hxU, heq₂⟩, fun hxfr ↦ hxnotcl hxfr.1⟩
  · rintro (⟨hxU, hgt₁, hlt₂⟩ | ⟨⟨hxU, heq₂⟩, hxnotfr⟩)
    · exact ⟨⟨hxU, hgt₁⟩, fun hxcl ↦ hlt₂.not_ge
        (closure_parallelSet_subset_setOf_frontierDist_ge hU hU_ne hU_univ ht₂ hxcl).2⟩
    · refine ⟨⟨hxU, heq₂ ▸ hlt⟩, fun hxcl ↦ hxnotfr ?_⟩
      rw [frontier, (isOpen_parallelSet hU t₂).interior_eq]
      exact ⟨hxcl, fun hmem ↦
        ((parallelSet_eq_setOf_frontierDist_gt ht₂ hfr).subset hmem).2.ne' heq₂⟩

/-- For `0 < t₁ < t₂`, `{x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}` is contained in
`U^{t₁} \ closure (U^{t₂})`. -/
theorem setOf_frontierDist_Ioo_subset_parallelSet_diff_closure {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂} ⊆
      parallelSet U t₁ \ closure (parallelSet U t₂) := by
  rw [parallelSet_diff_closure_parallelSet_eq_union hU hU_ne hU_univ ht₁ hlt]
  exact Set.subset_union_left

/-- For `0 < t₁ < t₂`, `U^{t₁} \ closure (U^{t₂})` is contained in
`{x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x ≤ t₂}`. -/
theorem parallelSet_diff_closure_subset_setOf_frontierDist_Ioc {U : Set (Euc (Fin n))}
    (hU : IsOpen U) (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (hlt : t₁ < t₂) :
    parallelSet U t₁ \ closure (parallelSet U t₂) ⊆
      {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x ≤ t₂} := by
  rw [parallelSet_diff_closure_parallelSet_eq_union hU hU_ne hU_univ ht₁ hlt]
  rintro x (⟨hxU, hgt₁, hlt₂⟩ | ⟨⟨hxU, heq₂⟩, -⟩)
  · exact ⟨hxU, hgt₁, hlt₂.le⟩
  · exact ⟨hxU, heq₂ ▸ hlt, heq₂.le⟩

/-- When `frontier (parallelSet U t₂) = {x ∈ U | frontierDist U x = t₂}`, the collar
`U^{t₁} \ closure (U^{t₂})` equals `{x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}`. -/
theorem parallelSet_diff_closure_parallelSet_eq {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (hfr_eq : frontier (parallelSet U t₂) = {x ∈ U | frontierDist U x = t₂}) :
    parallelSet U t₁ \ closure (parallelSet U t₂) =
      {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂} := by
  rw [parallelSet_diff_closure_parallelSet_eq_union hU hU_ne hU_univ ht₁ hlt, hfr_eq,
    Set.sdiff_self, Set.union_empty]

/-- For an open nonempty proper subset `U ⊆ ℝ^n`, at most countably many `t > 0` satisfy
`frontier (parallelSet U t) ≠ {x ∈ U | frontierDist U x = t}`. -/
theorem countable_frontier_parallelSet_ne_levelSet {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) :
    {t : ℝ | 0 < t ∧ frontier (parallelSet U t) ≠ {x ∈ U | frontierDist U x = t}}.Countable := by
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ hU_ne hU_univ
  let S : Set ℝ := {t : ℝ | 0 < t ∧ frontier (parallelSet U t) ≠ {x ∈ U | frontierDist U x = t}}
  let ℬ : Set (Set (Euc (Fin n))) := TopologicalSpace.countableBasis (Euc (Fin n))
  have hℬ_count : Countable ℬ :=
    (TopologicalSpace.countable_countableBasis (Euc (Fin n))).to_subtype
  have hbasis := TopologicalSpace.isBasis_countableBasis (Euc (Fin n))
  have hex : ∀ t : S, ∃ B : ℬ, sSup (frontierDist U '' B.1) = t.1 := by
    rintro ⟨t, ht_pos, ht_ne⟩
    have hsub := frontier_parallelSet_subset_levelSet hU hU_ne hU_univ ht_pos
    obtain ⟨x, hx_lvl, hx_not_fr⟩ :
        ∃ x, x ∈ {x ∈ U | frontierDist U x = t} ∧ x ∉ frontier (parallelSet U t) := by
      by_contra! hall; exact ht_ne (Subset.antisymm hsub hall)
    have hx_not_cl : x ∉ closure (parallelSet U t) := fun hxcl ↦ hx_not_fr <| by
      rw [frontier, (isOpen_parallelSet hU t).interior_eq]
      refine ⟨hxcl, ?_⟩
      rw [parallelSet_eq_setOf_frontierDist_gt ht_pos hfr]
      exact fun hmem ↦ hmem.2.ne' hx_lvl.2
    have hxW : x ∈ U \ closure (parallelSet U t) := ⟨hx_lvl.1, hx_not_cl⟩
    obtain ⟨B, hB_mem, hxB, hB_sub⟩ :=
      hbasis.exists_subset_of_mem_open hxW (hU.sdiff isClosed_closure)
    refine ⟨⟨B, hB_mem⟩, ?_⟩
    have h_ub : ∀ z ∈ frontierDist U '' B, z ≤ t := by
      rintro _ ⟨y, hyB, rfl⟩
      obtain ⟨hyU, hy_not_cl⟩ := hB_sub hyB
      by_contra! hgt
      apply hy_not_cl (subset_closure _)
      rw [parallelSet_eq_setOf_frontierDist_gt ht_pos hfr]; exact ⟨hyU, hgt⟩
    have ht_mem : t ∈ frontierDist U '' B := ⟨x, hxB, hx_lvl.2⟩
    exact le_antisymm (csSup_le ⟨t, ht_mem⟩ h_ub) (le_csSup ⟨t, h_ub⟩ ht_mem)
  choose f hf using hex
  have hinj : Function.Injective f := fun t₁ t₂ heq ↦ Subtype.ext
    ((hf t₁).symm.trans ((congrArg (fun B : ℬ ↦ sSup (frontierDist U '' B.1)) heq).trans (hf t₂)))
  exact Set.countable_coe_iff.mp hinj.countable

/-- The set of `t > 0` with `frontier (parallelSet U t) ≠ {x ∈ U | frontierDist U x = t}` has
Lebesgue measure zero. -/
theorem volume_frontier_parallelSet_ne_levelSet {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) :
    volume {t : ℝ | 0 < t ∧ frontier (parallelSet U t) ≠ {x ∈ U | frontierDist U x = t}} = 0 :=
  (countable_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ).measure_zero volume

/-- For any finite Borel measure `ν` on `ℝ^n` and `U ⊆ ℝ^n`, at most countably many level sets
`{x ∈ U | frontierDist U x = t}` (`t > 0`) have nonzero `ν`-measure. -/
theorem countable_levelSet_frontierDist_measure_ne_zero (U : Set (Euc (Fin n)))
    (ν : Measure (Euc (Fin n))) [IsFiniteMeasure ν] :
    {t : ℝ | 0 < t ∧ ν {x ∈ U | frontierDist U x = t} ≠ 0}.Countable := by
  refine Set.Countable.mono ?_
    (Measure.countable_meas_level_set_pos (μ := ν) (continuous_frontierDist U).measurable)
  rintro t ⟨-, hne⟩
  rw [Set.mem_ofPred_eq, pos_iff_ne_zero]
  exact fun h0 ↦ hne (measure_mono_null (fun _ hx ↦ hx.2) h0)

/-- For an open nonempty proper subset `U ⊆ ℝ^n` and finite Borel measure `ν`, at most countably
many `frontier (parallelSet U t)` (`t > 0`) have nonzero `ν`-measure. -/
theorem countable_frontier_parallelSet_measure_ne_zero {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) (ν : Measure (Euc (Fin n)))
    [IsFiniteMeasure ν] :
    {t : ℝ | 0 < t ∧ ν (frontier (parallelSet U t)) ≠ 0}.Countable := by
  refine Set.Countable.mono ?_ (countable_levelSet_frontierDist_measure_ne_zero U ν)
  rintro t ⟨ht, hne⟩
  exact ⟨ht, fun h0 ↦
    hne (measure_mono_null (frontier_parallelSet_subset_levelSet hU hU_ne hU_univ ht) h0)⟩

end LevelSetGeometry

/-! ### 2. Level-set disintegration (`μ = τ ⊗_{∂U^t} μ_t`) and sharp slice formulas -/

section LevelSetDisintegration

/-- If `m` is a finite measure and `g : X → ℝ` is measurable with `|g x| = 1` everywhere, then
`(m.withDensityᵥ g).variation = m`. -/
theorem variation_withDensityᵥ_of_abs_eq_one {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsFiniteMeasure m] {g : X → ℝ} (hg : Measurable g)
    (habs : ∀ x, |g x| = 1) :
    (m.withDensityᵥ g).variation = m := by
  have hint : Integrable g m := Integrable.of_bound hg.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, habs x])
  rw [Measure.variation_withDensityᵥ hint]
  have henorm : (fun x ↦ ‖g x‖ₑ) = (1 : X → ℝ≥0∞) := by
    ext x; rw [← ofReal_norm, Real.norm_eq_abs, habs x, ENNReal.ofReal_one, Pi.one_apply]
  rw [henorm, withDensity_one]

variable {n : ℕ}

/-- **Level-set disintegration (`μ = τ ⊗_{∂U^t} μ_t`)** of a signed Borel measure `μ` on an open
set `U ⊆ ℝ^n` along the boundary-distance level sets `{x ∈ U | frontierDist U x = t}`. -/
def IsLevelSetDisintegration (U : Set (Euc (Fin n))) (μ : SignedMeasure (Euc (Fin n)))
    (τ : Measure ℝ) (μSlice : ℝ → SignedMeasure (Euc (Fin n))) : Prop :=
  IsMeasureConcentratedOn τ (Set.Ioi 0) ∧ IsFiniteMeasure τ ∧
  (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ μSlice t B)) ∧
  (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ (μSlice t).variation B)) ∧
  (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
    Measurable (fun t ↦ ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t])) ∧
  (∀ t : ℝ, 0 < t → IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t}) ∧
  (∀ᵐ t ∂τ, 0 < t ∧ IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} ∧
    (μSlice t).variation {x ∈ U | frontierDist U x = t} = 1) ∧
  (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
    ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
      ∫ t, (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ) ∧
  (∀ B : Set (Euc (Fin n)), MeasurableSet B → μ.variation (U ∩ B) = ∫⁻ t, (μSlice t).variation B ∂τ)

/-- Definitional equality for `IsLevelSetDisintegration`. -/
theorem isLevelSetDisintegration_def (U : Set (Euc (Fin n))) (μ : SignedMeasure (Euc (Fin n)))
    (τ : Measure ℝ) (μSlice : ℝ → SignedMeasure (Euc (Fin n))) :
    IsLevelSetDisintegration U μ τ μSlice = (IsMeasureConcentratedOn τ (Set.Ioi 0) ∧
      IsFiniteMeasure τ ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ μSlice t B)) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ (μSlice t).variation B)) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Measurable (fun t ↦ ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t])) ∧
      (∀ t : ℝ, 0 < t → IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t}) ∧
      (∀ᵐ t ∂τ, 0 < t ∧ IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} ∧
        (μSlice t).variation {x ∈ U | frontierDist U x = t} = 1) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
          ∫ t, (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B →
        μ.variation (U ∩ B) = ∫⁻ t, (μSlice t).variation B ∂τ)) := (rfl)

@[simp, grind =]
theorem isLevelSetDisintegration_iff {U : Set (Euc (Fin n))} {μ : SignedMeasure (Euc (Fin n))}
    {τ : Measure ℝ} {μSlice : ℝ → SignedMeasure (Euc (Fin n))} :
    IsLevelSetDisintegration U μ τ μSlice ↔ IsMeasureConcentratedOn τ (Set.Ioi 0) ∧
      IsFiniteMeasure τ ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ μSlice t B)) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → Measurable (fun t ↦ (μSlice t).variation B)) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        Measurable (fun t ↦ ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t])) ∧
      (∀ t : ℝ, 0 < t → IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t}) ∧
      (∀ᵐ t ∂τ, 0 < t ∧ IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} ∧
        (μSlice t).variation {x ∈ U | frontierDist U x = t} = 1) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
        ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
          ∫ t, (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B →
        μ.variation (U ∩ B) = ∫⁻ t, (μSlice t).variation B ∂τ) := Iff.rfl

section Projections

variable {U : Set (Euc (Fin n))} {μ : SignedMeasure (Euc (Fin n))}
  {τ : Measure ℝ} {μSlice : ℝ → SignedMeasure (Euc (Fin n))}

/-- The parameter measure `τ` of a level-set disintegration is concentrated on `(0, ∞)`. -/
theorem IsLevelSetDisintegration.concentrated_tau (h : IsLevelSetDisintegration U μ τ μSlice) :
    IsMeasureConcentratedOn τ (Set.Ioi 0) := h.1

/-- The parameter measure `τ` of a level-set disintegration is finite. -/
theorem IsLevelSetDisintegration.isFiniteMeasure_tau (h : IsLevelSetDisintegration U μ τ μSlice) :
    IsFiniteMeasure τ := h.2.1

/-- Set evaluation `t ↦ μSlice t B` is Borel measurable for every measurable `B`. -/
theorem IsLevelSetDisintegration.measurable_apply (h : IsLevelSetDisintegration U μ τ μSlice)
    {B : Set (Euc (Fin n))} (hB : MeasurableSet B) : Measurable (fun t ↦ μSlice t B) := h.2.2.1 B hB

/-- Variation evaluation `t ↦ (μSlice t).variation B` is Borel measurable for measurable `B`. -/
theorem IsLevelSetDisintegration.measurable_variation_apply
    (h : IsLevelSetDisintegration U μ τ μSlice) {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    Measurable (fun t ↦ (μSlice t).variation B) := h.2.2.2.1 B hB

/-- Slice integration `t ↦ ∫ᵛ x, φ x ∂[mul ℝ ℝ; μSlice t]` is Borel measurable for bounded Borel
`φ`. -/
theorem IsLevelSetDisintegration.measurable_integral (h : IsLevelSetDisintegration U μ τ μSlice)
    {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    Measurable (fun t ↦ ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) :=
  h.2.2.2.2.1 φ hφ hbdd

/-- Every positive slice `μSlice t` (`t > 0`) is concentrated on `{x ∈ U | frontierDist U x = t}`.
-/
theorem IsLevelSetDisintegration.concentrated_levelSet (h : IsLevelSetDisintegration U μ τ μSlice)
    {t : ℝ} (ht : 0 < t) : IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} :=
  h.2.2.2.2.2.1 t ht

/-- Almost-everywhere normalization of slices under `τ`. -/
theorem IsLevelSetDisintegration.ae_slice (h : IsLevelSetDisintegration U μ τ μSlice) :
    ∀ᵐ t ∂τ, 0 < t ∧ IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} ∧
      (μSlice t).variation {x ∈ U | frontierDist U x = t} = 1 := h.2.2.2.2.2.2.1

/-- Global signed disintegration identity for bounded Borel functions `φ`. -/
theorem IsLevelSetDisintegration.integral_eq (h : IsLevelSetDisintegration U μ τ μSlice)
    {φ : Euc (Fin n) → ℝ} (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
      ∫ t, (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ := h.2.2.2.2.2.2.2.1 φ hφ hbdd

/-- Global total-variation disintegration identity for measurable sets `B`. -/
theorem IsLevelSetDisintegration.variation_apply_eq (h : IsLevelSetDisintegration U μ τ μSlice)
    {B : Set (Euc (Fin n))} (hB : MeasurableSet B) :
    μ.variation (U ∩ B) = ∫⁻ t, (μSlice t).variation B ∂τ := h.2.2.2.2.2.2.2.2 B hB

/-- For an open set `U` and `0 < t`, `Measure.support (μSlice t).variation` is contained in
`{x ∈ U | frontierDist U x = t}`. -/
theorem IsLevelSetDisintegration.support_variation_subset_levelSet
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) {t : ℝ} (ht : 0 < t) :
    Measure.support (μSlice t).variation ⊆ {x ∈ U | frontierDist U x = t} :=
  Measure.support_subset_of_isClosed (isClosed_levelSet_frontierDist hU ht)
    (isConcentratedOn_iff.mp (h.concentrated_levelSet ht))

/-- For `τ`-almost every `t`, `(μSlice t).variation U = 1` and `(μSlice t).variation Set.univ = 1`.
-/
theorem IsLevelSetDisintegration.ae_variation_eq_one
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) :
    ∀ᵐ t ∂τ, (μSlice t).variation U = 1 ∧ (μSlice t).variation Set.univ = 1 := by
  filter_upwards [h.ae_slice] with t ⟨ht, hconc, hmass⟩
  let L : Set (Euc (Fin n)) := {x ∈ U | frontierDist U x = t}
  have huniv : (μSlice t).variation Set.univ = 1 := by
    rw [← Set.union_compl_self L,
      measure_union disjoint_compl_right (isClosed_levelSet_frontierDist hU ht).measurableSet.compl,
      hmass, isConcentratedOn_iff.mp hconc, add_zero]
  exact ⟨le_antisymm ((measure_mono (Set.subset_univ U)).trans_eq huniv)
    (hmass ▸ measure_mono fun _ hx ↦ hx.1), huniv⟩

/-- Outside a countable set of `t > 0`, `μSlice t` is concentrated on `frontier (parallelSet U t)`
and `Measure.support (μSlice t).variation ⊆ frontier (parallelSet U t)`. -/
theorem IsLevelSetDisintegration.countable_not_concentrated_frontier_parallelSet
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) (hU_ne : U.Nonempty)
    (hU_univ : U ≠ Set.univ) :
    {t : ℝ | 0 < t ∧ (¬ IsConcentratedOn (μSlice t) (frontier (parallelSet U t)) ∨
      ¬ Measure.support (μSlice t).variation ⊆ frontier (parallelSet U t))}.Countable := by
  refine Set.Countable.mono ?_ (countable_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)
  rintro t ⟨ht, hnc | hns⟩
  · exact ⟨ht, fun heq ↦ hnc (heq.symm ▸ h.concentrated_levelSet ht)⟩
  · exact ⟨ht, fun heq ↦ hns (heq.symm ▸ h.support_variation_subset_levelSet hU ht)⟩

/-- For Lebesgue-almost every `t > 0`, `μSlice t` is concentrated on `frontier (parallelSet U t)`
and `Measure.support (μSlice t).variation ⊆ frontier (parallelSet U t)`. -/
theorem IsLevelSetDisintegration.ae_volume_concentrated_frontier_parallelSet
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) (hU_ne : U.Nonempty)
    (hU_univ : U ≠ Set.univ) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      IsConcentratedOn (μSlice t) (frontier (parallelSet U t)) ∧
      Measure.support (μSlice t).variation ⊆ frontier (parallelSet U t) := by
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    ((h.countable_not_concentrated_frontier_parallelSet hU hU_ne hU_univ).measure_zero volume)]
    with t htnot htpos
  exact ⟨by_contra fun hc ↦ htnot ⟨htpos, Or.inl hc⟩, by_contra fun hs ↦ htnot ⟨htpos, Or.inr hs⟩⟩

/-- The parameter measure `τ` equals `(μ.variation.restrict U).map (frontierDist U)`. -/
theorem IsLevelSetDisintegration.tau_eq_map_variation
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) :
    τ = (μ.variation.restrict U).map (frontierDist U) := by
  ext A hA
  rw [Measure.map_apply (continuous_frontierDist U).measurable hA,
    Measure.restrict_apply ((continuous_frontierDist U).measurable hA), Set.inter_comm,
    h.variation_apply_eq ((continuous_frontierDist U).measurable hA)]
  have hae : (fun t ↦ (μSlice t).variation (frontierDist U ⁻¹' A)) =ᵐ[τ] A.indicator 1 := by
    filter_upwards [h.ae_slice] with t ⟨ht, hconc, hmass⟩
    let L : Set (Euc (Fin n)) := {x ∈ U | frontierDist U x = t}
    have hcompl : (μSlice t).variation Lᶜ = 0 := isConcentratedOn_iff.mp hconc
    by_cases htA : t ∈ A
    · rw [Set.indicator_of_mem htA, Pi.one_apply, ← measure_inter_add_sdiff (frontierDist U ⁻¹' A)
        (isClosed_levelSet_frontierDist hU ht).measurableSet, Set.inter_eq_self_of_subset_right
        (fun x hx ↦ by simpa only [Set.mem_preimage, hx.2] using htA),
        measure_mono_null (fun _ (hx : _ ∈ _ \ L) ↦ hx.2) hcompl, add_zero, hmass]
    · rw [Set.indicator_of_notMem htA]
      refine measure_mono_null (fun x hx ↦ ?_) hcompl
      exact fun hxL ↦ htA (by simpa only [Set.mem_preimage, hxL.2] using hx)
  rw [lintegral_congr_ae hae, lintegral_indicator_one hA]

/-- Global level-set disintegration formula over `(0, ∞)` and `{x ∈ U | frontierDist U x = t}`
for any Borel function `φ` bounded on `U`. -/
theorem IsLevelSetDisintegration.setIntegral_eq_setIntegral_Ioi
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) {φ : Euc (Fin n) → ℝ}
    (hφ : Measurable φ) (hbdd : ∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) :
    ∫ᵛ x in U, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
      ∫ t in Set.Ioi 0,
        (∫ᵛ x in {x ∈ U | frontierDist U x = t}, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t])
        ∂τ := by
  obtain ⟨C, hC⟩ := hbdd
  have hφU_meas : Measurable (U.indicator φ) := hφ.indicator hU.measurableSet
  have hφU_bdd : ∃ M : ℝ, ∀ x, |U.indicator φ x| ≤ M := ⟨max C 0, fun x ↦ by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left C 0)
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact le_max_right C 0⟩
  have hmain := h.integral_eq hφU_meas hφU_bdd
  rw [Set.indicator_indicator, Set.inter_self, VectorMeasure.integral_indicator hU.measurableSet]
    at hmain
  have hτ_rest : τ.restrict (Set.Ioi 0) = τ :=
    (isMeasureConcentratedOn_iff_restrict_eq_self measurableSet_Ioi).mp h.concentrated_tau
  rw [hmain, hτ_rest]
  refine integral_congr_ae (h.ae_slice.mono fun t ⟨ht, hconc, _⟩ ↦ ?_)
  let L : Set (Euc (Fin n)) := {x ∈ U | frontierDist U x = t}
  have h1 : ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t] =
      ∫ᵛ x in L, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t] :=
    (VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero
      (isClosed_levelSet_frontierDist hU ht).measurableSet
      ((measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)).mono
        fun _ h1 h2 ↦ absurd h2 h1)).symm
  exact h1.trans (VectorMeasure.setIntegral_congr_fun fun _ hx ↦ Set.indicator_of_mem hx.1 φ)

private lemma slice_integral_indicator_eq_apply {s : SignedMeasure (Euc (Fin n))}
    {L A : Set (Euc (Fin n))} (hL : MeasurableSet L) (hA : MeasurableSet A)
    (hconc : IsConcentratedOn s L) :
    ∫ᵛ x, A.indicator (1 : Euc (Fin n) → ℝ) x ∂[ContinuousLinearMap.mul ℝ ℝ; s] = s (A ∩ L) ∧
    ∫ᵛ x in L, A.indicator (1 : Euc (Fin n) → ℝ) x ∂[ContinuousLinearMap.mul ℝ ℝ; s] =
      s (A ∩ L) := by
  have hcompl : s.variation Lᶜ = 0 := isConcentratedOn_iff.mp hconc
  have hset : ∫ᵛ x in L, A.indicator (1 : Euc (Fin n) → ℝ) x ∂[ContinuousLinearMap.mul ℝ ℝ; s] =
      s (A ∩ L) := by
    rw [VectorMeasure.setIntegral_indicator hL hA, Set.inter_comm]
    change ∫ᵛ _ in A ∩ L, (1 : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; s] = s (A ∩ L)
    rw [VectorMeasure.setIntegral_const (1 : ℝ)]; simp
  refine ⟨?_, hset⟩
  rw [← hset]
  exact (VectorMeasure.setIntegral_eq_integral_of_ae_compl_eq_zero hL
    ((measure_eq_zero_iff_ae_notMem.mp hcompl).mono fun _ h1 h2 ↦ absurd h2 h1)).symm

private lemma apply_inter_Ioo_frontierDist_of_integral_eq {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {μ : SignedMeasure (Euc (Fin n))} {τ : Measure ℝ} {μSlice : ℝ → SignedMeasure (Euc (Fin n))}
    (hconc_ae : ∀ᵐ t ∂τ, IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t})
    (hint_eq : ∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
      ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
        ∫ t, (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ)
    {A : Set (Euc (Fin n))} (hA : MeasurableSet A) {t₁ t₂ : ℝ} :
    μ (A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}) =
      ∫ t in Set.Ioo t₁ t₂, μSlice t (A ∩ {x ∈ U | frontierDist U x = t}) ∂τ ∧
    μ (A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}) =
      ∫ t in Set.Ioo t₁ t₂, (∫ᵛ x in {x ∈ U | frontierDist U x = t},
        A.indicator 1 x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ := by
  let S : Set (Euc (Fin n)) := A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}
  have hS_meas : MeasurableSet S := hA.inter (hU.measurableSet.inter
    ((isOpen_Ioo.preimage (continuous_frontierDist U)).measurableSet))
  let φ : Euc (Fin n) → ℝ := S.indicator 1
  have hmain := hint_eq φ (measurable_const.indicator hS_meas)
    ⟨1, fun x ↦ by by_cases hx : x ∈ S <;> simp [φ, hx]⟩
  have hindU : U.indicator φ = S.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hxS : x ∈ S
    · simp [φ, hxS, hxS.2.1]
    · simp [φ, hxS]
  rw [hindU, VectorMeasure.integral_indicator_const 1 hS_meas, ContinuousLinearMap.mul_apply',
    one_mul] at hmain
  have hL_meas : ∀ t : ℝ, MeasurableSet {x ∈ U | frontierDist U x = t} := fun t ↦
    hU.measurableSet.inter ((isClosed_singleton.preimage (continuous_frontierDist U)).measurableSet)
  have hae₁ : (fun t ↦ ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) =ᵐ[τ]
      (Set.Ioo t₁ t₂).indicator (fun t ↦ μSlice t (A ∩ {x ∈ U | frontierDist U x = t})) := by
    filter_upwards [hconc_ae] with t hconc
    have hcompl := measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)
    by_cases htI : t ∈ Set.Ioo t₁ t₂
    · rw [Set.indicator_of_mem htI, VectorMeasure.integral_congr_ae (f := φ) (g := A.indicator 1)
        (hcompl.mono fun x hxnot ↦ by
          have hxL : x ∈ {x ∈ U | frontierDist U x = t} := by_contra fun hnl ↦ hxnot hnl
          have hxI : t₁ < frontierDist U x ∧ frontierDist U x < t₂ := hxL.2 ▸ Set.mem_Ioo.mp htI
          by_cases hxA : x ∈ A
          · have hxS : x ∈ S := ⟨hxA, hxL.1, hxI⟩; simp [φ, hxS, hxA]
          · have hxS : x ∉ S := fun hs ↦ hxA hs.1; simp [φ, hxS, hxA])]
      exact (slice_integral_indicator_eq_apply (hL_meas t) hA hconc).1
    · rw [Set.indicator_of_notMem htI]
      refine VectorMeasure.integral_eq_zero_of_ae (hcompl.mono fun x hxnot ↦ ?_)
      have hxL : x ∈ {x ∈ U | frontierDist U x = t} := by_contra fun hnl ↦ hxnot hnl
      have hxnotS : x ∉ S := fun hs ↦ htI ⟨hxL.2 ▸ hs.2.2.1, hxL.2 ▸ hs.2.2.2⟩
      simp [φ, hxnotS]
  have hae₂ : (fun t ↦ μSlice t (A ∩ {x ∈ U | frontierDist U x = t})) =ᵐ[τ.restrict (Set.Ioo t₁ t₂)]
      fun t ↦ ∫ᵛ x in {x ∈ U | frontierDist U x = t},
        A.indicator 1 x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t] :=
    (ae_restrict_of_ae hconc_ae).mono fun t hconc ↦
      (slice_integral_indicator_eq_apply (hL_meas t) hA hconc).2.symm
  rw [hmain, integral_congr_ae hae₁, integral_indicator measurableSet_Ioo]
  exact ⟨rfl, integral_congr_ae hae₂⟩

/-- **Sharp open-strip slice formula**: for any open `U ⊆ ℝ^n`, measurable `A ⊆ ℝ^n`, and
`t₁ < t₂`, `μ` on `A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}` equals the
`(t₁, t₂)`-integral of the slice measures `μSlice t (A ∩ {x ∈ U | frontierDist U x = t})`. -/
theorem IsLevelSetDisintegration.apply_inter_Ioo_frontierDist
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) {A : Set (Euc (Fin n))}
    (hA : MeasurableSet A) {t₁ t₂ : ℝ} :
    μ (A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}) =
      ∫ t in Set.Ioo t₁ t₂, μSlice t (A ∩ {x ∈ U | frontierDist U x = t}) ∂τ ∧
    μ (A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}) =
      ∫ t in Set.Ioo t₁ t₂,
        (∫ᵛ x in {x ∈ U | frontierDist U x = t},
          A.indicator 1 x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ :=
  apply_inter_Ioo_frontierDist_of_integral_eq hU (h.ae_slice.mono fun _ ht ↦ ht.2.1)
    (fun _ hφ hbdd ↦ h.integral_eq hφ hbdd) hA

/-- **Repaired collar slice formula**: for `0 < t₁ < t₂`, whenever either `τ {t₂} = 0` or
`frontier (parallelSet U t₂) = {x ∈ U | frontierDist U x = t₂}`, the collar measure
`μ (A ∩ (parallelSet U t₁ \ closure (parallelSet U t₂)))` equals
`∫ t in Ioo t₁ t₂, μSlice t (A ∩ {x ∈ U | frontierDist U x = t}) ∂τ`. -/
theorem IsLevelSetDisintegration.apply_inter_parallelSet_diff_closure
    (h : IsLevelSetDisintegration U μ τ μSlice) (hU : IsOpen U) (hU_ne : U.Nonempty)
    (hU_univ : U ≠ Set.univ) {A : Set (Euc (Fin n))} (hA : MeasurableSet A)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (hlt : t₁ < t₂)
    (hend : τ {t₂} = 0 ∨ frontier (parallelSet U t₂) = {x ∈ U | frontierDist U x = t₂}) :
    μ (A ∩ (parallelSet U t₁ \ closure (parallelSet U t₂))) =
      ∫ t in Set.Ioo t₁ t₂, μSlice t (A ∩ {x ∈ U | frontierDist U x = t}) ∂τ := by
  rw [← (h.apply_inter_Ioo_frontierDist hU hA).1]
  rcases hend with hτ0 | hfr_eq
  · have ht₂ : 0 < t₂ := ht₁.trans hlt
    rw [parallelSet_diff_closure_parallelSet_eq_union hU hU_ne hU_univ ht₁ hlt,
      Set.inter_union_distrib_left]
    let E₁ : Set (Euc (Fin n)) := A ∩ {x ∈ U | t₁ < frontierDist U x ∧ frontierDist U x < t₂}
    let E₂ : Set (Euc (Fin n)) :=
      A ∩ ({x ∈ U | frontierDist U x = t₂} \ frontier (parallelSet U t₂))
    have hE₁_meas : MeasurableSet E₁ := hA.inter (hU.measurableSet.inter
      (isOpen_Ioo.preimage (continuous_frontierDist U)).measurableSet)
    have hE₂_meas : MeasurableSet E₂ := hA.inter
      ((isClosed_levelSet_frontierDist hU ht₂).measurableSet.diff isClosed_frontier.measurableSet)
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hx₁.2.2.2.ne hx₂.2.1.2
    have hvar_lvl : μ.variation {x ∈ U | frontierDist U x = t₂} = 0 := by
      have htau := h.tau_eq_map_variation hU
      rwa [htau, Measure.map_apply (continuous_frontierDist U).measurable
        (measurableSet_singleton t₂), Measure.restrict_apply
        ((continuous_frontierDist U).measurable (measurableSet_singleton t₂)),
        Set.inter_comm] at hτ0
    have hμ_E₂ : μ E₂ = 0 := (VectorMeasure.variation_apply_eq_zero hE₂_meas).mp
      (measure_mono_null (fun _ hx ↦ hx.2.1) hvar_lvl) E₂ Subset.rfl hE₂_meas
    change μ (E₁ ∪ E₂) = μ E₁; rw [μ.of_union hdisj hE₁_meas hE₂_meas, hμ_E₂, add_zero]
  · rw [parallelSet_diff_closure_parallelSet_eq hU hU_ne hU_univ ht₁ hlt hfr_eq]

end Projections

private lemma exists_borel_polar_density (μ : SignedMeasure (Euc (Fin n))) :
    ∃ g : Euc (Fin n) → ℝ, Measurable g ∧ (∀ x, |g x| = 1) ∧
      g =ᵐ[μ.variation] μ.rnDeriv μ.variation ∧ μ.variation.withDensityᵥ g = μ := by
  let ν : Measure (Euc (Fin n)) := μ.variation
  let g₀ : Euc (Fin n) → ℝ := μ.rnDeriv ν
  have hg₀_meas : Measurable g₀ := SignedMeasure.measurable_rnDeriv μ ν
  have hg₀_ae : ∀ᵐ x ∂ν, |g₀ x| = 1 :=
    (VectorMeasure.ae_norm_scalarRNDeriv_variation_eq_one μ).mono fun x hx ↦ by
      rwa [VectorMeasure.scalarRNDeriv_real, Real.norm_eq_abs] at hx
  let A₁ : Set (Euc (Fin n)) := {x | |g₀ x| = 1}
  have hA₁_meas : MeasurableSet A₁ :=
    (continuous_abs.measurable.comp hg₀_meas) (measurableSet_singleton 1)
  classical
  let g : Euc (Fin n) → ℝ := A₁.piecewise g₀ (fun _ ↦ 1)
  have hg_ae : g =ᵐ[ν] g₀ := hg₀_ae.mono fun x hx ↦ by
    have hxA : x ∈ A₁ := hx; simp [g, hxA]
  refine ⟨g, hg₀_meas.piecewise hA₁_meas measurable_const, fun x ↦ ?_, hg_ae, ?_⟩
  · by_cases hx : x ∈ A₁
    · simp only [g, Set.piecewise_eq_of_mem _ _ _ hx]; exact hx
    · simp [g, hx]
  · rw [WithDensityᵥEq.congr_ae hg_ae]
    exact SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation μ ν Measure.AbsolutelyContinuous.rfl

private lemma exists_levelSet_kernel_disintegration {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) (ν : Measure (Euc (Fin n)))
    [IsFiniteMeasure ν] (hνU : ν Uᶜ = 0) :
    ∃ (τ : Measure ℝ) (κ' : Kernel ℝ (Euc (Fin n))),
      IsFiniteMeasure τ ∧ IsMeasureConcentratedOn τ (Set.Ioi 0) ∧ (∀ t : ℝ, κ' t Set.univ ≤ 1) ∧
      (∀ t : ℝ, t ≤ 0 → κ' t = 0) ∧
      (∀ t : ℝ, 0 < t → IsMeasureConcentratedOn (κ' t) {x ∈ U | frontierDist U x = t}) ∧
      (∀ᵐ t ∂τ, 0 < t ∧ (κ' t) {x ∈ U | frontierDist U x = t} = 1) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B → ν B = ∫⁻ t, κ' t B ∂τ) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ →
        ∀ C : ℝ, (∀ x, ‖φ x‖ ≤ C) → ∫ x, φ x ∂ν = ∫ t, (∫ x, φ x ∂(κ' t)) ∂τ) := by
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ hU_ne hU_univ
  classical
  let s : Euc (Fin n) → ℝ := U.indicator (frontierDist U)
  have hs_meas : Measurable s := (continuous_frontierDist U).measurable.indicator hU.measurableSet
  have hs_fiber : ∀ t : ℝ, 0 < t → s ⁻¹' {t} = {x ∈ U | frontierDist U x = t} := fun t ht ↦ by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sep_iff, s]
    refine ⟨fun hsx ↦ ?_, fun ⟨hxU, hxt⟩ ↦ by simp [hxU, hxt]⟩
    by_cases hxU : x ∈ U
    · exact ⟨hxU, by simpa [hxU] using hsx⟩
    · rw [Set.indicator_of_notMem hxU] at hsx; exact absurd hsx ht.ne
  let τ : Measure ℝ := ν.map s
  obtain ⟨N, κ, hdis⟩ := MeasureTheory.exists_isFiberwiseDisintegration hs_meas ν
  let κ' : Kernel ℝ (Euc (Fin n)) := Kernel.piecewise (measurableSet_Ioi (a := (0 : ℝ))) κ 0
  have hτ_conc : IsMeasureConcentratedOn τ (Set.Ioi 0) := by
    rw [isMeasureConcentratedOn_iff, Measure.map_apply hs_meas measurableSet_Ioi.compl]
    refine measure_mono_null (fun x (hx : x ∈ s ⁻¹' (Set.Ioi 0)ᶜ) ↦ ?_) hνU
    exact fun hxU ↦ hx (by rw [Set.mem_Ioi]; simpa [s, hxU] using
      frontierDist_pos_of_mem_open hU hfr hxU)
  have hκ'_ae : ∀ᵐ t ∂τ, κ' t = κ t := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isMeasureConcentratedOn_iff.mp hτ_conc)]
      with t htnot
    have ht : t ∈ Set.Ioi (0 : ℝ) := by_contra fun hni ↦ htnot hni
    simp [κ', Kernel.piecewise_apply, ht]
  refine ⟨τ, κ', inferInstance, hτ_conc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : 0 < t
    · simpa [κ', Kernel.piecewise_apply, Set.mem_Ioi.mpr ht] using hdis.measure_univ_le_one t
    · simp [κ', Kernel.piecewise_apply, Set.mem_Ioi, ht]
  · intro t ht; simp [κ', Kernel.piecewise_apply, Set.mem_Ioi, not_lt.mpr ht]
  · intro t ht
    rw [isMeasureConcentratedOn_iff]
    have heq : κ' t = κ t := by simp [κ', Kernel.piecewise_apply, Set.mem_Ioi.mpr ht]
    change κ' t ({x ∈ U | frontierDist U x = t})ᶜ = 0
    rw [heq, ← hs_fiber t ht]
    by_cases htN : t ∈ N
    · simp [hdis.apply_eq_zero_of_mem htN]
    · exact hdis.fiber_compl_null_of_notMem htN
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (isMeasureConcentratedOn_iff.mp hτ_conc),
      measure_eq_zero_iff_ae_notMem.mp hdis.map_null, hκ'_ae] with t ht_not_compl ht_notN hκ_eq
    have ht : 0 < t := by_contra fun hle ↦ ht_not_compl hle
    have hprob : IsProbabilityMeasure (κ t) := hdis.isProbabilityMeasure_of_notMem ht_notN
    have hfib0 : κ t (s ⁻¹' {t})ᶜ = 0 := hdis.fiber_compl_null_of_notMem ht_notN
    refine ⟨ht, ?_⟩
    rw [hκ_eq, ← hs_fiber t ht]
    have hmeas_fib : MeasurableSet (s ⁻¹' {t}) :=
      hs_fiber t ht ▸ (isClosed_levelSet_frontierDist hU ht).measurableSet
    have huniv := measure_univ (μ := κ t)
    rw [← Set.union_compl_self (s ⁻¹' {t}), measure_union disjoint_compl_right hmeas_fib.compl,
      hfib0, add_zero] at huniv
    exact huniv
  · intro B hB
    rw [← hdis.lintegral_apply_eq hB]
    exact lintegral_congr_ae (hκ'_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
  · intro φ hφ C hC
    rw [hdis.integral_eq_of_bounded hφ.aestronglyMeasurable hC]
    exact integral_congr_ae (hκ'_ae.mono fun _ ht ↦ by dsimp only; rw [ht])

/-- **Existence of level-set disintegration**: every signed Borel measure `μ` concentrated on an
open nonempty proper subset `U ⊆ ℝ^n` admits a level-set disintegration `(τ, μSlice)` along
`frontierDist U`. -/
theorem exists_isLevelSetDisintegration {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) (μ : SignedMeasure (Euc (Fin n)))
    (hμU : IsConcentratedOn μ U) :
    ∃ (τ : Measure ℝ) (μSlice : ℝ → SignedMeasure (Euc (Fin n))),
      IsLevelSetDisintegration U μ τ μSlice := by
  let ν : Measure (Euc (Fin n)) := μ.variation
  have hνU : ν Uᶜ = 0 := isConcentratedOn_iff.mp hμU
  obtain ⟨g, hg_meas, hg_abs, _, hμ_eq⟩ := exists_borel_polar_density μ
  obtain ⟨τ, κ', hτ_fin, hτ_conc, hκ'_le, _, hκ'_conc, hκ'_ae_one, hν_lint, hν_int⟩ :=
    exists_levelSet_kernel_disintegration hU hU_ne hU_univ ν hνU
  let μSlice : ℝ → SignedMeasure (Euc (Fin n)) := fun t ↦ (κ' t).withDensityᵥ g
  have hκ'_fin : ∀ t : ℝ, IsFiniteMeasure (κ' t) := fun t ↦
    ⟨(hκ'_le t).trans_lt ENNReal.one_lt_top⟩
  have hvar_slice : ∀ t : ℝ, (μSlice t).variation = κ' t := fun t ↦ by
    let _ := hκ'_fin t; exact variation_withDensityᵥ_of_abs_eq_one (κ' t) hg_meas hg_abs
  have hg_int_slice : ∀ t : ℝ, Integrable g (κ' t) := fun t ↦ by
    let _ := hκ'_fin t
    exact Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hg_abs x])
  have hslice_conc : ∀ t : ℝ, 0 < t →
      IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} := fun t ht ↦ by
    rw [isConcentratedOn_iff_isMeasureConcentratedOn_variation, hvar_slice t]; exact hκ'_conc t ht
  refine ⟨τ, μSlice, isLevelSetDisintegration_iff.mpr
    ⟨hτ_conc, hτ_fin, ?_, fun B hB ↦ by simp_rw [hvar_slice]; exact κ'.measurable_coe hB,
      ?_, hslice_conc, hκ'_ae_one.mono fun t ⟨ht, hmass⟩ ↦ ⟨ht, hslice_conc t ht,
        by rwa [hvar_slice t]⟩, ?_, ?_⟩⟩
  · intro B hB
    have heq : (fun t ↦ μSlice t B) = fun t ↦ ∫ x, B.indicator g x ∂(κ' t) := by
      ext t; change ((κ' t).withDensityᵥ g) B = _
      rw [withDensityᵥ_apply (hg_int_slice t) hB, MeasureTheory.integral_indicator hB]
    rw [heq]; exact (hg_meas.indicator hB).stronglyMeasurable.integral_kernel.measurable
  · intro φ hφ _
    have heq := funext fun t ↦ VectorMeasure.integral_mul_withDensityᵥ (f := φ) (hg_int_slice t)
    rw [heq]; exact (hφ.mul hg_meas).stronglyMeasurable.integral_kernel.measurable
  · intro φ hφ ⟨C, hC⟩
    have hg_int_ν : Integrable g ν := Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hg_abs x])
    have hae_U : (fun x ↦ U.indicator φ x * g x) =ᵐ[ν] fun x ↦ φ x * g x :=
      (measure_eq_zero_iff_ae_notMem.mp hνU).mono fun x hxnot ↦ by
        have hxU : x ∈ U := by_contra fun hnu ↦ hxnot hnu; simp [hxU]
    rw [← hμ_eq, VectorMeasure.integral_mul_withDensityᵥ hg_int_ν, integral_congr_ae hae_U,
      hν_int (fun x ↦ φ x * g x) (hφ.mul hg_meas) (max C 0) fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, hg_abs x, mul_one]; exact (hC x).trans (le_max_left C 0)]
    exact integral_congr_ae (ae_of_all _ fun t ↦
      (VectorMeasure.integral_mul_withDensityᵥ (hg_int_slice t)).symm)
  · intro B hB
    have hU_inter : ν (U ∩ B) = ν B := by
      rw [← measure_inter_add_sdiff B hU.measurableSet, Set.inter_comm B U,
        measure_mono_null (fun _ (hx : _ ∈ B \ U) ↦ hx.2) hνU, add_zero]
    change ν (U ∩ B) = _; rw [hU_inter, hν_lint B hB]
    exact lintegral_congr fun t ↦ by rw [hvar_slice t]

/-- **Counterexample to the unguarded collar slice formula**: on `ℝ^2`, let
`U = B_3(0, 0) ∪ B_1(5, 0)`, `μ = δ_{(5, 0)}`, `A = U`, `t₁ = 1 / 2`, and `t₂ = 1`. Then `U` is a
bounded nonempty proper open set, `μ` is concentrated on `U` and admits a level-set disintegration,
and `μ (A ∩ (parallelSet U (1 / 2) \ closure (parallelSet U 1))) = 1`, whereas for *every* pair
`(τ, μSlice)` satisfying Eq. (3.2) and `τ`-a.e. concentration on
`{x ∈ U | frontierDist U x = t}`, the open-interval slice integral over `(1 / 2, 1)` vanishes. -/
theorem exists_counterexample_disintegration_slice_closure :
    ∃ (U A : Set (Euc (Fin 2))) (μ : SignedMeasure (Euc (Fin 2))) (t₁ t₂ : ℝ),
      IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty ∧ U ≠ Set.univ ∧
      IsConcentratedOn μ U ∧ MeasurableSet A ∧ 0 < t₁ ∧ t₁ < t₂ ∧
      (∃ τ μSlice, IsLevelSetDisintegration U μ τ μSlice) ∧
      μ (A ∩ (parallelSet U t₁ \ closure (parallelSet U t₂))) = 1 ∧
      ∀ (τ : Measure ℝ) (μSlice : ℝ → SignedMeasure (Euc (Fin 2))),
        (∀ᵐ t ∂τ, IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t}) →
        (∀ φ : Euc (Fin 2) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x, |φ x| ≤ C) →
          ∫ᵛ x, U.indicator φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] =
            ∫ t, (∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ) →
        ∫ t in Set.Ioo t₁ t₂, μSlice t (A ∩ {x ∈ U | frontierDist U x = t}) ∂τ = 0 ∧
        ∫ t in Set.Ioo t₁ t₂,
          (∫ᵛ x in {x ∈ U | frontierDist U x = t},
            A.indicator 1 x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]) ∂τ = 0 := by
  let e₀ : Euc (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
  let c₁ : Euc (Fin 2) := 0
  let c₂ : Euc (Fin 2) := (5 : ℝ) • e₀
  have hdist_c : dist c₂ c₁ = 5 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
  let U : Set (Euc (Fin 2)) := Metric.ball c₁ 3 ∪ Metric.ball c₂ 1
  have hU_open : IsOpen U := Metric.isOpen_ball.union Metric.isOpen_ball
  have hc₂_U : c₂ ∈ U := Or.inr (Metric.mem_ball_self zero_lt_one)
  have hU_ne : U.Nonempty := ⟨c₂, hc₂_U⟩
  have hU_univ : U ≠ Set.univ := fun huniv ↦ by
    rcases (huniv ▸ Set.mem_univ ((10 : ℝ) • e₀) : (10 : ℝ) • e₀ ∈ U) with hp₁ | hp₂
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num),
        he₀_norm, mul_one] at hp₁; linarith
    · have hsub : (10 : ℝ) • e₀ - c₂ = (5 : ℝ) • e₀ := by dsimp [c₂]; rw [← sub_smul]; norm_num
      rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by norm_num),
        he₀_norm, mul_one] at hp₂; linarith
  have hfr := nonempty_frontier_of_nonempty_of_ne_univ hU_ne hU_univ
  have hsphere_fr : Metric.sphere c₂ 1 ⊆ frontier U := fun y hy ↦ by
    have hydist : dist y c₂ = 1 := Metric.mem_sphere.mp hy
    have hy_cl : y ∈ closure U := closure_mono Set.subset_union_right
      ((closure_ball c₂ one_ne_zero).symm ▸ Metric.mem_closedBall.mpr hydist.le)
    have hy_notU : y ∉ U := by
      rintro (hy₁ | hy₂)
      · linarith [Metric.mem_ball.mp hy₁, hdist_c, dist_triangle c₂ y c₁, dist_comm c₂ y]
      · exact (Metric.mem_ball.mp hy₂).ne hydist
    rw [frontier, hU_open.interior_eq]; exact ⟨hy_cl, hy_notU⟩
  have hd_c₂ : frontierDist U c₂ = 1 := le_antisymm
    (by
      have hq : c₂ + e₀ ∈ Metric.sphere c₂ 1 := by
        rw [Metric.mem_sphere, dist_self_add_left, he₀_norm]
      exact (frontierDist_def U c₂).trans_le
        ((Metric.infDist_le_dist_of_mem (hsphere_fr hq)).trans_eq
          (by rw [dist_self_add_right, he₀_norm])))
    (by
      rw [frontierDist_def, Metric.le_infDist hfr]; intro z hz
      rw [frontier, hU_open.interior_eq] at hz; by_contra! hlt
      exact hz.2 (Or.inr (Metric.mem_ball.mpr (by rwa [dist_comm]))))
  have hpar_sub : parallelSet U 1 ⊆ Metric.ball c₁ 3 := fun x hx ↦ by
    rw [parallelSet_eq_setOf_frontierDist_gt zero_lt_one hfr] at hx
    rcases hx.1 with hx₁ | hx₂
    · exact hx₁
    · exfalso
      let v : Euc (Fin 2) := x - c₂
      have hv_lt : ‖v‖ < 1 := by simpa [v, dist_eq_norm] using Metric.mem_ball.mp hx₂
      by_cases hv0 : v = 0
      · exact hx.2.ne' ((sub_eq_zero.mp hv0) ▸ hd_c₂)
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let y : Euc (Fin 2) := c₂ + ‖v‖⁻¹ • v
        have hy_sph : y ∈ Metric.sphere c₂ 1 := by
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
        have hdiff : x - y = (1 - ‖v‖⁻¹) • v := by dsimp [y, v]; rw [sub_smul, one_smul]; abel
        have h1 : 1 - ‖v‖⁻¹ < 0 := sub_neg.mpr ((one_lt_inv₀ hv_pos).mpr hv_lt)
        have hxy : dist x y = 1 - ‖v‖ := by
          rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_neg h1, neg_sub,
            sub_mul, inv_mul_cancel₀ hv_pos.ne', one_mul]
        linarith [hx.2, (frontierDist_def U x).trans_le
          (Metric.infDist_le_dist_of_mem (hsphere_fr hy_sph))]
  have hc₂_not_cl : c₂ ∉ closure (parallelSet U 1) := fun hcl ↦ by
    linarith [Metric.mem_closedBall.mp ((closure_ball c₁ (by norm_num : (3 : ℝ) ≠ 0)) ▸
      closure_mono hpar_sub hcl), hdist_c]
  have hc₂_par_half : c₂ ∈ parallelSet U (1 / 2) := by
    rw [parallelSet_eq_setOf_frontierDist_gt (by norm_num) hfr]; exact ⟨hc₂_U, by linarith [hd_c₂]⟩
  let μ : SignedMeasure (Euc (Fin 2)) := (Measure.dirac c₂).toSignedMeasure
  have hμU : IsConcentratedOn μ U := by
    rw [isConcentratedOn_toSignedMeasure_iff, isMeasureConcentratedOn_iff,
      Measure.dirac_apply' c₂ hU_open.measurableSet.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hc₂_U)]
  let Cset : Set (Euc (Fin 2)) := U ∩ (parallelSet U (1 / 2) \ closure (parallelSet U 1))
  have hCset_meas : MeasurableSet Cset := hU_open.measurableSet.inter
    ((isOpen_parallelSet hU_open (1 / 2)).measurableSet.diff isClosed_closure.measurableSet)
  have hc₂_Cset : c₂ ∈ Cset := ⟨hc₂_U, hc₂_par_half, hc₂_not_cl⟩
  have hμ_Cset : μ Cset = 1 := by
    rw [Measure.toSignedMeasure_apply_measurable hCset_meas, measureReal_def,
      Measure.dirac_apply' c₂ hCset_meas, Set.indicator_of_mem hc₂_Cset, Pi.one_apply,
      ENNReal.toReal_one]
  refine ⟨U, U, μ, 1 / 2, 1, hU_open, Metric.isBounded_ball.union Metric.isBounded_ball, hU_ne,
    hU_univ, hμU, hU_open.measurableSet, by norm_num, by norm_num,
    exists_isLevelSetDisintegration hU_open hU_ne hU_univ μ hμU, hμ_Cset,
    fun τ μSlice hconc_ae hint_eq ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := apply_inter_Ioo_frontierDist_of_integral_eq hU_open hconc_ae hint_eq
    hU_open.measurableSet (t₁ := (1 / 2 : ℝ)) (t₂ := 1)
  let S : Set (Euc (Fin 2)) := U ∩ {x ∈ U | (1 / 2 : ℝ) < frontierDist U x ∧ frontierDist U x < 1}
  have hS_meas : MeasurableSet S := hU_open.measurableSet.inter (hU_open.measurableSet.inter
    ((isOpen_Ioo.preimage (continuous_frontierDist U)).measurableSet))
  have hμS : μ S = 0 := by
    rw [Measure.toSignedMeasure_apply_measurable hS_meas, measureReal_def,
      Measure.dirac_apply' c₂ hS_meas,
      Set.indicator_of_notMem (fun hs : c₂ ∈ S ↦ hs.2.2.2.ne hd_c₂), ENNReal.toReal_zero]
  exact ⟨h₁.symm.trans hμS, h₂.symm.trans hμS⟩

end LevelSetDisintegration

/-! ### 3. Polar density of level-set slices -/

section PolarDensity

variable {n : ℕ}

private lemma integral_withDensity_ofReal_part {m : Measure (Euc (Fin n))}
    {f : Euc (Fin n) → ℝ} (hf : Integrable f m) (φ : C_c(Euc (Fin n), ℝ)) :
    ∫ x, φ x ∂(m.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x, max (f x) 0 * φ x ∂m ∧
    Integrable (fun x ↦ max (f x) 0 * φ x) m := by
  have haem : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) m :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.1.aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ haem
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ⟨integral_congr_ae (ae_of_all _ fun x ↦ ?_), ?_⟩
  · rcases le_total 0 (f x) with hfx | hfx
    · simp [ENNReal.toReal_ofReal hfx, max_eq_left hfx]
    · simp [ENNReal.ofReal_of_nonpos hfx, max_eq_right hfx]
  · refine (hf.norm.mul_const ‖φ.toBoundedContinuousFunction‖).mono'
      (((continuous_id.max continuous_const).comp_aestronglyMeasurable hf.1).mul
        φ.continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs (f x)]
    exact mul_le_mul (max_le (le_abs_self _) (abs_nonneg _))
      (BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x)
      (norm_nonneg _) (abs_nonneg _)

private lemma integral_withDensity_ofReal_sub_neg {m : Measure (Euc (Fin n))}
    {f : Euc (Fin n) → ℝ} (hf : Integrable f m) (φ : C_c(Euc (Fin n), ℝ)) :
    ∫ x, φ x ∂(m.withDensity fun x ↦ ENNReal.ofReal (f x)) -
      ∫ x, φ x ∂(m.withDensity fun x ↦ ENNReal.ofReal (-f x)) = ∫ x, φ x * f x ∂m := by
  have hf_neg : Integrable (fun x ↦ -f x) m := hf.neg
  obtain ⟨h₁, hint₁⟩ := integral_withDensity_ofReal_part hf φ
  obtain ⟨h₂, hint₂⟩ := integral_withDensity_ofReal_part hf_neg φ
  rw [h₁, h₂, ← integral_sub hint₁ hint₂]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rcases le_total 0 (f x) with hfx | hfx
  · rw [max_eq_left hfx, max_eq_right (neg_nonpos.mpr hfx)]; ring
  · rw [max_eq_right hfx, max_eq_left (neg_nonneg.mpr hfx)]; ring

private lemma ae_eq_of_isInductiveLimitDenseSeq_integral_mul_eq
    {m : Measure (Euc (Fin n))} {f₁ f₂ : Euc (Fin n) → ℝ}
    (hf₁ : Integrable f₁ m) (hf₂ : Integrable f₂ m) {g : ℕ → C_c(Euc (Fin n), ℝ)}
    (hg : MeasureTheory.IsInductiveLimitDenseSeq g)
    (heq : ∀ j : ℕ, ∫ x, g j x * f₁ x ∂m = ∫ x, g j x * f₂ x ∂m) : f₁ =ᵐ[m] f₂ := by
  let m₁p := m.withDensity fun x ↦ ENNReal.ofReal (f₁ x)
  let m₁n := m.withDensity fun x ↦ ENNReal.ofReal (-f₁ x)
  let m₂p := m.withDensity fun x ↦ ENNReal.ofReal (f₂ x)
  let m₂n := m.withDensity fun x ↦ ENNReal.ofReal (-f₂ x)
  let _ : IsFiniteMeasure m₁p := isFiniteMeasure_withDensity_ofReal hf₁.2
  let _ : IsFiniteMeasure m₁n := isFiniteMeasure_withDensity_ofReal hf₁.neg.2
  let _ : IsFiniteMeasure m₂p := isFiniteMeasure_withDensity_ofReal hf₂.2
  let _ : IsFiniteMeasure m₂n := isFiniteMeasure_withDensity_ofReal hf₂.neg.2
  have hm_eq : m₁p + m₂n = m₂p + m₁n := by
    refine MeasureTheory.ext_of_isInductiveLimitDenseSeq_real hg fun j ↦ ?_
    have hint_m : ∀ μ' : Measure (Euc (Fin n)), [IsFiniteMeasure μ'] → Integrable (g j) μ' :=
      fun μ' _ ↦ (g j).continuous.integrable_of_hasCompactSupport (g j).hasCompactSupport
    rw [integral_add_measure (hint_m m₁p) (hint_m m₂n),
      integral_add_measure (hint_m m₂p) (hint_m m₁n)]
    linarith [integral_withDensity_ofReal_sub_neg hf₁ (g j),
      integral_withDensity_ofReal_sub_neg hf₂ (g j), heq j]
  refine hf₁.ae_eq_of_withDensityᵥ_eq hf₂ ?_
  rw [withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf₁,
    withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part hf₂]
  ext B hB
  simp only [sub_apply, Measure.toSignedMeasure_apply_measurable hB, measureReal_def]
  have hB_eq : (m₁p + m₂n) B = (m₂p + m₁n) B := by rw [hm_eq]
  simp only [add_apply] at hB_eq
  have htoReal := congrArg ENNReal.toReal hB_eq
  rw [ENNReal.toReal_add (measure_ne_top m₁p B) (measure_ne_top m₂n B),
    ENNReal.toReal_add (measure_ne_top m₂p B) (measure_ne_top m₁n B)] at htoReal
  linarith

/-- **Polar density of level-set slices**: for any signed Borel measure `μ` concentrated on an open
set `U ⊆ ℝ^n` and any level-set disintegration `(τ, μSlice)` of `μ` on `U`, for `τ`-almost every
`t` and `(μSlice t).variation`-almost every `x`, the slice polar density
`signedMeasureDensity (μSlice t).variation (μSlice t) x` coincides with
`signedMeasureDensity μ.variation μ x`. -/
theorem ae_signedMeasureDensity_slice_eq {U : Set (Euc (Fin n))} (hU : IsOpen U)
    {μ : SignedMeasure (Euc (Fin n))} (hμU : IsConcentratedOn μ U) {τ : Measure ℝ}
    {μSlice : ℝ → SignedMeasure (Euc (Fin n))} (h : IsLevelSetDisintegration U μ τ μSlice) :
    ∀ᵐ t ∂τ, ∀ᵐ x ∂(μSlice t).variation,
      signedMeasureDensity (μSlice t).variation (μSlice t) x =
        signedMeasureDensity μ.variation μ x := by
  let _ : IsFiniteMeasure τ := h.isFiniteMeasure_tau
  let ν : Measure (Euc (Fin n)) := μ.variation
  have hνU : ν Uᶜ = 0 := isConcentratedOn_iff.mp hμU
  have hν_apply : ∀ B : Set (Euc (Fin n)), MeasurableSet B →
      ν B = ∫⁻ t, (μSlice t).variation B ∂τ := fun B hB ↦ by
    rw [← measure_inter_add_sdiff B hU.measurableSet, Set.inter_comm B U,
      measure_mono_null (fun _ (hx : _ ∈ B \ U) ↦ hx.2) hνU, add_zero]
    exact h.variation_apply_eq hB
  let κ₀ : Kernel ℝ (Euc (Fin n)) :=
    ⟨fun t ↦ (μSlice t).variation, Measure.measurable_of_measurable_coe _ fun _ hB ↦
      h.measurable_variation_apply hB⟩
  let N : Set ℝ := {t | 1 < κ₀ t Set.univ}
  have hN_meas : MeasurableSet N :=
    measurableSet_lt measurable_const (κ₀.measurable_coe MeasurableSet.univ)
  have hN_null : τ N = 0 := by
    have hae_not : ∀ᵐ t ∂τ, t ∉ N := by
      filter_upwards [h.ae_variation_eq_one hU] with t ⟨_, huniv⟩ htN
      have htN' : 1 < (μSlice t).variation Set.univ := htN
      exact lt_irrefl (1 : ℝ≥0∞) (huniv ▸ htN')
    simpa [ae_iff] using hae_not
  classical
  let κ : Kernel ℝ (Euc (Fin n)) := Kernel.piecewise hN_meas 0 κ₀
  have hκ_le_one : ∀ t : ℝ, κ t Set.univ ≤ 1 := fun t ↦ by
    by_cases htN : t ∈ N
    · simp [κ, Kernel.piecewise_apply, htN]
    · simpa [κ, Kernel.piecewise_apply, htN] using not_lt.mp htN
  let _ : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, hκ_le_one⟩⟩
  have hκ_ae : ∀ᵐ t ∂τ, κ t = (μSlice t).variation := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN_null] with t htnot
    simp [κ, Kernel.piecewise_apply, htnot, κ₀]
  have hκ_bind : κ ∘ₘ τ = ν := by
    ext B hB
    rw [Measure.bind_apply hB κ.aemeasurable, hν_apply B hB]
    exact lintegral_congr_ae (hκ_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
  have hint_ν : ∀ F : Euc (Fin n) → ℝ, Integrable F ν →
      ∫ x, F x ∂ν = ∫ t, (∫ x, F x ∂(μSlice t).variation) ∂τ := fun F hF ↦ by
    have hF' : Integrable F ((κ ∘ₖ Kernel.const Unit τ) ()) := by
      rwa [Kernel.comp_const, Kernel.const_apply, hκ_bind]
    have hcomp := ProbabilityTheory.Kernel.integral_comp (a := ()) hF'
    simp only [Kernel.comp_const, Kernel.const_apply, hκ_bind] at hcomp
    rw [hcomp]
    exact integral_congr_ae (hκ_ae.mono fun _ ht ↦ by dsimp only; rw [ht])
  obtain ⟨D₁, hD₁_meas, hD₁_abs, hD₁_eq_D₀, hμ_D₁⟩ := exists_borel_polar_density μ
  have hD₁_eq_dens : D₁ =ᵐ[ν] signedMeasureDensity ν μ :=
    hD₁_eq_D₀.trans (signedMeasureDensity_ae_eq_rnDeriv ν μ).symm
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hD₁_eq_dens)
  have hZ_slice_ae : ∀ᵐ t ∂τ, ∀ᵐ x ∂(μSlice t).variation, D₁ x = signedMeasureDensity ν μ x := by
    have hlint : ∫⁻ t, (μSlice t).variation Z ∂τ = 0 := (hν_apply Z hZ_meas).symm.trans hZ_null
    filter_upwards [(lintegral_eq_zero_iff (h.measurable_variation_apply hZ_meas)).mp hlint]
      with t htZ
    have hsub0 := measure_mono_null hZ_sub htZ
    simpa [ae_iff] using hsub0
  obtain ⟨g_seq, hg_dense⟩ := MeasureTheory.exists_isInductiveLimitDenseSeq (Euc (Fin n)) ℝ
  have hseq_ae : ∀ j : ℕ, ∀ᵐ t ∂τ,
      ∫ᵛ x, g_seq j x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t] =
        ∫ x, g_seq j x * D₁ x ∂(μSlice t).variation := fun j ↦ by
    let φ : C_c(Euc (Fin n), ℝ) := g_seq j
    let M : ℝ := ‖φ.toBoundedContinuousFunction‖
    have hM_nonneg : 0 ≤ M := norm_nonneg _
    have hφ_norm : ∀ x, ‖φ x‖ ≤ M := fun x ↦
      BoundedContinuousFunction.norm_coe_le_norm φ.toBoundedContinuousFunction x
    have hφ_bdd : ∀ x, |φ x| ≤ M := fun x ↦ Real.norm_eq_abs (φ x) ▸ hφ_norm x
    let Lj : ℝ → ℝ := fun t ↦ ∫ᵛ x, φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μSlice t]
    let Rj : ℝ → ℝ := fun t ↦ ∫ x, φ x * D₁ x ∂(μSlice t).variation
    have hLj_int : Integrable Lj τ := by
      refine Integrable.of_bound
        (h.measurable_integral φ.continuous.measurable ⟨M, hφ_bdd⟩).aestronglyMeasurable
        (‖ContinuousLinearMap.mul ℝ ℝ‖ * M) (h.ae_variation_eq_one hU |>.mono fun t ⟨_, huniv⟩ ↦ ?_)
      have hvar_real : (μSlice t).variation.real Set.univ = 1 := by simp [measureReal_def, huniv]
      exact (VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hφ_norm)).trans_eq
        (by rw [hvar_real]; ring)
    have hRj_ae_κ : Rj =ᵐ[τ] fun t ↦ ∫ x, φ x * D₁ x ∂(κ t) :=
      hκ_ae.mono fun t ht ↦ by simp [Rj, ht]
    have hRj_meas :=
      (φ.continuous.measurable.mul hD₁_meas).stronglyMeasurable.integral_kernel (κ := κ)
    have hRj_int : Integrable Rj τ := by
      refine (Integrable.of_bound hRj_meas.aestronglyMeasurable M (ae_of_all _ fun t ↦ ?_)).congr
        hRj_ae_κ.symm
      have hκ_real : (κ t).real Set.univ ≤ 1 := by
        rw [measureReal_def]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top (hκ_le_one t)).trans_eq ENNReal.toReal_one
      exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, hD₁_abs x, mul_one]; exact hφ_bdd x)).trans
        ((mul_le_mul_of_nonneg_left hκ_real hM_nonneg).trans_eq (mul_one M))
    refine hLj_int.ae_eq_of_forall_setIntegral_eq Lj Rj hRj_int fun S hS _ ↦ ?_
    let ψ : Euc (Fin n) → ℝ := (frontierDist U ⁻¹' S).indicator φ
    have hψ_meas : Measurable ψ :=
      φ.continuous.measurable.indicator ((continuous_frontierDist U).measurable hS)
    have hψ_bdd : ∀ x, |ψ x| ≤ M := fun x ↦ by
      by_cases hx : x ∈ frontierDist U ⁻¹' S
      · simp only [ψ, Set.indicator_of_mem hx]; exact hφ_bdd x
      · simp only [ψ, Set.indicator_of_notMem hx, abs_zero]; exact hM_nonneg
    have hψ_slice_ae : ∀ t : ℝ, IsConcentratedOn (μSlice t) {x ∈ U | frontierDist U x = t} →
        (t ∈ S → ψ =ᵐ[(μSlice t).variation] φ) ∧ (t ∉ S → ψ =ᵐ[(μSlice t).variation] 0) :=
      fun t hconc ↦ by
        have hcompl := measure_eq_zero_iff_ae_notMem.mp (isConcentratedOn_iff.mp hconc)
        refine ⟨fun htS ↦ hcompl.mono fun x hxnot ↦ ?_, fun htS ↦ hcompl.mono fun x hxnot ↦ ?_⟩
        · have hxL : x ∈ {x ∈ U | frontierDist U x = t} := by_contra fun hnl ↦ hxnot hnl
          have hxpre : x ∈ frontierDist U ⁻¹' S := by simpa only [Set.mem_preimage, hxL.2] using htS
          simp [ψ, hxpre]
        · have hxL : x ∈ {x ∈ U | frontierDist U x = t} := by_contra fun hnl ↦ hxnot hnl
          have hxpre : x ∉ frontierDist U ⁻¹' S := fun hp ↦ htS (hxL.2 ▸ hp)
          simp [ψ, hxpre]
    have hway1 : ∫ᵛ x, U.indicator ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = ∫ t in S, Lj t ∂τ := by
      rw [h.integral_eq hψ_meas ⟨M, hψ_bdd⟩, ← integral_indicator hS]
      refine integral_congr_ae (h.ae_slice.mono fun t ⟨_, hconc, _⟩ ↦ ?_)
      by_cases htS : t ∈ S
      · rw [Set.indicator_of_mem htS]
        exact VectorMeasure.integral_congr_ae ((hψ_slice_ae t hconc).1 htS)
      · rw [Set.indicator_of_notMem htS]
        exact VectorMeasure.integral_eq_zero_of_ae ((hψ_slice_ae t hconc).2 htS)
    have hD₁_int_ν : Integrable D₁ ν := Integrable.of_bound hD₁_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
    have hψD₁_int_ν : Integrable (fun x ↦ ψ x * D₁ x) ν :=
      Integrable.of_bound (hψ_meas.mul hD₁_meas).aestronglyMeasurable M (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, hD₁_abs x, mul_one]; exact hψ_bdd x)
    have hway2 : ∫ᵛ x, U.indicator ψ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ] = ∫ t in S, Rj t ∂τ := by
      rw [← hμ_D₁, VectorMeasure.integral_mul_withDensityᵥ hD₁_int_ν]
      have hae_U : (fun x ↦ U.indicator ψ x * D₁ x) =ᵐ[ν] fun x ↦ ψ x * D₁ x :=
        (measure_eq_zero_iff_ae_notMem.mp hνU).mono fun x hxnot ↦ by
          have hxU : x ∈ U := by_contra fun hnu ↦ hxnot hnu; simp [hxU]
      rw [integral_congr_ae hae_U, hint_ν _ hψD₁_int_ν, ← integral_indicator hS]
      refine integral_congr_ae (h.ae_slice.mono fun t ⟨_, hconc, _⟩ ↦ ?_)
      by_cases htS : t ∈ S
      · rw [Set.indicator_of_mem htS]
        exact integral_congr_ae (((hψ_slice_ae t hconc).1 htS).mono fun _ hx ↦ by simp [hx])
      · rw [Set.indicator_of_notMem htS]
        exact integral_eq_zero_of_ae (((hψ_slice_ae t hconc).2 htS).mono fun _ hx ↦ by simp [hx])
    exact hway1.symm.trans hway2
  filter_upwards [ae_all_iff.mpr hseq_ae, hZ_slice_ae] with t ht_all ht_D₁
  let m : Measure (Euc (Fin n)) := (μSlice t).variation
  have hm_rec : m.withDensityᵥ ((μSlice t).rnDeriv m) = μSlice t :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq_of_variation (μSlice t) m Measure.AbsolutelyContinuous.rfl
  have hf₁_int : Integrable ((μSlice t).rnDeriv m) m := SignedMeasure.integrable_rnDeriv _ _
  have hf₂_int : Integrable D₁ m := Integrable.of_bound hD₁_meas.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, hD₁_abs x])
  have hrn_eq_D₁ : (μSlice t).rnDeriv m =ᵐ[m] D₁ :=
    ae_eq_of_isInductiveLimitDenseSeq_integral_mul_eq hf₁_int hf₂_int hg_dense fun j ↦ by
      rw [← VectorMeasure.integral_mul_withDensityᵥ hf₁_int, hm_rec]; exact ht_all j
  exact (signedMeasureDensity_ae_eq_rnDeriv m (μSlice t)).trans (hrn_eq_D₁.trans ht_D₁)

end PolarDensity

/-! ### 4. One-dimensional Lebesgue–Besicovitch decomposition and nonnegative disintegration -/

section OneDimAndNonnegDecomp

/-- Canonical linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def realEquivEucOne : ℝ ≃ₗᵢ[ℝ] Euc (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
  invFun v := v.ofLp 0
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i; rfl
  norm_map' t := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem realEquivEucOne_apply (t : ℝ) (i : Fin 1) : (realEquivEucOne t).ofLp i = t := by rfl

@[simp, grind =]
theorem realEquivEucOne_symm_apply (v : Euc (Fin 1)) : realEquivEucOne.symm v = v.ofLp 0 := by rfl

/-- Upper `μ`-density $D_\mu^+\lambda(t)$ for Borel measures on `ℝ`. -/
noncomputable def realUpperMeasureDensity (μ lam : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  upperMeasureDensity (μ.map realEquivEucOne) (lam.map realEquivEucOne) (realEquivEucOne t)

/-- Lower `μ`-density $D_\mu^-\lambda(t)$ for Borel measures on `ℝ`. -/
noncomputable def realLowerMeasureDensity (μ lam : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  lowerMeasureDensity (μ.map realEquivEucOne) (lam.map realEquivEucOne) (realEquivEucOne t)

/-- Open-ball `μ`-density $D_\mu\lambda(t)$ for Borel measures on `ℝ`. -/
noncomputable def realMeasureDensity (μ lam : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  measureDensity (μ.map realEquivEucOne) (lam.map realEquivEucOne) (realEquivEucOne t)

/-- Singular part $\lambda_{\mathrm{sing}} = \lambda \mathbin{\llcorner} Y$ for Borel measures on
`ℝ`. -/
noncomputable def realSingularMeasurePart (μ lam : Measure ℝ) : Measure ℝ :=
  (singularMeasurePart (μ.map realEquivEucOne) (lam.map realEquivEucOne)).map realEquivEucOne.symm

/-- Definitional equality for `realUpperMeasureDensity`. -/
theorem realUpperMeasureDensity_def (μ lam : Measure ℝ) (t : ℝ) :
    realUpperMeasureDensity μ lam t =
      upperMeasureDensity (μ.map realEquivEucOne) (lam.map realEquivEucOne) (realEquivEucOne t) :=
  (rfl)

/-- Definitional equality for `realLowerMeasureDensity`. -/
theorem realLowerMeasureDensity_def (μ lam : Measure ℝ) (t : ℝ) :
    realLowerMeasureDensity μ lam t =
      lowerMeasureDensity (μ.map realEquivEucOne) (lam.map realEquivEucOne) (realEquivEucOne t) :=
  (rfl)

/-- Definitional equality for `realMeasureDensity`. -/
theorem realMeasureDensity_def (μ lam : Measure ℝ) (t : ℝ) :
    realMeasureDensity μ lam t =
      measureDensity (μ.map realEquivEucOne) (lam.map realEquivEucOne) (realEquivEucOne t) := (rfl)

/-- Definitional equality for `realSingularMeasurePart`. -/
theorem realSingularMeasurePart_def (μ lam : Measure ℝ) :
    realSingularMeasurePart μ lam =
      (singularMeasurePart (μ.map realEquivEucOne) (lam.map realEquivEucOne)).map
        realEquivEucOne.symm := (rfl)

private lemma map_realEquivEucOne_ball (m : Measure ℝ) (t : ℝ) (r : ℝ) :
    (m.map realEquivEucOne) (Metric.ball (realEquivEucOne t) r) = m (Metric.ball t r) := by
  rw [Measure.map_apply realEquivEucOne.continuous.measurable measurableSet_ball]
  congr 1; ext s; simp [Metric.mem_ball]

private lemma mem_support_map_realEquivEucOne_iff (m : Measure ℝ) (t : ℝ) :
    realEquivEucOne t ∈ Measure.support (m.map realEquivEucOne) ↔ t ∈ Measure.support m := by
  rw [← not_iff_not, ← Set.mem_compl_iff, ← Set.mem_compl_iff,
    compl_support_eq_setOf_exists_ball_measure_zero,
    compl_support_eq_setOf_exists_ball_measure_zero]
  simp only [Set.mem_ofPred_eq, map_realEquivEucOne_ball]

/-- Open-ball `limsup` characterization of `realUpperMeasureDensity`. -/
theorem realUpperMeasureDensity_eq_limsup (μ lam : Measure ℝ) (t : ℝ) :
    realUpperMeasureDensity μ lam t =
      Filter.limsup (fun r : ℝ ↦ lam (Metric.ball t r) / μ (Metric.ball t r)) (𝓝[>] 0) := by
  rw [realUpperMeasureDensity_def, upperMeasureDensity_def]; simp only [map_realEquivEucOne_ball]

/-- Open-ball `liminf` characterization of `realLowerMeasureDensity`. -/
theorem realLowerMeasureDensity_eq_liminf (μ lam : Measure ℝ) (t : ℝ) :
    realLowerMeasureDensity μ lam t =
      Filter.liminf (fun r : ℝ ↦ lam (Metric.ball t r) / μ (Metric.ball t r)) (𝓝[>] 0) := by
  rw [realLowerMeasureDensity_def, lowerMeasureDensity_def]; simp only [map_realEquivEucOne_ball]

private lemma isLocallyFiniteMeasure_map_realEquivEucOne (m : Measure ℝ)
    [IsLocallyFiniteMeasure m] : IsLocallyFiniteMeasure (m.map realEquivEucOne) := ⟨fun v ↦ by
  obtain ⟨U, hU_nhds, hmU⟩ := m.finiteAt_nhds (realEquivEucOne.symm v)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  refine ⟨Metric.ball v r, Metric.ball_mem_nhds v hr_pos, ?_⟩
  rw [← realEquivEucOne.apply_symm_apply v, map_realEquivEucOne_ball]
  exact (measure_mono hr_sub).trans_lt hmU⟩

/-- For locally finite Borel measures `μ` and `lam` on `ℝ`, `realMeasureDensity μ lam` agrees
`μ`-almost everywhere with `lam.rnDeriv μ`. -/
theorem realMeasureDensity_ae_eq_rnDeriv (μ lam : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    realMeasureDensity μ lam =ᵐ[μ] lam.rnDeriv μ := by
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne μ
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne lam
  let e : ℝ ≃ᵐ Euc (Fin 1) := realEquivEucOne.toHomeomorph.toMeasurableEquiv
  have hae₁ : realMeasureDensity μ lam =ᵐ[μ] fun t ↦ (lam.map e).rnDeriv (μ.map e) (e t) :=
    (e.measurableEmbedding.ae_map_iff).mp (measureDensity_ae_eq_rnDeriv
      (μ.map realEquivEucOne) (lam.map realEquivEucOne))
  exact hae₁.trans (e.measurableEmbedding.rnDeriv_map lam μ)

/-- For locally finite Borel measures `μ` and `lam` on `ℝ`, `realSingularMeasurePart μ lam`
coincides with `lam.singularPart μ`. -/
theorem realSingularMeasurePart_eq_singularPart (μ lam : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    realSingularMeasurePart μ lam = lam.singularPart μ := by
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne μ
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne lam
  let e : ℝ ≃ᵐ Euc (Fin 1) := realEquivEucOne.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : ℝ → Euc (Fin 1)) = realEquivEucOne := rfl
  have he_symm : (e.symm : Euc (Fin 1) → ℝ) = realEquivEucOne.symm := rfl
  rw [realSingularMeasurePart_def, singularMeasurePart_eq_singularPart, ← he_coe, ← he_symm,
    e.measurableEmbedding.singularPart_map lam μ, Measure.map_map e.symm.measurable e.measurable]
  simp [MeasurableEquiv.symm_comp_self]

/-- **One-dimensional Lebesgue–Besicovitch decomposition**:
`lam = μ.withDensity (realMeasureDensity μ lam) + realSingularMeasurePart μ lam`. -/
theorem realMeasure_eq_withDensity_realMeasureDensity_add_singular (μ lam : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    lam = μ.withDensity (realMeasureDensity μ lam) + realSingularMeasurePart μ lam := by
  rw [withDensity_congr_ae (realMeasureDensity_ae_eq_rnDeriv μ lam),
    realSingularMeasurePart_eq_singularPart μ lam, lam.rnDeriv_add_singularPart μ]

/-- With respect to Lebesgue measure on `ℝ`, `realSingularMeasurePart volume τ` equals
`τ.restrict {t : ℝ | realUpperMeasureDensity volume τ t = ⊤}`. -/
theorem realSingularMeasurePart_volume_eq_restrict (τ : Measure ℝ) :
    realSingularMeasurePart volume τ =
      τ.restrict {t : ℝ | realUpperMeasureDensity volume τ t = ⊤} := by
  let e : ℝ ≃ᵐ Euc (Fin 1) := realEquivEucOne.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : ℝ → Euc (Fin 1)) = realEquivEucOne := rfl
  have he_symm : (e.symm : Euc (Fin 1) → ℝ) = realEquivEucOne.symm := rfl
  have hsupp_vol : Measure.support (volume : Measure ℝ) = Set.univ := Measure.support_eq_univ
  have hY : (Measure.support ((volume : Measure ℝ).map e))ᶜ ∪
      {v ∈ Measure.support ((volume : Measure ℝ).map e) |
        upperMeasureDensity ((volume : Measure ℝ).map e) (τ.map e) v = ⊤} =
      e.symm ⁻¹' {t : ℝ | realUpperMeasureDensity volume τ t = ⊤} := by
    ext v; conv_lhs => rw [← realEquivEucOne.apply_symm_apply v]
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, he_coe,
      he_symm, mem_support_map_realEquivEucOne_iff, hsupp_vol, Set.mem_univ, not_true_eq_false,
      false_or, true_and, realUpperMeasureDensity_def]
  have hmap_symm : (τ.map e).map e.symm = τ := by
    rw [Measure.map_map e.symm.measurable e.measurable]; simp [MeasurableEquiv.symm_comp_self]
  rw [realSingularMeasurePart_def, singularMeasurePart_def, ← he_coe, ← he_symm, hY,
    ← e.symm.restrict_map, hmap_symm]

/-- For locally finite `τ` on `ℝ`, `volume {t : ℝ | realUpperMeasureDensity volume τ t = ⊤} = 0`. -/
theorem volume_realUpperMeasureDensity_eq_top (τ : Measure ℝ) [IsLocallyFiniteMeasure τ] :
    volume {t : ℝ | realUpperMeasureDensity volume τ t = ⊤} = 0 := by
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne (volume : Measure ℝ)
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne τ
  let e : ℝ ≃ᵐ Euc (Fin 1) := realEquivEucOne.toHomeomorph.toMeasurableEquiv
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), realUpperMeasureDensity volume τ t < ⊤ :=
    (e.measurableEmbedding.ae_map_iff).mp (ae_upperMeasureDensity_lt_top
      ((volume : Measure ℝ).map realEquivEucOne) (τ.map realEquivEucOne))
  simpa [ae_iff] using
    hae.mono fun _ ht (htop : realUpperMeasureDensity volume τ _ = ⊤) ↦ ht.ne htop

/-- The `μ`-density of `realSingularMeasurePart μ lam` vanishes `μ`-almost everywhere. -/
theorem realMeasureDensity_realSingularMeasurePart_ae_eq_zero (μ lam : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure lam] :
    ∀ᵐ t ∂μ, realMeasureDensity μ (realSingularMeasurePart μ lam) t = 0 := by
  rw [realSingularMeasurePart_eq_singularPart μ lam]
  let _ := Measure.isLocallyFiniteMeasure_of_le (Measure.singularPart_le lam μ)
  filter_upwards [realMeasureDensity_ae_eq_rnDeriv μ (lam.singularPart μ),
    Measure.rnDeriv_singularPart lam μ] with t ht hrn; rw [ht, hrn, Pi.zero_apply]

private lemma map_realSingularMeasurePart (μ lam : Measure ℝ) :
    (realSingularMeasurePart μ lam).map realEquivEucOne =
      singularMeasurePart (μ.map realEquivEucOne) (lam.map realEquivEucOne) := by
  rw [realSingularMeasurePart_def, Measure.map_map realEquivEucOne.continuous.measurable
    realEquivEucOne.symm.continuous.measurable]
  have hcomp : (realEquivEucOne ∘ realEquivEucOne.symm : Euc (Fin 1) → Euc (Fin 1)) = id := by
    ext v i; fin_cases i; rfl
  simp [hcomp]

/-- Symmetric open-interval differentiation of the singular part on `ℝ`:
`realSingularMeasurePart volume τ (Ioo (t - r) (t + r)) / volume (Ioo (t - r) (t + r)) → 0` as
`r → 0+` for Lebesgue-almost every `t ∈ ℝ`. -/
theorem ae_tendsto_realSingularMeasurePart_Ioo_div_zero (τ : Measure ℝ)
    [IsLocallyFiniteMeasure τ] :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ ↦ realSingularMeasurePart volume τ (Set.Ioo (t - r) (t + r)) /
        volume (Set.Ioo (t - r) (t + r))) (𝓝[>] 0) (𝓝 0) := by
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne (volume : Measure ℝ)
  let _ := isLocallyFiniteMeasure_map_realEquivEucOne τ
  let e : ℝ ≃ᵐ Euc (Fin 1) := realEquivEucOne.toHomeomorph.toMeasurableEquiv
  have hae : ∀ᵐ t ∂(volume : Measure ℝ),
      Tendsto (fun r : ℝ ↦ singularMeasurePart ((volume : Measure ℝ).map realEquivEucOne)
        (τ.map realEquivEucOne) (Metric.ball (realEquivEucOne t) r) /
        ((volume : Measure ℝ).map realEquivEucOne) (Metric.ball (realEquivEucOne t) r))
        (𝓝[>] 0) (𝓝 0) :=
    (e.measurableEmbedding.ae_map_iff).mp (ae_tendsto_singularMeasurePart_ball_div_zero
      ((volume : Measure ℝ).map realEquivEucOne) (τ.map realEquivEucOne))
  refine hae.mono fun t htend ↦ ?_
  rw [← map_realSingularMeasurePart] at htend
  simpa only [map_realEquivEucOne_ball, Real.ball_eq_Ioo] using htend

/-- **Nonnegative level-set disintegration with Lebesgue–Besicovitch parameter splitting**: for any
finite nonnegative Borel measure `μ` concentrated on an open nonempty proper subset `U ⊆ ℝ^n`,
there exist a singular finite measure `τSing` on `ℝ` concentrated on `(0, ∞)` and measurable
families of finite nonnegative measures `μAc` and `μSing` concentrated on
`{x ∈ U | frontierDist U x = t}` (and on `frontier (parallelSet U t)` for Lebesgue-a.e. `t > 0`)
reconstructing `μ` on sets and bounded Borel functions. -/
theorem exists_nonneg_levelSetDisintegration_decomp {n : ℕ} {U : Set (Euc (Fin n))} (hU : IsOpen U)
    (hU_ne : U.Nonempty) (hU_univ : U ≠ Set.univ) (μ : Measure (Euc (Fin n)))
    [IsFiniteMeasure μ] (hμU : IsMeasureConcentratedOn μ U) :
    ∃ (τSing : Measure ℝ) (μAc μSing : ℝ → Measure (Euc (Fin n))),
      IsFiniteMeasure τSing ∧ IsMeasureConcentratedOn τSing (Set.Ioi 0) ∧ τSing ⟂ₘ volume ∧
      (realMeasureDensity volume τSing =ᵐ[volume] 0) ∧
      (measureDensity volume (τSing.map realEquivEucOne) =ᵐ[volume] 0) ∧
      (∀ t : ℝ, IsFiniteMeasure (μAc t) ∧ IsFiniteMeasure (μSing t)) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B →
        Measurable (fun t ↦ μAc t B) ∧ Measurable (fun t ↦ μSing t B)) ∧
      (∀ t : ℝ, 0 < t →
        IsMeasureConcentratedOn (μAc t) {x ∈ U | frontierDist U x = t} ∧
        IsMeasureConcentratedOn (μSing t) {x ∈ U | frontierDist U x = t}) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
        IsMeasureConcentratedOn (μAc t) (frontier (parallelSet U t)) ∧
        IsMeasureConcentratedOn (μSing t) (frontier (parallelSet U t))) ∧
      (∀ B : Set (Euc (Fin n)), MeasurableSet B →
        μ B = ∫⁻ t in Set.Ioi 0, μAc t B ∂volume + ∫⁻ t in Set.Ioi 0, μSing t B ∂τSing) ∧
      (∀ φ : Euc (Fin n) → ℝ, Measurable φ → (∃ C : ℝ, ∀ x ∈ U, |φ x| ≤ C) →
        ∫ x in U, φ x ∂μ = ∫ t in Set.Ioi 0, (∫ x, φ x ∂(μAc t)) ∂volume +
          ∫ t in Set.Ioi 0, (∫ x, φ x ∂(μSing t)) ∂τSing) := by
  obtain ⟨τ, κ', hτ_fin, hτ_conc, hκ'_le_one, hκ'_nonpos, hκ'_conc, _, hμ_lint, hμ_int⟩ :=
    exists_levelSet_kernel_disintegration hU hU_ne hU_univ μ (isMeasureConcentratedOn_iff.mp hμU)
  let _ : IsFiniteMeasure τ := hτ_fin
  let T₀ : ℝ → ℝ≥0∞ := τ.rnDeriv volume
  have hT₀_meas : Measurable T₀ := Measure.measurable_rnDeriv τ volume
  let G : Set ℝ := Set.Ioi 0 ∩ {t : ℝ | T₀ t < ⊤}
  let T : ℝ → ℝ≥0∞ := G.indicator T₀
  have hT_meas : Measurable T :=
    hT₀_meas.indicator (measurableSet_Ioi.inter (measurableSet_lt hT₀_meas measurable_const))
  have hT_lt_top : ∀ t : ℝ, T t < ⊤ := fun t ↦ by
    by_cases htG : t ∈ G
    · simpa [T, htG] using htG.2
    · simp [T, htG]
  have hT_ae : T =ᵐ[volume] T₀ := by
    have hwd_compl : (volume.withDensity T₀) (Set.Ioi (0 : ℝ))ᶜ = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.withDensity_rnDeriv_le τ volume (Set.Ioi 0)ᶜ).trans_eq
        (isMeasureConcentratedOn_iff.mp hτ_conc))
    rw [withDensity_apply _ measurableSet_Ioi.compl, lintegral_eq_zero_iff hT₀_meas] at hwd_compl
    filter_upwards [Measure.rnDeriv_lt_top τ volume,
      (ae_restrict_iff' measurableSet_Ioi.compl).mp hwd_compl] with t hlt hcompl
    by_cases ht_pos : 0 < t
    · have htG : t ∈ G := ⟨ht_pos, hlt⟩; simp [T, htG]
    · have htG : t ∉ G := fun hg ↦ ht_pos hg.1; simp [T, htG, hcompl ht_pos]
  let τSing : Measure ℝ := realSingularMeasurePart volume τ
  have hτSing_eq : τSing = τ.singularPart volume := realSingularMeasurePart_eq_singularPart volume τ
  let _ : IsFiniteMeasure τSing :=
    hτSing_eq ▸ isFiniteMeasure_of_le τ (Measure.singularPart_le τ volume)
  have hτ_decomp : τ = volume.withDensity T + τSing := by
    rw [withDensity_congr_ae hT_ae, hτSing_eq, τ.rnDeriv_add_singularPart volume]
  have hτSing_conc : IsMeasureConcentratedOn τSing (Set.Ioi 0) := by
    rw [isMeasureConcentratedOn_iff, hτSing_eq]
    exact nonpos_iff_eq_zero.mp ((Measure.singularPart_le τ volume (Set.Ioi 0)ᶜ).trans_eq
      (isMeasureConcentratedOn_iff.mp hτ_conc))
  let μSing : ℝ → Measure (Euc (Fin n)) := fun t ↦ κ' t
  let μAc : ℝ → Measure (Euc (Fin n)) := fun t ↦ T t • κ' t
  have hfin_slices : ∀ t : ℝ, IsFiniteMeasure (μAc t) ∧ IsFiniteMeasure (μSing t) := fun t ↦ by
    refine ⟨⟨?_⟩, ⟨(hκ'_le_one t).trans_lt ENNReal.one_lt_top⟩⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (hT_lt_top t) ((hκ'_le_one t).trans_lt ENNReal.one_lt_top)
  have hconc_lvl : ∀ t : ℝ, 0 < t →
      IsMeasureConcentratedOn (μAc t) {x ∈ U | frontierDist U x = t} ∧
      IsMeasureConcentratedOn (μSing t) {x ∈ U | frontierDist U x = t} :=
    fun t ht ↦ ⟨(hκ'_conc t ht).smul (T t), hκ'_conc t ht⟩
  have heuc_dens_zero : measureDensity volume (τSing.map realEquivEucOne) =ᵐ[volume] 0 := by
    let _ := isLocallyFiniteMeasure_map_realEquivEucOne τ
    rw [show τSing = realSingularMeasurePart volume τ from rfl, map_realSingularMeasurePart,
      realEquivEucOne.measurePreserving.map_eq]
    exact measureDensity_singularMeasurePart_ae_eq_zero volume (τ.map realEquivEucOne)
  refine ⟨τSing, μAc, μSing, inferInstance, hτSing_conc,
    hτSing_eq ▸ Measure.mutuallySingular_singularPart τ volume,
    realMeasureDensity_realSingularMeasurePart_ae_eq_zero volume τ, heuc_dens_zero,
    hfin_slices, fun B hB ↦ ⟨hT_meas.mul (κ'.measurable_coe hB), κ'.measurable_coe hB⟩,
    hconc_lvl, ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (volume_frontier_parallelSet_ne_levelSet hU hU_ne hU_univ)] with t htnot htpos
    rw [by_contra fun hne ↦ htnot ⟨htpos, hne⟩]; exact hconc_lvl t htpos
  · intro B hB
    rw [hμ_lint B hB, hτ_decomp, lintegral_add_measure,
      lintegral_withDensity_eq_lintegral_mul _ hT_meas (κ'.measurable_coe hB),
      ← lintegral_indicator measurableSet_Ioi,
      (isMeasureConcentratedOn_iff_restrict_eq_self measurableSet_Ioi).mp hτSing_conc]
    congr 1; refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · simp [Set.mem_Ioi.mpr ht, μAc]
    · have htG : t ∉ G := fun hg ↦ ht hg.1; simp [Set.mem_Ioi, ht, T, htG]
  · intro φ hφ ⟨C, hC⟩
    let φU : Euc (Fin n) → ℝ := U.indicator φ
    have hφU_meas : Measurable φU := hφ.indicator hU.measurableSet
    have hφU_bdd : ∀ x, ‖φU x‖ ≤ max C 0 := fun x ↦ by
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ U
      · simp only [φU, Set.indicator_of_mem hx]; exact (hC x hx).trans (le_max_left C 0)
      · simp only [φU, Set.indicator_of_notMem hx, abs_zero]; exact le_max_right C 0
    let F : ℝ → ℝ := fun t ↦ ∫ x, φ x ∂(κ' t)
    have hF_ae : (fun t ↦ ∫ x, φU x ∂(κ' t)) = F := funext fun t ↦ by
      by_cases ht : 0 < t
      · refine integral_congr_ae ((measure_eq_zero_iff_ae_notMem.mp
          (isMeasureConcentratedOn_iff.mp (hκ'_conc t ht))).mono fun x hxnot ↦ ?_)
        exact Set.indicator_of_mem (by_contra fun hnl ↦ hxnot hnl : x ∈ {x ∈ U | _}).1 φ
      · simp [F, hκ'_nonpos t (not_lt.mp ht)]
    rw [← MeasureTheory.integral_indicator hU.measurableSet,
      hμ_int φU hφU_meas (max C 0) hφU_bdd, hF_ae]
    have hF_int_τ : Integrable F τ := Integrable.of_bound
      (hF_ae ▸ hφU_meas.stronglyMeasurable.integral_kernel.measurable).aestronglyMeasurable
      (max C 0) (ae_of_all _ fun t ↦ by
        rw [← hF_ae]; let _ := (hfin_slices t).2
        have hreal : (κ' t).real Set.univ ≤ 1 :=
          (ENNReal.toReal_mono ENNReal.one_ne_top (hκ'_le_one t)).trans_eq ENNReal.toReal_one
        exact (norm_integral_le_of_norm_le_const (ae_of_all _ hφU_bdd)).trans
          ((mul_le_mul_of_nonneg_left hreal (le_max_right C 0)).trans_eq (mul_one _)))
    rw [hτ_decomp] at hF_int_τ ⊢
    obtain ⟨hF_int_ac, hF_int_sing⟩ := integrable_add_measure.mp hF_int_τ
    rw [integral_add_measure hF_int_ac hF_int_sing,
      integral_withDensity_eq_integral_toReal_smul hT_meas (ae_of_all _ hT_lt_top),
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      (isMeasureConcentratedOn_iff_restrict_eq_self measurableSet_Ioi).mp hτSing_conc]
    congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]; exact (integral_smul_measure φ (T t)).symm
    · have htG : t ∉ G := fun hg ↦ ht hg.1; simp [Set.mem_Ioi, ht, T, htG]

end OneDimAndNonnegDecomp

end Papers.arxiv_2410_09214
