module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Li, Yannan Liu, Jian Lu,
   "Existence of solutions to the generalized dual Minkowski problem", arXiv:2404.01962,
   https://arxiv.org/abs/2404.01962. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DualCurvature.Aleksandrov
public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.DualCurvature.Measure
public import PaperLib.Geometry.Convex.Zonoid.CosineTransform
public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.GreatSubsphere

import PaperLib.Geometry.Convex.OrthogonalGroup

/-!
# Preliminaries for the Generalized Dual Minkowski Problem (`arXiv:2404.01962`)

This module establishes the foundational definitions, invariance and monotonicity lemmas, radial
and support function identities, and measure concentration predicates
(`NotConcentratedGreatSubsphere`, `NotConcentratedClosedHemisphere`, `SatisfiesSubspaceMass`) from
Section 2 and Section 1 of `arXiv:2404.01962`: *Existence of solutions to the
generalized dual Minkowski problem* by Mingyang Li, Yannan Liu, and Jian Lu.

## Main declarations

- `Papers.arxiv_2404_01962.IsOriginSymmetricSet`
- `Papers.arxiv_2404_01962.NotConcentratedGreatSubsphere`
- `Papers.arxiv_2404_01962.NotConcentratedClosedHemisphere`
- `Papers.arxiv_2404_01962.SatisfiesSubspaceMass`
- `Papers.arxiv_2404_01962.notConcentratedClosedHemisphere_of_even`
- `Papers.arxiv_2404_01962.satisfiesSubspaceMass_of_zero_lt_q_le_one`
- `Papers.arxiv_2404_01962.dualMixedVolume_mono_left`
- `Papers.arxiv_2404_01962.dualCurvatureMeasure_smul_left`
- `Papers.arxiv_2404_01962.isEvenSphereMeasure_dualCurvatureMeasure`
- `Papers.arxiv_2404_01962.inv_radialFun_eq_sSup_inner_div_supportFun`
- `Papers.arxiv_2404_01962.inner_div_innerSupportFun_le_inv_radialFun`
- `Papers.arxiv_2404_01962.exists_isMinOn_radialFun_eq_innerSupportFun`
- `Papers.arxiv_2404_01962.isOriginSymmetric_wulffShapeBody`

## Source correspondence

- `main.tex` (`arXiv:2404.01962`): Section `\label{sec2}`
  (Preliminaries), equations `\eqref{eq:102}`, `\eqref{eq:82}`, `\eqref{eq:88}`, `\eqref{eq:93}`,
  and the measure conditions in Section 1 and `\eqref{sMassIneq}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01962

open Filter MeasureTheory Metric Module Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### Section 1: Basic spherical predicates, origin symmetry, and measure concentration -/

section MeasureConditions

variable {n : ℕ}

/-- Origin symmetry of a set `Q : Set (EuclideanSpace ℝ (Fin n))`: `x ∈ Q → -x ∈ Q`. -/
def IsOriginSymmetricSet (Q : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Q → -x ∈ Q

/-- Definitional unfolding of `IsOriginSymmetricSet`. -/
theorem isOriginSymmetricSet_def (Q : Set (EuclideanSpace ℝ (Fin n))) :
    IsOriginSymmetricSet Q ↔ ∀ x : EuclideanSpace ℝ (Fin n), x ∈ Q → -x ∈ Q := Iff.rfl

@[simp]
theorem isOriginSymmetricSet_iff {Q : Set (EuclideanSpace ℝ (Fin n))} :
    IsOriginSymmetricSet Q ↔ ∀ x ∈ Q, -x ∈ Q := Iff.rfl

theorem IsOriginSymmetricSet.neg_mem {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsOriginSymmetricSet Q) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Q) : -x ∈ Q :=
  hQ x hx

theorem IsOriginSymmetricSet.radialFun_neg {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hQ : IsOriginSymmetricSet Q) (u : EuclideanSpace ℝ (Fin n)) :
    Convex.radialFun Q (-u) = Convex.radialFun Q u := by
  have hset : {c : ℝ | 0 ≤ c ∧ c • (-u) ∈ Q} = {c : ℝ | 0 ≤ c ∧ c • u ∈ Q} := by
    ext c
    simp only [mem_ofPred_eq, smul_neg]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ neg_neg (c • u) ▸ hQ _ h, hQ _⟩
  rw [Convex.radialFun_def, hset, Convex.radialFun_def]

theorem isOriginSymmetric_wulffShape {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : ∀ u, f (-u) = f u) :
    IsOriginSymmetricSet (Convex.wulffShape f) := by
  intro x hx u
  have hu := hx (-u)
  rw [show ((-u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) = -u.1
    from rfl, inner_neg_right, ← inner_neg_left, hf u] at hu
  exact hu

/-- A finite Borel measure `μ` on `S^{n-1}` is not concentrated on any great subsphere if
`μ (S^{n-1} \ {u | u ∈ W}) ≠ 0` for every proper subspace `W : Submodule ℝ E` (`W ≠ ⊤`),
equivalently `μ` gives strictly positive measure to the complement of every hyperplane `vᗮ`. -/
def NotConcentratedGreatSubsphere
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Prop :=
  ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W ≠ ⊤ →
    μ {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | (u : EuclideanSpace ℝ (Fin n)) ∉ W} ≠ 0

/-- Definitional unfolding of `NotConcentratedGreatSubsphere`. -/
theorem notConcentratedGreatSubsphere_def
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    NotConcentratedGreatSubsphere μ ↔
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W ≠ ⊤ →
        μ {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          (u : EuclideanSpace ℝ (Fin n)) ∉ W} ≠ 0 := by rfl

theorem NotConcentratedGreatSubsphere.ne_zero [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hμ : NotConcentratedGreatSubsphere μ) : μ ≠ 0 := by
  intro h0
  have hne := hμ ⊥ (by simp)
  rw [h0] at hne
  exact hne rfl

theorem NotConcentratedGreatSubsphere.measureReal_univ_pos [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedGreatSubsphere μ) : 0 < μ.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ.ne_zero) (measure_lt_top μ univ).ne

theorem NotConcentratedGreatSubsphere.measure_inner_ne_zero
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hμ : NotConcentratedGreatSubsphere μ) (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    μ {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (ℝ ∙ v.1)ᗮ
  have hW : W ≠ ⊤ := by
    intro htop
    have hvmem : v.1 ∈ W := htop ▸ Submodule.mem_top
    have hv0 : ⟪v.1, v.1⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvmem
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow] at hv0
    norm_num at hv0
  have hsub : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ W} ⊆
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} := by
    intro u hu heq
    apply hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr heq
  exact fun h0 ↦ hμ W hW (measure_mono_null hsub h0)

/-- Characterization via hyperplanes `{u | ⟪u, v⟫ = 0}`: a measure is not concentrated on any
great subsphere iff for every unit vector `v`, `{u | ⟪u, v⟫ ≠ 0}` has positive measure. -/
theorem notConcentratedGreatSubsphere_iff_inner
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} :
    NotConcentratedGreatSubsphere μ ↔
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        μ {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} ≠ 0 := by
  refine ⟨fun h v ↦ h.measure_inner_ne_zero v, fun h W hW hzero ↦ ?_⟩
  have horth_ne : Wᗮ ≠ ⊥ := by
    intro hbot
    exact hW (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]⟩
  have hsub : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} ⊆
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ W} := by
    intro u hu huW
    apply hu
    have hperp : ⟪u.1, w⟫ = 0 := (Submodule.mem_orthogonal W w).mp hw_mem u.1 huW
    simp only [v, real_inner_smul_right, hperp, mul_zero]
  exact h v (measure_mono_null hsub hzero)

/-- A finite Borel measure `μ` on `S^{n-1}` is not concentrated in any closed hemisphere if
every open hemisphere `{u | 0 < ⟪u, v⟫}` has positive `μ`-measure. -/
def NotConcentratedClosedHemisphere
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Prop :=
  ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, μ (Metric.openHemisphere v.1) ≠ 0

/-- Definitional unfolding of `NotConcentratedClosedHemisphere`. -/
theorem notConcentratedClosedHemisphere_def
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    NotConcentratedClosedHemisphere μ ↔
      ∀ v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        μ (Metric.openHemisphere v.1) ≠ 0 := by rfl

theorem NotConcentratedClosedHemisphere.ne_zero [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hμ : NotConcentratedClosedHemisphere μ) : μ ≠ 0 := by
  intro h0
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne := hμ e₀
  rw [h0] at hne
  exact hne rfl

theorem NotConcentratedClosedHemisphere.measureReal_univ_pos [NeZero n]
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : NotConcentratedClosedHemisphere μ) : 0 < μ.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ.ne_zero) (measure_lt_top μ univ).ne

theorem NotConcentratedClosedHemisphere.notConcentratedGreatSubsphere
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hμ : NotConcentratedClosedHemisphere μ) : NotConcentratedGreatSubsphere μ := by
  rw [notConcentratedGreatSubsphere_iff_inner]
  intro v h0
  have hsub : Metric.openHemisphere v.1 ⊆
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} :=
    fun _ hu ↦ ne_of_gt (Metric.mem_openHemisphere.mp hu)
  exact hμ v (measure_mono_null hsub h0)

/-- An even finite Borel measure that is not concentrated on any great subsphere is also not
concentrated in any closed hemisphere. -/
theorem notConcentratedClosedHemisphere_of_even
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (heven : ConvexBody.IsEvenSphereMeasure μ) (hgreat : NotConcentratedGreatSubsphere μ) :
    NotConcentratedClosedHemisphere μ := by
  intro v hzero
  have hopen_meas : MeasurableSet (Metric.openHemisphere v.1) :=
    (Metric.isOpen_openHemisphere v.1).measurableSet
  have hpre : Neg.neg ⁻¹' (Metric.openHemisphere v.1) = Metric.openHemisphere (-v.1) := by
    ext u
    simp only [mem_preimage, Metric.mem_openHemisphere, coe_neg_sphere, inner_neg_left,
      inner_neg_right]
  have hneg_zero : μ (Metric.openHemisphere (-v.1)) = 0 := by
    rw [← hpre, heven.measure_neg_preimage hopen_meas, hzero]
  have hunion : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | ⟪u.1, v.1⟫ ≠ 0} =
      Metric.openHemisphere v.1 ∪ Metric.openHemisphere (-v.1) := by
    ext u
    simp only [mem_ofPred_eq, mem_union, Metric.mem_openHemisphere, inner_neg_right, neg_pos]
    exact ne_iff_gt_or_lt
  have hne := hgreat.measure_inner_ne_zero v
  rw [hunion] at hne
  exact hne (measure_union_null hzero hneg_zero)

/-- The `q`-th subspace mass inequality for a spherical Borel measure `μ`:
`μ` is nonzero (`0 < μ.real univ`), and for every proper subspace `W : Submodule ℝ E` (`W ≠ ⊥`
and `W ≠ ⊤`, i.e. dimension `i ∈ {1, …, n - 1}`),
`μ.real {u | u.1 ∈ W} / μ.real univ < min ((Module.finrank ℝ W : ℝ) / q) 1`.
The `0 < μ.real univ` guard prevents division-by-zero vacuity. -/
def SatisfiesSubspaceMass
    (q : ℝ) (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) : Prop :=
  0 < μ.real univ ∧
    ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W ≠ ⊥ → W ≠ ⊤ →
      μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (u : EuclideanSpace ℝ (Fin n)) ∈ W} / μ.real univ <
        min ((Module.finrank ℝ W : ℝ) / q) 1

/-- Definitional unfolding of `SatisfiesSubspaceMass`. -/
theorem satisfiesSubspaceMass_def (q : ℝ)
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    SatisfiesSubspaceMass q μ ↔
      0 < μ.real univ ∧
        ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)), W ≠ ⊥ → W ≠ ⊤ →
          μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            (u : EuclideanSpace ℝ (Fin n)) ∈ W} / μ.real univ <
            min ((Module.finrank ℝ W : ℝ) / q) 1 := by rfl

theorem SatisfiesSubspaceMass.notConcentratedGreatSubsphere {q : ℝ}
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hμ : SatisfiesSubspaceMass q μ) : NotConcentratedGreatSubsphere μ := by
  intro W hW hzero
  by_cases hbot : W = ⊥
  · subst hbot
    have hc : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        (u : EuclideanSpace ℝ (Fin n)) ∉ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))} =
        univ := by
      ext u
      simp only [mem_ofPred_eq, Submodule.mem_bot, mem_univ, iff_true]
      intro hu
      have h1 := norm_eq_of_mem_sphere u
      simp [hu] at h1
    rw [hc] at hzero
    have h0 : μ.real univ = 0 := by simp [Measure.real, hzero]
    linarith [hμ.1]
  · have hlt := hμ.2 W hbot hW
    have hlt1 : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ W} /
        μ.real univ < 1 := hlt.trans_le (min_le_right _ _)
    have hW_meas : MeasurableSet
        {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ W} :=
      (Submodule.isClosed_of_finiteDimensional W).preimage
        continuous_subtype_val |>.measurableSet
    have hzero_real : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ W} = 0 := by
      simp [Measure.real, hzero]
    have hadd := measureReal_add_measureReal_compl (μ := μ) hW_meas
    have hcompl_eq : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ W}ᶜ =
        {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ W} := rfl
    rw [hcompl_eq, hzero_real, add_zero] at hadd
    rw [hadd, div_self hμ.1.ne'] at hlt1
    linarith

/-- When `0 < q ≤ 1`, not being concentrated on any great subsphere implies the $q$-th subspace
mass inequality. -/
theorem satisfiesSubspaceMass_of_zero_lt_q_le_one [NeZero n] {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)} [IsFiniteMeasure μ]
    (hgreat : NotConcentratedGreatSubsphere μ) : SatisfiesSubspaceMass q μ := by
  refine ⟨hgreat.measureReal_univ_pos, fun W hbot htop ↦ ?_⟩
  have hnt : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).mpr hbot
  have hpos_rank : 0 < Module.finrank ℝ W := Module.finrank_pos
  have hone_le_div : (1 : ℝ) ≤ (Module.finrank ℝ W : ℝ) / q := by
    rw [le_div_iff₀ hq0, one_mul]
    exact hq1.trans (by exact_mod_cast hpos_rank)
  rw [min_eq_right hone_le_div]
  have hW_meas : MeasurableSet
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ W} :=
    (Submodule.isClosed_of_finiteDimensional W).preimage
      continuous_subtype_val |>.measurableSet
  have hcompl_pos : 0 < μ.real
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ W} :=
    ENNReal.toReal_pos (hgreat W htop) (measure_lt_top μ _).ne
  have hadd := measureReal_add_measureReal_compl (μ := μ) hW_meas
  have hcompl_eq : {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ W}ᶜ =
      {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∉ W} := rfl
  have hlt : μ.real {u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 | u.1 ∈ W} < μ.real univ := by
    rw [hcompl_eq] at hadd
    linarith
  exact (div_lt_one hgreat.measureReal_univ_pos).mpr hlt

end MeasureConditions

/-! ### Section 2: Homogeneity, monotonicity, and dual curvature measure identities -/

section DualIdentities

private lemma ne_zero_sphere {E : Type*} [NormedAddCommGroup E] (u : sphere (0 : E) 1) :
    (u : E) ≠ 0 := by
  intro h0
  have h1 := norm_eq_of_mem_sphere u
  simp [h0] at h1

private lemma radialFun_mono_of_starConvex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₁ K₂ : Set E} (hK₂ : IsCompact K₂)
    (hstar₂ : StarConvex ℝ (0 : E) K₂) (h0₂ : (0 : E) ∈ K₂) (hsub : K₁ ⊆ K₂)
    {u : E} (hu : u ≠ 0) :
    Convex.radialFun K₁ u ≤ Convex.radialFun K₂ u := by
  by_cases h0₁ : (0 : E) ∈ K₁
  · exact csSup_le ⟨0, le_rfl, by simpa using h0₁⟩ fun c ⟨hc, hcu⟩ ↦
      (Convex.smul_mem_iff_le_radialFun hK₂ hstar₂ h0₂ hu hc).mp (hsub hcu)
  · have hle : {c : ℝ | 0 ≤ c ∧ c • u ∈ K₁} ⊆ {c : ℝ | 0 ≤ c ∧ c • u ∈ K₂} :=
      fun _ hc ↦ ⟨hc.1, hsub hc.2⟩
    rcases ({c : ℝ | 0 ≤ c ∧ c • u ∈ K₁}).eq_empty_or_nonempty with hemp | hne
    · rw [Convex.radialFun_def, hemp, Real.sSup_empty]
      exact Convex.radialFun_nonneg K₂ u
    · exact csSup_le_csSup (Convex.bddAbove_radialSet hK₂ hu) hne hle

/-- Monotonicity of `Convex.dualMixedVolume` in the first star-body argument `K`:
increasing for `q ≥ 0` and decreasing for `q ≤ 0`. -/
theorem dualMixedVolume_mono_left {n : ℕ} {q : ℝ}
    {K₁ K₂ Q : Set (EuclideanSpace ℝ (Fin n))}
    (hK₁ : Convex.IsStarBody K₁) (hK₂ : Convex.IsStarBody K₂) (hQ : Convex.IsStarBody Q)
    (hsub : K₁ ⊆ K₂) :
    (0 ≤ q → Convex.dualMixedVolume q K₁ Q ≤ Convex.dualMixedVolume q K₂ Q) ∧
    (q ≤ 0 → Convex.dualMixedVolume q K₂ Q ≤ Convex.dualMixedVolume q K₁ Q) := by
  have hrad : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Convex.radialFun K₁ u.1 ≤ Convex.radialFun K₂ u.1 := fun u ↦
    radialFun_mono_of_starConvex hK₂.isCompact hK₂.starConvex hK₂.zero_mem hsub
      (ne_zero_sphere u)
  constructor
  · intro hq
    rw [Convex.dualMixedVolume_def, Convex.dualMixedVolume_def]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (Convex.integrable_radialFun_rpow_mul hK₁ hQ q)
      (Convex.integrable_radialFun_rpow_mul hK₂ hQ q) fun u ↦ ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (Convex.radialFun_nonneg Q u.1) _)
    exact rpow_le_rpow (Convex.radialFun_nonneg K₁ u.1) (hrad u) hq
  · intro hq
    rw [Convex.dualMixedVolume_def, Convex.dualMixedVolume_def]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (Convex.integrable_radialFun_rpow_mul hK₂ hQ q)
      (Convex.integrable_radialFun_rpow_mul hK₁ hQ q) fun u ↦ ?_) (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (Convex.radialFun_nonneg Q u.1) _)
    exact rpow_le_rpow_of_nonpos (hK₁.radialFun_pos (ne_zero_sphere u)) (hrad u) hq

/-- Positive scaling of `Convex.dualCurvatureMeasure` in the first body argument `K`. -/
theorem dualCurvatureMeasure_smul_left {n : ℕ} (q : ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (Q : Set (EuclideanSpace ℝ (Fin n))) {c : ℝ} (hc : 0 < c) :
    Convex.dualCurvatureMeasure q (c • K) Q =
      ENNReal.ofReal (c ^ q) • Convex.dualCurvatureMeasure q K Q := by
  have h := Convex.lpDualCurvatureMeasure_smul_left 0 q K h0 Q hc
  simpa [Convex.lpDualCurvatureMeasure_zero_left] using h

/-- If `K` is an origin-symmetric convex body and `Q` is an origin-symmetric set, then
`Convex.dualCurvatureMeasure q K Q` is an even spherical Borel measure
(`ConvexBody.IsEvenSphereMeasure`). -/
theorem isEvenSphereMeasure_dualCurvatureMeasure {n : ℕ} (q : ℝ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) (hK : K.IsOriginSymmetric)
    {Q : Set (EuclideanSpace ℝ (Fin n))} (hQ : IsOriginSymmetricSet Q) :
    ConvexBody.IsEvenSphereMeasure (Convex.dualCurvatureMeasure q K Q) := by
  by_cases h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))
  · let negL : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearIsometryEquiv.neg ℝ
    have hK_map : K.map negL.toContinuousLinearMap = K := by
      apply ConvexBody.ext
      rw [ConvexBody.coe_map]
      ext x
      simp only [mem_image, negL]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hK.neg_mem hy,
        fun hx ↦ ⟨-x, hK.neg_mem hx, by simp⟩⟩
    have hQ_img : negL '' Q = Q := by
      ext x
      simp only [mem_image, negL]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hQ.neg_mem hy,
        fun hx ↦ ⟨-x, hQ.neg_mem hx, by simp⟩⟩
    have hmap := Convex.dualCurvatureMeasure_map_linearIsometryEquiv q K h0 Q negL
    rw [hK_map, hQ_img] at hmap
    have hsph : Convex.toHomeomorphSphere negL = (Neg.neg :
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      ext u
      simp [negL]
    rw [hsph] at hmap
    rw [ConvexBody.isEvenSphereMeasure_iff]
    exact hmap.symm
  · rw [Convex.dualCurvatureMeasure_of_notMem q K h0 Q]
    exact ConvexBody.isEvenSphereMeasure_zero

/-- Polar duality between radial and support functions: for any convex body `K` with `0 ∈ int K`,
`1 / ρ_K(u) = max_{x ∈ S^{n-1}} (u · x) / h_K(x)`, expressed as
`(Convex.radialFun (K : Set _) u.1)⁻¹ = sSup ...`. -/
theorem inv_radialFun_eq_sSup_inner_div_supportFun {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ =
      sSup ((fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪u.1, x.1⟫ / K.innerSupportFun x.1) '' univ) := by
  have hK_star : Convex.IsStarBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0
  have hrad_pos : 0 < Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 :=
    hK_star.radialFun_pos (ne_zero_sphere u)
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsup_pos : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      0 < K.innerSupportFun x.1 := fun x ↦ by
    have hmem : r • x.1 ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere x, mul_one]
    calc 0 < r := hr
      _ = ⟪r • x.1, x.1⟫ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
            one_pow, mul_one]
      _ ≤ K.innerSupportFun x.1 := K.inner_le_innerSupportFun x.1 hmem
  have hcont_f : Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪u.1, x.1⟫ / K.innerSupportFun x.1) :=
    (continuous_const.inner continuous_subtype_val).div
      (Convex.continuous_innerSupportFun_sphere K) fun x ↦ (hsup_pos x).ne'
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hbdd : BddAbove ((fun x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪u.1, x.1⟫ / K.innerSupportFun x.1) '' univ) :=
    (isCompact_univ.image hcont_f).bddAbove
  refine le_antisymm ?_ ?_
  · let y := Convex.radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin n))) u
    have hy_front : y ∈ frontier (K : Set (EuclideanSpace ℝ (Fin n))) :=
      Convex.range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u
    obtain ⟨v₀, hv₀⟩ := K.exists_isOuterNormal ⟨0, h0⟩ hy_front
    let x₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀.norm_eq_one⟩
    have hv₀_eq : ⟪y, x₀.1⟫ = K.innerSupportFun x₀.1 := by
      refine le_antisymm (K.inner_le_innerSupportFun _ hv₀.mem) ?_
      obtain ⟨z, hz, hz_eq⟩ := K.exists_mem_inner_eq_innerSupportFun x₀.1
      rw [← hz_eq, real_inner_comm]
      nth_rw 2 [real_inner_comm]
      exact hv₀.inner_le hz
    have hinner_eq : Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 *
        ⟪u.1, x₀.1⟫ = K.innerSupportFun x₀.1 := by
      simpa [y, Convex.radialBoundaryMap_def, real_inner_smul_left] using hv₀_eq
    have hle_x₀ : (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ =
        ⟪u.1, x₀.1⟫ / K.innerSupportFun x₀.1 := by
      field_simp [(hsup_pos x₀).ne', hrad_pos.ne']
      linarith
    rw [hle_x₀]
    exact le_csSup hbdd ⟨x₀, mem_univ x₀, rfl⟩
  · have hne_sph : (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)).Nonempty :=
      ⟨u, mem_univ u⟩
    refine csSup_le (hne_sph.image _) ?_
    rintro _ ⟨x, -, rfl⟩
    rw [div_le_iff₀ (hsup_pos x), ← div_eq_inv_mul]
    rw [le_div_iff₀ hrad_pos]
    have hmem := Convex.radialFun_smul_mem K.isCompact (interior_subset h0) (ne_zero_sphere u)
    have hin := K.inner_le_innerSupportFun x.1 hmem
    rw [real_inner_smul_left, mul_comm] at hin
    exact hin

/-- Pointwise polar inequality between radial and support functions: for any `u, x ∈ S^{n-1}`,
`⟪u, x⟫ / h_K(x) ≤ 1 / ρ_K(u)`. -/
theorem inner_div_innerSupportFun_le_inv_radialFun {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n))))
    (u x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ⟪u.1, x.1⟫ / K.innerSupportFun x.1 ≤
      (Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1)⁻¹ := by
  have hK_star : Convex.IsStarBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0
  have hrad_pos : 0 < Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1 :=
    hK_star.radialFun_pos (ne_zero_sphere u)
  obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hsup_pos : 0 < K.innerSupportFun x.1 := by
    have hmem : r • x.1 ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := hrK <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere x, mul_one]
    calc 0 < r := hr
      _ = ⟪r • x.1, x.1⟫ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
            one_pow, mul_one]
      _ ≤ K.innerSupportFun x.1 := K.inner_le_innerSupportFun x.1 hmem
  rw [div_le_iff₀ hsup_pos, ← div_eq_inv_mul, le_div_iff₀ hrad_pos]
  have hmem := Convex.radialFun_smul_mem K.isCompact (interior_subset h0) (ne_zero_sphere u)
  have hin := K.inner_le_innerSupportFun x.1 hmem
  rw [real_inner_smul_left, mul_comm] at hin
  exact hin

/-- For a centered convex body `K`, the minimum of `ρ_K` on `S^{n-1}` equals the minimum of
`h_K` on `S^{n-1}`, and is attained at the same unit direction `ũ`. -/
theorem exists_isMinOn_radialFun_eq_innerSupportFun {n : ℕ} [NeZero n]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ u₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      IsMinOn (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u.1) univ u₀ ∧
      K.innerSupportFun u₀.1 = Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u₀.1 ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u₀.1 ≤
          K.innerSupportFun u.1) := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_star : Convex.IsStarBody (K : Set (EuclideanSpace ℝ (Fin n))) :=
    Convex.isStarBody_of_isCompact_convex K.isCompact K.convex h0
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨u₀, -, hu₀_min⟩ := isCompact_univ.exists_isMinOn ⟨e₀, mem_univ e₀⟩
    hK_star.continuous_radialFun.continuousOn
  set r := Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) u₀.1
  have hr_pos : 0 < r := hK_star.radialFun_pos (ne_zero_sphere u₀)
  have hr_le : ∀ w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r ≤
      Convex.radialFun (K : Set (EuclideanSpace ℝ (Fin n))) w.1 :=
    fun w ↦ hu₀_min (mem_univ w)
  have hball : closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆
      (K : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ interior_subset h0
    · rw [Convex.mem_iff_norm_le_radialFun K.isCompact (K.convex.starConvex (interior_subset h0))
        hx0]
      let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]⟩
      exact (mem_closedBall_zero_iff.mp hx).trans (hr_le w)
  have hle_supp : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r ≤ K.innerSupportFun u.1 := by
    intro u
    have hmem : r • u.1 ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := hball <| by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le,
        norm_eq_of_mem_sphere u, mul_one]
    calc r = ⟪r • u.1, u.1⟫ := by
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
            one_pow, mul_one]
      _ ≤ K.innerSupportFun u.1 := K.inner_le_innerSupportFun u.1 hmem
  have hsupp_eq : K.innerSupportFun u₀.1 = r := by
    refine le_antisymm ?_ (hle_supp u₀)
    let x := Convex.radialBoundaryMap (K : Set (EuclideanSpace ℝ (Fin n))) u₀
    have hx_eq : x = r • u₀.1 := Convex.radialBoundaryMap_def _ _
    have hx_front : x ∈ frontier (K : Set (EuclideanSpace ℝ (Fin n))) :=
      Convex.range_radialBoundaryMap K.isCompact K.convex h0 ▸ mem_range_self u₀
    obtain ⟨v, hv⟩ := K.exists_isOuterNormal ⟨0, h0⟩ hx_front
    have hvu : v = u₀.1 := by
      have hv_norm : ‖v‖ = 1 := hv.norm_eq_one
      have hmem_ball : r • v ∈ (K : Set (EuclideanSpace ℝ (Fin n))) := hball <| by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, hv_norm, mul_one]
      have hle_ball := hv.inner_le hmem_ball
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
        hx_eq, real_inner_smul_right] at hle_ball
      have h1_le : 1 ≤ ⟪v, u₀.1⟫ := by nlinarith
      have hsq : ‖v - u₀.1‖ ^ 2 ≤ 0 := by
        rw [norm_sub_sq_real, hv_norm, norm_eq_of_mem_sphere u₀]
        nlinarith
      have h0_norm : ‖v - u₀.1‖ = 0 := by nlinarith [sq_nonneg ‖v - u₀.1‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0_norm)
    obtain ⟨z, hz, hz_eq⟩ := K.exists_mem_inner_eq_innerSupportFun u₀.1
    rw [← hz_eq, real_inner_comm]
    have hle_x := hv.inner_le hz
    rw [hvu, hx_eq, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u₀, one_pow, mul_one, real_inner_comm] at hle_x
    rw [real_inner_comm]
    exact hle_x
  exact ⟨u₀, hu₀_min, hsupp_eq, hle_supp⟩

/-- For any positive continuous function `g` on `S^{n-1}`, the Alexandrov body `wulffShape g`
is origin-symmetric whenever `g` is even. -/
theorem isOriginSymmetric_wulffShapeBody {n : ℕ}
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hg : ∀ u, 0 < g u) (heven : ∀ u, g (-u) = g u) :
    (Convex.wulffShapeBody g hg).IsOriginSymmetric := by
  rw [ConvexBody.isOriginSymmetric_iff]
  intro x hx u
  have hx' : x ∈ Convex.wulffShape g := hx
  exact isOriginSymmetric_wulffShape heven x hx' u

end DualIdentities

end Papers.arxiv_2404_01962
