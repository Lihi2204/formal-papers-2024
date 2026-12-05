module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.Frank
public import PaperLib.Probability.Copula.Measure
public import Papers.arxiv_2404_17404.CondDepDefs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bivariate Frank Distributions and Conditional Dependence (Proposition 2.2)

This module formalizes bivariate Frank distributions (`IsBivariateFrank`, `frankMeasure`,
Definition 2.2) and Proposition 2.2 (`prop2_2_frank_condTailLim`, `prop2_2_frank_isCondDepWith`)
of Zhaolei Cui and Yuebao Wang (`arXiv:2404.17404`), together with reusable copula quantile
coupling and atomless right-interval differentiation helpers.

## Main declarations

- `copulaCoupling`, `fst_copulaCoupling`, `snd_copulaCoupling`,
  `measureReal_Iic_copulaCoupling`, `ae_Ico_eq_Ioc_of_noAtoms`, `ae_preimage_Ico_eq_Ioc`,
  `condTailLim_of_jointCdf_hasDerivAt`: Sklar quantile coupling and right-interval differentiation.
- `IsBivariateFrank`, `isBivariateFrank_def`, `isBivariateFrank_iff`, `frankMeasure`,
  `frankMeasure_def`, `instIsProbabilityMeasureFrankMeasure`, `fst_frankMeasure`,
  `snd_frankMeasure`, `isBivariateFrank_frankMeasure`: Definition 2.2 and canonical realization.
- `prop2_2_frank_condTailLim`, `prop2_2_frank_isCondDepWith`: repaired Proposition 2.2.

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 389–458 (Definition 2.2
  and Proposition 2.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2404_17404

/-! ### 1. Copula Coupling Helpers and Atomless Right-Interval Differentiation -/

section CopulaAndDifferentiationHelpers

/-- Pushforward of a bivariate copula measure `C.measure` along `(μ.quantile, ν.quantile)`. -/
def copulaCoupling (μ ν : Measure ℝ) (C : Copula) : Measure (ℝ × ℝ) :=
  C.measure.map (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2))

lemma measurable_quantile_pair (μ ν : Measure ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) :=
  (μ.measurable_quantile.comp measurable_fst).prodMk (ν.measurable_quantile.comp measurable_snd)

lemma isProbabilityMeasure_copulaCoupling (μ ν : Measure ℝ) (C : Copula) :
    IsProbabilityMeasure (copulaCoupling μ ν C) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_quantile_pair μ ν).aemeasurable).mpr inferInstance

lemma fst_copulaCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (C : Copula) :
    (copulaCoupling μ ν C).fst = μ := by
  rw [copulaCoupling, Measure.fst, Measure.map_map measurable_fst (measurable_quantile_pair μ ν)]
  change C.measure.map (μ.quantile ∘ Prod.fst) = μ
  rw [← Measure.map_map μ.measurable_quantile measurable_fst, ← Measure.fst, C.fst_measure,
    ProbabilityTheory.unitUniformMeasure_eq_Ioo, Measure.map_quantile_volume_Ioo]

lemma snd_copulaCoupling (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (C : Copula) :
    (copulaCoupling μ ν C).snd = ν := by
  rw [copulaCoupling, Measure.snd, Measure.map_map measurable_snd (measurable_quantile_pair μ ν)]
  change C.measure.map (ν.quantile ∘ Prod.snd) = ν
  rw [← Measure.map_map ν.measurable_quantile measurable_snd, ← Measure.snd, C.snd_measure,
    ProbabilityTheory.unitUniformMeasure_eq_Ioo, Measure.map_quantile_volume_Ioo]

lemma measureReal_Iic_copulaCoupling (μ ν : Measure ℝ) (C : Copula) (x y : ℝ) :
    (copulaCoupling μ ν C).real {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} =
      C ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩
        ⟨cdf ν y, cdf_nonneg ν y, cdf_le_one ν y⟩ := by
  have h1 : ∀ᵐ p ∂C.measure, p.1 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_fst.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ u ∂C.measure.fst, u ∈ Set.Ioo (0 : ℝ) 1
    rw [C.fst_measure]; exact ae_mem_Ioo_unitUniformMeasure
  have h2 : ∀ᵐ p ∂C.measure, p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
    refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Ioo).mp ?_
    change ∀ᵐ v ∂C.measure.snd, v ∈ Set.Ioo (0 : ℝ) 1
    rw [C.snd_measure]; exact ae_mem_Ioo_unitUniformMeasure
  have hae : ((fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) ⁻¹'
      {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} : Set (ℝ × ℝ)) =ᵐ[C.measure]
      (Set.Iic (cdf μ x) ×ˢ Set.Iic (cdf ν y)) :=
    (h1.and h2).mono fun _ ⟨hp1, hp2⟩ ↦
      and_congr (μ.quantile_le_iff hp1.1 hp1.2) (ν.quantile_le_iff hp2.1 hp2.2)
  have hset : {p : ℝ × ℝ | p.1 ≤ x ∧ p.2 ≤ y} = Set.Iic x ×ˢ Set.Iic y := rfl
  rw [copulaCoupling, map_measureReal_apply (measurable_quantile_pair μ ν)
    (hset ▸ measurableSet_Iic.prod measurableSet_Iic),
    measureReal_congr hae, ← ProbabilityTheory.jointCdf_def, C.jointCdf_measure]
  exact C.cdf_of_mem_Icc ⟨cdf_nonneg μ x, cdf_le_one μ x⟩ ⟨cdf_nonneg ν y, cdf_le_one ν y⟩

lemma ae_Ico_eq_Ioc_of_noAtoms {ν : Measure ℝ} [NullSingletonClass ν] (y t : ℝ) :
    (Set.Ico y (y + t) : Set ℝ) =ᵐ[ν] Set.Ioc y (y + t) :=
  MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (t := {y}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦
      le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, h2.le⟩) h1) (measure_singleton y),
    measure_mono_null (t := {y + t}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦
      le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1.le, hlt⟩)) (measure_singleton (y + t))⟩

private lemma ae_preimage_Ico_eq_Ioc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) [NullSingletonClass (P.map Y)] (y t : ℝ) :
    {ω | Y ω ∈ Set.Ico y (y + t)} =ᵐ[P] {ω | Y ω ∈ Set.Ioc y (y + t)} := by
  have hsing : ∀ z : ℝ, P {ω | Y ω = z} = 0 := fun z ↦ by
    change P (Y ⁻¹' {z}) = 0
    rw [← Measure.map_apply hY (measurableSet_singleton z)]
    exact measure_singleton z
  exact MeasureTheory.ae_eq_set.mpr
    ⟨measure_mono_null (t := {ω | Y ω = y}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦
      le_antisymm (not_lt.mp fun hlt ↦ hnot ⟨hlt, h2.le⟩) h1) (hsing y),
    measure_mono_null (t := {ω | Y ω = y + t}) (fun _ ⟨⟨h1, h2⟩, hnot⟩ ↦
      le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1.le, hlt⟩)) (hsing (y + t))⟩

lemma condTailLim_of_jointCdf_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (Φ : ℝ → ℝ → ℝ)
    (hΦ : ∀ x z : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ z} = Φ (cdf (P.map X) x) (cdf (P.map Y) z))
    {x y L : ℝ} (hy : y ∈ ProbabilityTheory.rightPosSupport (P.map Y))
    (hderiv : HasDerivAt (fun v ↦ Φ (cdf (P.map X) x) v) (1 - L) (cdf (P.map Y) y)) :
    HasCondTailLim P X Y x y ∧ condTailLim P X Y x y = L := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hG_cont : Continuous (cdf (P.map Y)) := Measure.continuous_cdf_of_noAtoms (P.map Y)
  have hden_eq : ∀ t > 0, P.real {ω | Y ω ∈ Set.Ico y (y + t)} =
      cdf (P.map Y) (y + t) - cdf (P.map Y) y := fun t ht ↦ by
    rw [measureReal_congr (ae_preimage_Ico_eq_Ioc (P := P) hY y t)]
    change P.real (Y ⁻¹' Set.Ioc y (y + t)) = _
    rw [← map_measureReal_apply hY measurableSet_Ioc,
      Measure.measureReal_Ioc_eq_cdf_sub (P.map Y) (by linarith)]
  have hG_pos : ∀ t > 0, 0 < cdf (P.map Y) (y + t) - cdf (P.map Y) y := fun t ht ↦ by
    rw [← hden_eq t ht]
    change 0 < P.real (Y ⁻¹' Set.Ico y (y + t))
    rw [← map_measureReal_apply hY measurableSet_Ico]
    exact ProbabilityTheory.measureReal_Ico_pos_of_mem_rightPosSupport (P.map Y) hy ht
  have hratio_eq : ∀ t > 0, condTailRatio P X Y x y t =
      1 - (Φ (cdf (P.map X) x) (cdf (P.map Y) (y + t)) -
        Φ (cdf (P.map X) x) (cdf (P.map Y) y)) / (cdf (P.map Y) (y + t) - cdf (P.map Y) y) := by
    intro t ht
    have hIco_ae := ae_preimage_Ico_eq_Ioc (P := P) hY y t
    have hnum_ae : {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} =ᵐ[P]
        {ω | x < X ω ∧ Y ω ∈ Set.Ioc y (y + t)} :=
      hIco_ae.mono fun _ hω ↦ and_congr_right fun _ ↦ hω
    have hsplit_Y : P.real {ω | Y ω ∈ Set.Ioc y (y + t)} =
        P.real {ω | X ω ≤ x ∧ Y ω ∈ Set.Ioc y (y + t)} +
          P.real {ω | x < X ω ∧ Y ω ∈ Set.Ioc y (y + t)} := by
      have hu := @measureReal_union _ _ P
        {ω | X ω ≤ x ∧ Y ω ∈ Set.Ioc y (y + t)}
        {ω | x < X ω ∧ Y ω ∈ Set.Ioc y (y + t)}
        (disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1.1)
        ((measurableSet_lt measurable_const hX).inter (hY measurableSet_Ioc))
        (measure_ne_top P _) (measure_ne_top P _)
      refine Eq.trans ?_ hu
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.right And.right⟩
      rcases le_or_gt (X ω) x with hx | hx
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    have hsplit_XY : P.real {ω | X ω ≤ x ∧ Y ω ≤ y + t} =
        P.real {ω | X ω ≤ x ∧ Y ω ≤ y} + P.real {ω | X ω ≤ x ∧ Y ω ∈ Set.Ioc y (y + t)} := by
      have hu := @measureReal_union _ _ P
        {ω | X ω ≤ x ∧ Y ω ≤ y}
        {ω | X ω ≤ x ∧ Y ω ∈ Set.Ioc y (y + t)}
        (disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2.1 h1.2)
        ((measurableSet_le hX measurable_const).inter (hY measurableSet_Ioc))
        (measure_ne_top P _) (measure_ne_top P _)
      refine Eq.trans ?_ hu
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc]
      refine ⟨fun ⟨hx, hy_le⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨hx, hy'⟩ ↦
        ⟨hx, hy'.trans (by linarith)⟩) fun ⟨hx, _, hy_le⟩ ↦ ⟨hx, hy_le⟩⟩
      rcases le_or_gt (Y ω) y with hy' | hy'
      · exact Or.inl ⟨hx, hy'⟩
      · exact Or.inr ⟨hx, hy', hy_le⟩
    have hIoc_Y : P.real {ω | Y ω ∈ Set.Ioc y (y + t)} =
        cdf (P.map Y) (y + t) - cdf (P.map Y) y := by rw [← measureReal_congr hIco_ae, hden_eq t ht]
    have hdiff : P.real {ω | x < X ω ∧ Y ω ∈ Set.Ico y (y + t)} =
        (cdf (P.map Y) (y + t) - cdf (P.map Y) y) -
          (Φ (cdf (P.map X) x) (cdf (P.map Y) (y + t)) -
            Φ (cdf (P.map X) x) (cdf (P.map Y) y)) := by
      rw [measureReal_congr hnum_ae]; linarith [hΦ x (y + t), hΦ x y]
    rw [condTailRatio_def, hdiff, hden_eq t ht, sub_div, div_self (hG_pos t ht).ne']
  have hG_tend : Tendsto (fun t : ℝ ↦ cdf (P.map Y) (y + t)) (𝓝[>] (0 : ℝ))
      (𝓝[≠] cdf (P.map Y) y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc : ContinuousAt (fun t : ℝ ↦ cdf (P.map Y) (y + t)) 0 :=
            hG_cont.continuousAt.comp (continuous_const.add continuous_id).continuousAt
          simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto)
      (eventually_nhdsWithin_of_forall fun t ht ↦ ne_of_gt (sub_pos.mp (hG_pos t ht)))
  have hslope : Tendsto (fun v ↦ (Φ (cdf (P.map X) x) v - Φ (cdf (P.map X) x) (cdf (P.map Y) y)) /
      (v - cdf (P.map Y) y)) (𝓝[≠] cdf (P.map Y) y) (𝓝 (1 - L)) :=
    hderiv.tendsto_slope.congr fun v ↦ by simp [slope_def_field]
  have hlim : Tendsto (condTailRatio P X Y x y) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hslope.comp hG_tend)
    rw [show (1 : ℝ) - (1 - L) = L by ring] at h1
    exact h1.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ (hratio_eq t ht).symm)
  exact hasCondTailLim_and_eq_of_tendsto hlim

end CopulaAndDifferentiationHelpers

/-! ### 2. Definition 2.2 and Repaired Proposition 2.2 (Bivariate Frank) -/

section BivariateFrank

/-- **Bivariate Frank distribution** with parameter `θ > 0`: the joint CDF at `(x, y)` equals the
Frank copula applied to `(cdf (P.map X) x, cdf (P.map Y) y)`. -/
def IsBivariateFrank {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (θ : ℝ) : Prop :=
  0 < θ ∧ ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
    -(1 / θ) * Real.log (1 + (Real.exp (-θ * cdf (P.map X) x) - 1) *
      (Real.exp (-θ * cdf (P.map Y) y) - 1) / (Real.exp (-θ) - 1))

/-- Definitional unfolding of `IsBivariateFrank`. -/
theorem isBivariateFrank_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (θ : ℝ) :
    IsBivariateFrank P X Y θ ↔
      0 < θ ∧ ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
        -(1 / θ) * Real.log (1 + (Real.exp (-θ * cdf (P.map X) x) - 1) *
          (Real.exp (-θ * cdf (P.map Y) y) - 1) / (Real.exp (-θ) - 1)) := Iff.rfl

/-- Characterization of `IsBivariateFrank`. -/
@[simp, grind =]
theorem isBivariateFrank_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Y : Ω → ℝ)
    (θ : ℝ) :
    IsBivariateFrank P X Y θ ↔
      0 < θ ∧ ∀ x y : ℝ, P.real {ω | X ω ≤ x ∧ Y ω ≤ y} =
        -(1 / θ) * Real.log (1 + (Real.exp (-θ * cdf (P.map X) x) - 1) *
          (Real.exp (-θ * cdf (P.map Y) y) - 1) / (Real.exp (-θ) - 1)) := Iff.rfl

/-- Canonical bivariate Frank probability measure on `ℝ × ℝ` with prescribed marginals `μ, ν` and
dependence parameter `θ > 0`. -/
def frankMeasure (μ ν : Measure ℝ) (θ : ℝ) (hθ : 0 < θ) : Measure (ℝ × ℝ) :=
  copulaCoupling μ ν (Copula.frank θ hθ)

/-- Definitional unfolding of `frankMeasure`. -/
theorem frankMeasure_def (μ ν : Measure ℝ) (θ : ℝ) (hθ : 0 < θ) :
    frankMeasure μ ν θ hθ =
      (Copula.frank θ hθ).measure.map (fun p : ℝ × ℝ ↦ (μ.quantile p.1, ν.quantile p.2)) :=
  (rfl)

/-- Every `frankMeasure μ ν θ hθ` is a probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureFrankMeasure (μ ν : Measure ℝ) (θ : ℝ) (hθ : 0 < θ) :
    IsProbabilityMeasure (frankMeasure μ ν θ hθ) :=
  isProbabilityMeasure_copulaCoupling μ ν (Copula.frank θ hθ)

/-- The first marginal of `frankMeasure μ ν θ hθ` is `μ`. -/
@[simp]
theorem fst_frankMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure μ] (θ : ℝ) (hθ : 0 < θ) :
    (frankMeasure μ ν θ hθ).fst = μ :=
  fst_copulaCoupling μ ν (Copula.frank θ hθ)

/-- The second marginal of `frankMeasure μ ν θ hθ` is `ν`. -/
@[simp]
theorem snd_frankMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure ν] (θ : ℝ) (hθ : 0 < θ) :
    (frankMeasure μ ν θ hθ).snd = ν :=
  snd_copulaCoupling μ ν (Copula.frank θ hθ)

/-- The canonical `frankMeasure μ ν θ hθ` satisfies `IsBivariateFrank` with marginals `μ` and
`ν`. -/
theorem isBivariateFrank_frankMeasure (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (θ : ℝ) (hθ : 0 < θ) :
    IsBivariateFrank (frankMeasure μ ν θ hθ) Prod.fst Prod.snd θ := by
  refine ⟨hθ, fun x y ↦ ?_⟩
  have h1 : (frankMeasure μ ν θ hθ).map Prod.fst = μ := fst_frankMeasure μ ν θ hθ
  have h2 : (frankMeasure μ ν θ hθ).map Prod.snd = ν := snd_frankMeasure μ ν θ hθ
  rw [h1, h2]
  exact (measureReal_Iic_copulaCoupling μ ν (Copula.frank θ hθ) x y).trans
    (Copula.frank_apply hθ _ _)

private lemma frank_denom_neg {θ u v : ℝ} (hθ : 0 < θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (Real.exp (-θ) - 1) + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) < 0 := by
  have he_lt1 : Real.exp (-θ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ)
  have hu_le : 1 - Real.exp (-θ * u) ≤ 1 - Real.exp (-θ) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  have hu_nn : 0 ≤ 1 - Real.exp (-θ * u) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hv_le : 1 - Real.exp (-θ * v) ≤ 1 - Real.exp (-θ) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) 1
  have hv_nn : 0 ≤ 1 - Real.exp (-θ * v) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  have hprod : (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) ≤ (Real.exp (-θ) - 1) ^ 2 := by
    nlinarith [mul_le_mul hu_le hv_le hv_nn (by linarith)]
  have hfac : (Real.exp (-θ) - 1) + (Real.exp (-θ) - 1) ^ 2 =
      (Real.exp (-θ) - 1) * Real.exp (-θ) := by ring
  have hbound : (Real.exp (-θ) - 1) + (Real.exp (-θ) - 1) ^ 2 < 0 :=
    hfac ▸ mul_neg_of_neg_of_pos (sub_neg.mpr he_lt1) (Real.exp_pos (-θ))
  linarith

private lemma frank_arg_pos {θ u v : ℝ} (hθ : 0 < θ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 < 1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) / (Real.exp (-θ) - 1) := by
  have hne : Real.exp (-θ) - 1 < 0 := sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))
  rw [show 1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) / (Real.exp (-θ) - 1) =
    ((Real.exp (-θ) - 1) + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1)) /
      (Real.exp (-θ) - 1) by field_simp [hne.ne]]
  exact div_pos_of_neg_of_neg (frank_denom_neg hθ hu0 hu1 hv0 hv1) hne

/-- Exact right-interval conditional tail limit for a bivariate Frank random vector `(X, Y)` with
atomless second marginal `Y`. -/
theorem prop2_2_frank_condTailLim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hF : IsBivariateFrank P X Y θ) (x : ℝ) {y : ℝ}
    (hy : y ∈ ProbabilityTheory.rightPosSupport (P.map Y)) :
    HasCondTailLim P X Y x y ∧
      condTailLim P X Y x y =
        (Real.exp (-θ) - Real.exp (-θ * cdf (P.map X) x)) /
          ((Real.exp (-θ) - 1) + (Real.exp (-θ * cdf (P.map X) x) - 1) *
            (Real.exp (-θ * cdf (P.map Y) y) - 1)) := by
  obtain ⟨hθ, hcdf⟩ := hF
  let u := cdf (P.map X) x
  let v := cdf (P.map Y) y
  let Φ : ℝ → ℝ → ℝ := fun a b ↦
    -(1 / θ) * Real.log (1 + (Real.exp (-θ * a) - 1) * (Real.exp (-θ * b) - 1) /
      (Real.exp (-θ) - 1))
  let D : ℝ := (Real.exp (-θ) - 1) + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1)
  let L : ℝ := (Real.exp (-θ) - Real.exp (-θ * u)) / D
  have hD_neg : D < 0 :=
    frank_denom_neg hθ (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _)
  have harg_pos : 0 < 1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) /
      (Real.exp (-θ) - 1) :=
    frank_arg_pos hθ (cdf_nonneg _ _) (cdf_le_one _ _) (cdf_nonneg _ _) (cdf_le_one _ _)
  have he_ne : Real.exp (-θ) - 1 ≠ 0 :=
    (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))).ne
  have hexp_deriv : HasDerivAt (fun b : ℝ ↦ Real.exp (-θ * b) - 1) (-θ * Real.exp (-θ * v)) v := by
    have h0 : HasDerivAt (fun b : ℝ ↦ -θ * b) (-θ) v := by
      simpa using (hasDerivAt_id v).const_mul (-θ)
    simpa [mul_comm] using h0.exp.sub_const 1
  have hinner_deriv : HasDerivAt
      (fun b : ℝ ↦ 1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * b) - 1) / (Real.exp (-θ) - 1))
      ((Real.exp (-θ * u) - 1) * (-θ * Real.exp (-θ * v)) / (Real.exp (-θ) - 1)) v := by
    simpa using
      ((hexp_deriv.const_mul (Real.exp (-θ * u) - 1)).div_const (Real.exp (-θ) - 1)).const_add 1
  have hlog_deriv : HasDerivAt (fun b : ℝ ↦ Φ u b) (1 - L) v := by
    have hlog := (hinner_deriv.log harg_pos.ne').const_mul (-(1 / θ))
    have harg_eq : 1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) / (Real.exp (-θ) - 1) =
        D / (Real.exp (-θ) - 1) := by dsimp only [D]; field_simp [he_ne]
    have hslope_eq : -(1 / θ) *
        ((Real.exp (-θ * u) - 1) * (-θ * Real.exp (-θ * v)) / (Real.exp (-θ) - 1) /
          (1 + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1) / (Real.exp (-θ) - 1))) =
        1 - L := by
      rw [harg_eq, div_div_div_cancel_right₀ he_ne]
      dsimp only [L]
      calc -(1 / θ) * ((Real.exp (-θ * u) - 1) * (-θ * Real.exp (-θ * v)) / D)
          = ((Real.exp (-θ * u) - 1) * Real.exp (-θ * v)) / D := by
              field_simp [hθ.ne', hD_neg.ne]
        _ = (D - (Real.exp (-θ) - Real.exp (-θ * u))) / D := by
              congr 1; dsimp only [D]; ring
        _ = 1 - (Real.exp (-θ) - Real.exp (-θ * u)) / D := by
              rw [sub_div, div_self hD_neg.ne]
    simpa only [Φ, hslope_eq] using hlog
  exact condTailLim_of_jointCdf_hasDerivAt hX hY Φ hcdf hy hlog_deriv

/-- **Repaired Proposition 2.2 (Frank distribution)**: a bivariate Frank random vector `(X, Y)`
with parameter `θ > 0`, `HasInfiniteRightEndpoint (cdf (P.map X))`, and atomless second marginal
(`NullSingletonClass (P.map Y)`) satisfies `IsCondDepWith` with
`s y = θ * exp (-θ * (1 - cdf (P.map Y) y)) / (1 - exp (-θ))`. -/
theorem prop2_2_frank_isCondDepWith {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} (hX : Measurable X) (hY : Measurable Y)
    [NullSingletonClass (P.map Y)] (hinf : HasInfiniteRightEndpoint (cdf (P.map X)))
    (hF : IsBivariateFrank P X Y θ) :
    IsCondDepWith P X Y
      (fun y ↦ θ * Real.exp (-θ * (1 - cdf (P.map Y) y)) / (1 - Real.exp (-θ))) := by
  have hθ : 0 < θ := hF.1
  have h1e_pos : 0 < 1 - Real.exp (-θ) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))
  rw [isCondDepWith_iff]
  refine ⟨(measurable_const.mul ((measurable_const.mul
    (measurable_const.sub (monotone_cdf _).measurable)).exp)).div_const _,
    fun y _ ↦ div_pos (mul_pos hθ (Real.exp_pos _)) h1e_pos, hinf,
    fun x y hy ↦ (prop2_2_frank_condTailLim hX hY hF x hy).1, fun ε hε ↦ ?_⟩
  have ha_tend : Tendsto (fun u : ℝ ↦ (Real.exp (θ * (1 - u)) - 1) / (θ * (1 - u)))
      (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have h0 : HasDerivAt (fun t : ℝ ↦ θ * t) θ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul θ
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.exp (θ * t)) θ 0 := by simpa using h0.exp
    have hslope1 : Tendsto (fun t : ℝ ↦ (Real.exp (θ * t) - 1) / t) (𝓝[≠] (0 : ℝ)) (𝓝 θ) :=
      hderiv.tendsto_slope_zero.congr fun t ↦ by
        rw [zero_add, mul_zero, Real.exp_zero, smul_eq_mul, inv_mul_eq_div]
    have hslope2 : Tendsto (fun t : ℝ ↦ (Real.exp (θ * t) - 1) / (θ * t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hdiv := (hslope1.mono_left (nhdsGT_le_nhdsNE 0)).div_const θ
      rw [div_self hθ.ne'] at hdiv
      exact hdiv.congr fun t ↦ by rw [div_div, mul_comm t θ]
    have h1u : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using
          (show ContinuousAt (fun u : ℝ ↦ 1 - u) 1 by fun_prop).continuousWithinAt.tendsto)
        (eventually_nhdsWithin_of_forall fun u hu ↦ sub_pos.mpr hu)
    exact hslope2.comp h1u
  have hFx_tend : Tendsto (cdf (P.map X)) atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_cdf_atTop (P.map X))
      (Eventually.of_forall fun x ↦ (hasInfiniteRightEndpoint_iff.mp hinf) x)
  have hB_tend : Tendsto (fun x ↦ Real.exp (θ * (1 - cdf (P.map X) x)) - 1) atTop (𝓝 0) := by
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (θ * (1 - u)) - 1) := by fun_prop
    have hlim1 : (fun u : ℝ ↦ Real.exp (θ * (1 - u)) - 1) 1 = 0 := by simp
    exact hlim1 ▸ (hcont.tendsto 1).comp (tendsto_cdf_atTop (P.map X))
  filter_upwards [(ha_tend.comp hFx_tend).eventually (Metric.closedBall_mem_nhds 1 (half_pos hε)),
    hB_tend.eventually (Metric.closedBall_mem_nhds 0 (half_pos hε))] with x hxA hxB y hy
  rw [(prop2_2_frank_condTailLim hX hY hF x hy).2]
  let u := cdf (P.map X) x; let v := cdf (P.map Y) y
  have hu0 : 0 ≤ u := cdf_nonneg _ _; have hu1 : u < 1 := (hasInfiniteRightEndpoint_iff.mp hinf) x
  have hv0 : 0 ≤ v := cdf_nonneg _ _; have hv1 : v ≤ 1 := cdf_le_one _ _
  let D : ℝ := (Real.exp (-θ) - 1) + (Real.exp (-θ * u) - 1) * (Real.exp (-θ * v) - 1)
  let a : ℝ := (Real.exp (θ * (1 - u)) - 1) / (θ * (1 - u))
  let b : ℝ := (Real.exp (-θ) - 1) * Real.exp (-θ * v) / D
  have hD_neg : D < 0 := frank_denom_neg hθ hu0 hu1.le hv0 hv1
  have hmul : Real.exp (-θ) * Real.exp (θ * (1 - u)) = Real.exp (-θ * u) := by
    rw [← Real.exp_add]; congr 1; ring
  have ha_eq : (Real.exp (-θ) - Real.exp (-θ * u)) / (-θ * Real.exp (-θ) * (1 - u)) = a := by
    rw [← hmul]; dsimp only [a]
    field_simp [hθ.ne', (sub_pos.mpr hu1).ne', (Real.exp_pos (-θ)).ne']; ring
  have hratio_eq :
      ((Real.exp (-θ) - Real.exp (-θ * u)) / D) /
        ((1 - u) * (θ * Real.exp (-θ * (1 - v)) / (1 - Real.exp (-θ)))) = a * b := by
    have hexp_v : Real.exp (-θ * (1 - v)) = Real.exp (-θ) * (Real.exp (-θ * v))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hexp_v, ← ha_eq]; dsimp only [b]
    field_simp [hθ.ne', h1e_pos.ne', hD_neg.ne, (sub_pos.mpr hu1).ne', (Real.exp_pos (-θ)).ne',
      (Real.exp_pos (-θ * v)).ne']; ring
  rw [hratio_eq]
  have hb_nonneg : 0 ≤ b :=
    div_nonneg_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le) hD_neg.le
  have hD_le : D ≤ (Real.exp (-θ) - 1) * Real.exp (-θ * v) := by
    have hexp_u : Real.exp (-θ) ≤ Real.exp (-θ * u) := Real.exp_le_exp.mpr (by nlinarith)
    have hexp_v1 : Real.exp (-θ * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [show D = (Real.exp (-θ) - 1) * Real.exp (-θ * v) +
      (Real.exp (-θ * u) - Real.exp (-θ)) * (Real.exp (-θ * v) - 1) from by dsimp only [D]; ring,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp_u) (sub_nonpos.mpr hexp_v1)]
  have hb_le_one : b ≤ 1 := by
    dsimp only [b]; rw [← neg_div_neg_eq, div_le_one (neg_pos.mpr hD_neg)]; linarith
  have hb_err : |b - 1| ≤ Real.exp (θ * (1 - u)) - 1 := by
    have hb_sub : -(b - 1) =
        -((Real.exp (-θ * u) - Real.exp (-θ)) * (Real.exp (-θ * v) - 1)) / (-D) := by
      dsimp only [b]
      calc -((Real.exp (-θ) - 1) * Real.exp (-θ * v) / D - 1)
          = (D - (Real.exp (-θ) - 1) * Real.exp (-θ * v)) / D := by
              rw [neg_sub, sub_div, div_self hD_neg.ne]
        _ = -((Real.exp (-θ * u) - Real.exp (-θ)) * (Real.exp (-θ * v) - 1)) / (-D) := by
              rw [neg_div_neg_eq]; congr 1; dsimp only [D]; ring
    rw [abs_of_nonpos (sub_nonpos.mpr hb_le_one), hb_sub]
    have hv_ge : Real.exp (-θ) ≤ Real.exp (-θ * v) := Real.exp_le_exp.mpr (by nlinarith)
    have hu_ge : 0 ≤ Real.exp (-θ * u) - Real.exp (-θ) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
    have hD_upper : (1 - Real.exp (-θ)) * Real.exp (-θ) ≤ -D := by
      nlinarith [sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hθ))]
    calc -((Real.exp (-θ * u) - Real.exp (-θ)) * (Real.exp (-θ * v) - 1)) / (-D)
        ≤ ((1 - Real.exp (-θ)) * (Real.exp (-θ * u) - Real.exp (-θ))) / (-D) :=
          div_le_div_of_nonneg_right (by nlinarith) (neg_pos.mpr hD_neg).le
      _ ≤ ((1 - Real.exp (-θ)) * (Real.exp (-θ * u) - Real.exp (-θ))) /
            ((1 - Real.exp (-θ)) * Real.exp (-θ)) :=
          div_le_div_of_nonneg_left (mul_nonneg h1e_pos.le hu_ge)
            (mul_pos h1e_pos (Real.exp_pos _)) hD_upper
      _ = Real.exp (θ * (1 - u)) - 1 := by
          rw [← hmul]; field_simp [h1e_pos.ne', (Real.exp_pos (-θ)).ne']
  have ha_bd : |a - 1| ≤ ε / 2 := by simpa [Real.dist_eq, a] using hxA
  have hb_bd : Real.exp (θ * (1 - u)) - 1 ≤ ε / 2 :=
    (le_abs_self _).trans (by simpa [Real.dist_eq] using hxB)
  calc |a * b - 1| = |(a - 1) * b + (b - 1)| := by ring_nf
    _ ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
    _ = |a - 1| * |b| + |b - 1| := by rw [abs_mul]
    _ ≤ |a - 1| * 1 + |b - 1| := by gcongr; rwa [abs_of_nonneg hb_nonneg]
    _ ≤ ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

end BivariateFrank

end Papers.arxiv_2404_17404

end

end
