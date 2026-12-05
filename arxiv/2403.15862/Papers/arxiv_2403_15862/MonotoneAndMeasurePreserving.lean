module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Fabio Baione,
   "Non-monotone dependence modeling with copulas: an application to the volume-return
   relationship", arXiv:2403.15862 (v1), https://arxiv.org/abs/2403.15862. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Copulas and Uniform Measure-Preserving Transformations

This module formalizes Section 2 of Marchione and Baione (`arXiv:2403.15862v1`), connecting
monotone dependence with the Fréchet–Hoeffding bounds and non-monotone dependence with functions
preserving the standard uniform distribution on `[0, 1]`.

## Main declarations

- `Papers.arxiv_2403_15862.jointCdf_comp_strictMono` and `jointCdf_comp_strictAnti`:
  Theorem 1, showing that `X₂ = φ(X₁)` yields the Fréchet–Hoeffding upper
  bound `min(F₁(x₁), F₂(x₂))` when `φ` is strictly increasing and the lower bound
  `max(F₁(x₁) + F₂(x₂) - 1, 0)` when `φ` is strictly decreasing.
- `Papers.arxiv_2403_15862.eq_id_of_strictMonoOn_measurePreserving` and
  `eq_one_sub_of_strictAntiOn_measurePreserving`: a strictly monotone function on `[0, 1]` that
  preserves `unitUniformMeasure` must be `u ↦ u` or `u ↦ 1 - u`.
- `Papers.arxiv_2403_15862.IsUniformMeasurePreserving` and `transformSecondCopula`:
  transforming the second coordinate of a copula by a uniform measure-preserving map yields a
  new copula, concentrating on the graph of `g` when applied to `Copula.frechetUpper`.
- `Papers.arxiv_2403_15862.scarsiniPiecewiseLinear` and `doublingMap`:
  the Scarsini–Venetoulias six-piece linear transformation (Equation (1)) and
  the doubling transformation (Equation (2)), with proofs that both preserve
  `unitUniformMeasure`.

## Source correspondence

- `MarchioneBaione_-_Arxiv.tex`, Section 2 (lines 99–163),
  Theorem 1, Equation (1), and Equation (2).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_15862

open MeasureTheory ProbabilityTheory Set

private lemma measureReal_map_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    (μ.map f).real s = μ.real (f ⁻¹' s) := by
  rw [measureReal_def, Measure.map_apply hf hs, ← measureReal_def]

/-! ### 1. Monotone Transformations and Fréchet–Hoeffding Bounds (Theorem 1) -/

/-- Joint cumulative distribution function of a pair `(X₁, φ ∘ X₁)` where `φ` is strictly
increasing (`\label{montrans}`, increasing case): `F(x₁, x₂) = min(F_{X₁}(x₁), F_{X₂}(x₂))`. -/
theorem jointCdf_comp_strictMono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁) {φ : ℝ → ℝ}
    (hφ : StrictMono φ) (x₁ x₂ : ℝ) :
    P.real {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} =
      min (cdf (P.map X₁) x₁) (cdf (P.map (φ ∘ X₁)) x₂) := by
  have hφ_meas : Measurable φ := hφ.monotone.measurable
  rw [cdf_eq_real, cdf_eq_real, measureReal_map_apply P hX₁ measurableSet_Iic,
    measureReal_map_apply P (hφ_meas.comp hX₁) measurableSet_Iic]
  rcases le_or_gt (φ x₁) x₂ with hle | hgt
  · have hsub : {ω | X₁ ω ≤ x₁} ⊆ {ω | (φ ∘ X₁) ω ≤ x₂} := fun _ hω ↦
      (hφ.monotone hω).trans hle
    have hinter : {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} = {ω | X₁ ω ≤ x₁} := by
      ext ω; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsub h⟩⟩
    rw [hinter]
    exact (min_eq_left (measureReal_mono hsub (measure_ne_top P _))).symm
  · have hsub : {ω | (φ ∘ X₁) ω ≤ x₂} ⊆ {ω | X₁ ω ≤ x₁} := by
      intro ω hω
      by_contra hnot
      exact not_le_of_gt (hgt.trans (hφ (not_le.mp hnot))) hω
    have hinter : {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} = {ω | (φ ∘ X₁) ω ≤ x₂} := by
      ext ω; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    rw [hinter]
    exact (min_eq_right (measureReal_mono hsub (measure_ne_top P _))).symm

/-- Joint cumulative distribution function of a pair `(X₁, φ ∘ X₁)` where `φ` is strictly
decreasing (`\label{montrans}`, decreasing case):
`F(x₁, x₂) = max(F_{X₁}(x₁) + F_{X₂}(x₂) - 1, 0)`. -/
theorem jointCdf_comp_strictAnti {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁) {φ : ℝ → ℝ}
    (hφ : StrictAnti φ) (x₁ x₂ : ℝ) :
    P.real {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} =
      max (cdf (P.map X₁) x₁ + cdf (P.map (φ ∘ X₁)) x₂ - 1) 0 := by
  have hφ_meas : Measurable φ := hφ.antitone.measurable
  rw [cdf_eq_real, cdf_eq_real, measureReal_map_apply P hX₁ measurableSet_Iic,
    measureReal_map_apply P (hφ_meas.comp hX₁) measurableSet_Iic]
  set A : Set Ω := {ω | X₁ ω ≤ x₁}
  set B : Set Ω := {ω | φ (X₁ ω) ≤ x₂}
  have hA : MeasurableSet A := hX₁ measurableSet_Iic
  have hB : MeasurableSet B := (hφ_meas.comp hX₁) measurableSet_Iic
  rcases le_or_gt (φ x₁) x₂ with hle | hgt
  · have hunion : A ∪ B = univ := by
      ext ω
      simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]
      rcases le_or_gt (X₁ ω) x₁ with hω | hω
      · exact Or.inl hω
      · exact Or.inr ((hφ hω).le.trans hle)
    have hadd := measureReal_union_add_inter (μ := P) (s := A) hB
    rw [hunion] at hadd
    have huniv : P.real univ = 1 := by simp [measureReal_def]
    have hinter : P.real (A ∩ B) = P.real A + P.real B - 1 := by linarith
    have hnonneg : 0 ≤ P.real A + P.real B - 1 := by
      rw [← hinter]; exact measureReal_nonneg
    rw [show {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} = A ∩ B from rfl, hinter]
    exact (max_eq_left hnonneg).symm
  · have hdisj : Disjoint A B := by
      rw [disjoint_left]
      intro ω hωA hωB
      exact not_le_of_gt (hgt.trans_le (hφ.antitone hωA)) hωB
    have hinter : {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h; exact disjoint_left.mp hdisj h.1 h.2
    have huniv : P.real univ = 1 := by simp [measureReal_def]
    have hunion_le : P.real A + P.real B ≤ 1 := by
      rw [← measureReal_union hdisj hB]
      exact (measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq huniv
    have hle' : P.real (X₁ ⁻¹' Iic x₁) + P.real (φ ∘ X₁ ⁻¹' Iic x₂) ≤ 1 := hunion_le
    rw [hinter, measureReal_empty, max_eq_right (by linarith)]

/-- For continuous marginals, the Sklar copula of `(X₁, φ ∘ X₁)` with `φ` strictly increasing
is the Fréchet–Hoeffding upper bound `Copula.frechetUpper`. -/
theorem sklarCopula_comp_strictMono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    {φ : ℝ → ℝ} (hφ : StrictMono φ)
    [NullSingletonClass ((P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).fst)]
    [NullSingletonClass ((P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).snd)] :
    sklarCopula (P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))) = Copula.frechetUpper := by
  have hpair_meas : Measurable (fun ω ↦ (X₁ ω, φ (X₁ ω))) :=
    hX₁.prodMk (hφ.monotone.measurable.comp hX₁)
  apply Eq.symm
  apply eq_sklarCopula_of_jointCdf_eq
  intro x₁ x₂
  rw [jointCdf_def,
    measureReal_map_apply P hpair_meas (measurableSet_Iic.prod measurableSet_Iic)]
  have hset : (fun ω ↦ (X₁ ω, φ (X₁ ω))) ⁻¹' (Set.Iic x₁ ×ˢ Set.Iic x₂) =
      {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} := by
    ext ω; simp
  rw [hset, jointCdf_comp_strictMono P hX₁ hφ x₁ x₂]
  have hfst : (P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).fst = P.map X₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst hpair_meas]; rfl
  have hsnd : (P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).snd = P.map (φ ∘ X₁) := by
    rw [Measure.snd, Measure.map_map measurable_snd hpair_meas]; rfl
  rw [hfst, hsnd, Copula.frechetUpper_apply, coe_cdfUnit, coe_cdfUnit]

/-- For continuous marginals, the Sklar copula of `(X₁, φ ∘ X₁)` with `φ` strictly decreasing
is the Fréchet–Hoeffding lower bound `Copula.frechetLower`. -/
theorem sklarCopula_comp_strictAnti {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X₁ : Ω → ℝ} (hX₁ : Measurable X₁)
    {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    [NullSingletonClass ((P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).fst)]
    [NullSingletonClass ((P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).snd)] :
    sklarCopula (P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))) = Copula.frechetLower := by
  have hpair_meas : Measurable (fun ω ↦ (X₁ ω, φ (X₁ ω))) :=
    hX₁.prodMk (hφ.antitone.measurable.comp hX₁)
  apply Eq.symm
  apply eq_sklarCopula_of_jointCdf_eq
  intro x₁ x₂
  rw [jointCdf_def,
    measureReal_map_apply P hpair_meas (measurableSet_Iic.prod measurableSet_Iic)]
  have hset : (fun ω ↦ (X₁ ω, φ (X₁ ω))) ⁻¹' (Set.Iic x₁ ×ˢ Set.Iic x₂) =
      {ω | X₁ ω ≤ x₁ ∧ φ (X₁ ω) ≤ x₂} := by
    ext ω; simp
  rw [hset, jointCdf_comp_strictAnti P hX₁ hφ x₁ x₂]
  have hfst : (P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).fst = P.map X₁ := by
    rw [Measure.fst, Measure.map_map measurable_fst hpair_meas]; rfl
  have hsnd : (P.map (fun ω ↦ (X₁ ω, φ (X₁ ω)))).snd = P.map (φ ∘ X₁) := by
    rw [Measure.snd, Measure.map_map measurable_snd hpair_meas]; rfl
  rw [hfst, hsnd, Copula.frechetLower_apply, coe_cdfUnit, coe_cdfUnit]

/-! ### 2. Monotone Uniform Measure-Preserving Functions -/

/-- A function `g : ℝ → ℝ` preserves the standard uniform distribution on `[0, 1]`. -/
def IsUniformMeasurePreserving (g : ℝ → ℝ) : Prop :=
  MeasurePreserving g unitUniformMeasure unitUniformMeasure

/-- Characterization of `IsUniformMeasurePreserving`. -/
@[simp]
theorem isUniformMeasurePreserving_iff {g : ℝ → ℝ} :
    IsUniformMeasurePreserving g ↔ MeasurePreserving g unitUniformMeasure unitUniformMeasure :=
  Iff.rfl

/-- Any strictly increasing function on `(0, 1)` that preserves `unitUniformMeasure` must equal
the identity on `(0, 1)`. -/
theorem eq_id_of_strictMonoOn_measurePreserving_Ioo {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Ioo (0 : ℝ) 1))
    (hg_mp : IsUniformMeasurePreserving g) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    g u = u := by
  have hpre : Ioo (0 : ℝ) 1 ∩ g ⁻¹' Iic (g u) = Ioc (0 : ℝ) u := by
    ext v
    simp only [mem_inter_iff, mem_Ioo, mem_preimage, mem_Iic, mem_Ioc]
    refine ⟨fun ⟨hv, hgv⟩ ↦ ⟨hv.1, ?_⟩, fun ⟨hv0, hvu⟩ ↦ ⟨⟨hv0, hvu.trans_lt hu.2⟩, ?_⟩⟩
    · by_contra hgt
      push Not at hgt
      exact not_le_of_gt (hg_mono hu ⟨hv.1, hv.2⟩ hgt) hgv
    · exact hg_mono.monotoneOn ⟨hv0, hvu.trans_lt hu.2⟩ hu hvu
  have hmeas_eq : unitUniformMeasure.real (g ⁻¹' Iic (g u)) = unitUniformMeasure.real (Iic u) := by
    rw [measureReal_def, measureReal_def, unitUniformMeasure_eq_Ioo,
      Measure.restrict_apply (hg_mp.measurable measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic, inter_comm _ (Ioo 0 1), hpre]
    have hIic : Iic u ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) u := by
      ext v; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨hvu, hv0, _⟩ ↦ ⟨hv0, hvu⟩, fun ⟨hv0, hvu⟩ ↦ ⟨hvu, hv0, hvu.trans_lt hu.2⟩⟩
    rw [hIic]
  have hmp_real : unitUniformMeasure.real (g ⁻¹' Iic (g u)) =
      unitUniformMeasure.real (Iic (g u)) := by
    rw [measureReal_def, measureReal_def,
      hg_mp.measure_preimage measurableSet_Iic.nullMeasurableSet]
  rw [hmp_real, measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hu.1.le, hu.2.le⟩,
    measureReal_Iic_unitUniformMeasure] at hmeas_eq
  have hgu_pos : 0 < g u := by
    by_contra hle
    push Not at hle
    have h0 : max 0 (min (g u) 1) = 0 := max_eq_left ((min_le_left _ _).trans hle)
    rw [h0] at hmeas_eq
    linarith [hu.1]
  have hgu_lt_one : g u < 1 := by
    by_contra hge
    push Not at hge
    have h1 : max 0 (min (g u) 1) = 1 := by
      rw [min_eq_right hge]; norm_num
    rw [h1] at hmeas_eq
    linarith [hu.2]
  rw [min_eq_left hgu_lt_one.le, max_eq_right hgu_pos.le] at hmeas_eq
  exact hmeas_eq

/-- Any strictly increasing self-map of `[0, 1]` that preserves `unitUniformMeasure` must equal
the identity on `[0, 1]`. -/
theorem eq_id_of_strictMonoOn_measurePreserving {g : ℝ → ℝ}
    (hg_maps : MapsTo g (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hg_mono : StrictMonoOn g (Icc (0 : ℝ) 1))
    (hg_mp : IsUniformMeasurePreserving g) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    g u = u := by
  have hpre : Icc (0 : ℝ) 1 ∩ g ⁻¹' Iic (g u) = Icc (0 : ℝ) u := by
    ext v
    simp only [mem_inter_iff, mem_Icc, mem_preimage, mem_Iic]
    refine ⟨fun ⟨hv, hgv⟩ ↦ ⟨hv.1, ?_⟩, fun ⟨hv0, hvu⟩ ↦ ⟨⟨hv0, hvu.trans hu.2⟩, ?_⟩⟩
    · by_contra hgt
      push Not at hgt
      exact not_le_of_gt (hg_mono hu ⟨hv.1, hv.2⟩ hgt) hgv
    · exact hg_mono.monotoneOn ⟨hv0, hvu.trans hu.2⟩ hu hvu
  have hmeas_eq : unitUniformMeasure.real (g ⁻¹' Iic (g u)) = unitUniformMeasure.real (Iic u) := by
    rw [measureReal_def, measureReal_def, unitUniformMeasure_def,
      Measure.restrict_apply (hg_mp.measurable measurableSet_Iic),
      Measure.restrict_apply measurableSet_Iic, inter_comm _ (Icc 0 1), hpre]
    have hIic : Iic u ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) u := by
      ext v; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨hvu, hv0, _⟩ ↦ ⟨hv0, hvu⟩, fun ⟨hv0, hvu⟩ ↦ ⟨hvu, hv0, hvu.trans hu.2⟩⟩
    rw [hIic]
  have hmp_real : unitUniformMeasure.real (g ⁻¹' Iic (g u)) =
      unitUniformMeasure.real (Iic (g u)) := by
    rw [measureReal_def, measureReal_def,
      hg_mp.measure_preimage measurableSet_Iic.nullMeasurableSet]
  rw [hmp_real, measureReal_Iic_unitUniformMeasure_of_mem_Icc hu,
    measureReal_Iic_unitUniformMeasure_of_mem_Icc (hg_maps hu)] at hmeas_eq
  exact hmeas_eq

/-- Any strictly decreasing self-map of `[0, 1]` that preserves `unitUniformMeasure` must equal
`u ↦ 1 - u` on `[0, 1]`. -/
theorem eq_one_sub_of_strictAntiOn_measurePreserving {g : ℝ → ℝ}
    (hg_maps : MapsTo g (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hg_anti : StrictAntiOn g (Icc (0 : ℝ) 1))
    (hg_mp : IsUniformMeasurePreserving g) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    g u = 1 - u := by
  have hrev : IsUniformMeasurePreserving (fun x ↦ 1 - x) := by
    have hmeas_sub : Measurable (fun x : ℝ ↦ 1 - x) := measurable_const.sub measurable_id
    refine ⟨hmeas_sub, ?_⟩
    apply Measure.eq_of_cdf
    ext x
    rw [cdf_eq_real,
      measureReal_map_apply unitUniformMeasure hmeas_sub measurableSet_Iic,
      cdf_unitUniformMeasure]
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Iic x = Ici (1 - x) := by
      ext t; simp only [mem_preimage, mem_Iic, mem_Ici]; constructor <;> intro h <;> linarith
    rw [hpre, measureReal_def, unitUniformMeasure_def, Measure.restrict_apply measurableSet_Ici]
    have hinter : Ici (1 - x) ∩ Icc (0 : ℝ) 1 = Icc (max 0 (1 - x)) 1 := by
      ext t; simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]; tauto
    rw [hinter, Real.volume_Icc]
    by_cases hx0 : x ≤ 0
    · have hle0 : 1 - max 0 (1 - x) ≤ 0 := by linarith [le_max_right (0 : ℝ) (1 - x)]
      rw [ENNReal.ofReal_eq_zero.mpr hle0, ENNReal.toReal_zero,
        min_eq_left (hx0.trans zero_le_one), max_eq_left hx0]
    · push Not at hx0
      have hle1 : max 0 (1 - x) ≤ 1 := max_le zero_le_one (by linarith)
      rw [ENNReal.toReal_ofReal (by linarith)]
      by_cases hx1 : x ≤ 1
      · rw [max_eq_right (by linarith), min_eq_left hx1, max_eq_right hx0.le]; ring
      · push Not at hx1
        rw [max_eq_left (by linarith), sub_zero, min_eq_right hx1.le, max_eq_right zero_le_one]
  have hcomp_mp : IsUniformMeasurePreserving (fun x ↦ 1 - g x) := hrev.comp hg_mp
  have hcomp_maps : MapsTo (fun x ↦ 1 - g x) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    intro x hx
    exact ⟨by linarith [(hg_maps hx).2], by linarith [(hg_maps hx).1]⟩
  have hcomp_mono : StrictMonoOn (fun x ↦ 1 - g x) (Icc (0 : ℝ) 1) := by
    intro a ha b hb hab
    linarith [hg_anti ha hb hab]
  have hid := eq_id_of_strictMonoOn_measurePreserving hcomp_maps hcomp_mono hcomp_mp hu
  linarith

/-! ### 3. Transforming a Copula via a Measure-Preserving Function -/

/-- Given a bivariate copula `C` and a uniform measure-preserving function `g : ℝ → ℝ`,
`transformSecondCopula C hg` is the copula of `(U, g(V))` when `(U, V) ~ C.measure`. -/
def transformSecondCopula (C : Copula) {g : ℝ → ℝ} (hg : IsUniformMeasurePreserving g) :
    Copula :=
  have hmap_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1, g p.2)) :=
    measurable_fst.prodMk (hg.measurable.comp measurable_snd)
  have hprob : IsProbabilityMeasure (C.measure.map (fun p : ℝ × ℝ ↦ (p.1, g p.2))) :=
    ⟨by rw [Measure.map_apply hmap_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hfst : (C.measure.map (fun p : ℝ × ℝ ↦ (p.1, g p.2))).fst = unitUniformMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst hmap_meas]
    exact C.fst_measure
  have hsnd : (C.measure.map (fun p : ℝ × ℝ ↦ (p.1, g p.2))).snd = unitUniformMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd hmap_meas]
    have hcomp : Prod.snd ∘ (fun p : ℝ × ℝ ↦ (p.1, g p.2)) = g ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hg.measurable measurable_snd]
    change (C.measure.snd).map g = unitUniformMeasure
    rw [C.snd_measure, hg.map_eq]
  @sklarCopula (C.measure.map (fun p : ℝ × ℝ ↦ (p.1, g p.2))) hprob
    (hfst ▸ inferInstance) (hsnd ▸ inferInstance)

/-- Evaluation formula for `transformSecondCopula C hg` on `[0, 1]²`:
`Q(u, v) = P_{(U, V) ~ C}(U ≤ u, g(V) ≤ v)`. -/
theorem transformSecondCopula_apply (C : Copula) {g : ℝ → ℝ}
    (hg : IsUniformMeasurePreserving g) (u v : unitInterval) :
    transformSecondCopula C hg u v =
      C.measure.real {p : ℝ × ℝ | p.1 ≤ u ∧ g p.2 ≤ v} := by
  have hmap_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1, g p.2)) :=
    measurable_fst.prodMk (hg.measurable.comp measurable_snd)
  have hfst : (C.measure.map (fun p : ℝ × ℝ ↦ (p.1, g p.2))).fst = unitUniformMeasure := by
    rw [Measure.fst, Measure.map_map measurable_fst hmap_meas]; exact C.fst_measure
  have hsnd : (C.measure.map (fun p : ℝ × ℝ ↦ (p.1, g p.2))).snd = unitUniformMeasure := by
    rw [Measure.snd, Measure.map_map measurable_snd hmap_meas]
    have hcomp : Prod.snd ∘ (fun p : ℝ × ℝ ↦ (p.1, g p.2)) = g ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map hg.measurable measurable_snd]
    change (C.measure.snd).map g = unitUniformMeasure
    rw [C.snd_measure, hg.map_eq]
  rw [transformSecondCopula, sklarCopula_apply, hfst, hsnd]
  have hae_g : ∀ᵐ p ∂C.measure, g p.2 ∈ Icc (0 : ℝ) 1 := by
    have hsnd_ae : ∀ᵐ y ∂(C.measure.snd.map g), y ∈ Icc (0 : ℝ) 1 := by
      rw [C.snd_measure, hg.map_eq]; exact ae_mem_Icc_unitUniformMeasure
    have hsnd_ae' : ∀ᵐ x ∂C.measure.snd, g x ∈ Icc (0 : ℝ) 1 :=
      (ae_map_iff hg.measurable.aemeasurable measurableSet_Icc).mp hsnd_ae
    exact (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_Icc.preimage hg.measurable)).mp hsnd_ae'
  have hae_eq : ({p : ℝ × ℝ | cdf unitUniformMeasure p.1 ≤ u ∧
      cdf unitUniformMeasure (g p.2) ≤ v} : Set (ℝ × ℝ)) =ᵐ[C.measure]
        {p : ℝ × ℝ | p.1 ≤ u ∧ g p.2 ≤ v} := by
    filter_upwards [C.ae_mem_Icc_measure, hae_g] with p hp hgp
    simp only [cdf_unitUniformMeasure, min_eq_left hp.1.2, max_eq_right hp.1.1,
      min_eq_left hgp.2, max_eq_right hgp.1]
  have hmeas_set : MeasurableSet
      {z : ℝ × ℝ | cdf unitUniformMeasure z.1 ≤ u ∧ cdf unitUniformMeasure z.2 ≤ v} :=
    ((cdf unitUniformMeasure).mono.measurable.comp measurable_fst measurableSet_Iic).inter
      ((cdf unitUniformMeasure).mono.measurable.comp measurable_snd measurableSet_Iic)
  rw [measureReal_map_apply C.measure hmap_meas hmeas_set]
  exact measureReal_congr hae_eq

/-- When `U ~ unitUniformMeasure` and `g : ℝ → ℝ` is measurable, the pushforward law of
`(U, g(U))` concentrates on the graph `{(u, g(u)) | u ∈ [0, 1]}`. -/
theorem ae_mem_graph_map_unitUniform {g : ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ p ∂(unitUniformMeasure.map (fun u : ℝ ↦ (u, g u))),
      p ∈ {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 = g q.1} := by
  refine (ae_map_iff (measurable_id.prodMk hg).aemeasurable
    ((measurableSet_Icc.preimage measurable_fst).inter
      (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)))).mpr ?_
  filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
  exact ⟨hu, rfl⟩

/-! ### 4. Classical Piecewise-Linear Uniform Measure-Preserving Examples -/

/-- The Scarsini–Venetoulias six-piece linear transformation (`\ref{scarsinipiecewiselinear}`)
parameterized by `0 ≤ β ≤ γ ≤ δ ≤ ε ≤ ζ ≤ 1`. -/
def scarsiniPiecewiseLinear (β γ δ ε ζ v : ℝ) : ℝ :=
  if v ≤ β then
    ((1 - ζ + β) / β) * v
  else if v ≤ γ then
    (1 - ζ + β) + ((ζ - β) / (γ - β)) * (v - β)
  else if v ≤ δ then
    (1 - ζ + β) + ((ζ - β) / (δ - γ)) * (δ - v)
  else if v ≤ ε then
    (1 - ζ + β) + ((ζ - β) / (ε - δ)) * (v - δ)
  else if v ≤ ζ then
    (1 - ζ + β) + ((ζ - β) / (ζ - ε)) * (ζ - v)
  else
    ((1 - ζ + β) / (1 - ζ)) * (1 - v)

/-- Definitional unfolding of `scarsiniPiecewiseLinear`. -/
theorem scarsiniPiecewiseLinear_def (β γ δ ε ζ v : ℝ) :
    scarsiniPiecewiseLinear β γ δ ε ζ v =
      if v ≤ β then
        ((1 - ζ + β) / β) * v
      else if v ≤ γ then
        (1 - ζ + β) + ((ζ - β) / (γ - β)) * (v - β)
      else if v ≤ δ then
        (1 - ζ + β) + ((ζ - β) / (δ - γ)) * (δ - v)
      else if v ≤ ε then
        (1 - ζ + β) + ((ζ - β) / (ε - δ)) * (v - δ)
      else if v ≤ ζ then
        (1 - ζ + β) + ((ζ - β) / (ζ - ε)) * (ζ - v)
      else
        ((1 - ζ + β) / (1 - ζ)) * (1 - v) := (rfl)

/-- The doubling transformation `g(v) = 2v` for `v ≤ 1/2` and `2v - 1` for `v > 1/2`
(`\ref{gausstypefn}`). -/
def doublingMap (v : ℝ) : ℝ :=
  if v ≤ 1 / 2 then 2 * v else 2 * v - 1

/-- Definitional unfolding of `doublingMap`. -/
theorem doublingMap_def (v : ℝ) :
    doublingMap v = if v ≤ 1 / 2 then 2 * v else 2 * v - 1 := (rfl)

/-- Measurability of `doublingMap`. -/
theorem measurable_doublingMap : Measurable doublingMap :=
  Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
    ((measurable_const.mul measurable_id).sub measurable_const)

/-- The doubling map `doublingMap` preserves `unitUniformMeasure` (`\ref{gausstypefn}`). -/
theorem isUniformMeasurePreserving_doublingMap :
    IsUniformMeasurePreserving doublingMap := by
  refine ⟨measurable_doublingMap, ?_⟩
  apply Measure.eq_of_cdf
  ext y
  rw [cdf_eq_real,
    measureReal_map_apply unitUniformMeasure measurable_doublingMap measurableSet_Iic,
    cdf_unitUniformMeasure, measureReal_def, unitUniformMeasure_def,
    Measure.restrict_apply (measurable_doublingMap measurableSet_Iic)]
  by_cases hy0 : y < 0
  · have hinter : doublingMap ⁻¹' Iic y ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext v
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false,
        not_and, doublingMap]
      intro hgv hv0 hv1
      by_cases hv : v ≤ 1 / 2
      · rw [ite_eq_left hv] at hgv; linarith
      · rw [ite_eq_right hv] at hgv; push Not at hv; linarith
    rw [hinter, measure_empty, ENNReal.toReal_zero, min_eq_left (hy0.le.trans zero_le_one),
      max_eq_left hy0.le]
  · push Not at hy0
    by_cases hy1 : y ≤ 1
    · have hinter : doublingMap ⁻¹' Iic y ∩ Icc (0 : ℝ) 1 =
          Icc (0 : ℝ) (y / 2) ∪ Ioc (1 / 2 : ℝ) ((y + 1) / 2) := by
        ext v
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_union, mem_Ioc, doublingMap]
        constructor
        · rintro ⟨hgv, hv0, hv1⟩
          by_cases hv : v ≤ 1 / 2
          · rw [ite_eq_left hv] at hgv; exact Or.inl ⟨hv0, by linarith⟩
          · rw [ite_eq_right hv] at hgv; push Not at hv; exact Or.inr ⟨hv, by linarith⟩
        · rintro (⟨hv0, hvy⟩ | ⟨hv, hvy⟩)
          · have hvle : v ≤ 1 / 2 := by linarith
            rw [ite_eq_left hvle]
            exact ⟨by linarith, hv0, hvle.trans (by norm_num)⟩
          · have hvgt : ¬ v ≤ 1 / 2 := not_le_of_gt hv
            rw [ite_eq_right hvgt]
            exact ⟨by linarith, by linarith, by linarith⟩
      have hdisj : Disjoint (Icc (0 : ℝ) (y / 2)) (Ioc (1 / 2 : ℝ) ((y + 1) / 2)) := by
        rw [disjoint_left]
        intro v hv1 hv2
        linarith [hv1.2, hv2.1]
      rw [hinter, measure_union hdisj measurableSet_Ioc, Real.volume_Icc, Real.volume_Ioc,
        ENNReal.toReal_add (by simp) (by simp),
        ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith),
        min_eq_left hy1, max_eq_right hy0]
      ring
    · push Not at hy1
      have hinter : doublingMap ⁻¹' Iic y ∩ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
        ext v
        simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, doublingMap]
        exact ⟨fun h ↦ h.2, fun hv ↦ ⟨by split_ifs <;> linarith [hv.1, hv.2], hv⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one,
        min_eq_right hy1.le, max_eq_right zero_le_one]

/-- Measurability of `scarsiniPiecewiseLinear`. -/
theorem measurable_scarsiniPiecewiseLinear (β γ δ ε ζ : ℝ) :
    Measurable (scarsiniPiecewiseLinear β γ δ ε ζ) := by
  unfold scarsiniPiecewiseLinear
  repeat' apply Measurable.ite measurableSet_Iic
  all_goals fun_prop

private lemma volume_real_Ioc_inter_linear_mono {a b c d y : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ∀ v ∈ Ioc a b, g v = c + ((d - c) / (b - a)) * (v - a)) :
    (volume (Ioc a b ∩ g ⁻¹' Iic y)).toReal =
      if y < c then 0 else if d ≤ y then b - a else (b - a) * ((y - c) / (d - c)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    split_ifs with hyc hyd
    · have hemp : Ioc a b ∩ g ⁻¹' Iic y = ∅ := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, mem_empty_iff_false,
          iff_false, not_and]
        intro hv hgv
        rw [hg v hv] at hgv
        have : 0 ≤ ((d - c) / (b - a)) * (v - a) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hcd) hba.le) (sub_nonneg.mpr hv.1.le)
        linarith
      rw [hemp, measure_empty, ENNReal.toReal_zero]
    · have hsub : Ioc a b ∩ g ⁻¹' Iic y = Ioc a b := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, and_iff_left_iff_imp]
        intro hv
        rw [hg v hv]
        have h1 : ((d - c) / (b - a)) * (v - a) ≤ ((d - c) / (b - a)) * (b - a) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 a)
            (div_nonneg (sub_nonneg.mpr hcd) hba.le)
        rw [div_mul_cancel₀ _ hba.ne'] at h1
        linarith
      rw [hsub, Real.volume_Ioc, ENNReal.toReal_ofReal hba.le]
    · push Not at hyc hyd
      have hdc : 0 < d - c := sub_pos.mpr (hyc.trans_lt hyd)
      have hset : Ioc a b ∩ g ⁻¹' Iic y = Ioc a (a + (b - a) * ((y - c) / (d - c))) := by
        ext v
        simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic]
        constructor
        · rintro ⟨hv, hgv⟩
          rw [hg v hv] at hgv
          refine ⟨hv.1, ?_⟩
          have h1 : ((d - c) / (b - a)) * (v - a) ≤ y - c := by linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hba] at h1
          have h2 : v - a ≤ (b - a) * ((y - c) / (d - c)) := by
            rw [← mul_div_assoc, le_div_iff₀ hdc]; linarith
          linarith
        · rintro ⟨hva, hvb⟩
          have hvle : v ≤ b := by
            have : (y - c) / (d - c) ≤ 1 := (div_le_one hdc).mpr (by linarith)
            nlinarith
          have hv : v ∈ Ioc a b := ⟨hva, hvle⟩
          refine ⟨hv, ?_⟩
          rw [hg v hv]
          have h2 : v - a ≤ (b - a) * ((y - c) / (d - c)) := by linarith
          rw [← mul_div_assoc, le_div_iff₀ hdc] at h2
          have h1 : ((d - c) / (b - a)) * (v - a) ≤ y - c := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
          linarith
      rw [hset, Real.volume_Ioc, add_sub_cancel_left,
        ENNReal.toReal_ofReal (mul_nonneg hba.le (div_nonneg (sub_nonneg.mpr hyc) hdc.le))]

private lemma volume_real_Ioc_inter_linear_anti {a b c d y : ℝ} {g : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hg : ∀ v ∈ Ioc a b, g v = c + ((d - c) / (b - a)) * (b - v)) :
    (volume (Ioc a b ∩ g ⁻¹' Iic y)).toReal =
      if y < c then 0 else if d ≤ y then b - a else (b - a) * ((y - c) / (d - c)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hba : 0 < b - a := sub_pos.mpr hlt
    split_ifs with hyc hyd
    · have hemp : Ioc a b ∩ g ⁻¹' Iic y = ∅ := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, mem_empty_iff_false,
          iff_false, not_and]
        intro hv hgv
        rw [hg v hv] at hgv
        have : 0 ≤ ((d - c) / (b - a)) * (b - v) :=
          mul_nonneg (div_nonneg (sub_nonneg.mpr hcd) hba.le) (sub_nonneg.mpr hv.2)
        linarith
      rw [hemp, measure_empty, ENNReal.toReal_zero]
    · have hsub : Ioc a b ∩ g ⁻¹' Iic y = Ioc a b := by
        ext v; simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, and_iff_left_iff_imp]
        intro hv
        rw [hg v hv]
        have h1 : ((d - c) / (b - a)) * (b - v) ≤ ((d - c) / (b - a)) * (b - a) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left hv.1.le b)
            (div_nonneg (sub_nonneg.mpr hcd) hba.le)
        rw [div_mul_cancel₀ _ hba.ne'] at h1
        linarith
      rw [hsub, Real.volume_Ioc, ENNReal.toReal_ofReal hba.le]
    · push Not at hyc hyd
      have hdc : 0 < d - c := sub_pos.mpr (hyc.trans_lt hyd)
      have hset : Ioc a b ∩ g ⁻¹' Iic y = Icc (b - (b - a) * ((y - c) / (d - c))) b := by
        ext v
        simp only [mem_inter_iff, mem_Ioc, mem_preimage, mem_Iic, mem_Icc]
        constructor
        · rintro ⟨hv, hgv⟩
          rw [hg v hv] at hgv
          refine ⟨?_, hv.2⟩
          have h1 : ((d - c) / (b - a)) * (b - v) ≤ y - c := by linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hba] at h1
          have h2 : b - v ≤ (b - a) * ((y - c) / (d - c)) := by
            rw [← mul_div_assoc, le_div_iff₀ hdc]; linarith
          linarith
        · rintro ⟨hva, hvb⟩
          have hvgt : a < v := by
            have : (y - c) / (d - c) < 1 := (div_lt_one hdc).mpr (by linarith)
            nlinarith
          have hv : v ∈ Ioc a b := ⟨hvgt, hvb⟩
          refine ⟨hv, ?_⟩
          rw [hg v hv]
          have h2 : b - v ≤ (b - a) * ((y - c) / (d - c)) := by linarith
          rw [← mul_div_assoc, le_div_iff₀ hdc] at h2
          have h1 : ((d - c) / (b - a)) * (b - v) ≤ y - c := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hba]; linarith
          linarith
      rw [hset, Real.volume_Icc, sub_sub_cancel,
        ENNReal.toReal_ofReal (mul_nonneg hba.le (div_nonneg (sub_nonneg.mpr hyc) hdc.le))]

/-- The Scarsini–Venetoulias transformation (`\ref{scarsinipiecewiselinear}`) preserves
`unitUniformMeasure` for every parameter tuple `0 ≤ β ≤ γ ≤ δ ≤ ε ≤ ζ ≤ 1`. -/
theorem isUniformMeasurePreserving_scarsiniPiecewiseLinear {β γ δ ε ζ : ℝ}
    (h0β : 0 ≤ β) (hβγ : β ≤ γ) (hγδ : γ ≤ δ) (hδε : δ ≤ ε) (hεζ : ε ≤ ζ) (hζ1 : ζ ≤ 1) :
    IsUniformMeasurePreserving (scarsiniPiecewiseLinear β γ δ ε ζ) := by
  refine ⟨measurable_scarsiniPiecewiseLinear β γ δ ε ζ, ?_⟩
  apply Measure.eq_of_cdf
  ext y
  rw [cdf_eq_real,
    measureReal_map_apply unitUniformMeasure (measurable_scarsiniPiecewiseLinear β γ δ ε ζ)
      measurableSet_Iic,
    cdf_unitUniformMeasure, measureReal_def, unitUniformMeasure_eq_Ioo,
    Measure.restrict_apply ((measurable_scarsiniPiecewiseLinear β γ δ ε ζ) measurableSet_Iic)]
  set g := scarsiniPiecewiseLinear β γ δ ε ζ
  set m := 1 - ζ + β
  have hm0 : 0 ≤ m := by dsimp [m]; linarith
  have hm1 : m ≤ 1 := by dsimp [m]; linarith
  have h1 : volume (g ⁻¹' Iic y ∩ Ioo 0 1) = volume (Ioc 0 1 ∩ g ⁻¹' Iic y) := by
    rw [inter_comm]
    refine le_antisymm (measure_mono (inter_subset_inter_left _ Ioo_subset_Ioc_self)) ?_
    have hsub : Ioc (0 : ℝ) 1 ∩ g ⁻¹' Iic y ⊆ (Ioo 0 1 ∩ g ⁻¹' Iic y) ∪ {1} := by
      rintro x ⟨⟨_, hx1⟩, hxg⟩
      rcases eq_or_lt_of_le hx1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨⟨‹_›, hlt⟩, hxg⟩
    calc volume (Ioc (0 : ℝ) 1 ∩ g ⁻¹' Iic y)
        ≤ volume ((Ioo 0 1 ∩ g ⁻¹' Iic y) ∪ {1}) := measure_mono hsub
      _ ≤ volume (Ioo 0 1 ∩ g ⁻¹' Iic y) + volume ({1} : Set ℝ) := measure_union_le _ _
      _ = volume (Ioo 0 1 ∩ g ⁻¹' Iic y) := by simp
  rw [h1]
  have hmeas_pre : MeasurableSet (g ⁻¹' Iic y) :=
    (measurable_scarsiniPiecewiseLinear β γ δ ε ζ) measurableSet_Iic
  have hstep : ∀ {a b c : ℝ}, a ≤ b → b ≤ c →
      (volume (Ioc a c ∩ g ⁻¹' Iic y)).toReal =
        (volume (Ioc a b ∩ g ⁻¹' Iic y)).toReal + (volume (Ioc b c ∩ g ⁻¹' Iic y)).toReal := by
    intro a b c hab hbc
    rw [← Ioc_union_Ioc_eq_Ioc hab hbc, union_inter_distrib_right,
      measure_union ((Ioc_disjoint_Ioc_of_le (le_refl b)).mono inf_le_left inf_le_left)
        (measurableSet_Ioc.inter hmeas_pre),
      ENNReal.toReal_add
        (ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_left))
        (ne_top_of_le_ne_top (by simp) (measure_mono inter_subset_left))]
  have hsum : (volume (Ioc 0 1 ∩ g ⁻¹' Iic y)).toReal =
      (volume (Ioc 0 β ∩ g ⁻¹' Iic y)).toReal + (volume (Ioc β γ ∩ g ⁻¹' Iic y)).toReal +
      (volume (Ioc γ δ ∩ g ⁻¹' Iic y)).toReal + (volume (Ioc δ ε ∩ g ⁻¹' Iic y)).toReal +
      (volume (Ioc ε ζ ∩ g ⁻¹' Iic y)).toReal + (volume (Ioc ζ 1 ∩ g ⁻¹' Iic y)).toReal := by
    rw [hstep h0β (hβγ.trans (hγδ.trans (hδε.trans (hεζ.trans hζ1)))),
      hstep hβγ (hγδ.trans (hδε.trans (hεζ.trans hζ1))),
      hstep hγδ (hδε.trans (hεζ.trans hζ1)),
      hstep hδε (hεζ.trans hζ1),
      hstep hεζ hζ1]
    ring
  have hv0 : (volume (Ioc 0 β ∩ g ⁻¹' Iic y)).toReal =
      if y < 0 then 0 else if m ≤ y then β else β * (y / m) := by
    have hlin := volume_real_Ioc_inter_linear_mono (g := g) (y := y) h0β hm0 fun v hv ↦ ?_
    · simpa only [sub_zero] using hlin
    · simp only [g, scarsiniPiecewiseLinear, ite_eq_left hv.2, m]; ring
  have hv1 : (volume (Ioc β γ ∩ g ⁻¹' Iic y)).toReal =
      if y < m then 0 else if 1 ≤ y then γ - β else (γ - β) * ((y - m) / (1 - m)) := by
    refine volume_real_Ioc_inter_linear_mono hβγ hm1 fun v hv ↦ ?_
    simp only [g, scarsiniPiecewiseLinear, ite_eq_right (not_le_of_gt hv.1),
      ite_eq_left hv.2, m]; ring
  have hv2 : (volume (Ioc γ δ ∩ g ⁻¹' Iic y)).toReal =
      if y < m then 0 else if 1 ≤ y then δ - γ else (δ - γ) * ((y - m) / (1 - m)) := by
    refine volume_real_Ioc_inter_linear_anti hγδ hm1 fun v hv ↦ ?_
    have hnot1 : ¬ v ≤ β := not_le_of_gt (hβγ.trans_lt hv.1)
    simp only [g, scarsiniPiecewiseLinear, ite_eq_right hnot1,
      ite_eq_right (not_le_of_gt hv.1), ite_eq_left hv.2, m]; ring
  have hv3 : (volume (Ioc δ ε ∩ g ⁻¹' Iic y)).toReal =
      if y < m then 0 else if 1 ≤ y then ε - δ else (ε - δ) * ((y - m) / (1 - m)) := by
    refine volume_real_Ioc_inter_linear_mono hδε hm1 fun v hv ↦ ?_
    have hnot1 : ¬ v ≤ β := not_le_of_gt ((hβγ.trans hγδ).trans_lt hv.1)
    have hnot2 : ¬ v ≤ γ := not_le_of_gt (hγδ.trans_lt hv.1)
    simp only [g, scarsiniPiecewiseLinear, ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_right (not_le_of_gt hv.1), ite_eq_left hv.2, m]; ring
  have hv4 : (volume (Ioc ε ζ ∩ g ⁻¹' Iic y)).toReal =
      if y < m then 0 else if 1 ≤ y then ζ - ε else (ζ - ε) * ((y - m) / (1 - m)) := by
    refine volume_real_Ioc_inter_linear_anti hεζ hm1 fun v hv ↦ ?_
    have hnot1 : ¬ v ≤ β := not_le_of_gt ((hβγ.trans (hγδ.trans hδε)).trans_lt hv.1)
    have hnot2 : ¬ v ≤ γ := not_le_of_gt ((hγδ.trans hδε).trans_lt hv.1)
    have hnot3 : ¬ v ≤ δ := not_le_of_gt (hδε.trans_lt hv.1)
    simp only [g, scarsiniPiecewiseLinear, ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_right hnot3, ite_eq_right (not_le_of_gt hv.1),
      ite_eq_left hv.2, m]; ring
  have hv5 : (volume (Ioc ζ 1 ∩ g ⁻¹' Iic y)).toReal =
      if y < 0 then 0 else if m ≤ y then 1 - ζ else (1 - ζ) * (y / m) := by
    have hlin := volume_real_Ioc_inter_linear_anti (g := g) (y := y) hζ1 hm0 fun v hv ↦ ?_
    · simpa only [sub_zero] using hlin
    · have hnot1 : ¬ v ≤ β := not_le_of_gt ((hβγ.trans (hγδ.trans (hδε.trans hεζ))).trans_lt hv.1)
      have hnot2 : ¬ v ≤ γ := not_le_of_gt ((hγδ.trans (hδε.trans hεζ)).trans_lt hv.1)
      have hnot3 : ¬ v ≤ δ := not_le_of_gt ((hδε.trans hεζ).trans_lt hv.1)
      have hnot4 : ¬ v ≤ ε := not_le_of_gt (hεζ.trans_lt hv.1)
      simp only [g, scarsiniPiecewiseLinear, ite_eq_right hnot1, ite_eq_right hnot2,
        ite_eq_right hnot3, ite_eq_right hnot4, ite_eq_right (not_le_of_gt hv.1), m]; ring
  rw [hsum, hv0, hv1, hv2, hv3, hv4, hv5]
  by_cases hy0 : y < 0
  · simp only [hy0, show y < m by linarith, ↓reduceIte, add_zero,
      min_eq_left (hy0.le.trans zero_le_one), max_eq_left hy0.le]
  · push Not at hy0
    by_cases hym : y < m
    · have hmpos : 0 < m := hy0.trans_lt hym
      simp only [not_lt_of_ge hy0, ↓reduceIte, not_le_of_gt hym, hym]
      rw [min_eq_left (hym.le.trans hm1), max_eq_right hy0]
      have : β * (y / m) + (1 - ζ) * (y / m) = y := by
        have hβζ : β + (1 - ζ) = m := by dsimp [m]; ring
        calc β * (y / m) + (1 - ζ) * (y / m) = (β + (1 - ζ)) * (y / m) := by ring
          _ = m * (y / m) := by rw [hβζ]
          _ = y := mul_div_cancel₀ y hmpos.ne'
      linarith
    · push Not at hym
      by_cases hy1 : y < 1
      · have h1m : 0 < 1 - m := sub_pos.mpr (hym.trans_lt hy1)
        simp only [not_lt_of_ge hy0, ↓reduceIte, hym, not_lt_of_ge hym, not_le_of_gt hy1]
        rw [min_eq_left hy1.le, max_eq_right hy0]
        have : (γ - β) * ((y - m) / (1 - m)) + (δ - γ) * ((y - m) / (1 - m)) +
            (ε - δ) * ((y - m) / (1 - m)) + (ζ - ε) * ((y - m) / (1 - m)) = y - m := by
          have h1 : (γ - β) + (δ - γ) + (ε - δ) + (ζ - ε) = ζ - β := by ring
          have h2 : ζ - β = 1 - m := by dsimp [m]; ring
          calc (γ - β) * ((y - m) / (1 - m)) + (δ - γ) * ((y - m) / (1 - m)) +
                (ε - δ) * ((y - m) / (1 - m)) + (ζ - ε) * ((y - m) / (1 - m))
              = ((γ - β) + (δ - γ) + (ε - δ) + (ζ - ε)) * ((y - m) / (1 - m)) := by ring
            _ = (1 - m) * ((y - m) / (1 - m)) := by rw [h1, h2]
            _ = y - m := mul_div_cancel₀ (y - m) h1m.ne'
        linarith
      · push Not at hy1
        simp only [not_lt_of_ge hy0, ↓reduceIte, hym, not_lt_of_ge hym, hy1]
        rw [min_eq_right hy1, max_eq_right zero_le_one]
        ring

/-- When `0 < β < γ < δ < ε < ζ < 1`, the six-piece Scarsini–Venetoulias transformation is
continuous on `ℝ` (Section 2, line 131). -/
theorem continuous_scarsiniPiecewiseLinear {β γ δ ε ζ : ℝ}
    (h0β : 0 < β) (hβγ : β < γ) (hγδ : γ < δ) (hδε : δ < ε) (hεζ : ε < ζ) (hζ1 : ζ < 1) :
    Continuous (scarsiniPiecewiseLinear β γ δ ε ζ) := by
  unfold scarsiniPiecewiseLinear
  refine Continuous.if_le (by fun_prop)
    (Continuous.if_le (by fun_prop)
      (Continuous.if_le (by fun_prop)
        (Continuous.if_le (by fun_prop)
          (Continuous.if_le (by fun_prop) (by fun_prop)
            continuous_id continuous_const fun v hv ↦ ?_)
          continuous_id continuous_const fun v hv ↦ ?_)
        continuous_id continuous_const fun v hv ↦ ?_)
      continuous_id continuous_const fun v hv ↦ ?_)
    continuous_id continuous_const fun v hv ↦ ?_
  · rw [hv]
    have h : 1 - ζ ≠ 0 := by linarith
    field_simp; ring
  · rw [hv, ite_eq_left hεζ.le]
    have h1 : ζ - ε ≠ 0 := by linarith
    field_simp
  · rw [hv, ite_eq_left hδε.le]
    have h1 : ε - δ ≠ 0 := by linarith
    field_simp; ring
  · rw [hv, ite_eq_left hγδ.le]
    have h1 : δ - γ ≠ 0 := by linarith
    field_simp
  · rw [hv, ite_eq_left hβγ.le]
    have h1 : γ - β ≠ 0 := by linarith
    field_simp; ring

/-- When `0 < β = γ = δ = ε < 1 = ζ`, `scarsiniPiecewiseLinear` has a jump discontinuity at `β`
(Section 2, line 131 & Figure 2). -/
theorem not_continuousAt_scarsiniPiecewiseLinear_discontinuous {β : ℝ} (h0β : 0 < β) (hβ1 : β < 1) :
    ¬ ContinuousAt (scarsiniPiecewiseLinear β β β β 1) β := by
  intro hcont
  have hval : scarsiniPiecewiseLinear β β β β 1 β = β := by
    simp only [scarsiniPiecewiseLinear, le_refl, ↓reduceIte]
    have h1 : 1 - 1 + β = β := by ring
    rw [h1, div_self h0β.ne', one_mul]
  have hev : ∀ᶠ v in nhdsWithin β (Set.Ioi β),
      scarsiniPiecewiseLinear β β β β 1 v = 1 + β - v := by
    filter_upwards [Ioo_mem_nhdsGT hβ1] with v hv
    have hnot : ¬ v ≤ β := not_le_of_gt hv.1
    simp only [scarsiniPiecewiseLinear, hnot, ↓reduceIte, hv.2.le]
    have h1 : 1 - β ≠ 0 := by linarith
    field_simp [h1]
    ring
  have hlim : Filter.Tendsto (scarsiniPiecewiseLinear β β β β 1) (nhdsWithin β (Set.Ioi β))
      (nhds 1) := by
    have ht : Filter.Tendsto (fun v : ℝ ↦ 1 + β - v) (nhdsWithin β (Set.Ioi β))
        (nhds (1 + β - β)) :=
      ((continuous_const.sub continuous_id).tendsto β).mono_left nhdsWithin_le_nhds
    have ht' : Filter.Tendsto (fun v : ℝ ↦ 1 + β - v) (nhdsWithin β (Set.Ioi β)) (nhds 1) := by
      simpa only [add_sub_cancel_right] using ht
    exact ht'.congr' (hev.mono fun _ h ↦ h.symm)
  have hlimβ : Filter.Tendsto (scarsiniPiecewiseLinear β β β β 1) (nhdsWithin β (Set.Ioi β))
      (nhds β) := by
    have hc : ContinuousWithinAt (scarsiniPiecewiseLinear β β β β 1) (Set.Ioi β) β :=
      hcont.continuousWithinAt
    rwa [ContinuousWithinAt, hval] at hc
  exact hβ1.ne (tendsto_nhds_unique hlimβ hlim)

end Papers.arxiv_2403_15862
