module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Optimal e-value testing
   for properly constrained hypotheses", arXiv:2412.21125, https://arxiv.org/abs/2412.21125.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2412_21125.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Bases
import Papers.arxiv_2412_21125.ProperlyConstrained
import Papers.arxiv_2412_21125.TestingGame

/-!
# Support-Union Reduction and Restricted Testing

This module formalizes Subsection 9.1 (`sec:finitely`) and the Appendix A proof of Lemma 18
(`lemma:X0`) from Eugenio Clerico, *Optimal e-value testing for properly constrained hypotheses*
(`arXiv:2412.21125v2`), under standard Lean axioms:

- Union of topological supports `supportUnion H` (`X₀ = ⋃_{P ∈ H} supp P`).
- Closedness and proper-constraint reduction (`lemma_X0`, `lemma:X0`): any finitely constrained
  hypothesis `H` on a closed domain `X ⊆ ℝⁿ` is properly constrained on `supportUnion H`.
- E-variable extension outside `supportUnion H` (`extendEVarOutside_mem_eVars`) and anytime
  validity of the `X₀`-restricted sequential testing procedure (`restrictedGameAccepts`,
  `restrictedTesting_valid`).

## Main declarations

- `Papers.«arxiv-2412.21125».supportUnion`, `Papers.«arxiv-2412.21125».lemma_X0`
- `Papers.«arxiv-2412.21125».restrictedGameAccepts`,
  `Papers.«arxiv-2412.21125».restrictedTesting_valid`,
  `Papers.«arxiv-2412.21125».extendEVarOutside_mem_eVars`

## Source correspondence

- Subsection 9.1 (`sec:finitely`, `main.tex:547–553`) and Appendix A (`app:proofs`,
  `main.tex:758–765`): `supportUnion`, `lemma_X0` (`lemma:X0`), `restrictedGameAccepts`,
  `restrictedTesting_valid`, `extendEVarOutside_mem_eVars`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_21125

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Prob (n : ℕ) := ProbabilityMeasure (EuclideanSpace ℝ (Fin n))

/-! ### Subsection 9.1: Support-union reduction `lemma:X0` and restricted testing -/

/-- The union `X₀ = ⋃_{P ∈ H} supp P` of topological supports of measures in `H`. -/
def supportUnion {n : ℕ} (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support

theorem supportUnion_def {n : ℕ} (H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))) :
    supportUnion H = ⋃ P ∈ H, (P : Measure (EuclideanSpace ℝ (Fin n))).support := by rfl

@[simp, grind =]
theorem mem_supportUnion_iff {n : ℕ}
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ supportUnion H ↔
      ∃ P ∈ H, x ∈ (P : Measure (EuclideanSpace ℝ (Fin n))).support := by
  simp [supportUnion]

/-- **Lemma 18** (`lemma:X0`, `main.tex:549–551, 758–765`): For any finitely constrained
hypothesis `H` on a closed set `X ⊆ ℝⁿ`, `X₀ = supportUnion H` is closed, contained in `X`,
supports every `P ∈ H`, and renders `H` a properly constrained hypothesis on `X₀`. -/
theorem lemma_X0 {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsFinitelyConstrained X H) :
    IsClosed (supportUnion H) ∧
      supportUnion H ⊆ X ∧
      H ⊆ probSpace (supportUnion H) ∧
      IsProperlyConstrained (supportUnion H) H := by
  classical
  obtain ⟨m, Φ, hΦ⟩ := isFinitelyConstrained_iff.mp hH
  obtain ⟨hHyp, -, -⟩ := isConstraint_iff.mp hΦ
  obtain ⟨hH_ne, hH_sub⟩ := isHypothesis_iff.mp hHyp
  let X₀ := supportUnion H
  have hX₀_sub : X₀ ⊆ X := iUnion₂_subset fun P hPH ↦ mem_probSpace_iff.mp (hH_sub hPH)
  let barX₀ := closure X₀
  have hbar_closed : IsClosed barX₀ := isClosed_closure
  have hbar_sub : barX₀ ⊆ X := closure_minimal hX₀_sub hX
  have hH_bar : H ⊆ probSpace barX₀ := fun P hPH ↦
    mem_probSpace_iff.mpr ((subset_iUnion₂ (s := fun Q (_ : Q ∈ H) ↦
      (Q : Measure (Euc n)).support) P hPH).trans subset_closure)
  have hcompat : IsCompatibleSet X H barX₀ := by
    obtain ⟨P₀, hP₀H⟩ := hH_ne
    exact isCompatibleSet_iff.mpr ⟨hbar_closed, hbar_sub, P₀, hP₀H,
      mem_probSpace_iff.mp (hH_bar hP₀H)⟩
  have hres_eq : restrictHyp H barX₀ = H := by
    ext P; simp only [mem_restrictHyp_iff, and_iff_left_iff_imp]
    exact fun hPH ↦ mem_probSpace_iff.mp (hH_bar hPH)
  have hΦ_bar : IsConstraint barX₀ H (restrictFun hbar_sub Φ) := by
    have h := ((lemma_Hsfic hX hΦ hbar_closed hbar_sub).2 hcompat).2.1
    rwa [hres_eq] at h
  have hX₀_ne : X₀.Nonempty := by
    obtain ⟨P₀, hP₀H⟩ := hH_ne
    have h0 : (P₀ : Measure (Euc n)) ≠ 0 := fun h ↦ by
      simpa [h] using (measure_univ (μ := (P₀ : Measure (Euc n))))
    obtain ⟨z, hz⟩ := Measure.nonempty_support h0
    exact ⟨z, mem_supportUnion_iff.mpr ⟨P₀, hP₀H, hz⟩⟩
  obtain ⟨t, ht_count, ht_sub, hX₀_cl⟩ := TopologicalSpace.exists_countable_dense_subset X₀
  have ht_ne : t.Nonempty := nonempty_iff_ne_empty.mpr fun he ↦ by
    rw [he, closure_empty, subset_empty_iff] at hX₀_cl
    exact hX₀_ne.ne_empty hX₀_cl
  obtain ⟨z, hz_range⟩ := ht_count.exists_eq_range ht_ne
  have hz_mem : ∀ i : ℕ, z i ∈ X₀ := fun i ↦ ht_sub (hz_range ▸ mem_range_self i)
  choose P_i hP_iH hz_supp using fun i ↦ mem_supportUnion_iff.mp (hz_mem i)
  obtain ⟨Pstar, hPstarH, hPstar_ge, _, _⟩ :=
    countable_convex_comb_mem_constraint hbar_closed hΦ_bar P_i hP_iH
  have hbar_sub_supp : barX₀ ⊆ (Pstar : Measure (Euc n)).support := by
    have h1 : t ⊆ (Pstar : Measure (Euc n)).support := by
      rw [hz_range]; rintro _ ⟨i, rfl⟩
      exact hPstar_ge (mem_iUnion.mpr ⟨i, hz_supp i⟩)
    exact closure_minimal (hX₀_cl.trans (closure_minimal h1 Measure.isClosed_support))
      Measure.isClosed_support
  have hsupp_sub_X₀ : (Pstar : Measure (Euc n)).support ⊆ X₀ :=
    subset_iUnion₂ (s := fun Q (_ : Q ∈ H) ↦ (Q : Measure (Euc n)).support) Pstar hPstarH
  have hX₀_eq_bar : X₀ = barX₀ :=
    Subset.antisymm subset_closure (hbar_sub_supp.trans hsupp_sub_X₀)
  have hX₀_closed : IsClosed X₀ := hX₀_eq_bar ▸ hbar_closed
  have hPstar_supp : (Pstar : Measure (Euc n)).support = X₀ :=
    Subset.antisymm hsupp_sub_X₀ (subset_closure.trans hbar_sub_supp)
  have hH_X₀ : H ⊆ probSpace X₀ := fun P hPH ↦ mem_probSpace_iff.mpr <|
    subset_iUnion₂ (s := fun Q (_ : Q ∈ H) ↦ (Q : Measure (Euc n)).support) P hPH
  have hcompat₀ : IsCompatibleSet X H X₀ :=
    isCompatibleSet_iff.mpr ⟨hX₀_closed, hX₀_sub, Pstar, hPstarH,
      mem_probSpace_iff.mp (hH_X₀ hPstarH)⟩
  have hres₀ : restrictHyp H X₀ = H := by
    ext P; simp only [mem_restrictHyp_iff, and_iff_left_iff_imp]
    exact fun hPH ↦ mem_probSpace_iff.mp (hH_X₀ hPH)
  have hfin₀ : IsFinitelyConstrained X₀ H := by
    have h := ((lemma_Hsfic hX hΦ hX₀_closed hX₀_sub).2 hcompat₀).1
    rwa [hres₀] at h
  have hprop₀ : IsProperlyConstrained X₀ H :=
    (lemma_profull hX₀_closed hfin₀).mpr ⟨Pstar, hPstarH, hPstar_supp⟩
  exact ⟨hX₀_closed, hX₀_sub, hH_X₀, hprop₀⟩

private noncomputable def projectToX₀ {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (x₀ : X₀) (x : X) : X₀ :=
  @dite X₀ ((x : EuclideanSpace ℝ (Fin n)) ∈ X₀) (Classical.propDecidable _)
    (fun h ↦ ⟨(x : EuclideanSpace ℝ (Fin n)), h⟩) (fun _ ↦ x₀)

@[simp]
private lemma projectToX₀_of_mem {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (x₀ : X₀) {x : X} (hx : (x : EuclideanSpace ℝ (Fin n)) ∈ X₀) :
    projectToX₀ x₀ x = ⟨(x : EuclideanSpace ℝ (Fin n)), hx⟩ := by
  dsimp [projectToX₀]; split_ifs; rfl

private lemma measurable_projectToX₀ {n : ℕ} {X X₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hX₀ : IsClosed X₀) (x₀ : X₀) : Measurable (projectToX₀ (X := X) x₀) := by
  classical
  let raw : X → Euc n := fun x ↦ if (x : Euc n) ∈ X₀ then (x : Euc n) else (x₀ : Euc n)
  have hset : MeasurableSet {x : X | (x : Euc n) ∈ X₀} :=
    hX₀.measurableSet.preimage measurable_subtype_coe
  have hraw : Measurable raw :=
    Measurable.ite hset measurable_subtype_coe measurable_const
  have hmem : ∀ x : X, raw x ∈ X₀ := fun x ↦ by
    dsimp [raw]; split_ifs with h
    · exact h
    · exact x₀.2
  have heq : projectToX₀ (X := X) x₀ = fun x ↦ ⟨raw x, hmem x⟩ := by
    ext x i; dsimp [projectToX₀, raw]; split_ifs <;> rfl
  rw [heq]
  exact hraw.subtype_mk

/-- Acceptance predicate after `T` rounds of the `X₀`-restricted testing procedure
(`main.tex:552`): no observation in `1..T` falls outside `X₀`, and the cumulative logarithmic
reward in the restricted game stays at or below `log (1 / δ)`. -/
noncomputable def restrictedGameAccepts {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) {Ee : Set (X₀ → ℝ)}
    (strat : TestingStrategy X₀ Ee) (x₀ : X₀) (δ : ℝ) (seq : ℕ → X) (T : ℕ) : Prop :=
  (∀ t : ℕ, 1 ≤ t → t ≤ T → (seq t : EuclideanSpace ℝ (Fin n)) ∈ X₀) ∧
    cumulativeReward strat (fun t ↦ @dite X₀ ((seq t : EuclideanSpace ℝ (Fin n)) ∈ X₀)
      (Classical.propDecidable _) (fun h ↦ ⟨(seq t : EuclideanSpace ℝ (Fin n)), h⟩)
      (fun _ ↦ x₀)) T ≤ (Real.log (1 / δ) : EReal)

theorem restrictedGameAccepts_def {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    (X₀ : Set (EuclideanSpace ℝ (Fin n))) {Ee : Set (X₀ → ℝ)}
    (strat : TestingStrategy X₀ Ee) (x₀ : X₀) (δ : ℝ) (seq : ℕ → X) (T : ℕ) :
    restrictedGameAccepts X₀ strat x₀ δ seq T =
      ((∀ t : ℕ, 1 ≤ t → t ≤ T → (seq t : EuclideanSpace ℝ (Fin n)) ∈ X₀) ∧
        cumulativeReward strat (fun t ↦ @dite X₀ ((seq t : EuclideanSpace ℝ (Fin n)) ∈ X₀)
          (Classical.propDecidable _) (fun h ↦ ⟨(seq t : EuclideanSpace ℝ (Fin n)), h⟩)
          (fun _ ↦ x₀)) T ≤ (Real.log (1 / δ) : EReal)) := by rfl

/-- Validity of the `X₀`-restricted sequential testing procedure (`main.tex:552`): under i.i.d.
draws from any `P ∈ H`, the restricted procedure never falsely rejects at any horizon `T ≥ 1`
with probability at least `1 - δ`. -/
theorem restrictedTesting_valid {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsFinitelyConstrained X H)
    {P : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))} (hPH : P ∈ H)
    (X_obs : ℕ → Ω → X)
    (hindep : ProbabilityTheory.iIndepFun (fun k : ℕ ↦ X_obs (k + 1)) ℙ)
    (hlaw : ∀ t : ℕ, 1 ≤ t → ProbabilityTheory.HasLaw (X_obs t) (subMeasure X P) ℙ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {Ee : Set (supportUnion H → ℝ)} (hEe : IsEClass (supportUnion H) H Ee)
    (strat : TestingStrategy (supportUnion H) Ee) (x₀ : supportUnion H) :
    1 - δ ≤ ℙ.real {ω | ∀ T : ℕ, 1 ≤ T →
      restrictedGameAccepts (supportUnion H) strat x₀ δ (fun t ↦ X_obs t ω) T} := by
  classical
  let X₀ := supportUnion H
  obtain ⟨hX₀_closed, hX₀_sub, hH_X₀, hprop₀⟩ := lemma_X0 hX hH
  have hHyp₀ : IsHypothesis X₀ H := hprop₀.isHypothesis
  have hPX₀ : P ∈ probSpace X₀ := hH_X₀ hPH
  let proj : X → X₀ := projectToX₀ x₀
  have hproj_meas : Measurable proj := measurable_projectToX₀ hX₀_closed x₀
  have hmap : (subMeasure X P).map proj = subMeasure X₀ P := by
    ext u hu
    rw [Measure.map_apply hproj_meas hu, subMeasure_apply hX P (hproj_meas hu),
      subMeasure_apply hX₀_closed P hu]
    have hpre_sub : Subtype.val '' (proj ⁻¹' u) ∩ X₀ = Subtype.val '' u := by
      ext z; refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hxp, rfl⟩, hxX₀⟩
        have hpx : projectToX₀ x₀ x = ⟨(x : Euc n), hxX₀⟩ := projectToX₀_of_mem x₀ hxX₀
        change projectToX₀ x₀ x ∈ u at hxp
        rw [hpx] at hxp
        exact ⟨⟨x.1, hxX₀⟩, hxp, rfl⟩
      · rintro ⟨y, hyu, rfl⟩
        refine ⟨⟨⟨y.1, hX₀_sub y.2⟩, ?_, rfl⟩, y.2⟩
        have hpy : projectToX₀ x₀ ⟨y.1, hX₀_sub y.2⟩ = y := by
          simp
        change projectToX₀ x₀ ⟨y.1, hX₀_sub y.2⟩ ∈ u
        rwa [hpy]
    have hnull : (P : Measure (Euc n)) (Subtype.val '' (proj ⁻¹' u) \ X₀) = 0 :=
      measure_mono_null (fun _ hz ↦ hz.2) (measure_compl_eq_zero_of_mem_probSpace hPX₀)
    have hpart := measure_inter_add_sdiff (μ := (P : Measure (Euc n)))
      (Subtype.val '' (proj ⁻¹' u)) hX₀_closed.measurableSet
    rw [hpre_sub, hnull, add_zero] at hpart
    exact hpart.symm
  let Y_obs : ℕ → Ω → X₀ := fun t ω ↦ proj (X_obs t ω)
  have hY_indep : ProbabilityTheory.iIndepFun (fun k ↦ Y_obs (k + 1)) ℙ :=
    hindep.comp (fun _ ↦ proj) (fun _ ↦ hproj_meas)
  have hproj_law : ProbabilityTheory.HasLaw proj (subMeasure X₀ P) (subMeasure X P) :=
    ⟨hproj_meas.aemeasurable, hmap⟩
  have hY_law : ∀ t : ℕ, 1 ≤ t → ProbabilityTheory.HasLaw (Y_obs t) (subMeasure X₀ P) ℙ :=
    fun t ht ↦ hproj_law.comp (hlaw t ht)
  have hgame := prop_game ℙ hX₀_closed hHyp₀ hPH Y_obs hY_indep hY_law hδ hEe strat
  let goodGame : Set Ω := {ω | ∀ T : ℕ, 1 ≤ T →
    cumulativeReward strat (fun t ↦ Y_obs t ω) T ≤ (Real.log (1 / δ) : EReal)}
  let badOut : Set Ω := ⋃ (t : ℕ) (_ : 1 ≤ t), {ω | (X_obs t ω : Euc n) ∉ X₀}
  have hbad_null : ℙ badOut = 0 := by
    refine measure_iUnion_null fun t ↦ measure_iUnion_null fun ht ↦ ?_
    have hlaw_t := hlaw t ht
    have hset : MeasurableSet {x : X | (x : Euc n) ∉ X₀} :=
      (hX₀_closed.measurableSet.preimage measurable_subtype_coe).compl
    rw [hlaw_t.measure_eq hset, subMeasure_apply hX P hset]
    exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx)
      (measure_compl_eq_zero_of_mem_probSpace hPX₀)
  have hsub : goodGame \ badOut ⊆
      {ω | ∀ T : ℕ, 1 ≤ T →
        restrictedGameAccepts X₀ strat x₀ δ (fun t ↦ X_obs t ω) T} := by
    intro ω ⟨hgg, hnb⟩ T hT
    refine ⟨fun t ht1 _ ↦ ?_, hgg T hT⟩
    by_contra hx
    exact hnb (mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht1, hx⟩⟩)
  have hreal_diff : ℙ.real (goodGame \ badOut) = ℙ.real goodGame := by
    rw [measureReal_def, measure_sdiff_null hbad_null]; rfl
  exact hgame.trans (hreal_diff ▸ measureReal_mono hsub)

/-- Any e-variable `E ∈ eVars (supportUnion H) H` extended outside `supportUnion H` by an
arbitrary non-negative measurable function `g : X → ℝ` belongs to `eVars X H`. -/
theorem extendEVarOutside_mem_eVars {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : IsClosed X)
    {H : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin n)))} (hH : IsFinitelyConstrained X H)
    {E : supportUnion H → ℝ} (hE : E ∈ eVars (supportUnion H) H)
    {g : X → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) :
    (fun x : X ↦
      @dite ℝ ((x : EuclideanSpace ℝ (Fin n)) ∈ supportUnion H) (Classical.propDecidable _)
        (fun h ↦ E ⟨(x : EuclideanSpace ℝ (Fin n)), h⟩) (fun _ ↦ g x)) ∈ eVars X H := by
  classical
  let X₀ := supportUnion H
  obtain ⟨hX₀_closed, hX₀_sub, hH_X₀, hprop₀⟩ := lemma_X0 hX hH
  obtain ⟨hE_meas, hE_nn, hE_exp⟩ := isEVariable_iff.mp (mem_eVars_iff.mp hE)
  obtain ⟨x₀_val, hx₀_mem⟩ := hprop₀.isHypothesis.nonempty_domain
  let x₀ : X₀ := ⟨x₀_val, hx₀_mem⟩
  let Eext : X → ℝ := fun x ↦
    @dite ℝ ((x : Euc n) ∈ X₀) (Classical.propDecidable _)
      (fun h ↦ E ⟨(x : Euc n), h⟩) (fun _ ↦ g x)
  have hι : MeasurableSet {x : X | (x : Euc n) ∈ X₀} :=
    hX₀_closed.measurableSet.preimage measurable_subtype_coe
  have hEext_eq : Eext = fun x : X ↦
      if (x : Euc n) ∈ X₀ then E (projectToX₀ x₀ x) else g x := by
    ext x; dsimp [Eext]
    split_ifs with hx
    · rw [projectToX₀_of_mem x₀ hx]
    · rfl
  have hEext_meas : Measurable Eext := by
    rw [hEext_eq]
    exact Measurable.ite hι (hE_meas.comp (measurable_projectToX₀ hX₀_closed x₀)) hg_meas
  refine mem_eVars_iff.mpr (isEVariable_iff.mpr ⟨hEext_meas, fun x ↦ ?_, fun P hPH ↦ ?_⟩)
  · change 0 ≤ Eext x
    dsimp [Eext]; split_ifs with hx
    · exact hE_nn ⟨x.1, hx⟩
    · exact hg_nn x
  · have hPX₀ : P ∈ probSpace X₀ := hH_X₀ hPH
    have hnull : subMeasure X P {x : X | (x : Euc n) ∉ X₀} = 0 := by
      have hset : MeasurableSet {x : X | (x : Euc n) ∉ X₀} := hι.compl
      rw [subMeasure_apply hX P hset]
      exact measure_mono_null (by rintro _ ⟨x, hx, rfl⟩; exact hx)
        (measure_compl_eq_zero_of_mem_probSpace hPX₀)
    let ι_emb : X₀ → X := fun s ↦ ⟨s.1, hX₀_sub s.2⟩
    have hι_meas : Measurable ι_emb := measurable_subtype_coe.subtype_mk
    have hmap : (subMeasure X₀ P).map ι_emb = subMeasure X P :=
      subMeasure_map_inclusion hX hX₀_closed hX₀_sub hPX₀
    have hae : (fun x : X ↦ ENNReal.ofReal (Eext x)) =ᵐ[subMeasure X P]
        fun x : X ↦
          if (x : Euc n) ∈ X₀ then ENNReal.ofReal (E (projectToX₀ x₀ x)) else 0 := by
      rw [EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hnull
      by_contra hnin
      have hxX₀ : (x : Euc n) ∈ X₀ := not_not.mp hnin
      apply hx
      rw [hEext_eq]
      simp [hxX₀]
    have hres_le : ∫⁻ x : X₀, ENNReal.ofReal (E x) ∂(subMeasure X₀ P) ≤ 1 := by
      simpa [expectENN_apply] using hE_exp P hPH
    change expectENN X P Eext ≤ 1
    rw [expectENN_apply, lintegral_congr_ae hae]
    have hle_ext : (∫⁻ x : X,
        (if (x : Euc n) ∈ X₀ then ENNReal.ofReal (E (projectToX₀ x₀ x)) else 0)
        ∂(subMeasure X P)) ≤
        ∫⁻ x : X, ENNReal.ofReal (E (projectToX₀ x₀ x)) ∂(subMeasure X P) := by
      refine lintegral_mono fun x ↦ ?_
      split_ifs <;> simp
    have hpush : ∫⁻ s : X₀, ENNReal.ofReal (E (projectToX₀ x₀ (ι_emb s)))
        ∂(subMeasure X₀ P) =
        ∫⁻ x : X, ENNReal.ofReal (E (projectToX₀ x₀ x)) ∂(subMeasure X P) := by
      rw [← hmap]
      exact (lintegral_map (ENNReal.measurable_ofReal.comp
        (hE_meas.comp (measurable_projectToX₀ hX₀_closed x₀))) hι_meas).symm
    have hcongr_s : (fun s : X₀ ↦ ENNReal.ofReal (E (projectToX₀ x₀ (ι_emb s)))) =
        fun s : X₀ ↦ ENNReal.ofReal (E s) := by
      ext s
      have hs : projectToX₀ x₀ (ι_emb s) = s := by
        simp [ι_emb]
      rw [hs]
    rw [hcongr_s] at hpush
    exact hle_ext.trans (hpush.symm.trans_le hres_le)

end Papers.arxiv_2412_21125
