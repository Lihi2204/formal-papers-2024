

/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Johnson, Lampros Gavalakis, Ioannis
   Kontoyiannis, "Relative entropy bounds for sampling with and without replacement",
   arXiv:2404.06632v2, https://arxiv.org/abs/2404.06632v2, DOI: https://doi.org/10.1017/jpr.2025.27.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06632.SamplingDistributions
public import TauCeti.Analysis.SpecialFunctions.Log.MulLog

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Tuple-to-Count Bridges and Stam's Relative-Entropy Bound

Ordered-tuple sampling bridges and Stam's bound from Oliver Johnson, Lampros Gavalakis, and
Ioannis Kontoyiannis, *Relative entropy bounds for sampling with and without replacement*
(arXiv:2404.06632v2).

All declarations reside in `namespace Papers.arxiv_2404_06632`.

## Main declarations

* `colorCount`, `sum_colorCount`, `exists_tuple_colorCount_eq`: empirical category counts of
  finite tuples.
* `sampleWithReplacement_dirac_real_singleton`, `sampleWithoutReplacement_dirac_real_singleton`,
  `map_colorCount_sampleWithoutReplacement_dirac`, `map_colorCount_sampleWithReplacement_dirac`,
  `klDiv_sampleWithoutReplacement_dirac_eq_samplingKLDiv`: exact singleton p.m.f., count-vector
  pushforward, and sufficient-statistic KL identities.
* `samplingRelEntropy_le_stam`, `mul_samplingRelEntropy_le_stam`: Stam's inequality
  `D(n, k, ℓ) ≤ (c - 1) k (k - 1) / (2 (n - 1) (n - k + 1))`.

## Source correspondence

`main.tex`:
* Equation (6): `samplingRelEntropy_le_stam`, `mul_samplingRelEntropy_le_stam`.
* Chain-rule / ordered-sample representation (Equation (4) tuple bridge):
  `sampleWithReplacement_dirac_real_singleton`, `sampleWithoutReplacement_dirac_real_singleton`,
  `map_colorCount_sampleWithoutReplacement_dirac`,
  `map_colorCount_sampleWithReplacement_dirac`,
  `klDiv_sampleWithoutReplacement_dirac_eq_samplingKLDiv`.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal

namespace Papers.arxiv_2404_06632

/-- Empirical category count of `a : ι` in a finite family `x : κ → ι`. -/
def colorCount {κ ι : Type*} [Fintype κ] (x : κ → ι) (a : ι) : ℕ := by
  classical exact (Finset.univ.filter fun j ↦ x j = a).card

/-- Definitional cardinality formula for `colorCount`. -/
theorem colorCount_def {κ ι : Type*} [Fintype κ] (x : κ → ι) (a : ι) :
    colorCount x a = (by classical exact (Finset.univ.filter fun j ↦ x j = a).card) := (rfl)

private lemma colorCount_eq_card_subtype {κ ι : Type*} [Fintype κ] (x : κ → ι) (a : ι) :
    colorCount x a = (by classical exact Fintype.card {j : κ // x j = a}) := by
  classical rw [colorCount_def, Fintype.card_subtype]

@[simp, grind =]
theorem sum_colorCount {κ ι : Type*} [Fintype κ] [Fintype ι] (x : κ → ι) :
    ∑ a : ι, colorCount x a = Fintype.card κ := by
  classical
  simp_rw [colorCount_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ)
    fun j _ ↦ Finset.mem_univ (x j)).symm

/-- Every count vector `ℓ : ι → ℕ` summing to `n` is `colorCount x` for some `x : Fin n → ι`. -/
theorem exists_tuple_colorCount_eq {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n : ℕ}
    (hℓ : ∑ a, ℓ a = n) : ∃ x : Fin n → ι, colorCount x = ℓ := by
  classical
  let e : Fin n ≃ Σ a : ι, Fin (ℓ a) := (Fintype.equivFinOfCardEq (by simp [hℓ])).symm
  refine ⟨fun j ↦ (e j).1, funext fun a ↦ ?_⟩
  rw [colorCount_def]; symm; rw [← Finset.card_fin (ℓ a)]
  refine Finset.card_bij (fun (r : Fin (ℓ a)) _ ↦ e.symm ⟨a, r⟩)
    (fun _ _ ↦ by simp) (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2)
    fun j hj ↦ ?_
  have hja : (e j).1 = a := (Finset.mem_filter.mp hj).2
  rcases hej : e j with ⟨b, r⟩; rw [hej] at hja; subst hja
  exact ⟨r, Finset.mem_univ r, by rw [← hej, e.symm_apply_apply]⟩

section OrderedSamples

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma sampleWithReplacement_dirac_real_singleton_eq_pow {n k : ℕ} (x : Fin n → ι)
    (z : Fin k → ι) :
    (sampleWithReplacement (ι := Fin k) (Measure.dirac x)).real {z} =
      (∏ a : ι, (colorCount x a : ℝ) ^ colorCount z a) / (n : ℝ) ^ k := by
  classical
  rw [sampleWithReplacement_dirac, measureReal_def,
    Measure.map_apply (measurable_readPopulation x) (measurableSet_singleton z), uniformOn_toReal]
  have hden : Nat.card {f : Fin k → Fin n // f ∈ (Set.univ : Set (Fin k → Fin n))} = n ^ k := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.Set.univ (Fin k → Fin n))).trans (by simp)
  let eqv : {f : Fin k → Fin n //
      f ∈ (Set.univ : Set (Fin k → Fin n)) ∩ (fun f i ↦ x (f i)) ⁻¹' {z}} ≃
      ∀ i : Fin k, {j : Fin n // x j = z i} :=
    { toFun := fun f i ↦ ⟨f.1 i, congrFun f.2.2 i⟩
      invFun := fun g ↦ ⟨fun i ↦ (g i).1, ⟨trivial, funext fun i ↦ (g i).2⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hnum : Nat.card {f : Fin k → Fin n //
      f ∈ (Set.univ : Set (Fin k → Fin n)) ∩ (fun f i ↦ x (f i)) ⁻¹' {z}} =
      ∏ a : ι, (colorCount x a) ^ colorCount z a := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_pi]
    simp_rw [← colorCount_eq_card_subtype]
    rw [← Finset.prod_fiberwise_of_maps_to (g := z) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.prod_const, ← colorCount_def]
  rw [hnum, hden]; push_cast; rfl

/-- Ordered with-replacement singleton probability `Q(z) = B(colorCount z) / multinomial`. -/
theorem sampleWithReplacement_dirac_real_singleton {n k : ℕ} (hn : 1 ≤ n) (x : Fin n → ι)
    (z : Fin k → ι) :
    (sampleWithReplacement (ι := Fin k) (Measure.dirac x)).real {z} =
      (urnWithReplacementMeasure (colorCount x) k).real {colorCount z} /
        (Nat.multinomial Finset.univ (colorCount z) : ℝ) := by
  have hsum_x : ∑ a : ι, colorCount x a = n := by simp
  have hpos : 0 < ∑ a : ι, colorCount x a := by omega
  have hsum_z : ∑ a : ι, colorCount z a = k := by simp
  have hmnz : (Nat.multinomial Finset.univ (colorCount z) : ℝ) ≠ 0 :=
    mod_cast (Nat.multinomial_pos Finset.univ (colorCount z)).ne'
  rw [sampleWithReplacement_dirac_real_singleton_eq_pow, urnWithReplacementMeasure_real_singleton
    hpos, ite_eq_left hsum_z, mul_div_cancel_left₀ _ hmnz]
  simp_rw [show (∑ j : ι, (colorCount x j : ℝ)) = n from mod_cast hsum_x, div_pow]
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsum_z]

private lemma sampleWithoutReplacement_dirac_real_singleton_eq_descFactorial {n k : ℕ}
    (x : Fin n → ι) (z : Fin k → ι) :
    (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)).real {z} =
      (∏ a : ι, ((colorCount x a).descFactorial (colorCount z a) : ℝ)) /
        (n.descFactorial k : ℝ) := by
  classical
  rw [sampleWithoutReplacement_dirac, measureReal_def,
    Measure.map_apply (measurable_readPopulation x) (measurableSet_singleton z), uniformOn_toReal]
  have hden : Nat.card {f : Fin k → Fin n // f ∈ {f : Fin k → Fin n | Function.Injective f}} =
      n.descFactorial k := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n))).trans
      (by simp [Fintype.card_embedding_eq])
  let eqv : {f : Fin k → Fin n //
      f ∈ {f : Fin k → Fin n | Function.Injective f} ∩ (fun f i ↦ x (f i)) ⁻¹' {z}} ≃
      ∀ a : ι, ({i : Fin k // z i = a} ↪ {j : Fin n // x j = a}) :=
    { toFun := fun f a ↦ ⟨fun i ↦ ⟨f.1 i.1, (congrFun f.2.2 i.1).trans i.2⟩,
        fun _ _ h ↦ Subtype.ext (f.2.1 (congrArg Subtype.val h))⟩
      invFun := fun g ↦ ⟨fun i ↦ (g (z i) ⟨i, rfl⟩).1, ⟨fun i₁ i₂ h12 ↦ by
        dsimp at h12
        have hz : z i₂ = z i₁ :=
          ((g (z i₂) ⟨i₂, rfl⟩).2).symm.trans ((congrArg x h12.symm).trans (g (z i₁) ⟨i₁, rfl⟩).2)
        have hc : ∀ b (hb : z i₂ = b), (g b ⟨i₂, hb⟩).1 = (g (z i₂) ⟨i₂, rfl⟩).1 := by
          rintro _ rfl; rfl
        exact congrArg Subtype.val
          ((g (z i₁)).injective (Subtype.ext (h12.trans (hc (z i₁) hz).symm))),
        funext fun i ↦ (g (z i) ⟨i, rfl⟩).2⟩⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl,
      right_inv := fun g ↦ funext fun _ ↦ Function.Embedding.ext fun ⟨_, hi⟩ ↦ by subst hi; rfl }
  have hnum : Nat.card {f : Fin k → Fin n //
      f ∈ {f : Fin k → Fin n | Function.Injective f} ∩ (fun f i ↦ x (f i)) ⁻¹' {z}} =
      ∏ a : ι, (colorCount x a).descFactorial (colorCount z a) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eqv, Fintype.card_pi]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Fintype.card_embedding_eq, ← colorCount_eq_card_subtype, ← colorCount_eq_card_subtype]
  rw [hnum, hden]; push_cast; rfl

/-- Ordered without-replacement singleton probability `P(z) = H(colorCount z) / multinomial`. -/
theorem sampleWithoutReplacement_dirac_real_singleton {n k : ℕ} (x : Fin n → ι)
    (z : Fin k → ι) :
    (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)).real {z} =
      (multivariateHypergeometricMeasure (colorCount x) k).real {colorCount z} /
        (Nat.multinomial Finset.univ (colorCount z) : ℝ) := by
  have hsum_x : ∑ a : ι, colorCount x a = n := by simp
  have hsum_z : ∑ a : ι, colorCount z a = k := by simp
  have hpf_nz : (∏ a : ι, ((colorCount z a).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sampleWithoutReplacement_dirac_real_singleton_eq_descFactorial,
    multivariateHypergeometricMeasure_real_singleton, ite_eq_left hsum_z, hsum_x,
    show (∏ a : ι, ((colorCount x a).descFactorial (colorCount z a) : ℝ)) =
      (∏ a : ι, ((colorCount z a).factorial : ℝ)) *
        ∏ a : ι, ((colorCount x a).choose (colorCount z a) : ℝ) by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ ↦
        mod_cast Nat.descFactorial_eq_factorial_mul_choose (colorCount x a) (colorCount z a),
    show (n.descFactorial k : ℝ) = (∏ a : ι, ((colorCount z a).factorial : ℝ)) *
      (Nat.multinomial Finset.univ (colorCount z) : ℝ) * (n.choose k : ℝ) from
      mod_cast ((hsum_z ▸ Nat.multinomial_spec Finset.univ (colorCount z)) ▸
        Nat.descFactorial_eq_factorial_mul_choose n k), div_div]
  field_simp [hpf_nz]

end OrderedSamples

private lemma card_filter_colorCount_eq {ι : Type*} [Fintype ι] {k : ℕ} {s : ι → ℕ}
    (hs : ∑ a, s a = k) :
    (by classical exact (Finset.univ.filter fun z : Fin k → ι ↦ colorCount z = s).card) =
      Nat.multinomial Finset.univ s := by
  classical
  obtain ⟨x, hx⟩ := exists_tuple_colorCount_eq hs
  let ms : MeasurableSpace ι := ⊤; have hms : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  set P := sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)
  let _ := isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x)
    (Equiv.refl (Fin k)).toEmbedding
  have htot := integral_fintype (μ := P) (f := fun _ ↦ (1 : ℝ)) Integrable.of_finite
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at htot
  have hfull := multivariateHypergeometricMeasure_full_sample s; rw [hs] at hfull
  have hsum_eval : ∑ z : Fin k → ι, P.real {z} =
      ((Finset.univ.filter fun z : Fin k → ι ↦ colorCount z = s).card : ℝ) /
        (Nat.multinomial Finset.univ s : ℝ) := by
    rw [← mul_one_div, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [P]; rw [sampleWithoutReplacement_dirac_real_singleton x z, hx, hfull]
    by_cases hzs : colorCount z = s <;> simp [hzs, measureReal_def]
  exact_mod_cast (div_eq_one_iff_eq (mod_cast (Nat.multinomial_pos Finset.univ s).ne')).mp
    (hsum_eval.symm.trans htot.symm)

section MapColorCount

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma map_colorCount_eq_of_singleton {k : ℕ} (μ : Measure (Fin k → ι)) (M : Measure (ι → ℕ))
    [IsFiniteMeasure μ] [IsFiniteMeasure M]
    (hsingle : ∀ z : Fin k → ι,
      μ.real {z} = M.real {colorCount z} / (Nat.multinomial Finset.univ (colorCount z) : ℝ))
    (hout : ∀ s : ι → ℕ, ∑ a, s a ≠ k → M.real {s} = 0) : μ.map colorCount = M := by
  classical
  apply Measure.ext_of_singleton; intro s
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton s),
    show (colorCount : (Fin k → ι) → (ι → ℕ)) ⁻¹' {s} =
      ↑(Finset.univ.filter fun z : Fin k → ι ↦ colorCount z = s) by ext z; simp,
    ← sum_measure_singleton, ENNReal.toReal_sum fun z _ ↦ measure_ne_top μ {z}]
  simp only [← measureReal_def]
  by_cases hs : ∑ a, s a = k
  · rw [Finset.sum_congr rfl fun z hz ↦ by rw [hsingle z, (Finset.mem_filter.mp hz).2],
      Finset.sum_const, nsmul_eq_mul, card_filter_colorCount_eq hs,
      mul_div_cancel₀ _ (mod_cast (Nat.multinomial_pos Finset.univ s).ne')]
  · rw [Finset.filter_eq_empty_iff.mpr fun (z : Fin k → ι) _ hzs ↦
      hs ((hzs ▸ sum_colorCount z).trans (Fintype.card_fin k)), Finset.sum_empty, hout s hs]

/-- Pushforward of `sampleWithoutReplacement (Measure.dirac x)` along `colorCount` (`k ≤ n`). -/
theorem map_colorCount_sampleWithoutReplacement_dirac {n k : ℕ} (hk : k ≤ n) (x : Fin n → ι) :
    (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)).map colorCount =
      multivariateHypergeometricMeasure (colorCount x) k := by
  let _ := isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) (Fin.castLEEmb hk)
  let _ := isProbabilityMeasure_multivariateHypergeometricMeasure (colorCount x) (n := k)
    (by simpa using hk)
  exact map_colorCount_eq_of_singleton _ _ (sampleWithoutReplacement_dirac_real_singleton x)
    fun s hs ↦ by rw [multivariateHypergeometricMeasure_real_singleton, ite_eq_right hs]

/-- Pushforward of `sampleWithReplacement (Measure.dirac x)` along `colorCount` (`1 ≤ n`). -/
theorem map_colorCount_sampleWithReplacement_dirac {n k : ℕ} (hn : 1 ≤ n) (x : Fin n → ι) :
    (sampleWithReplacement (ι := Fin k) (Measure.dirac x)).map colorCount =
      urnWithReplacementMeasure (colorCount x) k := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ := isProbabilityMeasure_sampleWithReplacement (ι := Fin k) (Measure.dirac x)
  have hpos : 0 < ∑ a : ι, colorCount x a := by simp; omega
  let _ := isProbabilityMeasure_urnWithReplacementMeasure (ℓ := colorCount x) (k := k) (Or.inl hpos)
  exact map_colorCount_eq_of_singleton _ _ (sampleWithReplacement_dirac_real_singleton hn x)
    fun s hs ↦ by rw [urnWithReplacementMeasure_real_singleton hpos, ite_eq_right hs]

end MapColorCount

private lemma ordered_klDiv_and_relEntropy {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (x : Fin n → ι) :
    klDiv (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x))
        (sampleWithReplacement (ι := Fin k) (Measure.dirac x)) =
        samplingKLDiv (colorCount x) k ∧
      samplingRelEntropy (colorCount x) k = ∑ z : Fin k → ι,
        (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)).real {z} *
          Real.log ((sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)).real {z} /
            (sampleWithReplacement (ι := Fin k) (Measure.dirac x)).real {z}) := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set P := sampleWithoutReplacement (ι := Fin k) (Measure.dirac x)
  set Q := sampleWithReplacement (ι := Fin k) (Measure.dirac x)
  let _ := isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) (Fin.castLEEmb hk)
  let _ := isProbabilityMeasure_sampleWithReplacement (ι := Fin k) (Measure.dirac x)
  set H := multivariateHypergeometricMeasure (colorCount x) k
  set B := urnWithReplacementMeasure (colorCount x) k
  have hk_sum : k ≤ ∑ a : ι, colorCount x a := by simpa using hk
  have hac_HB : H ≪ B :=
    (klDiv_ne_top_iff.mp (samplingKLDiv_def (colorCount x) k ▸ samplingKLDiv_ne_top hk_sum)).1
  have hac_PQ : P ≪ Q := Measure.AbsolutelyContinuous.mk fun A _ hQA ↦ by
    rw [← (Set.toFinite A).coe_toFinset, ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hQzR : Q.real {z} = 0 := by
      simp [measureReal_def, measure_mono_null
        (Set.singleton_subset_iff.mpr ((Set.toFinite A).mem_toFinset.mp hz)) hQA]
    rw [sampleWithReplacement_dirac_real_singleton hn x z] at hQzR
    have hHz0 : H {colorCount z} = 0 := hac_HB (((ENNReal.toReal_eq_zero_iff _).mp
      ((div_eq_zero_iff.mp hQzR).resolve_right
        (mod_cast (Nat.multinomial_pos Finset.univ (colorCount z)).ne'))).resolve_right
          (measure_ne_top _ _))
    have hPzR : P.real {z} = 0 := by
      rw [sampleWithoutReplacement_dirac_real_singleton x z]; simp [H, measureReal_def, hHz0]
    exact ((ENNReal.toReal_eq_zero_iff _).mp hPzR).resolve_right (measure_ne_top _ _)
  have hsum_eq : samplingRelEntropy (colorCount x) k =
      ∑ z : Fin k → ι, P.real {z} * Real.log (P.real {z} / Q.real {z}) := by
    rw [samplingRelEntropy_eq_sum hk_sum]
    symm
    have hterm (z : Fin k → ι) : P.real {z} * Real.log (P.real {z} / Q.real {z}) =
        (H.real {colorCount z} / (Nat.multinomial Finset.univ (colorCount z) : ℝ)) *
          Real.log (H.real {colorCount z} / B.real {colorCount z}) := by
      have hmnz : (Nat.multinomial Finset.univ (colorCount z) : ℝ) ≠ 0 :=
        mod_cast (Nat.multinomial_pos Finset.univ (colorCount z)).ne'
      by_cases hPz : P.real {z} = 0
      · have hp := (sampleWithoutReplacement_dirac_real_singleton x z).symm.trans hPz
        have hHz : H.real {colorCount z} = 0 := (div_eq_zero_iff.mp hp).resolve_right hmnz
        simp [hPz, hHz]
      · rw [sampleWithoutReplacement_dirac_real_singleton x z,
          sampleWithReplacement_dirac_real_singleton hn x z, div_div_div_cancel_right₀ hmnz]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin k → ι)))
      (g := colorCount) (t := Finset.piAntidiag Finset.univ k) fun z _ ↦
        Finset.mem_piAntidiag.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2],
      Finset.sum_const, nsmul_eq_mul, card_filter_colorCount_eq (Finset.mem_piAntidiag.mp hs).1,
      ← mul_assoc, mul_div_cancel₀ _ (mod_cast (Nat.multinomial_pos Finset.univ s).ne')]
  refine ⟨?_, hsum_eq⟩
  rw [klDiv_of_ac_of_integrable hac_PQ Integrable.of_finite,
    integral_fintype (f := llr P Q) (μ := P) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, samplingKLDiv_eq_ofReal_samplingRelEntropy hk_sum, hsum_eq]
  congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul]
  by_cases hPz : P.real {z} = 0
  · simp [hPz]
  · rw [Measure.llr_eq_log_real_div_real_singleton P Q z
      (fun h0 ↦ hPz (by simp [measureReal_def, hac_PQ h0])) (measure_ne_top Q _)]

/-- Sufficient-statistic identity: KL divergence between ordered sampling without vs. with
replacement from `x : Fin n → ι` equals `samplingKLDiv (colorCount x) k` for `k ≤ n`. -/
theorem klDiv_sampleWithoutReplacement_dirac_eq_samplingKLDiv {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n k : ℕ} (hk : k ≤ n) (x : Fin n → ι) :
    klDiv (sampleWithoutReplacement (ι := Fin k) (Measure.dirac x))
      (sampleWithReplacement (ι := Fin k) (Measure.dirac x)) =
      samplingKLDiv (colorCount x) k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl : k = 0 := Nat.le_zero.mp hk
    have hset : {f : Fin 0 → Fin 0 | Function.Injective f} = Set.univ := by
      ext f; simp [Function.Injective]
    rw [sampleWithoutReplacement_dirac, sampleWithReplacement_dirac, hset, klDiv_self,
      samplingKLDiv_zero]
  · exact (ordered_klDiv_and_relEntropy (Nat.one_le_iff_ne_zero.mpr hn0) hk x).1

private lemma colorCount_snoc {ι : Type*} {m : ℕ} (y : Fin m → ι) (a b : ι) :
    colorCount (Fin.snoc (α := fun _ ↦ ι) y a) b =
      colorCount y b + (by classical exact if a = b then 1 else 0) := by
  classical
  have hc {r : ℕ} (w : Fin r → ι) : colorCount w b = ∑ i : Fin r, if w i = b then 1 else 0 := by
    rw [colorCount_def, Finset.card_filter]
  rw [hc (Fin.snoc (α := fun _ ↦ ι) y a), hc y, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

private lemma prod_colorCount_snoc {ι : Type*} [Fintype ι] {m : ℕ} (F : ι → ℕ → ℝ)
    (y : Fin m → ι) (a : ι) :
    (∏ b : ι, F b (colorCount (Fin.snoc (α := fun _ ↦ ι) y a) b)) =
      F a (colorCount y a + 1) * ∏ b ∈ (by classical exact Finset.univ.erase a),
        F b (colorCount y b) := by
  classical
  have ha : colorCount (Fin.snoc (α := fun _ ↦ ι) y a) a = colorCount y a + 1 := by
    simp [colorCount_snoc]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), ha]
  exact congrArg (F a (colorCount y a + 1) * ·) (Finset.prod_congr rfl fun b hb ↦ by
    simp [colorCount_snoc, (Finset.mem_erase.mp hb).1.symm])

private lemma sampleWithoutReplacement_dirac_snoc {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n m : ℕ} {ℓ : ι → ℕ} {x : Fin n → ι} (hx : colorCount x = ℓ)
    (y : Fin m → ι) (a : ι) :
    (sampleWithoutReplacement (ι := Fin (m + 1)) (Measure.dirac x)).real
        {Fin.snoc (α := fun _ ↦ ι) y a} =
      (sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} *
        (((ℓ a - colorCount y a : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [sampleWithoutReplacement_dirac_real_singleton_eq_descFactorial,
    sampleWithoutReplacement_dirac_real_singleton_eq_descFactorial, hx,
    prod_colorCount_snoc (fun b s ↦ ((ℓ b).descFactorial s : ℝ)),
    ← Finset.mul_prod_erase Finset.univ (fun b ↦ ((ℓ b).descFactorial (colorCount y b) : ℝ))
      (Finset.mem_univ a), Nat.descFactorial_succ, Nat.descFactorial_succ]
  push_cast; ring

private lemma sampleWithReplacement_dirac_snoc {ι : Type*} [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {n m : ℕ} {ℓ : ι → ℕ} {x : Fin n → ι} (hx : colorCount x = ℓ)
    (y : Fin m → ι) (a : ι) :
    (sampleWithReplacement (ι := Fin (m + 1)) (Measure.dirac x)).real
        {Fin.snoc (α := fun _ ↦ ι) y a} =
      (sampleWithReplacement (ι := Fin m) (Measure.dirac x)).real {y} * ((ℓ a : ℝ) / (n : ℝ)) := by
  classical
  let _ := Fintype.ofFinite ι
  rw [sampleWithReplacement_dirac_real_singleton_eq_pow,
    sampleWithReplacement_dirac_real_singleton_eq_pow, hx,
    prod_colorCount_snoc (fun b s ↦ (ℓ b : ℝ) ^ s),
    ← Finset.mul_prod_erase Finset.univ (fun b ↦ (ℓ b : ℝ) ^ colorCount y b)
      (Finset.mem_univ a), pow_succ, pow_succ]
  ring

private lemma sampleWithoutReplacement_dirac_ne_zero_props {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n m : ℕ} {ℓ : ι → ℕ} (hm : m < n)
    (hℓ : ∑ a, ℓ a = n) {x : Fin n → ι} (hx : colorCount x = ℓ) {y : Fin m → ι}
    (hpy : (sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} ≠ 0) :
    (∀ b, colorCount y b ≤ ℓ b) ∧
      0 < (sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} ∧
      0 < (sampleWithReplacement (ι := Fin m) (Measure.dirac x)).real {y} ∧
      ∑ a : ι, ((ℓ a - colorCount y a : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) = 1 := by
  have hp_pos : 0 < (sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} :=
    lt_of_le_of_ne measureReal_nonneg hpy.symm
  have hprod_ne : ∏ b : ι, ((ℓ b).descFactorial (colorCount y b) : ℝ) ≠ 0 := fun h0 ↦ hpy <| by
    rw [sampleWithoutReplacement_dirac_real_singleton_eq_descFactorial, hx, h0, zero_div]
  have hle : ∀ b, colorCount y b ≤ ℓ b := fun b ↦ by
    by_contra hlt
    exact (Finset.prod_ne_zero_iff.mp hprod_ne b (Finset.mem_univ b))
      (mod_cast Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hlt))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hq_pos : 0 < (sampleWithReplacement (ι := Fin m) (Measure.dirac x)).real {y} := by
    rw [sampleWithReplacement_dirac_real_singleton_eq_pow, hx]
    refine div_pos (Finset.prod_pos fun b _ ↦ ?_) (by positivity)
    rcases eq_or_ne (colorCount y b) 0 with hb0 | hb0
    · simp [hb0]
    · have : 0 < ℓ b := lt_of_lt_of_le (Nat.pos_of_ne_zero hb0) (hle b); positivity
  have hν_sum : ∑ a : ι, ((ℓ a - colorCount y a : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) = 1 := by
    rw [← Finset.sum_div]
    have hsub : ∑ a : ι, ((ℓ a - colorCount y a : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) := by
      norm_cast
      rw [Finset.sum_tsub_distrib _ fun a _ ↦ hle a, hℓ, sum_colorCount, Fintype.card_fin]
    rw [hsub, div_self (Nat.cast_ne_zero.mpr (by omega))]
  exact ⟨hle, hp_pos, hq_pos, hν_sum⟩

private lemma sum_sampleWithoutReplacement_dirac_sq_colorCount {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {n m : ℕ} {ℓ : ι → ℕ} (hn : 2 ≤ n)
    (hm : m < n) (hℓ : ∑ a, ℓ a = n) {x : Fin n → ι} (hx : colorCount x = ℓ) (a : ι) :
    ∑ y : Fin m → ι,
        (sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} *
          ((colorCount y a : ℝ) - (m : ℝ) * ℓ a / n) ^ 2 =
      (m : ℝ) * (n - m) * ℓ a * (n - ℓ a) / ((n : ℝ) ^ 2 * (n - 1)) := by
  set Pm := sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)
  let _ := isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) (Fin.castLEEmb hm.le)
  let g : ℕ → ℝ := fun s ↦ ((s : ℝ) - (m : ℝ) * ℓ a / n) ^ 2
  have hint := integral_fintype (μ := Pm) (f := fun y : Fin m → ι ↦ g (colorCount y a))
    Integrable.of_finite
  simp only [smul_eq_mul] at hint
  have hm1 : ∫ y : Fin m → ι, g (colorCount y a) ∂Pm =
      ∫ s : ι → ℕ, g (s a) ∂multivariateHypergeometricMeasure ℓ m := by
    have he1 := hx ▸ map_colorCount_sampleWithoutReplacement_dirac hm.le x
    rw [← he1, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  have hm2 : ∫ s : ι → ℕ, g (s a) ∂multivariateHypergeometricMeasure ℓ m =
      hypergeomCenteredMoment n (ℓ a) m 2 := by
    have he2 := hℓ ▸ map_eval_multivariateHypergeometricMeasure ℓ m a
    rw [hypergeomCenteredMoment_def, ← he2, integral_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  exact hint.symm.trans (hm1.trans (hm2.trans (hypergeomCenteredMoment_two hn hm.le
    (hℓ ▸ Finset.single_le_sum (fun j _ ↦ Nat.zero_le (ℓ j)) (Finset.mem_univ a)))))

private lemma samplingRelEntropy_step_le {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n m : ℕ}
    (hn : 2 ≤ n) (hm : m < n) (hℓ : ∑ a, ℓ a = n) :
    samplingRelEntropy ℓ (m + 1) - samplingRelEntropy ℓ m ≤
      ((Fintype.card ι : ℝ) - 1) * m / (((n : ℝ) - 1) * (n - m)) := by
  classical
  obtain ⟨x, hx⟩ := exists_tuple_colorCount_eq hℓ
  let ms : MeasurableSpace ι := ⊤; have hms : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hn1 : 1 ≤ n := by omega
  let p : ∀ r : ℕ, (Fin r → ι) → ℝ := fun r z ↦
    (sampleWithoutReplacement (ι := Fin r) (Measure.dirac x)).real {z}
  let q : ∀ r : ℕ, (Fin r → ι) → ℝ := fun r z ↦
    (sampleWithReplacement (ι := Fin r) (Measure.dirac x)).real {z}
  have hD_eq (r : ℕ) (hr : r ≤ n) :
      samplingRelEntropy ℓ r = ∑ z : Fin r → ι, p r z * Real.log (p r z / q r z) :=
    hx ▸ (ordered_klDiv_and_relEntropy hn1 hr x).2
  let ν : (Fin m → ι) → ι → ℝ := fun y a ↦ ((ℓ a - colorCount y a : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)
  let w : ι → ℝ := fun a ↦ (ℓ a : ℝ) / (n : ℝ)
  have hchain : samplingRelEntropy ℓ (m + 1) - samplingRelEntropy ℓ m =
      ∑ y : Fin m → ι, p m y * ∑ a : ι, ν y a * Real.log (ν y a / w a) := by
    rw [hD_eq (m + 1) (by omega), ← (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ ι)).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm, hD_eq m hm.le, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Fin.snocEquiv_apply, p, q, sampleWithoutReplacement_dirac_snoc hx,
      sampleWithReplacement_dirac_snoc hx]
    by_cases hpy : p m y = 0
    · simp [p] at hpy; simp [hpy]
    · obtain ⟨hle, hp_pos, hq_pos, hν_sum⟩ :=
        sampleWithoutReplacement_dirac_ne_zero_props hm hℓ hx hpy
      have hsplit : (∑ a : ι, (p m y * ν y a) * Real.log ((p m y * ν y a) / (q m y * w a))) =
          ∑ a : ι, (p m y * ν y a * Real.log (p m y / q m y) +
            p m y * (ν y a * Real.log (ν y a / w a))) := Finset.sum_congr rfl fun a _ ↦ by
        by_cases hν0 : ν y a = 0
        · simp [hν0]
        · have hν_pos : 0 < ν y a := lt_of_le_of_ne (by positivity) (Ne.symm hν0)
          have hsub_ne : ℓ a - colorCount y a ≠ 0 := fun h0 ↦ hν0 (by simp [ν, h0])
          have hla_pos : 0 < ℓ a := by
            have := Nat.sub_pos_iff_lt.mp (Nat.pos_of_ne_zero hsub_ne); omega
          have hw_pos : 0 < w a := by dsimp [w]; positivity
          rw [mul_div_mul_comm,
            Real.log_mul (div_pos hp_pos hq_pos).ne' (div_pos hν_pos hw_pos).ne']; ring
      rw [show (∑ a : ι, (sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} *
            ν y a * Real.log ((sampleWithoutReplacement (ι := Fin m) (Measure.dirac x)).real {y} *
              ν y a / ((sampleWithReplacement (ι := Fin m) (Measure.dirac x)).real {y} *
                ((ℓ a : ℝ) / (n : ℝ))))) =
          ∑ a : ι, (p m y * ν y a) * Real.log ((p m y * ν y a) / (q m y * w a)) from rfl,
        hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
        show ∑ a : ι, p m y * ν y a * Real.log (p m y / q m y) =
          p m y * Real.log (p m y / q m y) * ∑ a : ι, ν y a by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        hν_sum, mul_one, add_sub_cancel_left]
  set Spos := Finset.univ.filter fun a : ι ↦ 0 < ℓ a
  have hSpos_sum (F : ι → ℝ) (hF0 : ∀ a, ℓ a = 0 → F a = 0) : ∑ a ∈ Spos, F a = ∑ a : ι, F a :=
    Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ hF0 a (by simpa [Spos] using ha)
  have hsum_la : ∑ a ∈ Spos, (ℓ a : ℝ) = n :=
    (hSpos_sum _ fun a h0 ↦ by simp [h0]).trans (mod_cast hℓ)
  have hw_sum : ∑ a ∈ Spos, w a = 1 := by
    dsimp [w]; rw [← Finset.sum_div, hsum_la, div_self (Nat.cast_ne_zero.mpr (by omega))]
  have hchisq_y (y : Fin m → ι) : p m y * ∑ a : ι, ν y a * Real.log (ν y a / w a) ≤
      p m y * ∑ a ∈ Spos, ((colorCount y a : ℝ) - (m : ℝ) * ℓ a / n) ^ 2 /
        ((((n : ℝ) - m) ^ 2) * w a) := by
    by_cases hpy : p m y = 0
    · simp [hpy]
    obtain ⟨hle, hp_pos, _, hν_sum⟩ :=
      sampleWithoutReplacement_dirac_ne_zero_props hm hℓ hx hpy
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    have hν_Spos : ∑ a ∈ Spos, ν y a = 1 := (hSpos_sum _ fun a h0 ↦ by simp [ν, h0]).trans hν_sum
    have hlhs : ∑ a : ι, ν y a * Real.log (ν y a / w a) =
        ∑ a ∈ Spos, (ν y a * Real.log (ν y a / w a) - ν y a + w a) := by
      rw [← hSpos_sum _ fun a h0 ↦ by simp [ν, h0], Finset.sum_add_distrib,
        Finset.sum_sub_distrib, hν_Spos, hw_sum]; ring
    rw [hlhs]; refine Finset.sum_le_sum fun a ha ↦ ?_
    have hla : 0 < ℓ a := (Finset.mem_filter.mp ha).2
    have hwa : 0 < w a := by dsimp [w]; positivity
    have hνa : 0 ≤ ν y a := by dsimp [ν]; positivity
    have hkl := TauCeti.mul_log_sub_mul_log_sub_le_sq_div hwa hνa
    have hgap : ν y a * Real.log (ν y a / w a) - ν y a + w a =
        ν y a * Real.log (ν y a) - w a * Real.log (w a) - (ν y a - w a) * (Real.log (w a) + 1) := by
      rcases hνa.eq_or_lt with h0 | hνpos
      · simp [← h0]; ring
      · rw [Real.log_div hνpos.ne' hwa.ne']; ring
    have hdsq : (ν y a - w a) ^ 2 / w a =
        ((colorCount y a : ℝ) - (m : ℝ) * ℓ a / n) ^ 2 / ((((n : ℝ) - m) ^ 2) * w a) := by
      have hn_nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnm_nz : (n : ℝ) - m ≠ 0 := by have : (m : ℝ) < n := mod_cast hm; linarith
      dsimp [ν]; rw [Nat.cast_sub hm.le, Nat.cast_sub (hle a)]; dsimp [w]
      field_simp [hn_nz, hnm_nz, hwa.ne']; ring
    linarith
  calc samplingRelEntropy ℓ (m + 1) - samplingRelEntropy ℓ m
      ≤ ∑ y : Fin m → ι, p m y * ∑ a ∈ Spos,
          ((colorCount y a : ℝ) - (m : ℝ) * ℓ a / n) ^ 2 / ((((n : ℝ) - m) ^ 2) * w a) := by
        rw [hchain]; exact Finset.sum_le_sum fun y _ ↦ hchisq_y y
    _ = ∑ a ∈ Spos, (∑ y : Fin m → ι, p m y * ((colorCount y a : ℝ) - (m : ℝ) * ℓ a / n) ^ 2) /
          ((((n : ℝ) - m) ^ 2) * w a) := by
        simp_rw [Finset.mul_sum, ← mul_div_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_div _ _ _).symm
    _ = ∑ a ∈ Spos, (m : ℝ) * (n - ℓ a) / ((n : ℝ) * (n - 1) * (n - m)) :=
        Finset.sum_congr rfl fun a ha ↦ by
          have hla_nz : (ℓ a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp ha).2.ne'
          have hn1_nz : (n : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ n := mod_cast hn; linarith
          have hnm_nz : (n : ℝ) - m ≠ 0 := by have : (m : ℝ) < n := mod_cast hm; linarith
          rw [sum_sampleWithoutReplacement_dirac_sq_colorCount hn hm hℓ hx a]; dsimp [w]
          field_simp [hla_nz, Nat.cast_ne_zero.mpr (by omega : n ≠ 0), hn1_nz, hnm_nz]
    _ = ((Spos.card : ℝ) - 1) * m / (((n : ℝ) - 1) * (n - m)) := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, hsum_la]; field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
    _ ≤ ((Fintype.card ι : ℝ) - 1) * m / (((n : ℝ) - 1) * (n - m)) := by
        have h2 : (2 : ℝ) ≤ n := mod_cast hn
        have hm' : (m : ℝ) < n := mod_cast hm
        have hc : (Spos.card : ℝ) ≤ Fintype.card ι := mod_cast Finset.card_le_univ Spos
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m)) (by nlinarith)

private lemma sum_range_cast_real (k : ℕ) :
    ∑ m ∈ Finset.range k, (m : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **Stam's inequality**: for `2 ≤ n`, `k ≤ n`, and `∑ i, ℓ i = n`,
`D(n, k, ℓ) ≤ (c - 1) k (k - 1) / (2 (n - 1) (n - k + 1))`. -/
theorem samplingRelEntropy_le_stam {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hn : 2 ≤ n) (hk : k ≤ n) (hℓ : ∑ i, ℓ i = n) :
    samplingRelEntropy ℓ k ≤
      ((Fintype.card ι : ℝ) - 1) * k * ((k : ℝ) - 1) /
        (2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1)) := by
  have hc_pos : 1 ≤ Fintype.card ι := by
    have : Nonempty ι := by by_contra hemp; rw [not_nonempty_iff] at hemp; simp at hℓ; omega
    exact Fintype.card_pos
  have hc_nn : 0 ≤ (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) ≤ Fintype.card ι := mod_cast hc_pos; linarith
  have hn2 : (2 : ℝ) ≤ n := mod_cast hn
  have hk_le : (k : ℝ) ≤ n := mod_cast hk
  calc samplingRelEntropy ℓ k
      = ∑ m ∈ Finset.range k, (samplingRelEntropy ℓ (m + 1) - samplingRelEntropy ℓ m) := by
        rw [Finset.sum_range_sub (fun m ↦ samplingRelEntropy ℓ m) k, samplingRelEntropy_zero,
          sub_zero]
    _ ≤ ∑ m ∈ Finset.range k,
          ((Fintype.card ι : ℝ) - 1) * m / (((n : ℝ) - 1) * ((n : ℝ) - k + 1)) :=
        Finset.sum_le_sum fun m hm ↦ by
          have hmk : m < k := Finset.mem_range.mp hm
          have hmk_r : (m : ℝ) + 1 ≤ k := mod_cast Nat.succ_le_of_lt hmk
          exact (samplingRelEntropy_step_le hn (lt_of_lt_of_le hmk hk) hℓ).trans
            (div_le_div_of_nonneg_left (mul_nonneg hc_nn (Nat.cast_nonneg m))
              (by nlinarith) (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
    _ = _ := by
        rw [← Finset.sum_div, ← Finset.mul_sum, sum_range_cast_real]
        field_simp [(by linarith : (n : ℝ) - 1 ≠ 0), (by linarith : (n : ℝ) - k + 1 ≠ 0)]

/-- Cleared-denominator form of **Stam's inequality** valid for all `k ≤ n` and `∑ i, ℓ i = n`. -/
theorem mul_samplingRelEntropy_le_stam {ι : Type*} [Fintype ι] {ℓ : ι → ℕ} {n k : ℕ}
    (hk : k ≤ n) (hℓ : ∑ i, ℓ i = n) :
    2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1) * samplingRelEntropy ℓ k ≤
      ((Fintype.card ι : ℝ) - 1) * k * ((k : ℝ) - 1) := by
  rcases Nat.lt_or_ge n 2 with hn_lt | hn
  · interval_cases n
    · obtain rfl : k = 0 := Nat.le_zero.mp hk; simp
    · interval_cases k <;> simp [samplingRelEntropy_one (by omega : 1 ≤ ∑ i, ℓ i)]
  · have hn2 : (2 : ℝ) ≤ n := mod_cast hn
    have hk_le : (k : ℝ) ≤ n := mod_cast hk
    linarith [(le_div_iff₀ (by nlinarith : 0 < 2 * ((n : ℝ) - 1) * ((n : ℝ) - k + 1))).mp
      (samplingRelEntropy_le_stam hn hk hℓ)]

end Papers.arxiv_2404_06632
