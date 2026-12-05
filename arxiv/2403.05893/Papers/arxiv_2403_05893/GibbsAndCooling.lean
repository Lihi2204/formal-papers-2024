module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Probability.Independence.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Gibbs Distributions, Cooling Schedules, and Annealed Importance Estimation

This module formalizes the general linear-code weight enumerator, energy function, Gibbs
distribution, zero-temperature limit, cooling schedule, and telescoping importance estimator
from Sections III and III-A (`mainresults.tex`) and Appendix I (`app-theoretical-guarantees.tex`)
of Jain–Rameshwar–Kashyap (`arXiv:2403.05893v1`):

* Constant-weight subcode `constWeightSet C ω`, weight enumerator `weightEnum C ω` (backed by
  `Set.weightDistribution`), weight spectrum `weightSpectrum C`, weight energy `weightEnergy ω`,
  and uniform target ground-state distribution `targetGroundDist C ω`.
* Gibbs partition function `gibbsPartition C E β`, Gibbs distribution `gibbsDist C E β` (and its
  restriction `gibbsCodeDist C E β` on `↥C`), probability-distribution guarantees, and bridge to
  `ProbabilityTheory.normalizedDensityMeasure`.
* Exact `β → ∞` convergence of `gibbsPartition` to the ground-state count (and `gibbsDist` to
  `targetGroundDist` whenever `0 < weightEnum C ω`), general minimum-energy convergence, and the
  non-asymptotic relative bound `0 ≤ Z_β - A(ω) ≤ 2^n · exp(-β)`.
* Linear cooling schedule `β_i = i / n`, initial partition `Z_0 = |C| = 2^k`, telescoping product
  (`eq:zbstar`), ratio expectation (`eq:expectation`), sample mean estimator (`eq:sampleav`,
  `eq:estimate`, `alg:estimate`, stated on `ProbabilityTheory.sampleMean`), and exact unbiasedness
  `𝔼[Ẑ_{β^⋆}] = Z_{β^⋆}`, instantiated on the canonical product space `Measure.pi`.

## Source correspondence

* `mainresults.tex:7-14`: `constWeightSet`, `weightEnum`, `weightSpectrum`, `targetGroundDist`.
* `mainresults.tex:29-47`: `weightEnergy`, `gibbsPartition`, `gibbsDist`,
  `tendsto_gibbsPartition_atTop`, `tendsto_gibbsDist_weightEnergy_atTop`,
  `tendsto_gibbsDist_minEnergy_atTop`.
* `mainresults.tex:69-96, 102-118`: `linearCooling`, `gibbsPartition_zero_eq_two_pow_finrank`,
  `gibbsPartition_telescoping`, `gibbsPartition_ratio_eq_expectation`, `annealedEstimator`,
  `integral_annealedEstimator_eq`, `canonicalAnnealedMeasure`, `integral_canonicalEstimator_eq`.
* `app-theoretical-guarantees.tex:26`: `gibbsPartition_sub_weightEnum_le`,
  `exists_relError_gibbsPartition`.

## Formalization Notes

* `mainresults.tex:43-46`: `lim_{β→∞} p_β(x) = p(x)` requires `A(ω) > 0` (nonempty ground state);
  when `A(ω) = 0`, `p = 0` everywhere while `p_β` concentrates on minimum-energy codewords.
  Formal counterexample in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2403_05893

open Finset Filter MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ENNReal NNReal Topology

section CodeGibbs

variable {ι : Type*} [Fintype ι]

/-! ### 1. Constant-weight sets, weight enumerators, and weight spectrum -/

/-- The constant-weight subset `C^(ω) = {c ∈ C | w_H(c) = ω}` (`mainresults.tex:7`). -/
@[expose] def constWeightSet (C : LinearCode (ZMod 2) ι) (ω : ℕ) : Set (ι → ZMod 2) :=
  {c | c ∈ C ∧ hammingNorm c = ω}

lemma mem_constWeightSet_iff {C : LinearCode (ZMod 2) ι} {ω : ℕ} {c : ι → ZMod 2} :
    c ∈ constWeightSet C ω ↔ c ∈ C ∧ hammingNorm c = ω := Iff.rfl

/-- Weight enumerator `A(ω) = |C^(ω)|`, backed by `TauCeti`'s `Set.weightDistribution`
(`mainresults.tex:9`). -/
@[expose] noncomputable def weightEnum (C : LinearCode (ZMod 2) ι) (ω : ℕ) : ℕ :=
  (C : Set (ι → ZMod 2)).weightDistribution ω

lemma weightEnum_def (C : LinearCode (ZMod 2) ι) (ω : ℕ) :
    weightEnum C ω = (C : Set (ι → ZMod 2)).weightDistribution ω := rfl

lemma weightEnum_eq_card_subtype (C : LinearCode (ZMod 2) ι) (ω : ℕ) [Fintype ↥C] :
    weightEnum C ω = Fintype.card {c : ↥C // hammingNorm c.1 = ω} := by
  classical
  rw [weightEnum_def, Set.weightDistribution_def, Nat.card_eq_fintype_card]
  refine Fintype.card_congr
    { toFun := fun c ↦ ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      invFun := fun c ↦ ⟨c.1.1, c.1.2, c.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

lemma weightEnum_eq_card_filter (C : LinearCode (ZMod 2) ι) (ω : ℕ) [Fintype ↥C] :
    weightEnum C ω = #(Finset.univ.filter (fun c : ↥C ↦ hammingNorm c.1 = ω)) := by
  classical
  rw [weightEnum_eq_card_subtype, Fintype.card_subtype]

lemma weightEnum_pos_iff (C : LinearCode (ZMod 2) ι) {ω : ℕ} :
    0 < weightEnum C ω ↔ ∃ c ∈ C, hammingNorm c = ω := by
  rw [weightEnum_def, Nat.pos_iff_ne_zero]
  simpa using Set.weightDistribution_ne_zero_iff (Set.toFinite (C : Set (ι → ZMod 2)))

/-- Weight spectrum `S = {0 ≤ ω ≤ n | A(ω) > 0}` of a linear code (`mainresults.tex:11`). -/
@[expose] def weightSpectrum (C : LinearCode (ZMod 2) ι) : Set ℕ :=
  {ω | ω ≤ Fintype.card ι ∧ 0 < weightEnum C ω}

lemma mem_weightSpectrum_iff {C : LinearCode (ZMod 2) ι} {ω : ℕ} :
    ω ∈ weightSpectrum C ↔ ω ≤ Fintype.card ι ∧ 0 < weightEnum C ω := Iff.rfl

lemma mem_weightSpectrum_iff_exists {C : LinearCode (ZMod 2) ι} {ω : ℕ} :
    ω ∈ weightSpectrum C ↔ ∃ c ∈ C, hammingNorm c = ω := by
  rw [mem_weightSpectrum_iff, weightEnum_pos_iff]
  exact ⟨fun h ↦ h.2, fun ⟨c, hc, hwc⟩ ↦
    ⟨hwc ▸ hammingNorm_le_card_fintype, c, hc, hwc⟩⟩

/-- Uniform ground-state distribution `p(x) = (1 / A(ω)) · 1_{C^(ω)}(x)` on `ι → ZMod 2`
(totalized to `0` when `A(ω) = 0`; `mainresults.tex:13`). -/
@[expose] noncomputable def targetGroundDist (C : LinearCode (ZMod 2) ι) (ω : ℕ)
    (x : ι → ZMod 2) : ℝ :=
  (constWeightSet C ω).indicator (fun _ ↦ (weightEnum C ω : ℝ)⁻¹) x

lemma targetGroundDist_def (C : LinearCode (ZMod 2) ι) (ω : ℕ) :
    targetGroundDist C ω =
      (constWeightSet C ω).indicator (fun _ ↦ (weightEnum C ω : ℝ)⁻¹) :=
  rfl

@[simp] lemma targetGroundDist_apply_mem {C : LinearCode (ZMod 2) ι} {ω : ℕ}
    {x : ι → ZMod 2} (hx : x ∈ constWeightSet C ω) :
    targetGroundDist C ω x = (weightEnum C ω : ℝ)⁻¹ :=
  Set.indicator_of_mem hx _

@[simp] lemma targetGroundDist_apply_notMem {C : LinearCode (ZMod 2) ι} {ω : ℕ}
    {x : ι → ZMod 2} (hx : x ∉ constWeightSet C ω) :
    targetGroundDist C ω x = 0 :=
  Set.indicator_of_notMem hx _

/-- When `A(ω) > 0`, `targetGroundDist C ω` is a probability distribution on `ι → ZMod 2`. -/
theorem isProbDist_targetGroundDist [DecidableEq ι] {C : LinearCode (ZMod 2) ι} {ω : ℕ}
    (hpos : 0 < weightEnum C ω) : IsProbDist (targetGroundDist C ω) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ constWeightSet C ω
    · simp [hx]
    · simp [hx]
  · simp only [targetGroundDist_def, Set.indicator_apply]
    have hcard : #(Finset.univ.filter (fun x : ι → ZMod 2 ↦ x ∈ constWeightSet C ω)) =
        weightEnum C ω := by
      rw [weightEnum_eq_card_filter]
      refine Finset.card_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2.1⟩)
        (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun c hc ↦ ?_)
      · rw [Finset.mem_filter] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2⟩
      · rw [Finset.mem_filter] at hc
        exact ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2, hc.2⟩, rfl⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hcard, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne')]

/-! ### 2. Energy function, Gibbs partition function, and Gibbs distribution -/

/-- Constant-weight energy function `E^(ω)(x) = |w_H(x) - ω|` (`mainresults.tex:35`). -/
@[expose] noncomputable def weightEnergy (ω : ℕ) (x : ι → ZMod 2) : ℝ :=
  |(hammingNorm x : ℝ) - (ω : ℝ)|

@[simp] lemma weightEnergy_apply (ω : ℕ) (x : ι → ZMod 2) :
    weightEnergy ω x = |(hammingNorm x : ℝ) - (ω : ℝ)| := rfl

lemma weightEnergy_nonneg (ω : ℕ) (x : ι → ZMod 2) : 0 ≤ weightEnergy ω x :=
  abs_nonneg _

lemma weightEnergy_eq_zero_iff (ω : ℕ) (x : ι → ZMod 2) :
    weightEnergy ω x = 0 ↔ hammingNorm x = ω := by
  rw [weightEnergy_apply, abs_eq_zero, sub_eq_zero, Nat.cast_inj]

lemma weightEnergy_le_card {ω : ℕ} (hω : ω ≤ Fintype.card ι) (x : ι → ZMod 2) :
    weightEnergy ω x ≤ Fintype.card ι := by
  have hx : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype
  rw [weightEnergy_apply, abs_le]
  constructor
  · have : (ω : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hω
    linarith [show (0 : ℝ) ≤ hammingNorm x from Nat.cast_nonneg _]
  · have : (hammingNorm x : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr hx
    linarith [show (0 : ℝ) ≤ (ω : ℝ) from Nat.cast_nonneg _]

/-- Gibbs partition function `Z_β = ∑_{c ∈ C} exp(-β E(c))` (`mainresults.tex:40`). -/
@[expose] noncomputable def gibbsPartition (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) : ℝ :=
  ∑ c ∈ (Set.toFinite (C : Set (ι → ZMod 2))).toFinset, Real.exp (-β * E c)

lemma gibbsPartition_def (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    gibbsPartition C E β =
      ∑ c ∈ (Set.toFinite (C : Set (ι → ZMod 2))).toFinset, Real.exp (-β * E c) := rfl

lemma gibbsPartition_eq_sum_subtype (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ) (β : ℝ)
    [Fintype ↥C] :
    gibbsPartition C E β = ∑ c : ↥C, Real.exp (-β * E c.1) := by
  rw [gibbsPartition_def]
  refine Finset.sum_bij (fun c hc ↦ ⟨c, (Set.Finite.mem_toFinset _).mp hc⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun c _ ↦ ⟨c.1, (Set.Finite.mem_toFinset _).mpr c.2, rfl⟩) (fun _ _ ↦ rfl)

lemma gibbsPartition_pos (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    0 < gibbsPartition C E β := by
  rw [gibbsPartition_def]
  exact Finset.sum_pos' (fun _ _ ↦ (Real.exp_pos _).le)
    ⟨0, (Set.Finite.mem_toFinset _).mpr C.zero_mem, Real.exp_pos _⟩

/-- Gibbs distribution `p_β(x) = (1 / Z_β) exp(-β E(x)) · 1_C(x)` on `ι → ZMod 2`
(`mainresults.tex:31`). -/
@[expose] noncomputable def gibbsDist (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) (x : ι → ZMod 2) : ℝ :=
  (C : Set (ι → ZMod 2)).indicator (fun z ↦ Real.exp (-β * E z) / gibbsPartition C E β) x

lemma gibbsDist_def (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    gibbsDist C E β =
      (C : Set (ι → ZMod 2)).indicator (fun z ↦ Real.exp (-β * E z) / gibbsPartition C E β) :=
  rfl

@[simp] lemma gibbsDist_apply_mem {C : LinearCode (ZMod 2) ι} (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) {x : ι → ZMod 2} (hx : x ∈ C) :
    gibbsDist C E β x = Real.exp (-β * E x) / gibbsPartition C E β :=
  Set.indicator_of_mem hx _

@[simp] lemma gibbsDist_apply_notMem {C : LinearCode (ZMod 2) ι} (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) {x : ι → ZMod 2} (hx : x ∉ C) :
    gibbsDist C E β x = 0 :=
  Set.indicator_of_notMem hx _

/-- Gibbs distribution restricted to codewords `↥C`. -/
@[expose] noncomputable def gibbsCodeDist (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) (c : ↥C) : ℝ :=
  Real.exp (-β * E c.1) / gibbsPartition C E β

lemma gibbsCodeDist_apply (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) (c : ↥C) :
    gibbsCodeDist C E β c = Real.exp (-β * E c.1) / gibbsPartition C E β := rfl

lemma gibbsCodeDist_pos (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) (c : ↥C) : 0 < gibbsCodeDist C E β c :=
  div_pos (Real.exp_pos _) (gibbsPartition_pos C E β)

lemma gibbsDist_coe (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) (c : ↥C) : gibbsDist C E β c.1 = gibbsCodeDist C E β c := by
  simp [gibbsCodeDist_apply, c.2]

theorem isProbDist_gibbsCodeDist (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) [Fintype ↥C] : IsProbDist (gibbsCodeDist C E β) := by
  rw [isProbDist_iff]
  refine ⟨fun c ↦ (gibbsCodeDist_pos C E β c).le, ?_⟩
  simp only [gibbsCodeDist_apply, ← Finset.sum_div, ← gibbsPartition_eq_sum_subtype]
  exact div_self (gibbsPartition_pos C E β).ne'

theorem isProbDist_gibbsDist [DecidableEq ι] (C : LinearCode (ZMod 2) ι)
    (E : (ι → ZMod 2) → ℝ) (β : ℝ) : IsProbDist (gibbsDist C E β) := by
  classical
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ C
    · simp only [gibbsDist_apply_mem _ _ hx]
      exact div_nonneg (Real.exp_pos _).le (gibbsPartition_pos C E β).le
    · simp [hx]
  · simp only [gibbsDist_def, Set.indicator_apply]
    rw [← Finset.sum_filter (s := Finset.univ)]
    have hsum : (∑ x ∈ Finset.univ.filter (· ∈ (C : Set (ι → ZMod 2))),
        Real.exp (-β * E x) / gibbsPartition C E β) =
        ∑ c : ↥C, Real.exp (-β * E c.1) / gibbsPartition C E β := by
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]
    exact (isProbDist_gibbsCodeDist C E β).sum_eq_one

/-- `PMF` associated to `gibbsCodeDist C E β`. -/
@[expose] noncomputable def gibbsCodePMF (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) : PMF ↥C :=
  ⟨fun c ↦ ENNReal.ofReal (gibbsCodeDist C E β c), by
    classical
    have hsum := (isProbDist_gibbsCodeDist C E β).sum_eq_one
    have h1 : (∑ c : ↥C, ENNReal.ofReal (gibbsCodeDist C E β c)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ (gibbsCodeDist_pos C E β c).le), hsum,
        ENNReal.ofReal_one]
    exact h1 ▸ hasSum_fintype _⟩

@[simp] lemma gibbsCodePMF_apply (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℝ) (c : ↥C) :
    gibbsCodePMF C E β c = ENNReal.ofReal (gibbsCodeDist C E β c) := rfl

/-- Bridge from `gibbsCodePMF` to `ProbabilityTheory.normalizedDensityMeasure` against
`Measure.count` on `↥C`. -/
theorem gibbsCodePMF_toMeasure_eq_normalizedDensityMeasure (C : LinearCode (ZMod 2) ι)
    [MeasurableSpace ↥C] [MeasurableSingletonClass ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℝ) :
    (gibbsCodePMF C E β).toMeasure =
      normalizedDensityMeasure Measure.count
        (fun c : ↥C ↦ ENNReal.ofReal (Real.exp (-β * E c.1))) := by
  classical
  let p : ↥C → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (Real.exp (-β * E c.1))
  have hint_eq : ∫⁻ c : ↥C, p c ∂Measure.count = ENNReal.ofReal (gibbsPartition C E β) := by
    rw [lintegral_count, tsum_fintype, gibbsPartition_eq_sum_subtype]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (Real.exp_pos _).le).symm
  ext s hs
  rw [PMF.toMeasure_apply (p := gibbsCodePMF C E β) hs,
    normalizedDensityMeasure_apply _ p hs, hint_eq, ← lintegral_indicator hs, lintegral_count,
    tsum_fintype, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Set.indicator_apply]
  split_ifs with hcs
  · rw [gibbsCodePMF_apply, gibbsCodeDist_apply, div_eq_inv_mul,
      ENNReal.ofReal_mul (inv_nonneg.mpr (gibbsPartition_pos C E β).le),
      ENNReal.ofReal_inv_of_pos (gibbsPartition_pos C E β)]
  · rw [mul_zero]

/-- Expectation of a real-valued function against `(gibbsCodePMF C E β).toMeasure`. -/
lemma integral_gibbsCodePMF (C : LinearCode (ZMod 2) ι) [MeasurableSpace ↥C]
    [MeasurableSingletonClass ↥C] [Fintype ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℝ) (f : ↥C → ℝ) :
    ∫ c, f c ∂(gibbsCodePMF C E β).toMeasure = ∑ c : ↥C, gibbsCodeDist C E β c * f c := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
    gibbsCodePMF_apply, ENNReal.toReal_ofReal (gibbsCodeDist_pos C E β c).le, smul_eq_mul]

/-! ### 3. Zero-temperature (`β → ∞`) limit and non-asymptotic closeness -/

/-- Set of zero-energy codewords `{c ∈ C | E c = 0}`. -/
@[expose] def zeroEnergyCodewords (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ) : Set ↥C :=
  {c | E c.1 = 0}

lemma zeroEnergyCodewords_weightEnergy_card (C : LinearCode (ZMod 2) ι) (ω : ℕ) :
    Nat.card ↥(zeroEnergyCodewords C (weightEnergy ω)) = weightEnum C ω := by
  classical
  rw [Nat.card_eq_fintype_card, weightEnum_eq_card_subtype]
  refine Fintype.card_congr
    { toFun := fun c ↦ ⟨c.1, (weightEnergy_eq_zero_iff ω c.1.1).mp c.2⟩
      invFun := fun c ↦ ⟨c.1, (weightEnergy_eq_zero_iff ω c.1.1).mpr c.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Partition function convergence `lim_{β → ∞} Z_β = #{c ∈ C | E(c) = 0}` for any nonnegative
energy function (`mainresults.tex:47`). -/
theorem tendsto_gibbsPartition_atTop (C : LinearCode (ZMod 2) ι) {E : (ι → ZMod 2) → ℝ}
    (hE : ∀ c ∈ C, 0 ≤ E c) :
    Tendsto (fun β ↦ gibbsPartition C E β) atTop
      (𝓝 (Nat.card ↥(zeroEnergyCodewords C E) : ℝ)) := by
  classical
  have hcard : (Nat.card ↥(zeroEnergyCodewords C E) : ℝ) =
      ∑ c : ↥C, if E c.1 = 0 then (1 : ℝ) else 0 := by
    rw [Nat.card_eq_fintype_card, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
    rfl
  rw [hcard]
  simp only [gibbsPartition_eq_sum_subtype]
  refine tendsto_finsetSum Finset.univ fun c _ ↦ ?_
  by_cases hc : E c.1 = 0
  · simp [hc]
  · have hc_pos : 0 < E c.1 := lt_of_le_of_ne (hE c.1 c.2) (Ne.symm hc)
    simp only [hc, ↓reduceIte]
    have hlim : Tendsto (fun β : ℝ ↦ -β * E c.1) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_mul_const hc_pos
    exact Real.tendsto_exp_atBot.comp hlim

/-- Specialization of `tendsto_gibbsPartition_atTop` to `weightEnergy ω`: `Z_β → A(ω)`
(`mainresults.tex:47`). -/
theorem tendsto_gibbsPartition_weightEnergy_atTop (C : LinearCode (ZMod 2) ι) (ω : ℕ) :
    Tendsto (fun β ↦ gibbsPartition C (weightEnergy ω) β) atTop (𝓝 (weightEnum C ω : ℝ)) := by
  rw [← zeroEnergyCodewords_weightEnergy_card C ω]
  exact tendsto_gibbsPartition_atTop C fun c _ ↦ weightEnergy_nonneg ω c

/-- Convergence of the Gibbs distribution `p_β(x) → p(x)` whenever `A(ω) > 0` (`ω ∈ S`;
`eq:limit`, `mainresults.tex:43-46`). -/
theorem tendsto_gibbsDist_weightEnergy_atTop {C : LinearCode (ZMod 2) ι} {ω : ℕ}
    (hpos : 0 < weightEnum C ω) (x : ι → ZMod 2) :
    Tendsto (fun β ↦ gibbsDist C (weightEnergy ω) β x) atTop
      (𝓝 (targetGroundDist C ω x)) := by
  classical
  by_cases hxC : x ∈ C
  · have hZ := tendsto_gibbsPartition_weightEnergy_atTop C ω
    have hZ0 : (weightEnum C ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    by_cases hxw : hammingNorm x = ω
    · have hmem : x ∈ constWeightSet C ω := ⟨hxC, hxw⟩
      have hterm : (fun β : ℝ ↦ gibbsDist C (weightEnergy ω) β x) =
          fun β ↦ (gibbsPartition C (weightEnergy ω) β)⁻¹ := by
        ext β; simp [hxC, weightEnergy_apply, hxw]
      rw [hterm, targetGroundDist_apply_mem hmem]
      exact hZ.inv₀ hZ0
    · have hnmem : x ∉ constWeightSet C ω := fun h ↦ hxw h.2
      have hEpos : 0 < weightEnergy ω x := lt_of_le_of_ne (weightEnergy_nonneg ω x) fun h ↦
        hxw ((weightEnergy_eq_zero_iff ω x).mp h.symm)
      have hnum : Tendsto (fun β : ℝ ↦ Real.exp (-β * weightEnergy ω x)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hEpos)
      have hterm : (fun β : ℝ ↦ gibbsDist C (weightEnergy ω) β x) =
          (fun β ↦ Real.exp (-β * weightEnergy ω x)) /
            fun β ↦ gibbsPartition C (weightEnergy ω) β := by
        ext β; simp [hxC]
      rw [hterm, targetGroundDist_apply_notMem hnmem]
      simpa [zero_div] using hnum.div hZ hZ0
  · have hnmem : x ∉ constWeightSet C ω := fun h ↦ hxC h.1
    simp [hxC, hnmem]

/-- General minimum-energy ground-state convergence for any energy `E`: `p_β` concentrates
uniformly on `{c ∈ C | E(c) = E_min}` as `β → ∞`. -/
theorem tendsto_gibbsDist_minEnergy_atTop (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (x : ι → ZMod 2) :
    let S := (Set.toFinite (C : Set (ι → ZMod 2))).toFinset
    let E₀ : ℝ := S.inf' ⟨0, (Set.Finite.mem_toFinset _).mpr C.zero_mem⟩ E
    let M : ℕ := Nat.card {c : ↥C // E c.1 = E₀}
    Tendsto (fun β ↦ gibbsDist C E β x) atTop
      (𝓝 ({z : ι → ZMod 2 | z ∈ C ∧ E z = E₀}.indicator (fun _ ↦ (M : ℝ)⁻¹) x)) := by
  classical
  dsimp only
  set S := (Set.toFinite (C : Set (ι → ZMod 2))).toFinset
  set E₀ : ℝ := S.inf' ⟨0, (Set.Finite.mem_toFinset _).mpr C.zero_mem⟩ E
  set M : ℕ := Nat.card {c : ↥C // E c.1 = E₀}
  have hE_ge : ∀ c : ↥C, 0 ≤ E c.1 - E₀ := fun c ↦
    sub_nonneg.mpr (Finset.inf'_le E ((Set.Finite.mem_toFinset _).mpr c.2))
  obtain ⟨c₀, hc₀_mem, hc₀⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, (Set.Finite.mem_toFinset _).mpr C.zero_mem⟩ E
  have hc₀C : c₀ ∈ C := (Set.Finite.mem_toFinset _).mp hc₀_mem
  have hMpos : 0 < M := by
    rw [show M = Fintype.card {c : ↥C // E c.1 = E₀} from Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨⟨c₀, hc₀C⟩, hc₀.symm⟩⟩
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hZ_lim : Tendsto (fun β ↦ gibbsPartition C (fun z ↦ E z - E₀) β) atTop (𝓝 (M : ℝ)) := by
    have hcard : Nat.card ↥(zeroEnergyCodewords C (fun z ↦ E z - E₀)) = M := by
      rw [Nat.card_eq_fintype_card,
        show M = Fintype.card {c : ↥C // E c.1 = E₀} from Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun c ↦ ⟨c.1, sub_eq_zero.mp c.2⟩
          invFun := fun c ↦ ⟨c.1, sub_eq_zero.mpr c.2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← hcard]
    exact tendsto_gibbsPartition_atTop C fun c hc ↦ hE_ge ⟨c, hc⟩
  by_cases hxC : x ∈ C
  · have hrewrite : ∀ β : ℝ, gibbsDist C E β x =
        Real.exp (-β * (E x - E₀)) / gibbsPartition C (fun z ↦ E z - E₀) β := fun β ↦ by
      simp only [gibbsDist_apply_mem _ _ hxC, gibbsPartition_eq_sum_subtype]
      have h1 : Real.exp (-β * E x) / ∑ c : ↥C, Real.exp (-β * E c.1) =
          (Real.exp (β * E₀) * Real.exp (-β * E x)) /
            (Real.exp (β * E₀) * ∑ c : ↥C, Real.exp (-β * E c.1)) := by
        rw [mul_div_mul_left _ _ (Real.exp_pos (β * E₀)).ne']
      rw [h1, ← Real.exp_add, Finset.mul_sum]
      congr 1
      · congr 1; ring
      · refine Finset.sum_congr rfl fun c _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have hrew : (fun β ↦ gibbsDist C E β x) =
        fun β ↦ Real.exp (-β * (E x - E₀)) / gibbsPartition C (fun z ↦ E z - E₀) β :=
      funext hrewrite
    rw [hrew]
    by_cases hxE : E x = E₀
    · have hmem : x ∈ {z : ι → ZMod 2 | z ∈ C ∧ E z = E₀} := ⟨hxC, hxE⟩
      rw [Set.indicator_of_mem hmem]
      simp only [hxE, sub_self, mul_zero, Real.exp_zero, one_div]
      exact hZ_lim.inv₀ hM0
    · have hpos_diff : 0 < E x - E₀ :=
        lt_of_le_of_ne (hE_ge ⟨x, hxC⟩) (fun h ↦ hxE (sub_eq_zero.mp h.symm))
      have hnmem : x ∉ {z : ι → ZMod 2 | z ∈ C ∧ E z = E₀} := fun h ↦ hxE h.2
      rw [Set.indicator_of_notMem hnmem]
      have hnum : Tendsto (fun β : ℝ ↦ Real.exp (-β * (E x - E₀))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hpos_diff)
      have hdiv :
          (fun β ↦ Real.exp (-β * (E x - E₀)) / gibbsPartition C (fun z ↦ E z - E₀) β) =
            (fun β ↦ Real.exp (-β * (E x - E₀))) /
              fun β ↦ gibbsPartition C (fun z ↦ E z - E₀) β := rfl
      rw [hdiv]
      simpa [zero_div] using hnum.div hZ_lim hM0
  · have hnmem : x ∉ {z : ι → ZMod 2 | z ∈ C ∧ E z = E₀} := fun h ↦ hxC h.1
    simp [hxC, hnmem]

/-- Non-asymptotic closeness bound for `weightEnergy ω` (`app-theoretical-guarantees.tex:26`):
for all `β ≥ 0`, `0 ≤ Z_β - A(ω) ≤ (|C| - A(ω)) · exp(-β)`. -/
theorem gibbsPartition_sub_weightEnum_le (C : LinearCode (ZMod 2) ι) (ω : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) :
    0 ≤ gibbsPartition C (weightEnergy ω) β - (weightEnum C ω : ℝ) ∧
      gibbsPartition C (weightEnergy ω) β - (weightEnum C ω : ℝ) ≤
        ((Nat.card ↥C - weightEnum C ω : ℕ) : ℝ) * Real.exp (-β) := by
  classical
  let Aset : Finset ↥C := Finset.univ.filter (fun c : ↥C ↦ hammingNorm c.1 = ω)
  have hAcard : #Aset = weightEnum C ω := (weightEnum_eq_card_filter C ω).symm
  have hpart : gibbsPartition C (weightEnergy ω) β =
      ∑ c ∈ Aset, Real.exp (-β * weightEnergy ω c.1) +
        ∑ c ∈ Asetᶜ, Real.exp (-β * weightEnergy ω c.1) := by
    rw [gibbsPartition_eq_sum_subtype, Finset.sum_add_sum_compl]
  have hsumA : ∑ c ∈ Aset, Real.exp (-β * weightEnergy ω c.1) = (weightEnum C ω : ℝ) := by
    have : ∀ c ∈ Aset, Real.exp (-β * weightEnergy ω c.1) = 1 := fun c hc ↦ by
      have hwc : hammingNorm c.1 = ω := (Finset.mem_filter.mp hc).2
      simp [weightEnergy_apply, hwc]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, hAcard]
  have hdiff : gibbsPartition C (weightEnergy ω) β - (weightEnum C ω : ℝ) =
      ∑ c ∈ Asetᶜ, Real.exp (-β * weightEnergy ω c.1) := by
    linarith [hpart, hsumA]
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le, ?_⟩
  have hterm : ∀ c ∈ Asetᶜ, Real.exp (-β * weightEnergy ω c.1) ≤ Real.exp (-β) := fun c hc ↦ by
    have hne : hammingNorm c.1 ≠ ω := fun h ↦
      (Finset.mem_compl.mp hc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hge : (1 : ℝ) ≤ weightEnergy ω c.1 := by
      rw [weightEnergy_apply]
      have h1 : hammingNorm c.1 + 1 ≤ ω ∨ ω + 1 ≤ hammingNorm c.1 := by omega
      rcases h1 with hlt | hgt
      · have : (hammingNorm c.1 : ℝ) + 1 ≤ ω := by exact_mod_cast hlt
        exact (by linarith : (1 : ℝ) ≤ -((hammingNorm c.1 : ℝ) - ω)).trans (neg_le_abs _)
      · have : (ω : ℝ) + 1 ≤ hammingNorm c.1 := by exact_mod_cast hgt
        exact (by linarith : (1 : ℝ) ≤ (hammingNorm c.1 : ℝ) - ω).trans (le_abs_self _)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hcomp_card : #Asetᶜ = Nat.card ↥C - weightEnum C ω := by
    rw [Nat.card_eq_fintype_card, Finset.card_compl, hAcard]
  calc ∑ c ∈ Asetᶜ, Real.exp (-β * weightEnergy ω c.1)
      ≤ ∑ _ ∈ Asetᶜ, Real.exp (-β) := Finset.sum_le_sum hterm
    _ = (#Asetᶜ : ℝ) * Real.exp (-β) := by simp
    _ = ((Nat.card ↥C - weightEnum C ω : ℕ) : ℝ) * Real.exp (-β) := by rw [hcomp_card]

/-- Relative multiplicative error form `Z_β = (1 + δ) A(ω)` with `0 ≤ δ ≤ 2^n exp(-β)` when
`A(ω) > 0` (`app-theoretical-guarantees.tex:26`). -/
theorem exists_relError_gibbsPartition {C : LinearCode (ZMod 2) ι} {ω : ℕ}
    (hpos : 0 < weightEnum C ω) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ ≤ (2 ^ Fintype.card ι : ℝ) * Real.exp (-β) ∧
      gibbsPartition C (weightEnergy ω) β = (1 + δ) * (weightEnum C ω : ℝ) := by
  classical
  let δ := (gibbsPartition C (weightEnergy ω) β - (weightEnum C ω : ℝ)) / (weightEnum C ω : ℝ)
  have hApos : (0 : ℝ) < (weightEnum C ω : ℝ) := Nat.cast_pos.mpr hpos
  have h1A : (1 : ℝ) ≤ (weightEnum C ω : ℝ) := by exact_mod_cast hpos
  have hbd := gibbsPartition_sub_weightEnum_le C ω hβ
  have hC_le : Nat.card ↥C ≤ 2 ^ Fintype.card ι := by
    have hnat : Nat.card ↥C ≤ Nat.card (ι → ZMod 2) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    simp_rw [Nat.card_eq_fintype_card] at hnat ⊢
    rw [Fintype.card_fun, ZMod.card] at hnat
    exact hnat
  have hsub_le : ((Nat.card ↥C - weightEnum C ω : ℕ) : ℝ) ≤ (2 ^ Fintype.card ι : ℝ) := by
    exact_mod_cast (Nat.sub_le (Nat.card ↥C) (weightEnum C ω)).trans hC_le
  refine ⟨δ, div_nonneg hbd.1 hApos.le, ?_, ?_⟩
  · calc δ ≤ ((Nat.card ↥C - weightEnum C ω : ℕ) : ℝ) * Real.exp (-β) / (weightEnum C ω : ℝ) :=
        div_le_div_of_nonneg_right hbd.2 hApos.le
      _ ≤ ((Nat.card ↥C - weightEnum C ω : ℕ) : ℝ) * Real.exp (-β) :=
        div_le_self (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) h1A
      _ ≤ (2 ^ Fintype.card ι : ℝ) * Real.exp (-β) :=
        mul_le_mul_of_nonneg_right hsub_le (Real.exp_pos _).le
  · dsimp [δ]; field_simp [hApos.ne']; ring

/-! ### 4. Cooling schedule, telescoping product, and estimator unbiasedness -/

/-- At inverse temperature `β = 0`, `Z_0 = |C| = 2 ^ k` (`mainresults.tex:78`). -/
theorem gibbsPartition_zero_eq_card (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ) :
    gibbsPartition C E 0 = (Nat.card ↥C : ℝ) := by
  classical
  rw [gibbsPartition_eq_sum_subtype, Nat.card_eq_fintype_card]
  simp

theorem gibbsPartition_zero_eq_two_pow_finrank (C : LinearCode (ZMod 2) ι)
    (E : (ι → ZMod 2) → ℝ) :
    gibbsPartition C E 0 = (2 : ℝ) ^ Module.finrank (ZMod 2) C := by
  have : Module.Finite (ZMod 2) ↥C := Module.finite_iff_finite.mpr inferInstance
  have hcard : Nat.card ↥C = 2 ^ Module.finrank (ZMod 2) C := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [gibbsPartition_zero_eq_card, hcard, Nat.cast_pow, Nat.cast_ofNat]

/-- Telescoping partition product `Z_{β_ℓ} = Z_{β_0} · ∏_{i=1}^ℓ (Z_{β_i} / Z_{β_{i-1}})`
(`eq:zbstar`, `mainresults.tex:76`). -/
theorem gibbsPartition_telescoping (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℕ → ℝ) (ℓ : ℕ) :
    gibbsPartition C E (β ℓ) = gibbsPartition C E (β 0) *
      ∏ i : Fin ℓ, gibbsPartition C E (β (i.1 + 1)) / gibbsPartition C E (β i.1) := by
  induction ℓ with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ← ih]
    have hpos : gibbsPartition C E (β k) ≠ 0 := (gibbsPartition_pos C E (β k)).ne'
    exact (mul_div_cancel₀ _ hpos).symm

/-- Ratio expectation identity `Z_{β₂} / Z_{β₁} = 𝔼_{c ~ p_{β₁}}[exp((β₁ - β₂) E(c))]`
(`eq:expectation`, `mainresults.tex:82`). -/
theorem gibbsPartition_ratio_eq_expectation (C : LinearCode (ZMod 2) ι) [MeasurableSpace ↥C]
    [MeasurableSingletonClass ↥C] (E : (ι → ZMod 2) → ℝ) (β₁ β₂ : ℝ) :
    gibbsPartition C E β₂ / gibbsPartition C E β₁ =
      ∫ c : ↥C, Real.exp ((β₁ - β₂) * E c.1) ∂(gibbsCodePMF C E β₁).toMeasure := by
  classical
  rw [integral_gibbsCodePMF]
  have hrhs : ∑ c : ↥C, gibbsCodeDist C E β₁ c * Real.exp ((β₁ - β₂) * E c.1) =
      (gibbsPartition C E β₁)⁻¹ * ∑ c : ↥C, Real.exp (-β₂ * E c.1) := by
    simp only [gibbsCodeDist_apply, div_eq_inv_mul, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hrhs, mul_comm, ← div_eq_mul_inv, gibbsPartition_eq_sum_subtype]

end CodeGibbs

section CoolingHelpers

/-- Linear cooling schedule `β_i = i / n` with step `1 / n` (`mainresults.tex:69-73`). -/
@[expose] noncomputable def linearCooling (n i : ℕ) : ℝ :=
  (i : ℝ) / (n : ℝ)

@[simp] lemma linearCooling_zero (n : ℕ) : linearCooling n 0 = 0 := by
  simp [linearCooling]

lemma linearCooling_succ_sub (n i : ℕ) :
    linearCooling n (i + 1) - linearCooling n i = (n : ℝ)⁻¹ := by
  simp [linearCooling, Nat.cast_add, div_eq_mul_inv]; ring

lemma linearCooling_strictMono {n : ℕ} (hn : 0 < n) : StrictMono (linearCooling n) := by
  intro i j hij
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hn)

/-- Annealed partition estimator `Ẑ_{β^⋆} = |C| · ∏_{i=1}^ℓ Y_i` (`eq:estimate`,
`mainresults.tex:94`), where `Y_i = sampleMean (x i)` (`ProbabilityTheory.sampleMean`). -/
@[expose] noncomputable def annealedEstimator {ι : Type*} (C : LinearCode (ZMod 2) ι) (ℓ t : ℕ)
    (x : Fin ℓ → Fin t → ℝ) : ℝ :=
  (Nat.card ↥C : ℝ) * ∏ i : Fin ℓ, sampleMean (x i)

lemma annealedEstimator_def {ι : Type*} (C : LinearCode (ZMod 2) ι) (ℓ t : ℕ)
    (x : Fin ℓ → Fin t → ℝ) :
    annealedEstimator C ℓ t x = (Nat.card ↥C : ℝ) * ∏ i : Fin ℓ, sampleMean (x i) := rfl

end CoolingHelpers

section AnnealedUnbiasedness

variable {ι : Type*} [Fintype ι]

/-- Exact unbiasedness of the annealed estimator (`mainresults.tex:96`) on any probability space
with jointly independent step samples `X_{i,j}` having mean `Z_{β_i} / Z_{β_{i-1}}`. -/
theorem integral_annealedEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : LinearCode (ZMod 2) ι) (E : (ι → ZMod 2) → ℝ)
    (β : ℕ → ℝ) (hβ0 : β 0 = 0) (ℓ t : ℕ) (ht : 1 ≤ t)
    {X : Fin ℓ → Fin t → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry X) P)
    (hint : ∀ i j, Integrable (X i j) P)
    (hmean : ∀ i : Fin ℓ, ∀ j : Fin t,
      ∫ ω, X i j ω ∂P = gibbsPartition C E (β (i.1 + 1)) / gibbsPartition C E (β i.1)) :
    Integrable (fun ω ↦ annealedEstimator C ℓ t (fun i j ↦ X i j ω)) P ∧
      ∫ ω, annealedEstimator C ℓ t (fun i j ↦ X i j ω) ∂P = gibbsPartition C E (β ℓ) := by
  classical
  let Y : Fin ℓ → Ω → ℝ := fun i ω ↦ sampleMean (fun j ↦ X i j ω)
  have hY_eq : ∀ i : Fin ℓ, Y i = fun ω ↦ (∑ j : Fin t, X i j ω) / (t : ℝ) := fun i ↦ by
    ext ω; simp [Y, sampleMean_apply]
  have hY_int : ∀ i : Fin ℓ, Integrable (Y i) P := fun i ↦ by
    rw [hY_eq i]
    exact (integrable_finsetSum Finset.univ fun j _ ↦ hint i j).div_const (t : ℝ)
  have hY_mean : ∀ i : Fin ℓ,
      ∫ ω, Y i ω ∂P = gibbsPartition C E (β (i.1 + 1)) / gibbsPartition C E (β i.1) := by
    intro i
    rw [hY_eq i, integral_div, integral_finsetSum Finset.univ fun j _ ↦ hint i j]
    simp_rw [hmean i]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  have hblock_indep : ∀ (i : Fin ℓ) (s : Finset (Fin ℓ)), i ∉ s →
      Y i ⟂ᵢ[P] (fun ω ↦ ∏ k ∈ s, Y k ω) := by
    intro i s his
    let S : Finset (Fin ℓ × Fin t) := Finset.univ.image (i, ·)
    let T : Finset (Fin ℓ × Fin t) := s.biUnion fun k ↦ Finset.univ.image (k, ·)
    have hST : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro p hpS hpT
      rcases Finset.mem_image.mp hpS with ⟨j₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hpT with ⟨k, hk, hmem⟩
      rcases Finset.mem_image.mp hmem with ⟨j₂, _, h⟩
      have hki : k = i := congrArg Prod.fst h
      exact his (hki ▸ hk)
    have hindST := hindep.indepFun_finset₀ S T hST fun p ↦ (hint p.1 p.2).aemeasurable
    let fS : (S → ℝ) → ℝ := fun v ↦
      (t : ℝ)⁻¹ * ∑ j : Fin t, v ⟨(i, j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    let fT : (T → ℝ) → ℝ := fun v ↦ ∏ k : s,
      (t : ℝ)⁻¹ * ∑ j : Fin t, v ⟨(k.1, j), Finset.mem_biUnion.mpr
        ⟨k.1, k.2, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩⟩
    have hfS : Measurable fS :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply _)
    have hfT : Measurable fT := Finset.measurable_prod Finset.univ fun k _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply _)
    have heqS : Y i = fS ∘ (fun ω (p : S) ↦ Function.uncurry X p.1 ω) := by
      ext ω; simp [Y, fS, sampleMean_apply, div_eq_inv_mul]
    have heqT : (fun ω ↦ ∏ k ∈ s, Y k ω) =
        fT ∘ (fun ω (p : T) ↦ Function.uncurry X p.1 ω) := by
      ext ω
      simp only [Function.comp_apply, fT, Y, sampleMean_apply, Fintype.card_fin, div_eq_inv_mul,
        Function.uncurry_apply_pair]
      rw [← Finset.prod_coe_sort s]
    rw [heqS, heqT]
    exact hindST.comp hfS hfT
  have hprod_res : ∀ s : Finset (Fin ℓ),
      Integrable (fun ω ↦ ∏ k ∈ s, Y k ω) P ∧
        ∫ ω, ∏ k ∈ s, Y k ω ∂P = ∏ k ∈ s, ∫ ω, Y k ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨integrable_const 1, by simp [probReal_univ]⟩
    | @insert i s his ih =>
      have hind := hblock_indep i s his
      have hint_mul : Integrable (fun ω ↦ Y i ω * ∏ k ∈ s, Y k ω) P :=
        hind.integrable_mul (hY_int i) ih.1
      have heq_mul : (fun ω ↦ ∏ k ∈ insert i s, Y k ω) =
          fun ω ↦ Y i ω * ∏ k ∈ s, Y k ω := by
        ext ω; rw [Finset.prod_insert his]
      refine ⟨heq_mul ▸ hint_mul, ?_⟩
      simp_rw [heq_mul]
      rw [hind.integral_fun_mul_eq_mul_integral (hY_int i).aestronglyMeasurable
          ih.1.aestronglyMeasurable,
        ih.2, Finset.prod_insert his]
  have hfull := hprod_res Finset.univ
  refine ⟨hfull.1.const_mul _, ?_⟩
  simp only [annealedEstimator_def, integral_const_mul]
  rw [hfull.2]
  simp_rw [hY_mean]
  rw [← gibbsPartition_zero_eq_card C E, ← hβ0]
  exact (gibbsPartition_telescoping C E β ℓ).symm

/-- Canonical joint product probability space `Ω_alg = (Fin ℓ × Fin t) → ↥C` realizing
independent draws across cooling stages and steps in `alg:estimate`. -/
noncomputable def canonicalAnnealedMeasure (C : LinearCode (ZMod 2) ι) [MeasurableSpace ↥C]
    (E : (ι → ZMod 2) → ℝ) (β : ℕ → ℝ) (ℓ t : ℕ) :
    Measure ((Fin ℓ × Fin t) → ↥C) :=
  Measure.pi fun p : Fin ℓ × Fin t ↦ (gibbsCodePMF C E (β p.1.1)).toMeasure

/-- Exact unbiasedness of `alg:estimate` on the canonical product probability space
`canonicalAnnealedMeasure`. -/
theorem integral_canonicalEstimator_eq (C : LinearCode (ZMod 2) ι) [MeasurableSpace ↥C]
    [MeasurableSingletonClass ↥C] (E : (ι → ZMod 2) → ℝ) (β : ℕ → ℝ) (hβ0 : β 0 = 0)
    (ℓ t : ℕ) (ht : 1 ≤ t) :
    let P := canonicalAnnealedMeasure C E β ℓ t
    let X : Fin ℓ → Fin t → ((Fin ℓ × Fin t) → ↥C) → ℝ :=
      fun i j ω ↦ Real.exp ((β i.1 - β (i.1 + 1)) * E (ω (i, j)).1)
    ∫ ω, annealedEstimator C ℓ t (fun i j ↦ X i j ω) ∂P = gibbsPartition C E (β ℓ) := by
  dsimp only
  let μ : Fin ℓ × Fin t → Measure ↥C := fun p ↦ (gibbsCodePMF C E (β p.1.1)).toMeasure
  let P : Measure ((Fin ℓ × Fin t) → ↥C) := Measure.pi μ
  let X : Fin ℓ → Fin t → ((Fin ℓ × Fin t) → ↥C) → ℝ :=
    fun i j ω ↦ Real.exp ((β i.1 - β (i.1 + 1)) * E (ω (i, j)).1)
  have hmeas_step : ∀ p : Fin ℓ × Fin t,
      Measurable (fun c : ↥C ↦ Real.exp ((β p.1.1 - β (p.1.1 + 1)) * E c.1)) :=
    fun _ ↦ measurable_of_finite _
  have hindep : iIndepFun (Function.uncurry X) P :=
    iIndepFun_pi (X := fun (p : Fin ℓ × Fin t) (c : ↥C) ↦
        Real.exp ((β p.1.1 - β (p.1.1 + 1)) * E c.1))
      fun p ↦ (hmeas_step p).aemeasurable
  have hint : ∀ i j, Integrable (X i j) P := fun i j ↦ by
    have hcomp : X i j =
        (fun c : ↥C ↦ Real.exp ((β i.1 - β (i.1 + 1)) * E c.1)) ∘ (Function.eval (i, j)) := rfl
    rw [hcomp]
    exact (measurePreserving_eval μ (i, j)).integrable_comp_of_integrable Integrable.of_finite
  have hmean : ∀ i j, ∫ ω, X i j ω ∂P =
      gibbsPartition C E (β (i.1 + 1)) / gibbsPartition C E (β i.1) := by
    intro i j
    have heval : ∫ ω, X i j ω ∂P =
        ∫ c : ↥C, Real.exp ((β i.1 - β (i.1 + 1)) * E c.1) ∂μ (i, j) := by
      have hsm : StronglyMeasurable
          (fun c : ↥C ↦ Real.exp ((β i.1 - β (i.1 + 1)) * E c.1)) :=
        (measurable_of_finite _).stronglyMeasurable
      have hmap := integral_map_of_stronglyMeasurable (μ := P) (measurable_pi_apply (i, j)) hsm
      rw [← (measurePreserving_eval μ (i, j)).map_eq, hmap]
    rw [heval]
    exact (gibbsPartition_ratio_eq_expectation C E (β i.1) (β (i.1 + 1))).symm
  exact (integral_annealedEstimator_eq C E β hβ0 ℓ t ht hindep hint hmean).2

end AnnealedUnbiasedness

end Papers.arxiv_2403_05893
