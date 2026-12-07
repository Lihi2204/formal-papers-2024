module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Galvan, "Cournot's principle for measure-theoretic probability", arXiv:2410.05228v4
(submitted 2024-10-07, revised 2025-01-27), https://arxiv.org/abs/2410.05228v2. Original paper
copyright (c) 2024 Bruno Galvan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_05228.Defs
import TauCeti.Probability.Moments.Pi

/-!
# Uniqueness of Probability Measures under Cournot's Principle

Weak law of large numbers for empirical relative frequencies, uniqueness of probability measures
governing a practically certain family of events, lower bounds on typicality thresholds and
single-trial non-uniqueness, and intended-domain non-vacuity and boundary situations for Bruno
Galvan's *Cournot's principle for measure-theoretic probability* (`arXiv:2410.05228v4`).

## Main declarations

* `Papers.arxiv_2410_05228.measureReal_pi_relFreq_deviation_le`,
  `Papers.arxiv_2410_05228.measureReal_pi_relFreqSet_ball_ge`,
  `Papers.arxiv_2410_05228.tendsto_measureReal_pi_relFreqSet_of_mem_nhds`,
  `Papers.arxiv_2410_05228.tendsto_measureReal_pi_relFreqSet_Ioo`,
  `Papers.arxiv_2410_05228.eventually_relFreqSet_mem_typicalEvents_Ioo` — Chebyshev weak law of
  large numbers for `relFreq` and `relFreqSet` under finite product probability measures.
* `Papers.arxiv_2410_05228.eq_of_typicalEvents_subset_of_not_disjoint` — main uniqueness theorem
  for probability measures whose typical event classes embed into a non-disjoint family `C n`.
* `Papers.arxiv_2410_05228.eq_of_typicalEvents_eq`,
  `Papers.arxiv_2410_05228.eq_of_typicalEvents_eq_same` — uniqueness of a probability measure from
  its classes of typical events for thresholds in `(1 / 2, 1)`.
* `Papers.arxiv_2410_05228.eq_of_cournotGoverns` — at most one probability measure can govern a
  given practically certain family of events.
* `Papers.arxiv_2410_05228.pos_of_typicalEvents_subset_of_not_disjoint`,
  `Papers.arxiv_2410_05228.half_lt_of_balanced_of_typicalEvents_subset`,
  `Papers.arxiv_2410_05228.not_le_real_and_le_one_sub_of_cournot_threshold`,
  `Papers.arxiv_2410_05228.exists_ne_typicalEvents_union_not_disjoint_single` — threshold lower
  bounds and single-trial non-uniqueness demonstrating the necessity of the product rule.
* `Papers.arxiv_2410_05228.cournotGoverns_bernoulli_half`,
  `Papers.arxiv_2410_05228.gaussianReal_zero_one_Iic_zero`,
  `Papers.arxiv_2410_05228.cournotGoverns_gaussianReal`,
  `Papers.arxiv_2410_05228.exists_two_practicallyCertainFamilies_same_measure`,
  `Papers.arxiv_2410_05228.exists_practicallyCertainFamily_no_governing_measure` — concrete
  discrete and continuous non-vacuity witnesses and examples of the remaining two situations.

## Source correspondence

* Section 2.1, Theorem 1 (lines 251–266):
  `measureReal_pi_relFreq_deviation_le` through `eventually_relFreqSet_mem_typicalEvents_Ioo` and
  `eq_of_typicalEvents_subset_of_not_disjoint` (Theorem 1).
* Section 2.1, Corollary 1 (lines 270–278):
  `eq_of_typicalEvents_eq` (Corollary 1) and `eq_of_typicalEvents_eq_same`.
* Section 4 (lines 356–376):
  `pos_of_typicalEvents_subset_of_not_disjoint`,
  `half_lt_of_balanced_of_typicalEvents_subset`,
  `not_le_real_and_le_one_sub_of_cournot_threshold`, and
  `exists_ne_typicalEvents_union_not_disjoint_single`.
* Section 5, Proposition 1 (lines 389–403):
  `eq_of_cournotGoverns` (Proposition 1), `exists_two_practicallyCertainFamilies_same_measure`, and
  `exists_practicallyCertainFamily_no_governing_measure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2410_05228

/-! ### Weak Law of Large Numbers for `relFreq` and `relFreqSet` -/

/-- Chebyshev weak law of large numbers for the empirical relative frequency `relFreq A n` of a
measurable event `A` under the `n`-fold product probability measure (`1 ≤ n`). -/
theorem measureReal_pi_relFreq_deviation_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n ↦ P).real { ω | ε ≤ |relFreq A n ω - P.real A| } ≤
      1 / 4 / (n * ε ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let f : Ω → ℝ := A.indicator (1 : Ω → ℝ)
  have hfm : AEMeasurable f P := (measurable_const.indicator hA).aemeasurable
  have hf01 : ∀ᵐ x ∂P, f x ∈ Set.Icc (0 : ℝ) 1 := ae_of_all _ fun x ↦ by
    classical
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hdev := TauCeti.measureReal_pi_deviation_le (ι := Fin n) hfm hf01 hε
  simpa [f, Fintype.card_fin, relFreq_apply, integral_indicator_one hA] using hdev

/-- Lower bound on the product probability that the empirical relative frequency of a measurable
event `A` lies in the `ε`-ball around `P.real A` (`1 ≤ n`). -/
theorem measureReal_pi_relFreqSet_ball_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    1 - 1 / 4 / (n * ε ^ 2) ≤
      (Measure.pi fun _ : Fin n ↦ P).real (relFreqSet A n (Metric.ball (P.real A) ε)) := by
  let μ : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
  let S : Set (Fin n → Ω) := relFreqSet A n (Metric.ball (P.real A) ε)
  have hS : MeasurableSet S := measurableSet_relFreqSet hA measurableSet_ball
  have hcompl : Sᶜ = { ω | ε ≤ |relFreq A n ω - P.real A| } := by
    ext ω
    simp [S, mem_relFreqSet_iff, Metric.mem_ball, Real.dist_eq]
  have hsub : μ.real S = 1 - μ.real { ω | ε ≤ |relFreq A n ω - P.real A| } := by
    have hc := probReal_compl_eq_one_sub (μ := μ) hS
    rw [hcompl] at hc
    linarith
  have hdev : μ.real { ω | ε ≤ |relFreq A n ω - P.real A| } ≤ 1 / 4 / (n * ε ^ 2) :=
    measureReal_pi_relFreq_deviation_le hA hn hε
  rw [show (Measure.pi fun _ : Fin n ↦ P).real (relFreqSet A n (Metric.ball (P.real A) ε)) =
    μ.real S from rfl, hsub]
  linarith

/-- For any measurable neighborhood `I` of `P.real A`, the product probability of the frequency
event `relFreqSet A n I` converges to `1` as `n → ∞`. -/
theorem tendsto_measureReal_pi_relFreqSet_of_mem_nhds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {I : Set ℝ} (hI : MeasurableSet I) (hmem : I ∈ 𝓝 (P.real A)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P).real (relFreqSet A n I)) atTop (𝓝 1) := by
  rcases Metric.mem_nhds_iff.mp hmem with ⟨ε, hε, hball⟩
  have hlow : Tendsto (fun n : ℕ ↦ 1 - 1 / 4 / ((n : ℝ) * ε ^ 2)) atTop (𝓝 1) := by
    have hmul : Tendsto (fun n : ℕ ↦ (n : ℝ) * ε ^ 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hε)
    have hdiv : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) / ((n : ℝ) * ε ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hmul
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    let μ : Measure (Fin n → Ω) := Measure.pi fun _ : Fin n ↦ P
    have hS : MeasurableSet (relFreqSet A n I) := measurableSet_relFreqSet hA hI
    have hcompl_eq : μ.real (relFreqSet A n I) = 1 - μ.real (relFreqSet A n I)ᶜ := by
      have hc := probReal_compl_eq_one_sub (μ := μ) hS
      linarith
    have hsub : (relFreqSet A n I)ᶜ ⊆ { ω | ε ≤ |relFreq A n ω - P.real A| } := by
      intro ω hω
      simp only [Set.mem_compl_iff, mem_relFreqSet_iff] at hω
      have hnot : relFreq A n ω ∉ Metric.ball (P.real A) ε := fun hm ↦ hω (hball hm)
      simpa [Metric.mem_ball, Real.dist_eq] using hnot
    have hle : μ.real (relFreqSet A n I)ᶜ ≤ 1 / 4 / (n * ε ^ 2) :=
      (measureReal_mono hsub).trans (measureReal_pi_relFreq_deviation_le hA hn hε)
    change 1 - 1 / 4 / ((n : ℝ) * ε ^ 2) ≤ μ.real (relFreqSet A n I)
    dsimp [μ] at hcompl_eq hle
    linarith
  · exact Eventually.of_forall fun n ↦ measureReal_le_one

/-- For any open interval `Set.Ioo a b` containing `P.real A`, the product probability of
`relFreqSet A n (Set.Ioo a b)` converges to `1` as `n → ∞`. -/
theorem tendsto_measureReal_pi_relFreqSet_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {a b : ℝ} (hab : P.real A ∈ Set.Ioo a b) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ P).real (relFreqSet A n (Set.Ioo a b)))
      atTop (𝓝 1) :=
  tendsto_measureReal_pi_relFreqSet_of_mem_nhds hA measurableSet_Ioo (isOpen_Ioo.mem_nhds hab)

/-- For any open interval `Set.Ioo a b` containing `P.real A` and any threshold `δ < 1`, the
frequency event `relFreqSet A n (Set.Ioo a b)` is eventually `δ`-typical under `P^n`. -/
theorem eventually_relFreqSet_mem_typicalEvents_Ioo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A)
    {a b : ℝ} (hab : P.real A ∈ Set.Ioo a b) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ n in atTop,
      relFreqSet A n (Set.Ioo a b) ∈ typicalEvents (Measure.pi fun _ : Fin n ↦ P) δ := by
  filter_upwards [(tendsto_measureReal_pi_relFreqSet_Ioo hA hab).eventually (Ioi_mem_nhds hδ)]
    with n hn
  exact mem_typicalEvents_iff.mpr ⟨measurableSet_relFreqSet hA measurableSet_Ioo, hn.le⟩

/-! ### Main Uniqueness Theorems -/

/-- If `C n` contains no disjoint pairs for all `1 ≤ n` and contains both `δ₁`-typical events
of `P₁^n` and `δ₂`-typical events of `P₂^n` for some `δ₁, δ₂ < 1`, then `P₁ = P₂`. -/
theorem eq_of_typicalEvents_subset_of_not_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {C : (n : ℕ) → Set (Set (Fin n → Ω))}
    (hC : ∀ n, 1 ≤ n → ∀ A ∈ C n, ∀ B ∈ C n, ¬ Disjoint A B)
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ < 1) (hδ₂ : δ₂ < 1)
    (hsub : ∀ n, 1 ≤ n →
      typicalEvents (Measure.pi fun _ : Fin n ↦ P₁) δ₁ ∪
        typicalEvents (Measure.pi fun _ : Fin n ↦ P₂) δ₂ ⊆ C n) :
    P₁ = P₂ := by
  ext A hA
  rw [← measureReal_eq_measureReal_iff]
  by_contra hne
  let ε : ℝ := |P₁.real A - P₂.real A| / 2
  have hε : 0 < ε := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) two_pos
  let I₁ : Set ℝ := Set.Ioo (P₁.real A - ε) (P₁.real A + ε)
  let I₂ : Set ℝ := Set.Ioo (P₂.real A - ε) (P₂.real A + ε)
  have hI₁ : P₁.real A ∈ I₁ := ⟨by linarith, by linarith⟩
  have hI₂ : P₂.real A ∈ I₂ := ⟨by linarith, by linarith⟩
  have hdisj : Disjoint I₁ I₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have h1 : |x - P₁.real A| < ε := abs_lt.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
    have h2 : |x - P₂.real A| < ε := abs_lt.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
    have htri : |P₁.real A - P₂.real A| ≤ |x - P₁.real A| + |x - P₂.real A| := by
      have hsub_eq : P₁.real A - P₂.real A = (x - P₂.real A) - (x - P₁.real A) := by ring
      rw [hsub_eq]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    linarith [show 2 * ε = |P₁.real A - P₂.real A| by dsimp [ε]; ring]
  have hev₁ := eventually_relFreqSet_mem_typicalEvents_Ioo hA hI₁ hδ₁
  have hev₂ := eventually_relFreqSet_mem_typicalEvents_Ioo hA hI₂ hδ₂
  obtain ⟨n, hn, hmem₁, hmem₂⟩ :=
    ((eventually_ge_atTop 1).and (hev₁.and hev₂)).exists
  have hC₁ : relFreqSet A n I₁ ∈ C n := hsub n hn (Set.mem_union_left _ hmem₁)
  have hC₂ : relFreqSet A n I₂ ∈ C n := hsub n hn (Set.mem_union_right _ hmem₂)
  exact hC n hn _ hC₁ _ hC₂ (disjoint_relFreqSet hdisj)

/-- Two probability measures whose `n`-fold typical event classes agree for all `1 ≤ n` at
thresholds `δ₁, δ₂ ∈ (1 / 2, 1)` must be equal. -/
theorem eq_of_typicalEvents_eq {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hδ₂ : δ₂ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (heq : ∀ n, 1 ≤ n →
      typicalEvents (Measure.pi fun _ : Fin n ↦ P₁) δ₁ =
        typicalEvents (Measure.pi fun _ : Fin n ↦ P₂) δ₂) :
    P₁ = P₂ := by
  refine eq_of_typicalEvents_subset_of_not_disjoint
    (C := fun n ↦ typicalEvents (Measure.pi fun _ : Fin n ↦ P₁) δ₁) ?_ hδ₁.2 hδ₂.2 ?_
  · intro n _ A hA B hB
    exact not_disjoint_of_mem_typicalEvents hδ₁.1 hA hB
  · intro n hn
    rw [heq n hn, Set.union_self]

/-- Two probability measures whose `n`-fold `δ`-typical event classes agree for all `1 ≤ n` at
a fixed threshold `δ ∈ (1 / 2, 1)` must be equal. -/
theorem eq_of_typicalEvents_eq_same {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    (heq : ∀ n, 1 ≤ n →
      typicalEvents (Measure.pi fun _ : Fin n ↦ P₁) δ =
        typicalEvents (Measure.pi fun _ : Fin n ↦ P₂) δ) :
    P₁ = P₂ :=
  eq_of_typicalEvents_eq hδ hδ heq

/-- At most one probability measure can govern a given practically certain family `C`. -/
theorem eq_of_cournotGoverns {Ω : Type*} [MeasurableSpace Ω]
    {P₁ P₂ : Measure Ω} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {C : (n : ℕ) → Set (Set (Fin n → Ω))} (hC : IsPracticallyCertainFamily C)
    (h₁ : CournotGoverns P₁ C) (h₂ : CournotGoverns P₂ C) :
    P₁ = P₂ := by
  rcases cournotGoverns_iff.mp h₁ with ⟨δ₁, hδ₁, hsub₁⟩
  rcases cournotGoverns_iff.mp h₂ with ⟨δ₂, hδ₂, hsub₂⟩
  exact eq_of_typicalEvents_subset_of_not_disjoint
    (fun _ hn _ hA _ hB ↦ hC.not_disjoint hn hA hB) hδ₁ hδ₂
    (fun n hn ↦ Set.union_subset (hsub₁ n hn) (hsub₂ n hn))

/-! ### Threshold Lower Bounds and Single-Trial Non-Uniqueness -/

/-- If the single-trial `δ`-typical events of a probability measure `P` embed into a non-disjoint
class `C 1`, then `0 < δ`. -/
theorem pos_of_typicalEvents_subset_of_not_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : (n : ℕ) → Set (Set (Fin n → Ω))}
    (hC : ∀ A ∈ C 1, ∀ B ∈ C 1, ¬ Disjoint A B) {δ : ℝ}
    (hsub : typicalEvents (Measure.pi fun _ : Fin 1 ↦ P) δ ⊆ C 1) :
    0 < δ := by
  by_contra hle
  push Not at hle
  have hempty : (∅ : Set (Fin 1 → Ω)) ∈ typicalEvents (Measure.pi fun _ : Fin 1 ↦ P) δ :=
    mem_typicalEvents_iff.mpr ⟨MeasurableSet.empty, by simpa using hle⟩
  exact hC ∅ (hsub hempty) ∅ (hsub hempty) (by simp)

/-- If `P` admits a measurable event of probability `1 / 2` and its single-trial `δ`-typical
events embed into a non-disjoint class `C 1`, then `1 / 2 < δ`. -/
theorem half_lt_of_balanced_of_typicalEvents_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hbal : ∃ A : Set Ω, MeasurableSet A ∧ P.real A = 1 / 2)
    {C : (n : ℕ) → Set (Set (Fin n → Ω))}
    (hC : ∀ A ∈ C 1, ∀ B ∈ C 1, ¬ Disjoint A B) {δ : ℝ}
    (hsub : typicalEvents (Measure.pi fun _ : Fin 1 ↦ P) δ ⊆ C 1) :
    1 / 2 < δ := by
  rcases hbal with ⟨A, hAm, hA⟩
  by_contra hle
  push Not at hle
  let μ : Measure (Fin 1 → Ω) := Measure.pi fun _ : Fin 1 ↦ P
  let S : Set (Fin 1 → Ω) := (fun ω : Fin 1 → Ω ↦ ω 0) ⁻¹' A
  have hSm : MeasurableSet S := hAm.preimage (measurable_pi_apply 0)
  have hmp : MeasurePreserving (Function.eval 0) μ P :=
    measurePreserving_eval (fun _ : Fin 1 ↦ P) 0
  have hS_meas : μ S = P A := hmp.measure_preimage hAm.nullMeasurableSet
  have hS_real : μ.real S = 1 / 2 := by
    rw [Measure.real_def, hS_meas, ← Measure.real_def, hA]
  have hSc_real : μ.real Sᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub hSm, hS_real]
    norm_num
  have hmem₁ : S ∈ typicalEvents μ δ := mem_typicalEvents_iff.mpr ⟨hSm, by linarith⟩
  have hmem₂ : Sᶜ ∈ typicalEvents μ δ := mem_typicalEvents_iff.mpr ⟨hSm.compl, by linarith⟩
  exact hC S (hsub hmem₁) Sᶜ (hsub hmem₂) disjoint_compl_right

/-- Under Cournot's principle for a practically certain family `C` at threshold `δ`, no
measurable event `A` can satisfy both `δ ≤ P.real A` and `δ ≤ 1 - P.real A`. -/
theorem not_le_real_and_le_one_sub_of_cournot_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {C : (n : ℕ) → Set (Set (Fin n → Ω))}
    (hC : IsPracticallyCertainFamily C) {δ : ℝ}
    (hsub : ∀ n, 1 ≤ n → typicalEvents (Measure.pi fun _ : Fin n ↦ P) δ ⊆ C n)
    {A : Set Ω} (hA : MeasurableSet A) :
    ¬ (δ ≤ P.real A ∧ δ ≤ 1 - P.real A) := by
  rintro ⟨h1, h2⟩
  let μ : Measure (Fin 1 → Ω) := Measure.pi fun _ : Fin 1 ↦ P
  let S : Set (Fin 1 → Ω) := (fun ω : Fin 1 → Ω ↦ ω 0) ⁻¹' A
  have hSm : MeasurableSet S := hA.preimage (measurable_pi_apply 0)
  have hmp : MeasurePreserving (Function.eval 0) μ P :=
    measurePreserving_eval (fun _ : Fin 1 ↦ P) 0
  have hS_real : μ.real S = P.real A := by
    rw [Measure.real_def, hmp.measure_preimage hA.nullMeasurableSet, ← Measure.real_def]
  have hSc_real : μ.real Sᶜ = 1 - P.real A := by
    rw [probReal_compl_eq_one_sub hSm, hS_real]
  have hmem₁ : S ∈ typicalEvents μ δ := mem_typicalEvents_iff.mpr ⟨hSm, by linarith⟩
  have hmem₂ : Sᶜ ∈ typicalEvents μ δ := mem_typicalEvents_iff.mpr ⟨hSm.compl, by linarith⟩
  exact hC.not_disjoint le_rfl (hsub 1 le_rfl hmem₁) (hsub 1 le_rfl hmem₂) disjoint_compl_right

/-- Without the multi-trial product rule, single-trial typicality does not determine `P`:
two distinct Bernoulli probability measures on `Bool` can have a union of `(3 / 4)`-typical
events containing no disjoint pair. -/
theorem exists_ne_typicalEvents_union_not_disjoint_single :
    ∃ P₁ P₂ : Measure Bool,
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧ P₁ ≠ P₂ ∧
      ∀ A ∈ typicalEvents P₁ (3 / 4 : ℝ) ∪ typicalEvents P₂ (3 / 4 : ℝ),
        ∀ B ∈ typicalEvents P₁ (3 / 4 : ℝ) ∪ typicalEvents P₂ (3 / 4 : ℝ),
          ¬ Disjoint A B := by
  let P₁ : Measure Bool := bernoulliMeasure true false ⟨9 / 10, by norm_num⟩
  let P₂ : Measure Bool := bernoulliMeasure true false ⟨4 / 5, by norm_num⟩
  refine ⟨P₁, P₂, inferInstance, inferInstance, ?_, ?_⟩
  · intro heq
    have h₁ : P₁.real {true} = 9 / 10 := by
      simp [P₁]
    have h₂ : P₂.real {true} = 4 / 5 := by
      simp [P₂]
    have h12 : P₁.real {true} = P₂.real {true} :=
      congrArg (fun μ : Measure Bool ↦ μ.real {true}) heq
    linarith
  · have htrue_mem : ∀ {p : unitInterval} {S : Set Bool},
        (p : ℝ) > 3 / 4 → 1 - (p : ℝ) < 3 / 4 →
        S ∈ typicalEvents (bernoulliMeasure true false p) (3 / 4 : ℝ) → true ∈ S := by
      intro p S _ hp1 hS
      have hle : (3 / 4 : ℝ) ≤ (bernoulliMeasure true false p).real S :=
        (mem_typicalEvents_iff.mp hS).2
      by_contra hnot
      by_cases hf : false ∈ S
      · have hval : (bernoulliMeasure true false p).real S = 1 - (p : ℝ) :=
          bernoulliMeasure_real_apply_of_notMem_of_mem p (MeasurableSet.of_discrete) hnot hf
        linarith
      · have hval : (bernoulliMeasure true false p).real S = 0 :=
          bernoulliMeasure_real_apply_of_notMem_of_notMem p (MeasurableSet.of_discrete) hnot hf
        linarith
    intro A hA B hB hdisj
    have hA_true : true ∈ A := by
      rcases hA with hA₁ | hA₂
      · exact htrue_mem (by norm_num) (by norm_num) hA₁
      · exact htrue_mem (by norm_num) (by norm_num) hA₂
    have hB_true : true ∈ B := by
      rcases hB with hB₁ | hB₂
      · exact htrue_mem (by norm_num) (by norm_num) hB₁
      · exact htrue_mem (by norm_num) (by norm_num) hB₂
    exact Set.disjoint_left.mp hdisj hA_true hB_true

/-! ### Intended-Domain Non-Vacuity and Situations 2–3 -/

/-- Fair coin tosses (`bernoulliMeasure true false (1 / 2)`) govern their `(2 / 3)`-typical
event family, which is practically certain, and any single-trial threshold embedding into it
must exceed `1 / 2`. -/
theorem cournotGoverns_bernoulli_half :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let C : (n : ℕ) → Set (Set (Fin n → Bool)) :=
      fun n ↦ typicalEvents (Measure.pi fun _ : Fin n ↦ P) (2 / 3 : ℝ)
    IsProbabilityMeasure P ∧ IsPracticallyCertainFamily C ∧ CournotGoverns P C ∧
      ∀ δ : ℝ, typicalEvents (Measure.pi fun _ : Fin 1 ↦ P) δ ⊆ C 1 → 1 / 2 < δ := by
  intro P C
  have hC : IsPracticallyCertainFamily C :=
    isPracticallyCertainFamily_typicalEvents P (by norm_num) (by norm_num)
  refine ⟨inferInstance, hC, cournotGoverns_typicalEvents_self P (by norm_num), ?_⟩
  intro δ hsub
  refine half_lt_of_balanced_of_typicalEvents_subset ?_
    (fun _ hA _ hB ↦ hC.not_disjoint le_rfl hA hB) hsub
  refine ⟨{true}, MeasurableSet.of_discrete, ?_⟩
  simp [P]

/-- The standard real Gaussian distribution assigns probability `1 / 2` to `Set.Iic 0`. -/
theorem gaussianReal_zero_one_Iic_zero :
    (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hneg : γ.map (fun x : ℝ ↦ -x) = γ := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsymm : γ (Set.Ici 0) = γ (Set.Iic 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (0 : ℝ) = Set.Ici 0 := by
      ext x
      simp
    calc γ (Set.Ici 0)
        = γ ((fun x : ℝ ↦ -x) ⁻¹' Set.Iic 0) := by rw [hpre]
      _ = (γ.map (fun x : ℝ ↦ -x)) (Set.Iic 0) :=
          (Measure.map_apply measurable_neg measurableSet_Iic).symm
      _ = γ (Set.Iic 0) := by rw [hneg]
  have hreal_eq : γ.real (Set.Ici 0) = γ.real (Set.Iic 0) := by
    simp [Measure.real_def, hsymm]
  have hnull : γ {0} = 0 := by
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_singleton 0
  have hzero : γ.real {0} = 0 := by
    simp [Measure.real_def, hnull]
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iic_union_Ici
  have hinter : Set.Iic (0 : ℝ) ∩ Set.Ici 0 = {0} := Set.Iic_inter_Ici.trans (Set.Icc_self 0)
  have hadd := measureReal_union_add_inter (μ := γ) (s := Set.Iic 0) (t := Set.Ici 0)
    measurableSet_Ici
  rw [hunion, hinter, probReal_univ, hzero, hreal_eq] at hadd
  change (gaussianReal 0 1).real (Set.Iic 0) = 1 / 2
  dsimp [γ] at hadd
  linarith

/-- The continuous non-atomic distribution `gaussianReal 0 1` governs its `(2 / 3)`-typical
event family, which is practically certain, and any single-trial threshold embedding into it
must exceed `1 / 2`. -/
theorem cournotGoverns_gaussianReal :
    let P : Measure ℝ := gaussianReal 0 1
    let C : (n : ℕ) → Set (Set (Fin n → ℝ)) :=
      fun n ↦ typicalEvents (Measure.pi fun _ : Fin n ↦ P) (2 / 3 : ℝ)
    NullSingletonClass P ∧ IsPracticallyCertainFamily C ∧ CournotGoverns P C ∧
      ∀ δ : ℝ, typicalEvents (Measure.pi fun _ : Fin 1 ↦ P) δ ⊆ C 1 → 1 / 2 < δ := by
  intro P C
  have hC : IsPracticallyCertainFamily C :=
    isPracticallyCertainFamily_typicalEvents P (by norm_num) (by norm_num)
  refine ⟨nullSingletonClass_gaussianReal one_ne_zero, hC,
    cournotGoverns_typicalEvents_self P (by norm_num), ?_⟩
  intro δ hsub
  exact half_lt_of_balanced_of_typicalEvents_subset
    ⟨Set.Iic 0, measurableSet_Iic, gaussianReal_zero_one_Iic_zero⟩
    (fun _ hA _ hB ↦ hC.not_disjoint le_rfl hA hB) hsub

/-- Situation 2: a single probability measure can govern two distinct practically certain
families of events. -/
theorem exists_two_practicallyCertainFamilies_same_measure :
    ∃ (P : Measure Bool) (C₁ C₂ : (n : ℕ) → Set (Set (Fin n → Bool))),
      IsProbabilityMeasure P ∧ IsPracticallyCertainFamily C₁ ∧ IsPracticallyCertainFamily C₂ ∧
      C₁ ≠ C₂ ∧ CournotGoverns P C₁ ∧ CournotGoverns P C₂ := by
  let P : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by norm_num⟩
  let C₁ : (n : ℕ) → Set (Set (Fin n → Bool)) :=
    fun n ↦ typicalEvents (Measure.pi fun _ : Fin n ↦ P) (2 / 3 : ℝ)
  let C₂ : (n : ℕ) → Set (Set (Fin n → Bool)) :=
    fun n ↦ typicalEvents (Measure.pi fun _ : Fin n ↦ P) (4 / 5 : ℝ)
  refine ⟨P, C₁, C₂, inferInstance,
    isPracticallyCertainFamily_typicalEvents P (by norm_num) (by norm_num),
    isPracticallyCertainFamily_typicalEvents P (by norm_num) (by norm_num), ?_,
    cournotGoverns_typicalEvents_self P (by norm_num),
    cournotGoverns_typicalEvents_self P (by norm_num)⟩
  intro heq
  let S : Set (Fin 1 → Bool) := (fun ω : Fin 1 → Bool ↦ ω 0) ⁻¹' {true}
  have hSm : MeasurableSet S := MeasurableSet.of_discrete
  have hmp : MeasurePreserving (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ P) P :=
    measurePreserving_eval (fun _ : Fin 1 ↦ P) 0
  have hS_real : (Measure.pi fun _ : Fin 1 ↦ P).real S = 3 / 4 := by
    rw [Measure.real_def, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      ← Measure.real_def]
    simp [P]
  have hmem₁ : S ∈ C₁ 1 := mem_typicalEvents_iff.mpr ⟨hSm, by linarith⟩
  have hmem₂ : S ∈ C₂ 1 := by
    rw [← heq]
    exact hmem₁
  have hle : (4 / 5 : ℝ) ≤ (Measure.pi fun _ : Fin 1 ↦ P).real S :=
    (mem_typicalEvents_iff.mp hmem₂).2
  linarith

/-- Situation 3: there exists a practically certain family of events governed by no probability
measure. -/
theorem exists_practicallyCertainFamily_no_governing_measure :
    ∃ C : (n : ℕ) → Set (Set (Fin n → Bool)),
      IsPracticallyCertainFamily C ∧
      ¬ ∃ P : Measure Bool, IsProbabilityMeasure P ∧ CournotGoverns P C := by
  let C : (n : ℕ) → Set (Set (Fin n → Bool)) := fun _ ↦ {Set.univ}
  refine ⟨C, isPracticallyCertainFamily_univ, ?_⟩
  rintro ⟨P, hP, hgov⟩
  rcases cournotGoverns_iff.mp hgov with ⟨δ, hδ, hsub⟩
  have hle1 : P.real {true} ≤ 1 := measureReal_le_one
  have hge0 : 0 ≤ P.real {true} := measureReal_nonneg
  by_cases h1 : P.real {true} = 1
  · let S : Set (Fin 1 → Bool) := (fun ω : Fin 1 → Bool ↦ ω 0) ⁻¹' {true}
    have hmp : MeasurePreserving (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ P) P :=
      measurePreserving_eval (fun _ : Fin 1 ↦ P) 0
    have hS_real : (Measure.pi fun _ : Fin 1 ↦ P).real S = 1 := by
      rw [Measure.real_def, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
        ← Measure.real_def, h1]
    have hmem : S ∈ C 1 :=
      hsub 1 le_rfl (mem_typicalEvents_iff.mpr ⟨MeasurableSet.of_discrete, by linarith⟩)
    rw [Set.mem_singleton_iff] at hmem
    have hfalse : (fun _ : Fin 1 ↦ false) ∈ S := by
      rw [hmem]
      exact Set.mem_univ _
    simp [S] at hfalse
  · by_cases h0 : P.real {true} = 0
    · have hfalse_eq : P.real {false} = 1 := by
        have hc : ({true} : Set Bool)ᶜ = {false} := by
          ext b
          cases b <;> simp
        rw [← hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete, h0]
        norm_num
      let S : Set (Fin 1 → Bool) := (fun ω : Fin 1 → Bool ↦ ω 0) ⁻¹' {false}
      have hmp : MeasurePreserving (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ P) P :=
        measurePreserving_eval (fun _ : Fin 1 ↦ P) 0
      have hS_real : (Measure.pi fun _ : Fin 1 ↦ P).real S = 1 := by
        rw [Measure.real_def, hmp.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
          ← Measure.real_def, hfalse_eq]
      have hmem : S ∈ C 1 :=
        hsub 1 le_rfl (mem_typicalEvents_iff.mpr ⟨MeasurableSet.of_discrete, by linarith⟩)
      rw [Set.mem_singleton_iff] at hmem
      have htrue : (fun _ : Fin 1 ↦ true) ∈ S := by
        rw [hmem]
        exact Set.mem_univ _
      simp [S] at htrue
    · have hIoo : P.real {true} ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hge0 (Ne.symm h0), lt_of_le_of_ne hle1 h1⟩
      have hev := eventually_relFreqSet_mem_typicalEvents_Ioo
        (P := P) (A := {true}) MeasurableSet.of_discrete hIoo hδ
      obtain ⟨n, hn, hmem⟩ := ((eventually_ge_atTop 1).and hev).exists
      have hCn : relFreqSet {true} n (Set.Ioo (0 : ℝ) 1) ∈ C n := hsub n hn hmem
      rw [Set.mem_singleton_iff] at hCn
      have hconst : (fun _ : Fin n ↦ false) ∈ relFreqSet {true} n (Set.Ioo (0 : ℝ) 1) := by
        rw [hCn]
        exact Set.mem_univ _
      rw [mem_relFreqSet_iff, relFreq_const_zero n (by simp)] at hconst
      norm_num at hconst

end Papers.arxiv_2410_05228
