module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bruno Galvan, "Cournot's principle for measure-theoretic probability", arXiv:2410.05228v2
(submitted 2024-10-07, revised 2025-01-27), https://arxiv.org/abs/2410.05228v2. Original paper
copyright (c) 2024 Bruno Galvan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2410_05228.Defs
import Papers.arxiv_2410_05228.Uniqueness

/-!
# Vague Typicality Threshold Discrepancy and Repair

Formalization of the Section 2.3 vague-typicality upper-bound discrepancy in Bruno Galvan's
*Cournot's principle for measure-theoretic probability* (`arXiv:2410.05228v2`), concrete
counterexamples on discrete and continuous probability spaces, the repaired `ε ≤ 1 / 3` bound
restoring properties `(a)`–`(c)`, and the Section 2.3 exclusion of `1 - 10⁻⁴⁰`.

## Main declarations

* `Papers.arxiv_2410_05228.typicalEvents_one_sub_subset_one_third` — `ε ≤ 2 / 3` yields
  `typicalEvents P (1 - ε) ⊆ typicalEvents P (1 / 3)`.
* `Papers.arxiv_2410_05228.exists_disjoint_of_eps_two_thirds_balanced` — on any probability measure
  admitting an event of probability `1 / 2`, taking `ε = 2 / 3` gives a
  `[1 / 3, 1 - 10⁻³⁰]`-vague typical instance violating `T ⊆ typicalEvents P (2 / 3)` and
  containing distinct disjoint events.
* `Papers.arxiv_2410_05228.bernoulli_half_vague_one_third_counterexample`,
  `Papers.arxiv_2410_05228.gaussian_vague_one_third_counterexample` — discrete (`bernoulliMeasure`)
  and continuous non-atomic (`gaussianReal`) instantiations of the disjoint-pair counterexample.
* `Papers.arxiv_2410_05228.typicalEvents_one_sub_subset_two_thirds_of_le`,
  `Papers.arxiv_2410_05228.strictTypicalEvents_one_sub_subset_two_thirds_of_le` — under the
  repaired bound `ε ≤ 1 / 3`, both `typicalEvents P (1 - ε)` and `strictTypicalEvents P (1 - ε)`
  lie in `typicalEvents P (2 / 3)`.
* `Papers.arxiv_2410_05228.vagueTypicalInstance_repaired_properties` — verification of the repaired
  inclusions and properties `(a)`–`(c)` for `[2 / 3, 1 - 10⁻³⁰]`-vague typical instances.
* `Papers.arxiv_2410_05228.bernoulli_half_repaired_vague_witness`,
  `Papers.arxiv_2410_05228.gaussian_repaired_vague_witness` — verification that
  `typicalEvents P (3 / 4)` and `strictTypicalEvents P (2 / 3)` are valid
  `[2 / 3, 1 - 10⁻³⁰]`-vague typical instances on `bernoulliMeasure true false (1 / 2)` and
  `gaussianReal 0 1`.
* `Papers.arxiv_2410_05228.not_subset_typicalEvents_one_sub_pow_forty`,
  `Papers.arxiv_2410_05228.not_isVagueTypicalInstance_one_sub_pow_forty` — explicit witness showing
  `typicalEvents P (1 - 10⁻⁴⁰)` fails the lower inclusion `typicalEvents P (1 - 10⁻³⁰) ⊆ T`
  and is not a vague typical instance.

## Source correspondence

* Section 2.3 (lines 284–322, specifically lines 306–321 and line 314): threshold bounds for vague
  typicality instances, properties `(a)`–`(c)`, and exclusion of `T(P, 1 - 10⁻⁴⁰)`.

## Formalization notes

In Section 2.3 (lines 306–321), the text writes `ε ≪ 1 ⇒ ε ≤ 2 / 3` and deduces
`T(P, 1 - 10⁻³⁰) ⊆ T ⊆ T(P, 2 / 3)` together with property `(c)` (no disjoint pairs in `T`).
Since `1 - 2 / 3 = 1 / 3`, `ε ≤ 2 / 3` only gives `T ⊆ T(P, 1 / 3)`, which admits disjoint pairs
on any probability space with an event of probability `1 / 2`. Replacing `ε ≤ 2 / 3` with
`ε ≤ 1 / 3` gives `1 - ε ≥ 2 / 3 > 1 / 2`, restoring `T ⊆ T(P, 2 / 3)` and property `(c)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2410_05228

/-! ### Consequences of `ε ≤ 2 / 3` and Balanced-Event Counterexamples -/

/-- If `ε ≤ 2 / 3`, then `(1 - ε)`-typical events are only guaranteed to lie in
`typicalEvents P (1 / 3)`. -/
theorem typicalEvents_one_sub_subset_one_third {α : Type*} [MeasurableSpace α]
    (P : Measure α) {ε : ℝ} (hε : ε ≤ 2 / 3) :
    typicalEvents P (1 - ε) ⊆ typicalEvents P (1 / 3) :=
  typicalEvents_antitone P (by linarith)

/-- For any probability measure `P` admitting a measurable event of probability `1 / 2`, taking
`ε = 2 / 3` and `T = typicalEvents P (1 - ε)` yields a `[1 / 3, 1 - 10⁻³⁰]`-vague typical
instance that fails `T ⊆ typicalEvents P (2 / 3)` and contains distinct disjoint events. -/
theorem exists_disjoint_of_eps_two_thirds_balanced {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hbal : ∃ A : Set Ω, MeasurableSet A ∧ P.real A = 1 / 2) :
    let ε : ℝ := 2 / 3
    let T : Set (Set Ω) := typicalEvents P (1 - ε)
    ε ≤ 2 / 3 ∧ IsVagueTypicalInstance P (1 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T ∧
      ¬ (T ⊆ typicalEvents P (2 / 3)) ∧ ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ Disjoint A B := by
  intro ε T
  rcases hbal with ⟨A, hAm, hA⟩
  have hAc_meas : MeasurableSet Aᶜ := hAm.compl
  have hAc_real : P.real Aᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub hAm, hA]
    norm_num
  have h1sub : (1 : ℝ) - ε = 1 / 3 := by norm_num [ε]
  have hA_mem : A ∈ T := mem_typicalEvents_iff.mpr ⟨hAm, by rw [h1sub, hA]; norm_num⟩
  have hAc_mem : Aᶜ ∈ T := mem_typicalEvents_iff.mpr ⟨hAc_meas, by rw [h1sub, hAc_real]; norm_num⟩
  have hinst : IsVagueTypicalInstance P (1 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T := by
    rw [isVagueTypicalInstance_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact isThresholdTypicalSet_iff.mpr ⟨1 - ε, Or.inl ⟨rfl, by norm_num [ε]⟩⟩
    · exact typicalEvents_antitone P (by norm_num [ε])
    · exact typicalEvents_antitone P (by norm_num [ε])
  have hnot_sub : ¬ (T ⊆ typicalEvents P (2 / 3)) := by
    intro hsub
    have hle : (2 / 3 : ℝ) ≤ P.real A := (mem_typicalEvents_iff.mp (hsub hA_mem)).2
    linarith
  have hne : A ≠ Aᶜ := by
    intro heq
    have hdisj : Disjoint A A := by
      conv_rhs => rw [heq]
      exact disjoint_compl_right
    have hempty : A = ∅ := disjoint_self.mp hdisj
    rw [hempty, measureReal_empty] at hA
    norm_num at hA
  exact ⟨le_rfl, hinst, hnot_sub, A, hA_mem, Aᶜ, hAc_mem, hne, disjoint_compl_right⟩

/-- On a fair coin toss `bernoulliMeasure true false (1 / 2)`, `typicalEvents P (1 - 2 / 3)` is
a `[1 / 3, 1 - 10⁻³⁰]`-vague typical instance that fails `T ⊆ typicalEvents P (2 / 3)` and
contains the distinct disjoint events `{true}` and `{false}`. -/
theorem bernoulli_half_vague_one_third_counterexample :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let T : Set (Set Bool) := typicalEvents P (1 - (2 / 3 : ℝ))
    IsProbabilityMeasure P ∧
      IsVagueTypicalInstance P (1 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T ∧
      ¬ (T ⊆ typicalEvents P (2 / 3)) ∧
      ({true} : Set Bool) ∈ T ∧ ({false} : Set Bool) ∈ T ∧
      ({true} : Set Bool) ≠ {false} ∧ Disjoint ({true} : Set Bool) {false} := by
  intro P T
  have htrue : P.real {true} = 1 / 2 := by simp [P]
  have hfalse : P.real {false} = 1 / 2 := by
    simp [P]
    norm_num
  have hmain := exists_disjoint_of_eps_two_thirds_balanced (P := P)
    ⟨{true}, MeasurableSet.of_discrete, htrue⟩
  refine ⟨inferInstance, hmain.2.1, hmain.2.2.1, ?_, ?_, ?_, ?_⟩
  · exact mem_typicalEvents_iff.mpr ⟨MeasurableSet.of_discrete, by linarith⟩
  · exact mem_typicalEvents_iff.mpr ⟨MeasurableSet.of_discrete, by linarith⟩
  · simp
  · simp

/-- On the continuous non-atomic standard normal distribution `gaussianReal 0 1`,
`typicalEvents P (1 - 2 / 3)` is a `[1 / 3, 1 - 10⁻³⁰]`-vague typical instance that fails
`T ⊆ typicalEvents P (2 / 3)` and contains the distinct disjoint events `Set.Iic 0` and
`(Set.Iic 0)ᶜ`. -/
theorem gaussian_vague_one_third_counterexample :
    let P : Measure ℝ := gaussianReal 0 1
    let T : Set (Set ℝ) := typicalEvents P (1 - (2 / 3 : ℝ))
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧
      IsVagueTypicalInstance P (1 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T ∧
      ¬ (T ⊆ typicalEvents P (2 / 3)) ∧
      Set.Iic (0 : ℝ) ∈ T ∧ (Set.Iic (0 : ℝ))ᶜ ∈ T ∧
      Set.Iic (0 : ℝ) ≠ (Set.Iic (0 : ℝ))ᶜ ∧ Disjoint (Set.Iic (0 : ℝ)) (Set.Iic (0 : ℝ))ᶜ := by
  intro P T
  have hIic : P.real (Set.Iic 0) = 1 / 2 := gaussianReal_zero_one_Iic_zero
  have hIic_compl : P.real (Set.Iic 0)ᶜ = 1 / 2 := by
    rw [probReal_compl_eq_one_sub measurableSet_Iic, hIic]
    norm_num
  have hmain := exists_disjoint_of_eps_two_thirds_balanced (P := P)
    ⟨Set.Iic 0, measurableSet_Iic, hIic⟩
  have hne : Set.Iic (0 : ℝ) ≠ (Set.Iic (0 : ℝ))ᶜ := by
    intro heq
    have h0 : (0 : ℝ) ∈ (Set.Iic (0 : ℝ))ᶜ := heq ▸ Set.mem_Iic.mpr le_rfl
    exact h0 (Set.mem_Iic.mpr le_rfl)
  refine ⟨inferInstance, nullSingletonClass_gaussianReal one_ne_zero,
    hmain.2.1, hmain.2.2.1, ?_, ?_, hne, disjoint_compl_right⟩
  · exact mem_typicalEvents_iff.mpr ⟨measurableSet_Iic, by linarith⟩
  · exact mem_typicalEvents_iff.mpr ⟨measurableSet_Iic.compl, by linarith⟩

/-! ### Repaired Bound `ε ≤ 1 / 3` and Properties `(a)–(c)` -/

/-- Under the repaired bound `ε ≤ 1 / 3`, every `(1 - ε)`-typical event lies in
`typicalEvents P (2 / 3)`. -/
theorem typicalEvents_one_sub_subset_two_thirds_of_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) {ε : ℝ} (hε : ε ≤ 1 / 3) :
    typicalEvents P (1 - ε) ⊆ typicalEvents P (2 / 3) :=
  typicalEvents_antitone P (by linarith)

/-- Under the repaired bound `ε ≤ 1 / 3`, every strictly `(1 - ε)`-typical event lies in
`typicalEvents P (2 / 3)`. -/
theorem strictTypicalEvents_one_sub_subset_two_thirds_of_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) {ε : ℝ} (hε : ε ≤ 1 / 3) :
    strictTypicalEvents P (1 - ε) ⊆ typicalEvents P (2 / 3) :=
  (strictTypicalEvents_subset_typicalEvents P (1 - ε)).trans
    (typicalEvents_one_sub_subset_two_thirds_of_le P hε)

/-- Every `[2 / 3, 1 - 10⁻³⁰]`-vague typical instance `T` for a probability measure `P` satisfies
the repaired inclusions and properties `(a)`–`(c)`. -/
theorem vagueTypicalInstance_repaired_properties {α : Type*} [MeasurableSpace α]
    {P : Measure α} [IsProbabilityMeasure P] {T : Set (Set α)}
    (hT : IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T) :
    typicalEvents P (1 - (10 : ℝ)⁻¹ ^ 30) ⊆ T ∧ T ⊆ typicalEvents P (2 / 3) ∧
      Set.univ ∈ T ∧ (∀ A ∈ T, ∀ B, MeasurableSet B → A ⊆ B → B ∈ T) ∧
      (∀ A ∈ T, ∀ B ∈ T, ¬ Disjoint A B) := by
  have hbounds := isVagueTypicalInstance_iff.mp hT
  exact ⟨hbounds.2.1, hbounds.2.2, hT.univ_mem (by norm_num),
    fun _ hA _ hB hAB ↦ hT.mem_of_subset hA hB hAB,
    fun _ hA _ hB ↦ hT.not_disjoint (by norm_num) hA hB⟩

private lemma repaired_vague_witnesses_of_prob {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) (typicalEvents P (3 / 4)) ∧
      IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30)
        (strictTypicalEvents P (2 / 3)) := by
  have h1 : IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) (typicalEvents P (3 / 4)) := by
    rw [isVagueTypicalInstance_iff]
    refine ⟨isThresholdTypicalSet_iff.mpr ⟨3 / 4, Or.inl ⟨rfl, by norm_num⟩⟩,
      typicalEvents_antitone P (by norm_num), typicalEvents_antitone P (by norm_num)⟩
  have h2 :
      IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) (strictTypicalEvents P (2 / 3)) := by
    rw [isVagueTypicalInstance_iff]
    refine ⟨isThresholdTypicalSet_iff.mpr ⟨2 / 3, Or.inr ⟨rfl, by norm_num⟩⟩, ?_,
      strictTypicalEvents_subset_typicalEvents P (2 / 3)⟩
    intro A hA
    obtain ⟨hAm, hAreal⟩ := mem_typicalEvents_iff.mp hA
    exact mem_strictTypicalEvents_iff.mpr ⟨hAm, lt_of_lt_of_le (by norm_num) hAreal⟩
  exact ⟨h1, h2⟩

/-- On `bernoulliMeasure true false (1 / 2)`, both `typicalEvents P (3 / 4)` and
`strictTypicalEvents P (2 / 3)` are valid `[2 / 3, 1 - 10⁻³⁰]`-vague typical instances and
therefore contain no disjoint events. -/
theorem bernoulli_half_repaired_vague_witness :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let T₁ : Set (Set Bool) := typicalEvents P (3 / 4)
    let T₂ : Set (Set Bool) := strictTypicalEvents P (2 / 3)
    IsProbabilityMeasure P ∧
      IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T₁ ∧
      IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T₂ ∧
      (∀ A ∈ T₁, ∀ B ∈ T₁, ¬ Disjoint A B) ∧
      (∀ A ∈ T₂, ∀ B ∈ T₂, ¬ Disjoint A B) := by
  intro P T₁ T₂
  obtain ⟨h1, h2⟩ := repaired_vague_witnesses_of_prob P
  exact ⟨inferInstance, h1, h2,
    (vagueTypicalInstance_repaired_properties h1).2.2.2.2,
    (vagueTypicalInstance_repaired_properties h2).2.2.2.2⟩

/-- On `gaussianReal 0 1`, both `typicalEvents P (3 / 4)` and `strictTypicalEvents P (2 / 3)` are
valid `[2 / 3, 1 - 10⁻³⁰]`-vague typical instances and therefore contain no disjoint events. -/
theorem gaussian_repaired_vague_witness :
    let P : Measure ℝ := gaussianReal 0 1
    let T₁ : Set (Set ℝ) := typicalEvents P (3 / 4)
    let T₂ : Set (Set ℝ) := strictTypicalEvents P (2 / 3)
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧
      IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T₁ ∧
      IsVagueTypicalInstance P (2 / 3) (1 - (10 : ℝ)⁻¹ ^ 30) T₂ ∧
      (∀ A ∈ T₁, ∀ B ∈ T₁, ¬ Disjoint A B) ∧
      (∀ A ∈ T₂, ∀ B ∈ T₂, ¬ Disjoint A B) := by
  intro P T₁ T₂
  obtain ⟨h1, h2⟩ := repaired_vague_witnesses_of_prob P
  exact ⟨inferInstance, nullSingletonClass_gaussianReal one_ne_zero, h1, h2,
    (vagueTypicalInstance_repaired_properties h1).2.2.2.2,
    (vagueTypicalInstance_repaired_properties h2).2.2.2.2⟩

/-! ### Exclusion of Too-Stringent Lower Thresholds -/

/-- For `P = bernoulliMeasure true false (1 - 10⁻³⁵)`, `typicalEvents P (1 - 10⁻⁴⁰)` excludes
`{true} ∈ typicalEvents P (1 - 10⁻³⁰)` and therefore fails the lower inclusion
`typicalEvents P (1 - 10⁻³⁰) ⊆ typicalEvents P (1 - 10⁻⁴⁰)`. -/
theorem not_subset_typicalEvents_one_sub_pow_forty :
    let P : Measure Bool :=
      bernoulliMeasure true false ⟨1 - (10 : ℝ)⁻¹ ^ 35, by norm_num⟩
    ¬ (typicalEvents P (1 - (10 : ℝ)⁻¹ ^ 30) ⊆ typicalEvents P (1 - (10 : ℝ)⁻¹ ^ 40)) := by
  intro P hsub
  have hreal : P.real {true} = 1 - (10 : ℝ)⁻¹ ^ 35 := by simp [P]
  have hmem30 : ({true} : Set Bool) ∈ typicalEvents P (1 - (10 : ℝ)⁻¹ ^ 30) :=
    mem_typicalEvents_iff.mpr ⟨MeasurableSet.of_discrete, by norm_num [hreal]⟩
  have hle40 : 1 - (10 : ℝ)⁻¹ ^ 40 ≤ P.real {true} :=
    (mem_typicalEvents_iff.mp (hsub hmem30)).2
  norm_num [hreal] at hle40

/-- Consequently, for `P = bernoulliMeasure true false (1 - 10⁻³⁵)` and any lower threshold `lo`,
`typicalEvents P (1 - 10⁻⁴⁰)` is not a `[lo, 1 - 10⁻³⁰]`-vague typical instance. -/
theorem not_isVagueTypicalInstance_one_sub_pow_forty (lo : ℝ) :
    let P : Measure Bool :=
      bernoulliMeasure true false ⟨1 - (10 : ℝ)⁻¹ ^ 35, by norm_num⟩
    ¬ IsVagueTypicalInstance P lo (1 - (10 : ℝ)⁻¹ ^ 30)
      (typicalEvents P (1 - (10 : ℝ)⁻¹ ^ 40)) := by
  intro P hinst
  exact not_subset_typicalEvents_one_sub_pow_forty (isVagueTypicalInstance_iff.mp hinst).2.1

end Papers.arxiv_2410_05228
